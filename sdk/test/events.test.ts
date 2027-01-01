import assert from "node:assert/strict";
import { test } from "node:test";
import {
  type HistoryRpc,
  INSTRUCTIONS_SYSVAR,
  Keypair,
  type PublicKey,
  type SentTransaction,
  eventOf,
  eventsIn,
  readCoinHistory,
  readTraderHistory,
} from "../src/index.ts";
import { at } from "./vectors.ts";

const key = () => Keypair.generate().publicKey;
const [user, mint, stranger, silent] = [key(), key(), key(), key()];
const { coin, maker } = at.of(mint);
const log = (...numbers: bigint[]) => `Program log: ${numbers.map((n) => `0x${n.toString(16)}`).join(", ")}`;
const [x, y] = [4_000_000_000n, 1_000_000_000_000_000n];

/** A transaction with these programs and accounts, and what it logged. The inner calls belong to the first instruction. */
function sent(calls: PublicKey[][], inner: PublicKey[][], logMessages: string[] | null, err: unknown = null): SentTransaction {
  const keys = [...new Map([...calls, ...inner].flat().map((k) => [k.toBase58(), k])).values()];
  const index = (k: PublicKey) => keys.findIndex((one) => one.equals(k));
  const [first, later] = [keys.slice(0, 3), keys.slice(3)];
  return {
    slot: 9,
    blockTime: 1_800_000_000,
    transaction: {
      signatures: ["sig"],
      message: {
        staticAccountKeys: first,
        compiledInstructions: calls.map(([program, ...accounts]) => {
          return { programIdIndex: index(program!), accountKeyIndexes: accounts.map(index) };
        }),
      },
    },
    meta: {
      err,
      logMessages,
      loadedAddresses: { writable: later.slice(0, 1), readonly: later.slice(1) },
      innerInstructions: [
        {
          index: 0,
          instructions: inner.map(([program, ...accounts]) => ({ programIdIndex: index(program!), accounts: accounts.map(index) })),
        },
      ],
    },
  };
}
const runs = (program: PublicKey, depth: number, ...lines: string[]) => [
  `Program ${program.toBase58()} invoke [${depth}]`,
  ...lines,
  `Program ${program.toBase58()} consumed 9 of 200000 compute units`,
  `Program ${program.toBase58()} success`,
];
const buy = log(102n, 5_000_000n, 2_000_000_000_000n, x, y);
const place = { coin, signature: "sig", slot: 9, time: 1_800_000_000 };
/** The log of a perp trade, the accounts of Core's instruction, and those of its call of the pad. */
const perp = (caller: PublicKey) => runs(caller, 1, ...runs(at.pad, 2, log(105n, 3_000_000n, 39_000n, x, y)));
const trade = [at.core, at.dex, at.portfolio(user), user, maker, at.pad, coin, INSTRUCTIONS_SYSVAR];
const question = [at.pad, coin, maker, INSTRUCTIONS_SYSVAR];

test("a spot trade, also when another program sends it", () => {
  const wanted = { kind: "buy", who: user, money: 5_000_000n, coins: 2n * 10n ** 12n, price: 25_000n, after: 40_000n, last: false };
  const direct = sent([[at.pad, user, coin]], [], runs(at.pad, 1, buy));
  assert.deepEqual(eventsIn(direct, at), [{ ...wanted, ...place, index: 0 }]);
  const through = sent([[stranger, user, coin]], [[at.pad, user, coin]], runs(stranger, 1, ...runs(at.pad, 2, buy)));
  const who = through.transaction.message.staticAccountKeys[1];
  assert.deepEqual(eventsIn(through, at), [{ ...wanted, ...place, who, index: 0 }]);
});

test("a perp trade belongs to the trader of Core's instruction", () => {
  const lines = runs(at.core, 1, ...runs(at.pad, 2, log(108n, 3_000_000n, 39_000n, x, y)), log(23n, 1n, 2n, 3n, 4n));
  const [event] = eventsIn(sent([trade], [question], lines), at);
  const wanted = { kind: "close long", who: user, money: 117_000n, coins: 3n * 10n ** 10n, price: 39_000n, after: 40_000n };
  assert.deepEqual(event, { ...wanted, last: false, ...place, index: 0 });
});

test("lines of other programs do not count, and quiet instructions do not confuse", () => {
  const calls = [[stranger, user, coin], [silent, user], [at.pad, user, coin], [stranger, coin]];
  const lines = [...runs(stranger, 1, buy), ...runs(at.pad, 1, buy), ...runs(stranger, 1, buy)];
  assert.equal(eventsIn(sent(calls, [], lines), at).length, 1);
  assert.deepEqual(eventsIn(sent(calls, [], lines, { InstructionError: [3, "InvalidArgument"] }), at), []);
  assert.deepEqual(eventsIn(sent(calls, [], runs(at.pad, 1, "Program log: hello", log(999n, 0n, 0n, 0n, 0n))), at), []);
});

test("behind the cut of a long log nothing counts", () => {
  // the line that says that the pad has ended did not fit any more, and what follows is a lie of the program that called it
  const [calls, asks, says] = [...runs(stranger, 1).slice(0, 1), ...runs(at.pad, 2, buy)];
  const lines = [calls!, asks!, says!, "Log truncated", log(103n, 1n, 1n, 1n, 1n)];
  const events = eventsIn(sent([[stranger, user, coin]], [[at.pad, user, coin]], lines), at);
  assert.deepEqual(events.map((one) => one.kind), ["buy"]);
});

test("a perp trade counts only in a call of Core, with a trader and a coin", () => {
  const count = (calls: PublicKey[][], inner: PublicKey[][], lines: string[]) => eventsIn(sent(calls, inner, lines), at).length;
  assert.equal(count([trade], [question], perp(at.core)), 1);
  assert.equal(count([[stranger, ...trade.slice(1)]], [question], perp(stranger)), 0);
  assert.equal(count([question], [], runs(at.pad, 1, log(105n, 3_000_000n, 39_000n, x, y))), 0);
  assert.equal(count([trade.slice(0, 3)], [question], perp(at.core)), 0);
  assert.equal(count([trade], [[at.pad]], perp(at.core)), 0);
  assert.equal(count([[at.pad, user]], [], runs(at.pad, 1, buy)), 0);
});

test("no transaction stops the reader", () => {
  let seed = 7;
  const random = (below: number) => (seed = (seed * 48_271) % 2_147_483_647) % below;
  /** This list, but now and then something in it is missing or wrong. */
  const torn = <T>(list: readonly T[], wrong: () => T): T[] =>
    list.flatMap((one) => (random(12) > 0 ? [one] : random(2) > 0 ? [wrong()] : []));
  const any = () => random(12);
  const line = () => log(BigInt(101 + random(16)), 5n, BigInt(random(2)), x, BigInt(random(2)));
  const whole = [
    sent([[at.pad, user, coin]], [], runs(at.pad, 1, buy, line())),
    sent([[stranger, user, coin]], [[at.pad, user, coin]], runs(stranger, 1, ...runs(at.pad, 2, buy))),
    sent([trade], [question], perp(at.core)),
  ];
  let events = 0;
  for (let n = 0; n < 6_000; n++) {
    const { transaction, meta } = whole[n % 3]!;
    const { staticAccountKeys, compiledInstructions } = transaction.message;
    const message = {
      staticAccountKeys: torn(staticAccountKeys, () => silent),
      compiledInstructions: compiledInstructions.map((one) => {
        return { programIdIndex: torn([one.programIdIndex], any)[0] ?? 99, accountKeyIndexes: torn(one.accountKeyIndexes, any) };
      }),
    };
    const innerInstructions = meta!.innerInstructions!.map(({ index, instructions }) => {
      return { index, instructions: instructions.map((one) => ({ ...one, accounts: torn(one.accounts, any) })) };
    });
    const logMessages = torn(meta!.logMessages!, line);
    const found = eventsIn({ slot: 9, transaction: { ...transaction, message }, meta: { ...meta!, innerInstructions, logMessages } }, at);
    for (const one of found) assert.ok(one.coin && (!("who" in one) || one.who));
    events += found.length;
  }
  assert.ok(events > 1_000, `${events}`);
});

test("the way to Raydium belongs to the coin, wherever its account stands", () => {
  const calls = [[at.pad, user, coin], [at.pad, coin, maker], [at.pad, coin]];
  const lines = [113n, 114n, 115n].flatMap((code) => runs(at.pad, 1, log(code, 5n, 6n, x, y)));
  const events = eventsIn(sent(calls, [], lines), at);
  assert.deepEqual(events.map((one) => [one.kind, one.coin]), [["move", coin], ["collect", coin], ["keep", coin]]);
});

test("launches, prices, claims, the way to Raydium and what a trade pays on top", () => {
  assert.deepEqual(eventOf([101n, 7n, 2n, x, y], user), { kind: "launch", number: 7n, tier: 2, after: 40_000n });
  assert.deepEqual(eventOf([109n, 39_000n, 40_000n, x, y], user), { kind: "price", mark: 39_000n, after: 40_000n });
  assert.deepEqual(eventOf([110n, 5n, 0n, 0n, 0n], user), { kind: "claim", by: "creator", amount: 5n });
  assert.deepEqual(eventOf([111n, 5n, 0n, 0n, 0n], user), { kind: "claim", by: "protocol", amount: 5n });
  assert.deepEqual(eventOf([112n, 5n, 0n, 0n, 0n], user), { kind: "extra", who: user, amount: 5n, coins: 0n });
  assert.deepEqual(eventOf([112n, 0n, 7n, 0n, 0n], user), { kind: "extra", who: user, amount: 0n, coins: 7n });
  assert.deepEqual(eventOf([113n, 5n, 6n, 7n, 0n], user), { kind: "move", lamports: 5n, coins: 6n, cost: 7n });
  assert.deepEqual(eventOf([114n, 5n, 2n, 0n, 0n], user), { kind: "collect", amount: 5n, creator: 2n });
  assert.deepEqual(eventOf([115n, 5n, 6n, x, y], user), { kind: "keep", lamports: 5n, coins: 6n, after: 40_000n });
  assert.equal(eventOf([1n, 2n, 3n, 4n, 5n], user), null);
  assert.equal(eventOf([102n, 5n, 0n, x, y], user), null, "coins for nothing have no price");
});

test("a page ends in front of a transaction that the node cannot show yet", async () => {
  const shown = new Map([1, 2, 3, 4].map((n) => {
    const lines = runs(at.pad, 1, log(102n, BigInt(n), 1n, x, y));
    return [`s${n}`, sent([[at.pad, user, coin]], [], lines)];
  }));
  let missing = ["s4", "s2"];
  const asked: unknown[] = [];
  const rpc: HistoryRpc = {
    getSignaturesForAddress: async (address, options) => {
      asked.push([address, options]);
      return ["s4", "bad", "s3", "s2", "s1"].map((signature) => ({ signature, err: signature === "bad" ? "x" : null }));
    },
    getTransaction: async (signature) => (missing.includes(signature) ? null : shown.get(signature)!),
  };
  const page = await readCoinHistory(rpc, at, mint, { limit: 5 });
  assert.deepEqual(page.events.map((one) => "money" in one && one.money), [1n, 3n]);
  assert.deepEqual([page.newest, page.older], ["bad", "s1"]);
  missing = [];
  const all = await readCoinHistory(rpc, at, mint, { until: "s0" });
  assert.deepEqual([all.events.length, all.newest, all.older], [4, "s4", undefined]);
  assert.deepEqual(asked, [[coin, { limit: 5 }], [coin, { limit: 100, until: "s0" }]]);
});

test("a transaction that the node shows a moment later is not lost", async () => {
  const late = new Set(["s1", "s2"]);
  const rpc: HistoryRpc = {
    getSignaturesForAddress: async () => ["s3", "s2", "s1"].map((signature) => ({ signature, err: null })),
    getTransaction: async (signature) => {
      const tx = sent([[at.pad, user, coin]], [], runs(at.pad, 1, log(102n, BigInt(signature.slice(1)), 1n, x, y)));
      return late.delete(signature) ? null : tx;
    },
  };
  const { events, newest } = await readCoinHistory(rpc, at, mint);
  assert.deepEqual(events.map((one) => "money" in one && one.money), [1n, 2n, 3n]);
  assert.equal(newest, "s3");
});

test("a history says how many of its transactions have no whole log", async () => {
  const shown: Record<string, string[] | null> = {
    whole: perp(at.core),
    cut: [...perp(at.core), "Log truncated"],
    none: null,
    failed: [...perp(at.core), "Log truncated"],
  };
  const rpc: HistoryRpc = {
    getSignaturesForAddress: async () => Object.keys(shown).map((signature) => ({ signature, err: signature === "failed" ? "x" : null })),
    getTransaction: async (signature) => sent([trade], [question], shown[signature]!),
  };
  for (const { events, cut } of [await readCoinHistory(rpc, at, mint), await readTraderHistory(rpc, at, user)]) {
    assert.deepEqual([events.length, cut], [2, 2]);
  }
});
