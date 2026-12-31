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
} from "../src/index.ts";
import { at } from "./vectors.ts";

const key = () => Keypair.generate().publicKey;
const [user, mint, stranger, silent] = [key(), key(), key(), key()];
const { coin, maker } = at.of(mint);
const log = (...numbers: bigint[]) => `Program log: ${numbers.map((n) => `0x${n.toString(16)}`).join(", ")}`;
const [x, y] = [4_000_000_000n, 1_000_000_000_000_000n];

/** A transaction with these programs and accounts, and what it logged. The inner calls belong to the first instruction. */
function sent(calls: PublicKey[][], inner: PublicKey[][], logMessages: string[], err: unknown = null): SentTransaction {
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

test("a spot trade, also when another program sends it", () => {
  const wanted = { kind: "buy", who: user, money: 5_000_000n, coins: 2n * 10n ** 12n, price: 25_000n, after: 40_000n, last: false };
  const direct = sent([[at.pad, user, coin]], [], runs(at.pad, 1, buy));
  assert.deepEqual(eventsIn(direct, at), [{ ...wanted, ...place, index: 0 }]);
  const through = sent([[stranger, user, coin]], [[at.pad, user, coin]], runs(stranger, 1, ...runs(at.pad, 2, buy)));
  const who = through.transaction.message.staticAccountKeys[1];
  assert.deepEqual(eventsIn(through, at), [{ ...wanted, ...place, who, index: 0 }]);
});

test("a perp trade belongs to the trader of Core's instruction", () => {
  const trade = [at.core, at.dex, at.portfolio(user), user, maker, at.pad, coin, INSTRUCTIONS_SYSVAR];
  const lines = runs(at.core, 1, ...runs(at.pad, 2, log(108n, 3_000_000n, 39_000n, x, y)), log(23n, 1n, 2n, 3n, 4n));
  const [event] = eventsIn(sent([trade], [[at.pad, coin, maker, INSTRUCTIONS_SYSVAR]], lines), at);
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

test("launches, prices, claims and what a sale pays on top", () => {
  assert.deepEqual(eventOf([101n, 7n, 2n, x, y], user), { kind: "launch", number: 7n, tier: 2, after: 40_000n });
  assert.deepEqual(eventOf([109n, 39_000n, 40_000n, x, y], user), { kind: "price", mark: 39_000n, after: 40_000n });
  assert.deepEqual(eventOf([110n, 5n, 0n, 0n, 0n], user), { kind: "claim", by: "creator", amount: 5n });
  assert.deepEqual(eventOf([111n, 5n, 0n, 0n, 0n], user), { kind: "claim", by: "protocol", amount: 5n });
  assert.deepEqual(eventOf([112n, 5n, 0n, 0n, 0n], user), { kind: "extra", who: user, amount: 5n });
  assert.equal(eventOf([1n, 2n, 3n, 4n, 5n], user), null);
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
