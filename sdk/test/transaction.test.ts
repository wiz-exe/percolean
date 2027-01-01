import assert from "node:assert/strict";
import { type TestContext, test } from "node:test";
import {
  AddressLookupTableAccount,
  Keypair,
  MOST_BYTES,
  MOST_UNITS,
  NOBODY,
  PublicKey,
  type SendOptions,
  type SendRpc,
  type TransactionInstruction,
  actions,
  base58,
  buildTransaction,
  bytesOf,
  createMetadata,
  decodeConfig,
  decodeMetadata,
  pack,
  pad,
  send,
  sendAction,
  sharedAddresses,
  unitsFor,
} from "../src/index.ts";
import { signer } from "./bank.ts";
import { at, records } from "./vectors.ts";

const wallet = Keypair.generate();
const payer = wallet.publicKey;
const blockhash = NOBODY.toBase58();
const inUse = { deactivationSlot: 2n ** 64n - 1n, lastExtendedSlot: 0, lastExtendedSlotStartIndex: 0 };
const config = decodeConfig(records.find((r) => r.kind === "Config")!.data);
const state = { ...inUse, addresses: sharedAddresses(at, config) };
const table = new AddressLookupTableAccount({ key: Keypair.generate().publicKey, state });

const longest = { name: "n".repeat(32), symbol: "s".repeat(10), uri: `https://${"u".repeat(192)}` };
function launch(): TransactionInstruction[] {
  const salt = actions.freshSalt(at, payer);
  const order = actions.launch(at, config, { creator: payer, salt, tier: 2, firstBuy: 50_000_000n, ...longest });
  assert.ok(!("error" in order));
  return order.instructions;
}

test("the size is the one that web3.js writes down", () => {
  const some = [[], [pad.openPortfolio(at, { user: payer })], launch()];
  for (const instructions of some) {
    for (const tables of [[], [table]]) {
      const transaction = buildTransaction(instructions, { payer, blockhash, units: 1, priorityFee: 1n, tables });
      assert.equal(bytesOf(instructions, payer, tables), transaction.serialize().length);
    }
  }
  assert.ok(bytesOf([...launch(), ...launch(), pad.tend(at, { mint: payer })], payer) > MOST_BYTES);
});

test("the largest launch fits, also without a lookup table", () => {
  assert.equal(launch().length, 6);
  assert.ok(bytesOf(launch(), payer) <= MOST_BYTES);
});

test("a mint whose address is not above the one of SOL is never launched", () => {
  let tried = 0;
  /** Salts that are counted up, until five of them were of no use. */
  const random = (bytes: Uint8Array) => {
    new DataView(bytes.buffer).setUint32(0, tried++);
    return bytes;
  };
  const isGood = (salt: Uint8Array) => at.mint(payer, salt).toBytes()[0]! > 6;
  let refused = 0;
  while (refused < 5) {
    const from = tried;
    assert.ok(isGood(actions.freshSalt(at, payer, random)));
    for (let n = from; n < tried - 1; n++, refused++) {
      const salt = new Uint8Array(32);
      new DataView(salt.buffer).setUint32(0, n);
      assert.ok(!isGood(salt));
      assert.deepEqual(actions.launch(at, config, { creator: payer, salt, tier: 1, name: "a", symbol: "b", uri: "c" }), { error: 1009 });
    }
  }
});

test("compute limits", () => {
  assert.deepEqual([unitsFor(0), unitsFor(100_000), unitsFor(1_390_000)], [20_000, 130_000, MOST_UNITS]);
  const budget = (priorityFee: bigint) => {
    const { message } = buildTransaction([], { payer, blockhash, units: 7, priorityFee });
    return message.compiledInstructions.map((one) => [...one.data]);
  };
  assert.deepEqual(budget(0n), [[2, 7, 0, 0, 0]]);
  assert.deepEqual(budget(258n), [[2, 7, 0, 0, 0], [3, 2, 1, 0, 0, 0, 0, 0, 0]]);
});

test("the name of a coin", () => {
  const { keys, data } = createMetadata(at, { creator: payer, mint: table.key, name: "Größe", symbol: "GR", uri: "https://a.b" });
  // op, three strings with their length, a royalty of 0, no creators, collection, uses, not mutable, no details
  const strings = ["070000004772c3b6c39f65", "020000004752", "0b00000068747470733a2f2f612e62"];
  assert.equal(Buffer.from(data).toString("hex"), ["21", ...strings, "0000", "00", "00", "00", "00", "00"].join(""));
  const flags = keys.map((k) => (k.isSigner ? "s" : "") + (k.isWritable ? "w" : ""));
  assert.deepEqual(flags, ["w", "", "s", "sw", "s", ""]);
  assert.throws(() => createMetadata(at, { creator: payer, mint: table.key, ...longest, symbol: "é".repeat(6) }), RangeError);
  assert.throws(() => createMetadata(at, { creator: payer, mint: table.key, ...longest, name: "" }), RangeError);

  // Metaplex pads what it stores
  const text = (value: string, size: number) => {
    const bytes = new Uint8Array(size);
    bytes.set(new TextEncoder().encode(value));
    return pack(size, 0, 0, 0, bytes);
  };
  const texts = [text("Größe", 32), text("GR", 10), text("https://a.b", 200)];
  const account = pack(4, payer.toBytes(), table.key.toBytes(), ...texts, 0, 0);
  const names = { mint: table.key, name: "Größe", symbol: "GR", uri: "https://a.b" };
  assert.deepEqual(decodeMetadata(account), { ...names, mutable: true });
  // no creators or a list of them, whether it was sold already, and whether it can be changed
  const person = new Uint8Array(34).fill(1);
  const list = (count: number) => [1, count, 0, 0, 0, ...Array.from({ length: count }, () => person)];
  for (const creators of [[0], list(0), list(1), list(5)]) {
    for (const mutable of [true, false]) {
      const whole = pack(account, ...creators, 0, Number(mutable), new Uint8Array(200));
      assert.deepEqual(decodeMetadata(whole), { ...names, mutable });
      const upToFlag = account.length + pack(...creators).length + 1;
      for (let length = account.length; length <= upToFlag; length++) {
        assert.deepEqual(decodeMetadata(whole.subarray(0, length)), { ...names, mutable: true }, "what is not there cannot be read");
      }
    }
  }
  assert.equal(decodeMetadata(pack(account, 2, 0, 0, 0, 0, 0, 0)).mutable, true, "neither with nor without creators");
});

test("base58 is the one of web3.js", () => {
  for (const key of [payer, NOBODY, table.key, at.config, new PublicKey(new Uint8Array(32).fill(1, 5))]) {
    assert.equal(base58(key.toBytes()), key.toBase58());
  }
});

/** What a node says about the transaction. "nothing": it does not answer this question. "down": it answers none. */
type Answer = "unknown" | "processed" | "confirmed" | "refused" | "nothing" | "down";
/** The answer by the second, and by how many times the transaction has come. */
type Says = (second: number, times: number) => Answer;

/**
 * `send` with a node that is made up. Five seconds pass with each question about the transaction, and a slot takes 400 ms. So the
 * blockhash is too old after 60 seconds. `behind`: how many slots the answers about the transaction are old. `swapsAt`: the second in which
 * the wallet signs, with the newest blockhash instead of ours.
 */
async function sending(t: TestContext, says: Says, { behind = 0, isStuck = false, swapsAt = 0 } = {}) {
  t.mock.timers.enable({ apis: ["Date"] });
  let [second, times, name] = [0, 0, ""];
  const slot = () => (isStuck ? 1_000 : 1_000 + Math.floor(second * 2.5));
  const ask = () => {
    const answer = says(second, times);
    if (answer === "down") throw new Error("fetch failed");
    return answer;
  };
  let fail: (problem: Error) => void;
  const endless = new Promise<never>((_, reject) => (fail = reject));
  const rpc: SendRpc = {
    simulateTransaction: async () => ({ context: { slot: 1_000 }, value: { err: null, logs: [] } }),
    getLatestBlockhashAndContext: async () => {
      if (times > 0) ask();
      return { context: { slot: slot() }, value: { blockhash, lastValidBlockHeight: slot() - 70 + 150 } };
    },
    sendRawTransaction: async (data) => {
      const signature = base58(data.subarray(1, 65));
      assert.ok(times++ === 0 || signature === name, "the same bytes each time");
      name = signature;
      ask();
      return name;
    },
    getSignatureStatuses: async (names) => {
      if (second > 1_000) return new Promise(() => fail(new Error("it never ends")));
      second += 5;
      t.mock.timers.tick(5_000);
      assert.deepEqual(names, [name]);
      const confirmationStatus = ask();
      if (confirmationStatus === "nothing") throw new Error("fetch failed");
      const err = confirmationStatus === "refused" ? { InstructionError: [0, { Custom: 1021 }] } : null;
      const status = confirmationStatus === "unknown" ? null : { slot: 1_001, err, confirmationStatus };
      return { context: { slot: slot() - behind }, value: [status] };
    },
  };
  const sign: SendOptions["sign"] = (transaction) => {
    if (swapsAt > 0) {
      second = swapsAt;
      t.mock.timers.tick(swapsAt * 1_000);
      transaction.message.recentBlockhash = payer.toBase58();
    }
    return signer(wallet)(transaction);
  };
  const steps: (string | undefined)[] = [];
  const result = await Promise.race([send(rpc, [], { payer, sign, pause: 0, onStep: (...step) => steps.push(...step) }), endless]);
  assert.deepEqual(steps, ["simulating", "signing", "sending", "confirming", name]);
  const { signature } = "sent" in result ? result.sent : result.failure;
  assert.equal(signature, name);
  return { end: "sent" in result ? "sent" : result.failure.code, second, times };
}

const down = (from: number, to: number, says: Says): Says => {
  return (second, times) => (from <= second && second < to ? "down" : says(second, times));
};
const ends: [title: string, says: Says, end: { end: string | number; second: number }, how?: Parameters<typeof sending>[2]][] = [
  ["the answer to the first sending is lost", down(0, 1, () => "confirmed"), { end: "sent", second: 5 }],
  ["the transaction itself is lost at first", (_, times) => (times < 4 ? "unknown" : "confirmed"), { end: "sent", second: 20 }],
  ["the programs refuse it", () => "refused", { end: 1021, second: 5 }],
  ["it is too late", () => "unknown", { end: "BlockhashNotFound", second: 70 }],
  ["it is in a block when the time is over", (s) => (s < 90 ? "processed" : "confirmed"), { end: "sent", second: 90 }],
  ["the network drops the block that it was in", (s) => (s < 90 ? "processed" : "unknown"), { end: "BlockhashNotFound", second: 90 }],
  ["a node that is behind knows it later", (s) => (s < 75 ? "unknown" : "confirmed"), { end: "sent", second: 75 }, { behind: 20 }],
  ["a node that is behind never knows it", () => "unknown", { end: "BlockhashNotFound", second: 75 }, { behind: 20 }],
  ["the network is down for a while", down(5, 40, (s) => (s < 50 ? "unknown" : "confirmed")), { end: "sent", second: 50 }],
  ["the network is down", down(5, Infinity, () => "unknown"), { end: "NoAnswer", second: 95 }],
  ["the network was down for so long that it can have forgotten it", down(5, 70, () => "unknown"), { end: "NoAnswer", second: 70 }],
  ["the node stands still", () => "unknown", { end: "NoAnswer", second: 50 }, { isStuck: true }],
  ["the node does not answer this question", () => "nothing", { end: "NoAnswer", second: 95 }],
  ["the wallet puts in a newer blockhash", (s) => (s < 95 ? "unknown" : "confirmed"), { end: "sent", second: 95 }, { swapsAt: 40 }],
  ["it is too late for a newer blockhash as well", () => "unknown", { end: "BlockhashNotFound", second: 110 }, { swapsAt: 40 }],
];
for (const [title, says, end, how] of ends) {
  test(`sending: ${title}`, async (t) => {
    const { times, ...found } = await sending(t, says, how);
    assert.deepEqual(found, end);
  });
}

test("a transaction that comes back without the signature of this wallet is not sent", async () => {
  const rpc: SendRpc = {
    simulateTransaction: async () => ({ context: { slot: 1 }, value: { err: null, logs: [] } }),
    getLatestBlockhashAndContext: async () => ({ context: { slot: 1 }, value: { blockhash, lastValidBlockHeight: 150 } }),
    sendRawTransaction: async () => assert.fail("it was sent"),
    getSignatureStatuses: async () => assert.fail("it was sent"),
  };
  await assert.rejects(send(rpc, [], { payer, sign: async (transaction) => transaction }), /^Error: it signed for another account$/);
});

test("an action sends what has to come first, one after the other", async () => {
  const tend = pad.tend(at, { mint: payer });
  const action = { first: [[tend, tend], [tend]], instructions: [tend, tend, tend] };
  /** Refuses the transaction with so many instructions. */
  const run = async (refuses: number) => {
    const seen: string[] = [];
    let slot = 7;
    const rpc: SendRpc = {
      simulateTransaction: async ({ message }, { minContextSlot }) => {
        const count = message.compiledInstructions.length - 1;
        seen.push(`${count} from ${minContextSlot}`);
        return { context: { slot }, value: { err: count === refuses ? "AccountInUse" : null, logs: [] } };
      },
      getLatestBlockhashAndContext: async () => ({ context: { slot }, value: { blockhash, lastValidBlockHeight: 150 } }),
      sendRawTransaction: async () => "",
      getSignatureStatuses: async () => {
        return { context: { slot }, value: [{ slot: ++slot, err: null, confirmationStatus: "confirmed" }] };
      },
    };
    const result = await sendAction(rpc, action, { payer, sign: signer(wallet), pause: 0 });
    return { seen, end: "sent" in result ? result.sent.slot : result.failure.code };
  };
  // each one waits for a node that knows the one before it
  assert.deepEqual(await run(0), { seen: ["2 from 0", "1 from 8", "3 from 9"], end: 10 });
  assert.deepEqual(await run(1), { seen: ["2 from 0", "1 from 8", "1 from 10"], end: "AccountInUse" });
});
