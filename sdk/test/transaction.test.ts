import assert from "node:assert/strict";
import { test } from "node:test";
import {
  AddressLookupTableAccount,
  Keypair,
  MOST_BYTES,
  MOST_UNITS,
  NOBODY,
  type TransactionInstruction,
  actions,
  buildTransaction,
  bytesOf,
  createMetadata,
  decodeConfig,
  decodeMetadata,
  pack,
  pad,
  sharedAddresses,
  unitsFor,
} from "../src/index.ts";
import { at, records } from "./vectors.ts";

const payer = Keypair.generate().publicKey;
const blockhash = NOBODY.toBase58();
const inUse = { deactivationSlot: 2n ** 64n - 1n, lastExtendedSlot: 0, lastExtendedSlotStartIndex: 0 };
const state = { ...inUse, addresses: sharedAddresses(at) };
const table = new AddressLookupTableAccount({ key: Keypair.generate().publicKey, state });
const config = decodeConfig(records.find((r) => r.kind === "Config")!.data);

const longest = { name: "n".repeat(32), symbol: "s".repeat(10), uri: `https://${"u".repeat(192)}` };
function launch(): TransactionInstruction[] {
  const order = actions.launch(at, config, { creator: payer, salt: new Uint8Array(32), tier: 2, firstBuy: 5_000_000n, ...longest });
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
  assert.deepEqual(decodeMetadata(account), { mint: table.key, name: "Größe", symbol: "GR", uri: "https://a.b" });
});
