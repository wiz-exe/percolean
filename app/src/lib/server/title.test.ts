import assert from "node:assert/strict";
import { test } from "node:test";
import { Addresses, Keypair, PublicKey } from "percolean-sdk";
import { ADDRESSES } from "../network.ts";
import { keyOf, nameOf } from "./title.ts";

const at = new Addresses(new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core));
const fresh = () => Keypair.generate().publicKey;
const text = (value: string, room: number) => {
  const bytes = Buffer.alloc(4 + room);
  bytes.writeUInt32LE(room);
  bytes.write(value, 4);
  return bytes;
};
/// A Metaplex account, as it comes from the node.
const named = (mint: PublicKey, name: string, symbol: string) => {
  const words = [text(name, 32), text(symbol, 10), text("", 200)];
  const data = Buffer.concat([Buffer.from([4]), me.toBytes(), mint.toBytes(), ...words, Buffer.alloc(300)]);
  const owner = "metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s";
  return { data: [data.toString("base64"), "base64"], owner, lamports: 1, executable: false, rentEpoch: 0 };
};
const me = fresh();
const says = (value: unknown[]) => Response.json({ jsonrpc: "2.0", id: "1", result: { context: { slot: 9 }, value } });

test("only an address of a coin is decoded", () => {
  const mint = me.toBase58();
  assert.ok(keyOf(mint)?.equals(me));
  for (const wrong of ["", "x", "1".repeat(31), "1".repeat(33), "0".repeat(44), "z".repeat(44), `${mint}\n`, `${mint}.`, "constructor"]) {
    assert.equal(keyOf(wrong), undefined, wrong);
  }
  const began = performance.now();
  for (let n = 0; n < 100; n++) assert.equal(keyOf("z".repeat(16_000)), undefined);
  assert.ok(performance.now() - began < 1_000);
});

test("many who open the page of a coin at the same time ask the node once", async (t) => {
  const mint = fresh();
  const node = t.mock.method(globalThis, "fetch", async (_: unknown, init?: RequestInit) => {
    const { method, params } = JSON.parse(String(init?.body)) as { method: string; params: unknown[] };
    assert.deepEqual([method, params[0]], ["getMultipleAccounts", [at.metadata(mint).toBase58()]]);
    return says([named(mint, "Goose", "GOOSE")]);
  });
  const names = await Promise.all(Array.from({ length: 50 }, (_, n) => nameOf(mint, `visitor ${n}`)));
  for (const one of names) assert.deepEqual([one?.name, one?.symbol], ["Goose", "GOOSE"]);
  assert.equal(node.mock.callCount(), 1);
});

test("a page without a name is still a page", async (t) => {
  t.mock.method(globalThis, "fetch", async () => says([null]));
  assert.equal(await nameOf(fresh(), "a"), null);
  const node = t.mock.method(globalThis, "fetch", async () => new Response("a secret", { status: 429 }));
  const mint = fresh();
  for (let n = 0; n < 20; n++) assert.equal(await nameOf(mint, "a"), null);
  assert.equal(node.mock.callCount(), 1);

  // nobody waits longer than three seconds
  t.mock.timers.enable({ apis: ["setTimeout"] });
  t.mock.method(globalThis, "fetch", () => new Promise(() => undefined));
  const late = nameOf(fresh(), "a");
  t.mock.timers.tick(3_000);
  assert.equal(await late, null);
});

test("who opens one page after the other gets no more names", async (t) => {
  const node = t.mock.method(globalThis, "fetch", async () => says([null]));
  for (let n = 0; n < 310; n++) await nameOf(fresh(), "b");
  assert.equal(node.mock.callCount(), 300);
  await nameOf(fresh(), "c");
  assert.equal(node.mock.callCount(), 301);
});
