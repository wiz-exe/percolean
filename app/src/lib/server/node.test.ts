import assert from "node:assert/strict";
import { test } from "node:test";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { ADDRESSES } from "../network.ts";
import { limit } from "./limit.ts";
import { mayAsk, read } from "./node.ts";

const me = Keypair.generate().publicKey;
const encoded = (...instructions: TransactionInstruction[]) => {
  const message = new TransactionMessage({ payerKey: me, recentBlockhash: me.toBase58(), instructions });
  return Buffer.from(new VersionedTransaction(message.compileToV0Message()).serialize()).toString("base64");
};
const payment = SystemProgram.transfer({ fromPubkey: me, toPubkey: me, lamports: 1 });

test("a page can ask what it needs and nothing else", () => {
  assert.ok(mayAsk("getMultipleAccounts", [[me.toBase58()]]));
  assert.ok(mayAsk("getLatestBlockhash", []));
  assert.ok(mayAsk("getProgramAccounts", [ADDRESSES.pad, {}]));
  for (const [method, params] of [
    ["getProgramAccounts", [ADDRESSES.core, {}]],
    ["getAccountInfo", [me.toBase58()]],
    ["requestAirdrop", [me.toBase58(), 1]],
    ["constructor", []],
    ["getSlot", {}],
    ["getSlot", undefined],
  ] as const) {
    assert.ok(!mayAsk(method, params), method);
  }
});

test("only transactions that call one of our programs go out", () => {
  const ours = new TransactionInstruction({ programId: new PublicKey(ADDRESSES.pad), keys: [], data: Buffer.from([8, 0]) });
  for (const method of ["sendTransaction", "simulateTransaction"]) {
    assert.ok(mayAsk(method, [encoded(payment, ours), {}]));
    assert.ok(!mayAsk(method, [encoded(payment), {}]));
    assert.ok(!mayAsk(method, ["no transaction"]));
    assert.ok(!mayAsk(method, []));
  }
});

test("what several ask at the same time is asked once", async (t) => {
  let asked = 0;
  const results: unknown[] = [{ value: 1 }, null, { value: 2 }];
  t.mock.method(globalThis, "fetch", async () => Response.json({ jsonrpc: "2.0", id: "1", result: results[asked++] }));
  const [a, b] = await Promise.all([read("getSlot", [1]), read("getSlot", [1])]);
  assert.equal(a, b);
  assert.deepEqual([asked, a.status, a.lasts], [1, 200, 2]);
  assert.equal(await read("getSlot", [1]), a);
  assert.equal((await read("getTransaction", ["x"])).lasts, 0);
  // the node did not know it, so it is asked again
  assert.equal((await read("getTransaction", ["x"])).lasts, 86_400);
  assert.equal(asked, 3);
});

test("a node that refuses or is not there", async (t) => {
  t.mock.method(globalThis, "fetch", async () => new Response("a secret", { status: 429 }));
  assert.deepEqual(await read("getSlot", [2]), { status: 429, body: "", lasts: 0 });
  t.mock.method(globalThis, "fetch", async () => new Response("a secret", { status: 401 }));
  assert.deepEqual(await read("getSlot", [2]), { status: 502, body: "", lasts: 0 });
  t.mock.method(globalThis, "fetch", async () => Promise.reject(new Error("a secret")));
  assert.deepEqual(await read("getSlot", [2]), { status: 502, body: "", lasts: 0 });
});

test("a limit counts each visitor and begins again", () => {
  const mayCome = limit(2, 1_000);
  assert.deepEqual([1, 2, 3].map(() => mayCome("a", 0)), [true, true, false]);
  assert.ok(mayCome("b", 0));
  assert.ok(!mayCome("a", 999));
  assert.ok(mayCome("a", 1_000));
});
