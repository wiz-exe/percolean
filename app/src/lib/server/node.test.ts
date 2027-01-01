import assert from "node:assert/strict";
import { test } from "node:test";
import { Keypair, PublicKey, SystemProgram, TransactionInstruction, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { RAYDIUM } from "percolean-sdk";
import { ADDRESSES } from "../network.ts";
import { limit, visitorOf } from "./limit.ts";
import { mayAsk, read } from "./node.ts";

const me = Keypair.generate().publicKey;
const encoded = (...instructions: TransactionInstruction[]) => {
  const message = new TransactionMessage({ payerKey: me, recentBlockhash: me.toBase58(), instructions });
  return Buffer.from(new VersionedTransaction(message.compileToV0Message()).serialize()).toString("base64");
};
const payment = SystemProgram.transfer({ fromPubkey: me, toPubkey: me, lamports: 1 });

const [key, { pad, core, table }] = [me.toBase58(), ADDRESSES];
const now = { commitment: "confirmed" };
const account = { encoding: "base64", ...now };
const coins = { ...account, filters: [{ dataSize: 752 }, { memcmp: { offset: 144, bytes: "KoeZyKmScsA", encoding: "base58" } }] };

test("a page can ask what it needs", () => {
  for (const [method, ...params] of [
    ["getSlot", now],
    ["getBlockTime", 5],
    ["getMinimumBalanceForRentExemption", 0, now],
    ["getAccountInfo", table, account],
    ["getMultipleAccounts", Array(100).fill(key), account],
    ["getMultipleAccounts", [key], { ...account, minContextSlot: 5 }],
    ["getProgramAccounts", pad, coins],
    ["getProgramAccounts", pad, { ...coins, minContextSlot: 5 }],
    ["getSignaturesForAddress", key, { ...now, limit: 100, before: key, until: key }],
    ["getTransaction", key, { ...now, maxSupportedTransactionVersion: 1 }],
  ] as const) {
    assert.ok(mayAsk(method, params), `${method} ${JSON.stringify(params)}`);
  }
});

test("nothing can be added to a question, and there are no others", () => {
  const { filters, ...unfiltered } = coins;
  for (const [method, ...params] of [
    ["getProgramAccounts", core, coins],
    ["getProgramAccounts", pad],
    ["getProgramAccounts", pad, unfiltered],
    ["getProgramAccounts", pad, { ...coins, filters: [] }],
    ["getProgramAccounts", pad, { ...coins, filters: filters.slice(0, 1) }],
    ["getProgramAccounts", pad, { ...coins, filters: filters.toReversed() }],
    ["getProgramAccounts", pad, { ...coins, encoding: "jsonParsed" }],
    ["getProgramAccounts", pad, { ...coins, dataSlice: { offset: 0, length: 1 } }],
    ["getProgramAccounts", pad, { ...coins, withContext: true }],
    ["getMultipleAccounts", Array(101).fill(key), account],
    ["getMultipleAccounts", [key, "no key"], account],
    ["getMultipleAccounts", [key], { ...account, dataSlice: { offset: 0, length: 1 } }],
    ["getMultipleAccounts", [key], { ...account, minContextSlot: "5" }],
    ["getMultipleAccounts", [key], { ...account, commitment: "processed" }],
    ["getMultipleAccounts", [key], { ...account, constructor: 1 }],
    ["getMultipleAccounts", [key], [account]],
    ["getMultipleAccounts", [key], account, 1],
    ["getMultipleAccounts", [key], null],
    ["getSignaturesForAddress", key, { ...now, limit: 101 }],
    ["getSignaturesForAddress", key, now],
    ["getSignaturesForAddress", key, { ...now, limit: 1, minContextSlot: 5 }],
    ["getTransaction", key, { ...now, maxSupportedTransactionVersion: 1, encoding: "jsonParsed" }],
    ["getAccountInfo", key, account],
    ["getSlot", { ...now, x: 1 }],
    ["getSlot"],
    ["requestAirdrop", key, 1],
    ["constructor"],
  ] as const) {
    assert.ok(!mayAsk(method, params), `${method} ${JSON.stringify(params)}`);
  }
  for (const params of [undefined, null, {}, "x", { length: 1, 0: now }]) assert.ok(!mayAsk("getSlot", params));
  assert.ok(!mayAsk("getMultipleAccounts", JSON.parse(`[["${key}"], {"encoding": "base64", "commitment": "confirmed", "__proto__": 1}]`)));
});

test("only transactions that call one of our programs or Raydium go out", () => {
  const to = (programId: PublicKey) => new TransactionInstruction({ programId, keys: [], data: Buffer.from([8, 0]) });
  for (const [method, options] of [
    ["sendTransaction", { encoding: "base64", maxRetries: 0, skipPreflight: true, preflightCommitment: "processed" }],
    ["simulateTransaction", { ...account, minContextSlot: 0, sigVerify: false, replaceRecentBlockhash: true }],
  ] as const) {
    for (const program of [new PublicKey(pad), new PublicKey(core), RAYDIUM]) {
      assert.ok(mayAsk(method, [encoded(payment, to(program)), options]));
      assert.ok(!mayAsk(method, [encoded(payment, to(program)), { ...options, accounts: { addresses: [key], encoding: "base64" } }]));
    }
    assert.ok(!mayAsk(method, [encoded(payment), options]));
    assert.ok(!mayAsk(method, [encoded(payment, to(me)), options]));
    assert.ok(!mayAsk(method, ["no transaction", options]));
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

test("a transaction without its time is asked for again", async (t) => {
  const results = [{ slot: 9, blockTime: null }, { slot: 9, blockTime: 5 }];
  const node = t.mock.method(globalThis, "fetch", async () => Response.json({ result: results[node.mock.callCount()] }));
  const ask = async () => (await read("getTransaction", ["new"])).lasts;
  assert.deepEqual([await ask(), await ask(), await ask()], [0, 86_400, 86_400]);
  assert.equal(node.mock.callCount(), 2);
});

test("a lookup table that one node does not have yet is asked for again", async (t) => {
  const results = [{ value: null }, { value: { data: ["", "base64"] } }];
  const node = t.mock.method(globalThis, "fetch", async () => Response.json({ result: results[node.mock.callCount()] }));
  const ask = async () => (await read("getAccountInfo", [table])).lasts;
  assert.deepEqual([await ask(), await ask(), await ask()], [0, 600, 600]);
});

test("a full memory forgets the oldest answer and not all of them", async (t) => {
  let asked = 0;
  t.mock.method(globalThis, "fetch", async () => Response.json({ result: ++asked }));
  // each is kept for ten seconds, so none of them is over
  const ask = (n: number) => read("getBlockTime", [n]);
  for (let n = 0; n < 501; n++) await ask(n);
  assert.equal(asked, 501);
  await ask(500);
  await ask(1);
  assert.equal(asked, 501);
  await ask(0);
  assert.equal(asked, 502);
});

test("an account of a stranger with megabytes in it does not get into the memory", async (t) => {
  let sent = 0;
  const long = () => new ReadableStream({ pull: (to) => (++sent > 1_000 ? to.close() : to.enqueue(new Uint8Array(10_000).fill(32))) });
  t.mock.method(globalThis, "fetch", async () => new Response(long()));
  assert.deepEqual(await read("getMultipleAccounts", [["long"]]), { status: 502, body: "", lasts: 0 });
  assert.ok(sent < 60, `${sent} of 1,000 pieces`);
});

test("a node that refuses or is not there", async (t) => {
  t.mock.method(globalThis, "fetch", async () => new Response("a secret", { status: 429 }));
  assert.deepEqual(await read("getSlot", [2]), { status: 429, body: "", lasts: 0 });
  t.mock.method(globalThis, "fetch", async () => new Response("a secret", { status: 401 }));
  assert.deepEqual(await read("getSlot", [3]), { status: 502, body: "", lasts: 0 });
  t.mock.method(globalThis, "fetch", async () => Promise.reject(new Error("a secret")));
  assert.deepEqual(await read("getSlot", [4]), { status: 502, body: "", lasts: 0 });
});

test("a node in trouble is not asked by everybody who tries again", async (t) => {
  let asked = 0;
  t.mock.method(globalThis, "fetch", async () => new Response("", { status: ++asked < 3 ? 429 : 500 }));
  assert.equal((await read("getSlot", [5])).status, 429);
  for (let n = 0; n < 9; n++) assert.equal((await read("getSlot", [5])).status, 429);
  assert.equal(asked, 1);
  // half a second later it can be well again
  await read("getSlot", [5], Date.now() + 501);
  assert.equal(asked, 2);
});

test("a full list of visitors forgets the first one and not all of them", () => {
  const mayCome = limit(1, 1_000);
  for (let n = 0; n < 5_000; n++) assert.ok(mayCome(`visitor ${n}`, 0));
  assert.ok(mayCome("one more", 1));
  assert.ok(!mayCome("visitor 1", 2));
  assert.ok(!mayCome("visitor 4999", 2));
  assert.ok(mayCome("visitor 0", 2));
  // whose time began again is no longer the first
  assert.ok(mayCome("visitor 2", 1_000));
  assert.ok(mayCome("and one more", 1_000));
  assert.ok(!mayCome("visitor 2", 1_001));
});

test("a visitor is one address, or one network of IPv6", () => {
  const from = (addresses?: string) => visitorOf(new Request("https://percolean.test", { headers: addresses ? { "x-forwarded-for": addresses } : {} }));
  for (const [addresses, visitor] of [
    [undefined, "unknown"],
    ["203.0.113.7", "203.0.113.7"],
    ["203.0.113.7, 10.0.0.1", "203.0.113.7"],
    ["::ffff:203.0.113.7", "::ffff:203.0.113.7"],
    ["2001:db8:1:2:3:4:5:6", "2001:db8:1:2"],
    ["2001:db8:1:2::", "2001:db8:1:2"],
    ["2001:db8:1:2::9, 10.0.0.1", "2001:db8:1:2"],
    ["2001:db8::7:3:4:5:6", "2001:db8:0:7"],
    ["2001:db8::1", "2001:db8:0:0"],
    ["::1", "0:0:0:0"],
    ["1:2:3:4:5:6:7::8:9", "1:2:3:4"],
  ] as const) {
    assert.equal(from(addresses), visitor, addresses);
  }
});

test("a limit counts each visitor and begins again", () => {
  const mayCome = limit(2, 1_000);
  assert.deepEqual([1, 2, 3].map(() => mayCome("a", 0)), [true, true, false]);
  assert.ok(mayCome("b", 0));
  assert.ok(!mayCome("a", 999));
  assert.ok(mayCome("a", 1_000));
});
