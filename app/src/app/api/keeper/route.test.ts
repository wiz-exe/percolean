/// The keeper behind the route, with a node that is made here. Nothing in it needs to be done.
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { type TestContext, test } from "node:test";
import { type AccountRpc, Addresses, Keypair, PublicKey } from "percolean-sdk";
import { FakeNode } from "../../../../../keeper/test/fake.ts";
import { ADDRESSES } from "../../../lib/network.ts";

const CLOSED = `data:text/javascript,export const IS_OPEN = false, NOT_OPEN = "Not on mainnet yet"`;
registerHooks({
  resolve(name, context, next) {
    if (!name.startsWith("@/")) return next(name, context);
    if (name === "@/lib/network" && context.parentURL?.endsWith("?closed")) return next(CLOSED, context);
    const isNew = context.parentURL?.endsWith("?new");
    return next(new URL(`../../../${name.slice(2)}.ts${isNew ? "?new" : ""}`, import.meta.url).href, context);
  },
});
type Route = { GET(request: Request): Promise<Response>; dynamic: string; maxDuration: number };
const route = (await import("./route.ts")) as Route;
const closed = (await import("./route.ts?closed" as string)) as Route;
/// The same in a process of its own, as it were: without the keeper of the other one.
const anew = (await import("./route.ts?new" as string)) as Route;

const KEY = Keypair.generate();
const SECRET = "0123456789abcdef";
const NODE_URL = "https://node.example.com/v2/a-long-secret";
const SHIFT = 130_000;

const ask = (from: Route, authorization?: string) =>
  from.GET(new Request("https://percolean.test/api/keeper", { headers: authorization ? { authorization } : {} }));
const answerOf = async (response: Promise<Response>) => {
  const { status, headers } = await response;
  assert.equal(headers.get("cache-control"), "no-store");
  return [status, (await (await response).text()).trim()];
};

/// The variables of a deployment, what it writes into its log, and the node that it asks.
function deploy(t: TestContext, variables: Record<string, string>, answer: (method: string, params: unknown[]) => unknown) {
  const names = ["CRON_SECRET", "KEEPER_KEY", "KEEPER_RPC"];
  Object.assign(process.env, variables);
  t.after(() => names.forEach((name) => delete process.env[name]));
  const lines: string[] = [];
  t.mock.method(console, "log", (line: string) => void lines.push(line));
  const asked: string[] = [];
  t.mock.method(globalThis, "fetch", async (url: unknown, init: RequestInit) => {
    assert.equal(String(url), variables.KEEPER_RPC);
    const { id, method, params } = JSON.parse(String(init.body)) as { id: string; method: string; params: unknown[] };
    asked.push(method);
    return Response.json({ jsonrpc: "2.0", id, result: await answer(method, params) });
  });
  return { lines, asked };
}

/// The answers of a node, as web3.js reads them.
function nodeFor(chain: FakeNode) {
  type Found = { owner: PublicKey; lamports: number; data: Uint8Array };
  const shown = ({ owner, lamports, data }: Found) => {
    const text = Buffer.from(data).toString("base64");
    return { owner: owner.toBase58(), lamports, data: [text, "base64"], executable: false, rentEpoch: 0 };
  };
  return async (method: string, [first, config]: unknown[]) => {
    if (method === "getMultipleAccounts") {
      const keys = (first as string[]).map((key) => new PublicKey(key));
      const { context, value } = await chain.getMultipleAccountsInfoAndContext(keys, config as { minContextSlot?: number });
      return { context, value: value.map((one) => one && shown(one)) };
    }
    assert.equal(method, "getProgramAccounts");
    const filters = config as Parameters<AccountRpc["getProgramAccounts"]>[1];
    const all = await chain.getProgramAccounts(new PublicKey(first as string), filters);
    return all.map(({ pubkey, account }) => ({ pubkey: pubkey.toBase58(), account: shown(account as Found) }));
  };
}

const SET = { CRON_SECRET: SECRET, KEEPER_KEY: JSON.stringify([...KEY.secretKey]), KEEPER_RPC: NODE_URL };
const AUTHORIZATION = `Bearer ${SECRET}`;

test("nobody but the cron starts the keeper, and without its settings it says so at once", async (t) => {
  assert.deepEqual([route.dynamic, route.maxDuration], ["force-dynamic", 180]);
  const { lines, asked } = deploy(t, {}, () => assert.fail("nothing is asked"));
  assert.deepEqual(await answerOf(ask(closed, AUTHORIZATION)), [200, "Not on mainnet yet."]);
  assert.deepEqual(await answerOf(ask(route, "Bearer undefined")), [503, "CRON_SECRET is not set."]);
  process.env.CRON_SECRET = SECRET;
  for (const wrong of [undefined, "", SECRET, `Bearer ${SECRET}x`, `Bearer ${SECRET.slice(1)}`, `bearer ${SECRET}`]) {
    assert.deepEqual(await answerOf(ask(route, wrong)), [401, "Only for the cron of this site."]);
  }
  assert.deepEqual(await answerOf(ask(route, AUTHORIZATION)), [503, "KEEPER_KEY is not set."]);
  assert.deepEqual([lines, asked], [[], []]);
});

test("what is wrong with the settings is in the log, and the settings are not", async (t) => {
  const { lines, asked } = deploy(t, SET, () => assert.fail("nothing is asked"));
  const bad = [
    { KEEPER_KEY: `x${SET.KEEPER_KEY}` },
    { KEEPER_RPC: "node.example.com/v2/a-long-secret" },
  ];
  for (const one of bad) {
    Object.assign(process.env, SET, one);
    assert.deepEqual(await answerOf(ask(route, AUTHORIZATION)), [500, "The keeper has not worked. The log says why."]);
  }
  assert.deepEqual(lines, [
    "the keeper has stopped: Error: this is no key file",
    "the keeper has stopped: Error: the address of the node is no URL",
  ]);
  assert.deepEqual(asked, []);
});

test("a run ends after its time or when the next one begins, and the next one needs no lists", async (t) => {
  const chain = new FakeNode(new Addresses(new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core)));
  chain.launch();
  chain.failures = [`request to ${NODE_URL} failed`];
  const { lines, asked } = deploy(t, SET, nodeFor(chain));
  const timeout = AbortSignal.timeout.bind(AbortSignal);
  const times: number[] = [];
  t.mock.method(AbortSignal, "timeout", (ms: number) => {
    if (ms === SHIFT) times.push(ms);
    // the first start fails, so the first run begins after five seconds
    return timeout(ms === SHIFT && times.length > 1 ? 4_000 : ms);
  });

  const first = ask(route, AUTHORIZATION);
  await new Promise((done) => setTimeout(done, 7_500));
  const lists = () => asked.filter((method) => method === "getProgramAccounts").length;
  assert.equal(lists(), 2);
  const began = Date.now();
  const second = ask(route, AUTHORIZATION);
  const [status, text] = await answerOf(first);
  assert.ok(Date.now() - began < 2_500, "the newer run stops the older one");
  assert.equal(status, 200);
  assert.match(String(text), /^[12] looks\.$/);
  assert.match((await answerOf(second)).join(), /^200,[23] looks\.$/);
  assert.ok(Date.now() - began < 7_000);
  assert.equal(times.length, 2);
  assert.equal(lists(), 2);

  assert.match(lines[0]!, /^no start: Error: request to \(node\) failed/);
  assert.match(lines.slice(1).join("\n"), /^fees: .*\n\d looks\n\d looks$/);
  assert.doesNotMatch(lines.join("\n"), /example|secret/);
});

test("of five requests at once the last one works, and the others have nothing to complain about", async (t) => {
  const chain = new FakeNode(new Addresses(new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core)));
  chain.launch();
  deploy(t, SET, nodeFor(chain));
  const timeout = AbortSignal.timeout.bind(AbortSignal);
  t.mock.method(AbortSignal, "timeout", (ms: number) => timeout(ms === SHIFT ? 1_000 : ms));
  const answers = await Promise.all(Array.from({ length: 5 }, () => answerOf(ask(anew, AUTHORIZATION))));
  assert.deepEqual(answers.slice(0, 4), Array(4).fill([200, "0 looks."]));
  assert.match(answers[4]!.join(), /^200,[123] looks\.$/);
});
