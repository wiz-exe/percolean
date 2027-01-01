/// The routes with everything in front of them, as Next calls them. What stands behind them, the node, the gateway and the storage, is made
/// here.
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import { type TestContext, test } from "node:test";
import {
  Addresses,
  COIN,
  COIN_MAGIC,
  COIN_SIZE,
  Connection,
  Keypair,
  listCoins,
  PublicKey,
  readCoinHistory,
  readCoins,
  readDesk,
  readHoldings,
  readNames,
  readRaydium,
  readTrader,
  readTraderHistory,
  send,
  TransactionInstruction,
} from "percolean-sdk";
import config from "../../../next.config.ts";
import { PICTURE_BYTES } from "../../lib/launch.ts";
import { ADDRESSES } from "../../lib/network.ts";
import { ask, RPC_URL } from "../../lib/rpc.ts";

// "@/" is known to Next only. A "?" loads a route and its files once more, for a site on mainnet with the settings of that moment. On the
// one with the name "closed" the programs are not there yet.
const mainnet = (isOpen: boolean) => {
  return `data:text/javascript,export const IS_OPEN = ${isOpen}, IS_MAINNET = true, NOT_OPEN = "Not on mainnet yet"`;
};
registerHooks({
  resolve(name, context, next) {
    const site = /\?.*$/.exec(context.parentURL ?? "")?.[0] ?? "";
    if (site && /\/network(\.ts)?$/.test(name)) return next(mainnet(site !== "?closed"), context);
    if (name.startsWith("@/")) return next(new URL(`../../${name.slice(2)}.ts${site}`, import.meta.url).href, context);
    return next(name.startsWith(".") ? name + site : name, context);
  },
});
type Route = (request: Request, context?: { params: Promise<{ path?: string[]; name?: string }> }) => Promise<Response>;
const route = async (path: string) => (await import(path)) as { GET: Route; POST: Route };
const rpc = await route("./rpc/route.ts");
const coin = await route("./coin/route.ts");
const closed = await route("./coin/route.ts?closed");
const ipfs = await route("./ipfs/[...path]/route.ts");
const own = await route("./file/[name]/route.ts");
const sol = (minute: string) => route(`./sol/route.ts?${minute}`);

const SITE = "https://percolean.test";
const FOREIGN = { "sec-fetch-site": "cross-site" };
/// Everything that leaves this site.
const outside = (t: TestContext, answer: (url: string, init: RequestInit) => Response | Promise<Response>) =>
  t.mock.method(globalThis, "fetch", async (url: unknown, init: RequestInit = {}) => answer(String(url), init)).mock;

/// A body that comes in pieces and does not say how long it is. `read` counts what was taken from it.
function endless(first = "") {
  const seen = { read: 0 };
  const piece = new Uint8Array(10_000).fill(32);
  const pull = (to: ReadableStreamDefaultController<Uint8Array>) => {
    const next = seen.read === 0 && first ? new TextEncoder().encode(first) : piece;
    seen.read += next.length;
    if (seen.read > 50_000_000) throw new Error("it reads everything");
    to.enqueue(next);
  };
  return { seen, body: new ReadableStream({ pull }, { highWaterMark: 0 }) };
}
const post = (path: string, body: BodyInit, headers: Record<string, string> = {}) =>
  new Request(`${SITE}/api/${path}`, { method: "POST", body, headers, duplex: "half" } as RequestInit);

// the relay

const SIGNATURE = "5".repeat(88);
const context = { slot: 9 };
const user = Keypair.generate();
const mint = Keypair.generate().publicKey;
const at = new Addresses(new PublicKey(ADDRESSES.pad), new PublicKey(ADDRESSES.core));

/// A chain with one coin, and one transaction in which nothing happened.
const bytes = Buffer.alloc(COIN_SIZE);
bytes.write(COIN_MAGIC.text, COIN_MAGIC.offset);
bytes.set(mint.toBytes(), COIN.mint[1]);
const account = { data: [bytes.toString("base64"), "base64"], owner: ADDRESSES.pad, lamports: 1, executable: false, rentEpoch: 0 };
const transaction = {
  signatures: [SIGNATURE],
  message: {
    accountKeys: [user.publicKey.toBase58()],
    header: { numRequiredSignatures: 1, numReadonlySignedAccounts: 0, numReadonlyUnsignedAccounts: 0 },
    instructions: [],
    recentBlockhash: mint.toBase58(),
  },
};
const status = { slot: 9, confirmations: 1, err: null, confirmationStatus: "confirmed" };
let questions = 0;
const NODE: Record<string, (params: unknown[]) => unknown> = {
  getSlot: () => 9,
  getBlockTime: () => 1_800_000_000,
  getLatestBlockhash: () => ({ context, value: { blockhash: mint.toBase58(), lastValidBlockHeight: 99 } }),
  getMinimumBalanceForRentExemption: () => 890_880,
  getAccountInfo: () => ({ context, value: null }),
  getMultipleAccounts: ([keys]) => {
    return { context, value: (keys as string[]).map((key) => (key === at.coin(mint).toBase58() ? account : null)) };
  },
  getProgramAccounts: () => [{ pubkey: at.coin(mint).toBase58(), account }],
  getSignaturesForAddress: () => [{ signature: SIGNATURE, slot: 9, err: null, memo: null, blockTime: null }],
  getTransaction: () => ({ slot: 9, blockTime: null, meta: null, transaction }),
  simulateTransaction: () => ({ context, value: { err: null, logs: [], unitsConsumed: 1 } }),
  sendTransaction: () => SIGNATURE,
  // the first time the transaction is not there yet
  getSignatureStatuses: () => ({ context, value: [questions++ ? status : null] }),
};

test("the relay takes every question of the SDK and of the pages, as web3.js writes it", async (t) => {
  const asked = new Set<string>();
  outside(t, async (url, init) => {
    if (url.startsWith(RPC_URL)) {
      const answer = await rpc[init.method === "POST" ? "POST" : "GET"](new Request(url, init));
      assert.equal(answer.status, 200, decodeURIComponent(`${url} ${String(init.body)}`));
      return answer;
    }
    assert.equal(url, ADDRESSES.rpc);
    const { method, params } = JSON.parse(String(init.body)) as { method: string; params: unknown[] };
    asked.add(method);
    return Response.json({ jsonrpc: "2.0", id: "1", result: NODE[method](params) });
  });
  const connection = new Connection(RPC_URL, { commitment: "confirmed", fetch: ask });

  for (const since of [undefined, 7]) {
    assert.equal((await listCoins(connection, at, since)).length, 1);
    assert.ok((await readCoins(connection, at, [mint], since))[0]);
    assert.deepEqual(await readRaydium(connection, at, [mint], since), [null]);
    assert.equal((await readDesk(connection, at, mint, user.publicKey, since)).coins, null);
    assert.equal((await readTrader(connection, at, user.publicKey, since)).exists, false);
  }
  const many = Array.from({ length: 101 }, () => Keypair.generate().publicKey);
  assert.equal((await readHoldings(connection, at, user.publicKey, many)).length, 101);
  assert.equal((await readNames(connection, at, many)).length, 101);
  for (const page of [{}, { limit: 50, before: SIGNATURE }, { until: SIGNATURE }, { before: SIGNATURE, until: SIGNATURE }]) {
    assert.equal((await readCoinHistory(connection, at, mint, page)).newest, SIGNATURE);
    assert.equal((await readTraderHistory(connection, at, user.publicKey, page)).newest, SIGNATURE);
  }
  assert.equal(await connection.getSlot("confirmed"), 9);
  assert.equal(await connection.getBlockTime(9), 1_800_000_000);
  assert.equal(await connection.getMinimumBalanceForRentExemption(0), 890_880);
  assert.equal((await connection.getAddressLookupTable(new PublicKey(ADDRESSES.table))).value, null);

  const order = new TransactionInstruction({ programId: at.pad, keys: [], data: Buffer.from([8]) });
  const result = await send(connection, [order], { payer: user.publicKey, sign: async (one) => (one.sign([user]), one), pause: 1 });
  assert.ok("sent" in result);
  assert.deepEqual([...asked].sort(), Object.keys(NODE).sort());
});

test("the relay answers nobody else, and does not read a long question", async (t) => {
  const node = outside(t, () => Response.json({ result: 9 }));
  const now = { commitment: "confirmed" };
  const url = `${RPC_URL}?${new URLSearchParams({ method: "getSlot", params: JSON.stringify([now]) })}`;
  const slot = JSON.stringify({ method: "getSlot", params: [now] });
  assert.equal((await rpc.GET(new Request(url, { headers: FOREIGN }))).status, 403);
  assert.equal((await rpc.POST(post("rpc", slot, FOREIGN))).status, 403);
  assert.equal((await rpc.GET(new Request(`${RPC_URL}?method=sendTransaction&params=[]`))).status, 403);
  assert.equal((await rpc.POST(post("rpc", "null"))).status, 400);
  assert.equal((await rpc.POST(post("rpc", " ".repeat(10_001)))).status, 413);
  const { seen, body } = endless();
  assert.equal((await rpc.POST(post("rpc", body))).status, 413);
  assert.ok(seen.read <= 20_000, `${seen.read} bytes`);
  assert.equal(node.callCount(), 0);

  // a read is asked once, no matter how it comes in
  const other = JSON.stringify({ method: "getBlockTime", params: [123] });
  for (let n = 0; n < 3; n++) assert.equal((await rpc.POST(post("rpc", other))).status, 200);
  assert.equal(node.callCount(), 1);
});

test("the list of all coins is the longest answer, so nobody gets it all the time", async (t) => {
  const node = outside(t, () => Response.json({ result: [] }));
  const filters = [{ dataSize: 752 }, { memcmp: { offset: 144, bytes: "KoeZyKmScsA", encoding: "base58" } }];
  const from = async (who: string, method: string, ...params: unknown[]) => {
    const url = `${RPC_URL}?${new URLSearchParams({ method, params: JSON.stringify(params) })}`;
    return (await rpc.GET(new Request(url, { headers: { "x-forwarded-for": who } }))).status;
  };
  // with another slot each time it is a new question
  const list = (who: string, minContextSlot: number) =>
    from(who, "getProgramAccounts", ADDRESSES.pad, { encoding: "base64", commitment: "confirmed", minContextSlot, filters });
  for (let n = 1; n <= 60; n++) assert.equal(await list("203.0.113.1", 1_000 + n), 200);
  assert.equal(await list("203.0.113.1", 1_061), 429);
  assert.equal(node.callCount(), 60);
  assert.equal(await list("203.0.113.2", 1_061), 200);
  // he still gets everything else
  assert.equal(await from("203.0.113.1", "getBlockTime", 61), 200);
});

// a launch

const CID = "bafybeigdyrzt5sfp7udm7hu76uh7y26nf3efuylqabf3oclgtqy55fbzdi";
/// One white pixel.
const GIF = Buffer.from("R0lGODlhAQABAIAAAP///wAAACwAAAAAAQABAAACAkQBADs=", "base64");
const HEAD = `--x\r\ncontent-disposition: form-data; name="picture"; filename="a.gif"\r\ncontent-type: image/gif\r\n\r\n`;
const FORM = { "content-type": "multipart/form-data; boundary=x" };
function launch(headers: Record<string, string> = {}, picture: Uint8Array = GIF): Request {
  const form = new FormData();
  form.set("picture", new File([new Uint8Array(picture)], "goose.gif"));
  form.set("name", "Goose");
  form.set("symbol", "goose");
  return new Request(`${SITE}/api/coin`, { method: "POST", body: form, headers });
}

test("a coin is stored for a page of this site, and only on an open one", async (t) => {
  process.env.PINATA_JWT = "a key";
  t.after(() => delete process.env.PINATA_JWT);
  const storage = outside(t, () => Response.json({ data: { cid: CID } }));

  assert.equal((await coin.POST(launch(FOREIGN))).status, 403);
  assert.equal((await coin.POST(launch({ "sec-fetch-site": "same-site" }))).status, 403);
  const refused = await closed.POST(launch());
  assert.equal(refused.status, 503);
  assert.deepEqual(await refused.json(), { message: "Not on mainnet yet." });
  assert.equal(storage.callCount(), 0);

  const taken = await coin.POST(launch({ "sec-fetch-site": "same-origin" }));
  assert.deepEqual([taken.status, await taken.json()], [200, { uri: `ipfs://${CID}` }]);
  assert.equal(storage.callCount(), 2);
});

test("on mainnet nobody launches while the site has no place that keeps the files for ever", async (t) => {
  const keys = ["PINATA_JWT", "BLOB_STORE_ID", "BLOB_READ_WRITE_TOKEN"];
  const names = [...keys, "NEXT_PUBLIC_SITE_URL", "NEXT_PUBLIC_VERCEL_PROJECT_PRODUCTION_URL"];
  const clear = () => names.forEach((name) => delete process.env[name]);
  t.after(clear);
  const storage = outside(t, () => assert.fail("nothing is stored"));
  const sites: [settings: Record<string, string>, canStore: boolean][] = [
    [{}, false],
    [{ BLOB_STORE_ID: "a store" }, false],
    [{ BLOB_STORE_ID: "a store", NEXT_PUBLIC_SITE_URL: "http://percolean.test" }, false],
    [{ BLOB_STORE_ID: "a store", NEXT_PUBLIC_SITE_URL: SITE }, true],
    [{ BLOB_READ_WRITE_TOKEN: "a key", NEXT_PUBLIC_VERCEL_PROJECT_PRODUCTION_URL: "percolean.test" }, true],
    [{ PINATA_JWT: "a key" }, true],
  ];
  for (const [number, [settings, expected]] of sites.entries()) {
    clear();
    Object.assign(process.env, settings);
    const { canStore } = (await import(`../../lib/server/store.ts?${number}`)) as { canStore: () => boolean };
    assert.equal(canStore(), expected, JSON.stringify(settings));
    if (expected) continue;
    const refused = await (await route(`./coin/route.ts?${number}`)).POST(launch());
    assert.deepEqual([refused.status, await refused.json()], [503, { message: "Launching is closed: this site cannot keep pictures." }]);
  }
  assert.equal(storage.callCount(), 0);
});

test("no more of a launch is read than a picture may have", async (t) => {
  const storage = outside(t, () => assert.fail("nothing is stored"));
  const { seen, body } = endless(HEAD);
  const cut = await coin.POST(post("coin", body, FORM));
  assert.deepEqual([cut.status, await cut.json()], [413, { message: "The picture is too large." }]);
  assert.ok(seen.read < PICTURE_BYTES + 50_000, `${seen.read} bytes`);

  const long = endless(HEAD);
  assert.equal((await coin.POST(post("coin", long.body, { ...FORM, "content-length": "2000000" }))).status, 413);
  assert.ok(long.seen.read <= 10_000, `${long.seen.read} bytes`);
  // room for the form around it, but not for a larger picture
  assert.equal((await coin.POST(launch({}, new Uint8Array(PICTURE_BYTES + 1)))).status, 413);
  assert.equal((await coin.POST(launch({}, new Uint8Array(PICTURE_BYTES)))).status, 415);
  assert.equal((await coin.POST(post("coin", "--x--", FORM))).status, 400);
  assert.equal(storage.callCount(), 0);
});

test("who sends one form after the other has to wait, also if each of them is wrong", async (t) => {
  const storage = outside(t, () => assert.fail("nothing is stored"));
  const from = (who: string, body: BodyInit) => coin.POST(post("coin", body, { ...FORM, "x-forwarded-for": who }));
  for (let n = 0; n < 60; n++) assert.equal((await from("203.0.113.1", "--x--")).status, 400);
  const { seen, body } = endless(HEAD);
  const refused = await from("203.0.113.1", body);
  assert.deepEqual([refused.status, await refused.json()], [429, { message: "Too many tries from here. Wait a minute." }]);
  assert.equal(seen.read, 0);
  assert.equal((await from("203.0.113.2", "--x--")).status, 400);
  assert.equal(storage.callCount(), 0);
});

// files from IPFS

const load = (path: string, headers: Record<string, string> = {}) =>
  ipfs.GET(new Request(`${SITE}/api/ipfs/${path}`, { headers }), { params: Promise.resolve({ path: path.split("/") }) });
const says = (headers: Headers, ...names: string[]) => Object.fromEntries(names.map((name) => [name, headers.get(name)]));
/// What the address says never changes, and nothing in it can run.
const KEPT = {
  "cache-control": "public, max-age=31536000, s-maxage=31536000, immutable",
  "x-content-type-options": "nosniff",
  "content-security-policy": "default-src 'none'; frame-ancestors 'none'",
};

test("a picture and a document come from the gateway, with the type that they have", async (t) => {
  const files: Record<string, Response> = {
    [CID]: new Response(GIF, { headers: { "content-type": "text/html" } }),
    [`${CID}/coin.json`]: new Response(`{"image": "ipfs://${CID}"}`, { headers: { "content-type": "text/html" } }),
  };
  const gateway = outside(t, (url) => files[url.replace("https://ipfs.io/ipfs/", "")]);
  for (const [path, type] of [[CID, "image/gif"], [`${CID}/coin.json`, "application/json"]]) {
    const answer = await load(path, { "sec-fetch-site": "same-origin" });
    assert.equal(answer.status, 200);
    assert.deepEqual(says(answer.headers, "content-type", ...Object.keys(KEPT), "cross-origin-resource-policy"), {
      "content-type": type,
      ...KEPT,
      "cross-origin-resource-policy": "same-origin",
    });
  }
  assert.equal(gateway.callCount(), 2);
});

test("nothing else comes from the gateway", async (t) => {
  const { seen, body } = endless();
  const svg = `<svg xmlns="http://www.w3.org/2000/svg"><script>alert(1)</script></svg>`;
  for (const [what, answer] of Object.entries({
    "an SVG": new Response(svg, { headers: { "content-type": "image/svg+xml" } }),
    "a page": new Response("<!doctype html>", { headers: { "content-type": "text/html" } }),
    "a list": new Response("[1]"),
    "a word": new Response(`"text"`),
    "null": new Response("null"),
    "a long document": new Response(JSON.stringify({ description: "x".repeat(100_000) })),
    "a long file": new Response(body),
    "a file that says how long it is": new Response(GIF, { headers: { "content-length": "1000001" } }),
    "nothing": new Response("no such file", { status: 404 }),
    "a file that the gateway must not show": new Response("gone", { status: 410 }),
    "a file that nobody has": new Response("", { status: 504 }),
  })) {
    outside(t, () => answer);
    const found = await load(CID);
    const seen = [found.status, found.headers.get("cache-control"), await found.text()];
    assert.deepEqual(seen, [404, "public, max-age=0, s-maxage=60", ""], what);
  }
  assert.ok(seen.read < PICTURE_BYTES + 50_000, `${seen.read} bytes`);

  // the same if the gateway looks for it for too long
  const timeout = t.mock.method(AbortSignal, "timeout", () => AbortSignal.abort());
  outside(t, (_, { signal }) => Promise.reject(signal!.reason));
  assert.equal((await load(CID)).status, 404);
  assert.deepEqual(timeout.mock.calls.map((call) => call.arguments), [[15_000]]);
  timeout.mock.restore();

  for (const trouble of [429, 500, "no way there"]) {
    outside(t, () => (typeof trouble === "number" ? new Response("", { status: trouble }) : Promise.reject(new Error(trouble))));
    const found = await load(CID);
    assert.deepEqual([found.status, found.headers.get("cache-control")], [502, "no-store"]);
  }

  const gateway = outside(t, () => assert.fail("nobody is asked"));
  for (const path of ["short", `${CID}/a/b`, `${CID}/..`, `${CID}/%2e%2e`, `${CID}?x=1`, `ipfs/${CID}`, "..", ""]) {
    assert.equal((await load(path)).status, 404, path);
  }
  assert.equal((await load(CID, FOREIGN)).status, 403);
  assert.equal(gateway.callCount(), 0);
});

test("the gateway may send us to its own subdomains and nowhere else", async (t) => {
  const own = `https://${CID}.ipfs.ipfs.io/`;
  const asked: string[] = [];
  const by = (place: string) =>
    outside(t, (url, { redirect }) => {
      assert.equal(redirect, "manual");
      asked.push(url);
      return url === own ? new Response(GIF) : new Response("", { status: 301, headers: { location: place } });
    });
  by(own);
  assert.equal((await load(CID)).status, 200);
  assert.deepEqual(asked.splice(0), [`https://ipfs.io/ipfs/${CID}`, own]);
  for (const place of [
    "http://169.254.169.254/",
    "https://evil-ipfs.io/",
    "https://ipfs.io.evil.example/",
    "https://ipfs.io:8443/",
    own.replace("https", "http"),
    "file:///etc/passwd",
  ]) {
    by(place);
    assert.equal((await load(CID)).status, 502, place);
    assert.equal(asked.splice(0).length, 1, place);
  }
  by(`/ipfs/${CID}`);
  assert.equal((await load(CID)).status, 502);
  assert.ok(asked.length < 6, "it goes round and round");
});

test("a visitor who loads too much has to wait", async (t) => {
  const gateway = outside(t, () => new Response(GIF.subarray()));
  const from = (who: string) => load(CID, { "x-forwarded-for": who });
  const all = await Promise.all(Array.from({ length: 601 }, () => from("203.0.113.7")));
  assert.deepEqual([all[599].status, all[600].status, all[600].headers.get("cache-control")], [200, 429, "no-store"]);
  assert.equal((await from("203.0.113.8")).status, 200);
  assert.equal(gateway.callCount(), 601);
});

// files that this site keeps itself

test("a file comes out of the store, and what is not there is asked for once a minute", async (t) => {
  Object.assign(process.env, { BLOB_READ_WRITE_TOKEN: "vercel_blob_rw_store_secret", VERCEL_BLOB_RETRIES: "0" });
  t.after(() => ["BLOB_READ_WRITE_TOKEN", "VERCEL_BLOB_RETRIES"].forEach((name) => delete process.env[name]));
  const get = (name: string, who = "203.0.113.1") =>
    own.GET(new Request(`${SITE}/api/file/${name}`, { headers: { "x-forwarded-for": who } }), { params: Promise.resolve({ name }) });
  const [there, missing] = ["a", "b"].map((letter) => `${letter.repeat(64)}.gif`);
  const place = "https://store.public.blob.vercel-storage.com/a.gif";
  const store = outside(t, (url) => {
    if (url === place) return new Response(GIF, { headers: { "content-type": "text/html" } });
    return url.includes(there) ? Response.json({ url: place }) : Response.json({ error: { code: "not_found" } }, { status: 404 });
  });

  const answer = await get(there);
  assert.equal(answer.status, 200);
  assert.deepEqual(says(answer.headers, "content-type", ...Object.keys(KEPT), "access-control-allow-origin"), {
    "content-type": "image/gif",
    ...KEPT,
    // wallets and explorers show the coin as well
    "access-control-allow-origin": "*",
  });
  assert.equal(store.callCount(), 2);
  const none = async (name: string) => {
    const { status, headers } = await get(name);
    assert.deepEqual([status, headers.get("cache-control")], [404, "public, max-age=0, s-maxage=60"], name);
  };
  await none(missing);
  assert.equal(store.callCount(), 3);
  for (const name of ["a.gif", there.replace("gif", "svg"), `${there}\n`, `../${there}`, there.toUpperCase(), ""]) await none(name);
  assert.equal(store.callCount(), 3);

  // the store is in trouble, and the key for it is not said to anybody
  t.mock.method(console, "error", () => undefined);
  outside(t, () => Response.json({ error: { code: "service_unavailable", message: "a secret" } }, { status: 503 }));
  const trouble = await get(there);
  assert.deepEqual([trouble.status, trouble.headers.get("cache-control"), await trouble.text()], [502, "no-store", ""]);

  // names that nobody has cost a question each
  const flood = outside(t, () => Response.json({ error: { code: "not_found" } }, { status: 404 }));
  const codes: number[] = [];
  for (let n = 0; n < 1_201; n++) codes.push((await get(`${n.toString(16).padStart(64, "0")}.png`, "203.0.113.9")).status);
  assert.deepEqual([codes[1_199], codes[1_200], flood.callCount()], [404, 429, 1_200]);
});

// the price of SOL

test("the price of SOL is asked for once in a minute", async (t) => {
  t.mock.timers.enable({ apis: ["Date"], now: 1_000 });
  const exchange = outside(t, () => Response.json({ data: { amount: "199.875", base: "SOL", currency: "USD" } }));
  const { GET } = await sol("once");
  const price = async () => {
    const answer = await GET(new Request(`${SITE}/api/sol`));
    assert.deepEqual([answer.status, answer.headers.get("cache-control")], [200, "public, max-age=0, s-maxage=60"]);
    return answer.json();
  };
  assert.deepEqual(await Promise.all([price(), price(), price()]), Array(3).fill({ usd: 199.875 }));
  t.mock.timers.tick(59_999);
  await price();
  assert.equal(exchange.callCount(), 1);
  assert.equal(exchange.calls[0]!.arguments[0], "https://api.coinbase.com/v2/prices/SOL-USD/spot");
  t.mock.timers.tick(1);
  await price();
  assert.equal(exchange.callCount(), 2);
});

test("without a price of SOL the answer says so", async (t) => {
  const answers: Record<string, () => Response | Promise<Response>> = {
    nobody: () => Promise.reject(new Error("no way there")),
    refused: () => Response.json({ errors: [{ id: "rate_limit_exceeded" }] }, { status: 429 }),
    page: () => new Response("<!doctype html>"),
    word: () => Response.json({ data: { amount: "much" } }),
    nothing: () => Response.json({ data: { amount: "0" } }),
  };
  for (const [what, answer] of Object.entries(answers)) {
    outside(t, answer);
    const found = await (await sol(what)).GET(new Request(`${SITE}/api/sol`));
    assert.deepEqual([found.status, await found.json()], [200, { usd: null }], what);
  }
  // nobody waits longer than five seconds
  const timeout = t.mock.method(AbortSignal, "timeout", () => AbortSignal.abort());
  outside(t, (_, { signal }) => Promise.reject(signal!.reason));
  assert.deepEqual(await (await (await sol("late")).GET(new Request(`${SITE}/api/sol`))).json(), { usd: null });
  assert.deepEqual(timeout.mock.calls.map((call) => call.arguments), [[5_000]]);
  timeout.mock.restore();
});

// the pages

test("no page can be framed, and the files keep their own policy", async () => {
  const [{ source, headers }, ...others] = await config.headers!();
  assert.equal(others.length, 0);
  assert.deepEqual(Object.fromEntries(headers.map(({ key, value }) => [key.toLowerCase(), value])), {
    "content-security-policy": "frame-ancestors 'none'",
    "x-frame-options": "DENY",
    "x-content-type-options": "nosniff",
    "referrer-policy": "strict-origin-when-cross-origin",
    "permissions-policy": "camera=(), microphone=(), geolocation=()",
  });
  const gets = (path: string) => new RegExp(`^${source}$`).test(path);
  const pages = ["/", "/launch", "/coin/x", "/_next/static/a.js"];
  for (const path of [...pages, "/api/rpc", "/api/sol", "/api/coin", "/api/files"]) assert.ok(gets(path), path);
  for (const path of ["/api/file/x.png", `/api/ipfs/${CID}`, `/api/ipfs/${CID}/a.png`]) assert.ok(!gets(path), path);
  assert.deepEqual(config.images, { unoptimized: true });
});
