/** The loop around the looks, and what the log may show. All of it against a node without a chain, in real time. */
import assert from "node:assert/strict";
import { createServer } from "node:http";
import type { AddressInfo } from "node:net";
import { mock, test } from "node:test";
import { setTimeout } from "node:timers/promises";
import {
  type Addresses,
  type Coin,
  Keypair,
  LAMPORTS,
  NOBODY,
  type PublicKey,
  RAYDIUM,
  type VersionedTransaction,
  exitPrice,
  value,
} from "../../sdk/src/index.ts";
import { TERMS } from "../../scripts/terms.ts";
import { connect, hider, keyFrom } from "../node.ts";
import { Keeper } from "../run.ts";
import type { SenderRpc } from "../sender.ts";
import { type FakeCoin, FakeNode } from "./fake.ts";

/** It executes every transaction at once, or refuses every one. */
class Chain extends FakeNode implements SenderRpc {
  refusal: string | null = null;
  /** What the programs write into the log of a simulation. */
  logs: string[] = [];
  /** How long a simulation takes, in ms, and with which of these accounts it never ends. */
  delay = 0;
  readonly stuck: PublicKey[] = [];
  /** What was simulated: the accounts of each transaction, and how many micro lamports it pays for a compute unit. */
  readonly simulated: { readonly keys: readonly PublicKey[]; readonly fee: bigint }[] = [];
  /** So many slots too late is every transaction, if one believes what it says. */
  ahead = 0;

  async getLatestBlockhashAndContext() {
    return { context: { slot: this.slot }, value: { blockhash: NOBODY.toBase58(), lastValidBlockHeight: this.slot + 150 } };
  }
  async simulateTransaction({ message: { staticAccountKeys: keys, compiledInstructions } }: VersionedTransaction) {
    // number 3 of the compute budget program
    const price = compiledInstructions.find(({ data }) => data.length === 9 && data[0] === 3)!;
    this.simulated.push({ keys, fee: new DataView(Uint8Array.from(price.data).buffer).getBigUint64(1, true) });
    const isStuck = this.stuck.some((key) => keys.some((one) => one.equals(key)));
    await setTimeout(isStuck ? 60_000 : this.delay, undefined, { ref: !isStuck });
    return { context: { slot: this.slot }, value: { err: this.refusal, logs: this.logs, unitsConsumed: 50_000 } };
  }
  async sendRawTransaction() {
    return "";
  }
  async getSignatureStatuses(signatures: string[]) {
    const through = { slot: this.slot + this.ahead, err: null, confirmationStatus: "confirmed" };
    return { context: { slot: this.slot }, value: signatures.map(() => through) };
  }
}

function start(change: (chain: Chain) => void = () => {}): { chain: Chain; keeper: Keeper; lines: string[] } {
  const chain = new Chain();
  const key = Keypair.generate();
  chain.others.set(key.publicKey.toBase58(), { owner: NOBODY, lamports: 10 ** 9, data: new Uint8Array(0) });
  change(chain);
  const lines: string[] = [];
  const keeper = new Keeper({ rpc: chain, at: chain.at, key, priorityFee: 1n, log: (line) => void lines.push(line) });
  return { chain, keeper, lines };
}

/** One coin with an old price, so that it always needs a `tend`. */
const old = (chain: Chain) => void chain.launch({ market: { lastOracleSlot: BigInt(chain.slot - 800_000), markPrice: 277_077n } });

/** Somebody has a long of this size. The price is the exit price, or so many percent of it. */
function held(chain: Chain, size = 5_000_000_000n, percent = 100n): FakeCoin {
  const book = { netLong: size, longs: size };
  const exit = exitPrice({ ...TERMS, x: TERMS.x0, y: TERMS.y0, netShort: 0n, ...book } as unknown as Coin);
  const market = { lastOracleSlot: BigInt(chain.slot), markPrice: (exit * percent) / 100n, bankruptcyBuffer: LAMPORTS / 100n };
  const coin = chain.launch({ coin: book, market });
  chain.hold(chain.user(), coin, size);
  return coin;
}
/** Somebody has a long of 1.4 SOL, and the fastest price needs so many slots to bring it to nothing. But it stands still. */
function near(chain: Chain, slots: bigint): void {
  const coin = held(chain);
  // at 3x the price goes 0.375% in a slot
  chain.capital = (value(5_000_000_000n, coin.market!.markPrice!) * slots * 375n) / 100_000n;
}
/** So many people have lost all they had, because this market has taken more from its longs than anybody has. */
function broke(chain: Chain, count: number): FakeCoin {
  const coin = chain.launch({ market: { lastOracleSlot: BigInt(chain.slot), markPrice: 277_077n, kLong: 0n } });
  for (let n = 0; n < count; n++) chain.hold(chain.user(), coin, 5_000_000_000n);
  return coin;
}

test("a look in every three seconds, and more of them the sooner somebody can be at nothing", async () => {
  const starts = [(chain: Chain) => void chain.launch(), ...[400n, 50n, 8n].map((slots) => (chain: Chain) => near(chain, slots))];
  const looks = await Promise.all(starts.map((one) => start(one).keeper.run(AbortSignal.timeout(4_200))));
  // in every 1.4 seconds if it takes 50 slots, and in no less than every second slot
  for (const [n, [least, most]] of [[2, 2], [2, 2], [3, 4], [6, 10]].entries()) {
    assert.ok(looks[n]! >= least! && looks[n]! <= most!, `${looks} looks`);
  }
});

test("the end of a transaction begins the next look", async () => {
  const { chain, keeper } = start(old);
  chain.delay = 700;
  const looks = await keeper.run(AbortSignal.timeout(4_000));
  assert.ok(looks > 3 && looks < 7, `${looks} looks`);
});

test("a price with more than a step to go does not wait until the last one is through", async () => {
  const pricesAt = async (percent: bigint) => {
    const { chain, keeper } = start((one) => void held(one, undefined, percent));
    chain.delay = 10_000;
    await keeper.run(AbortSignal.timeout(3_200));
    return chain.simulated.length;
  };
  // a step is 1.5%, and after four slots there can be another one
  const [far, ...others] = await Promise.all([120n, 102n, 101n].map(pricesAt));
  assert.ok(far! === 3 || far! === 4, `${far} prices`);
  assert.deepEqual(others, [1, 0]);
});

test("a price that another one has overtaken does not keep its place", async () => {
  const { chain, keeper } = start((one) => void held(one, undefined, 200n));
  chain.delay = 60_000;
  const [coin] = chain.coins;
  // somebody else brings a price in every second slot, and nothing of the keeper comes to its end
  const others = setInterval(() => {
    chain.slot += 2;
    coin!.market = { ...coin!.market, lastOracleSlot: BigInt(chain.slot), markPrice: (coin!.market!.markPrice! * 999n) / 1000n };
  }, 400);
  await keeper.run(AbortSignal.timeout(6_000));
  clearInterval(others);
  // three are held at the same time, and three older ones would be the most without that
  assert.ok(chain.simulated.length > 6, `${chain.simulated.length} prices`);
});

test("a coin whose transactions never end holds back neither other coins nor what is broke", async () => {
  const { chain, keeper } = start();
  const stuck = broke(chain, 400);
  const other = broke(chain, 1);
  old(chain);
  chain.stuck.push(chain.at.of(stuck.mint).market);
  const began = Date.now();
  /** What closes somebody pays ten times as much as a price. */
  const triesFor = ({ mint }: FakeCoin) => {
    const { market } = chain.at.of(mint);
    const all = chain.simulated.filter(({ keys }) => keys.some((key) => key.equals(market)));
    return { closings: all.filter(({ fee }) => fee === 10n).length, prices: all.filter(({ fee }) => fee === 1n).length };
  };
  await keeper.run(AbortSignal.timeout(2_000));
  assert.equal(triesFor(stuck).closings, 12);
  assert.ok(triesFor(other).closings > 1 && triesFor(chain.coins.at(-1)!).prices > 1);
  // after three seconds somebody is closed with a new transaction, but only once, and the prices have places of their own
  for (const time of [5_000, 8_000]) {
    await keeper.run(AbortSignal.timeout(began + time - Date.now()));
    assert.equal(triesFor(stuck).closings, 2 * 12);
  }
  assert.ok(triesFor(stuck).prices > 2 && triesFor(stuck).prices <= 2 * 3, `${triesFor(stuck).prices} prices`);
});

test("six coins whose prices do not come through leave room for the others", async () => {
  const { chain, keeper } = start();
  const stuck = Array.from({ length: 6 }, () => held(chain, undefined, 200n));
  chain.stuck.push(...stuck.map(({ mint }) => chain.at.of(mint).market));
  await keeper.run(AbortSignal.timeout(3_000));
  old(chain);
  const late = chain.at.of(chain.coins.at(-1)!.mint).market;
  await keeper.run(AbortSignal.timeout(3_000));
  assert.ok(chain.simulated.some(({ keys }) => keys.some((key) => key.equals(late))));
});

test("what passes by itself is in the log only after ten minutes, and why a price waits", async () => {
  mock.timers.enable({ apis: ["Date"], now: 1_800_000_000_000 });
  try {
    // longs of 20% of the coins, and the price would rise
    const { chain, keeper, lines } = start((one) => void held(one, 20_388_000_000n, 90n));
    chain.capital = 10n ** 12n;
    const waits = async (seconds: number) => {
      for (let time = 0; time < seconds; time += 50) {
        await keeper.run(AbortSignal.timeout(30));
        mock.timers.tick(50_000);
      }
      return lines.filter((line) => line.startsWith("price of"));
    };
    assert.deepEqual(await waits(600), []);
    const line = `price of ${chain.coins[0]!.mint}: it waits, because longs have more than 12% of the coins`;
    assert.deepEqual(await waits(100), [line]);
    // after an hour it is there again
    assert.deepEqual(await waits(3_400), [line]);
    assert.deepEqual(await waits(200), [line, line]);
  } finally {
    mock.timers.reset();
  }
});

test("what is refused is tried again after one second, two, four and so on, and sooner at another price", async () => {
  // there is a look in every second slot
  const { chain, keeper, lines } = start((one) => near(one, 8n));
  old(chain);
  chain.refusal = "AccountNotFound";
  const refused = () => lines.filter((line) => /^tend .*: the price is old; refused: /.test(line)).length;
  await keeper.run(AbortSignal.timeout(5_000));
  assert.equal(refused(), 3, lines.join("\n"));
  const coin = chain.coins.at(-1)!;
  coin.market = { ...coin.market, markPrice: 277_078n };
  await keeper.run(AbortSignal.timeout(1_000));
  assert.equal(refused(), 4);
});

test("what the network has lost is tried again after one second, every time", async () => {
  const { chain, keeper, lines } = start(old);
  // the node does not know the block yet with which it was signed
  chain.refusal = "BlockhashNotFound";
  await keeper.run(AbortSignal.timeout(5_500));
  const tries = lines.filter((line) => /^tend .*: the price is old; Error: /.test(line)).length;
  assert.ok(tries >= 4 && tries <= 6, lines.join("\n"));
});

/** What a node says if Raydium refuses a pool. */
const REFUSED = (at: Addresses) => [
  "Program log: AnchorError thrown in programs/cp-swap/src/instructions/initialize.rs:206. Error Code: NotApproved. Error Number: 6000.",
  `Program ${RAYDIUM} failed: custom program error: 0x1770`,
  `Program ${at.pad} failed: custom program error: 0x1770`,
];

test("a coin that Raydium refuses is tried again every thirty seconds, and the log says once what the answer was", async () => {
  mock.timers.enable({ apis: ["Date"], now: 1_800_000_000_000 });
  try {
    const { chain, keeper, lines } = start((one) => void one.sell());
    chain.refusal = "InvalidAccountData";
    chain.logs = REFUSED(chain.at);
    for (let time = 0; time < 100; time += 5) {
      await keeper.run(AbortSignal.timeout(40));
      // the answer belongs to this second, also if the computer is busy
      await keeper.end(5_000);
      mock.timers.tick(5_000);
    }
    // at once, and after 30, 60 and 90 seconds, and what a node refuses is simulated once more in a later slot
    assert.equal(chain.simulated.length, 2 * 4);
    assert.equal(lines.length, 1, lines.join("\n"));
    const first = `move ${chain.coins[0]!.mint} to Raydium: 60.000000 SOL and 147,000,000 coins wait for it; refused: `;
    assert.ok(lines[0]!.startsWith(first), lines[0]);
    assert.match(lines[0]!, /\(AnchorError thrown .* Error Code: NotApproved\. Error Number: 6000\.\)$/);
  } finally {
    mock.timers.reset();
  }
});

test("coins move to Raydium one after the other, and prices do not wait for them", async () => {
  const { chain, keeper } = start((one) => void [1, 2, 3].map(() => one.sell()));
  chain.delay = 1_000;
  old(chain);
  const isFor = ({ mint }: FakeCoin) => chain.simulated.some(({ keys }) => keys.some((key) => key.equals(chain.at.of(mint).coin)));
  await keeper.run(AbortSignal.timeout(700));
  assert.deepEqual(chain.coins.map(isFor), [true, false, false, true]);
  chain.move(chain.coins[0]!);
  await keeper.run(AbortSignal.timeout(1_500));
  assert.deepEqual(chain.coins.map(isFor), [true, true, false, true]);
});

test("what is through is not sent again because a look has begun before", async () => {
  const { chain, keeper, lines } = start((one) => void one.sell());
  old(chain);
  const [coin, other] = chain.coins;
  // the price of the other coin comes through first and begins the next look, and the move while that is on its way
  const [read, simulate] = [chain.getMultipleAccountsInfoAndContext, chain.simulateTransaction].map((one) => one.bind(chain) as any);
  chain.getMultipleAccountsInfoAndContext = async (...asked) => {
    const answer = await read(...asked);
    await setTimeout(700);
    return answer;
  };
  chain.simulateTransaction = async (...asked) => {
    const isPrice = asked[0].message.staticAccountKeys.some((key) => key.equals(chain.at.of(other!.mint).coin));
    if (isPrice) return simulate(...asked);
    await setTimeout(200);
    chain.slot++;
    chain.move(coin!);
    return simulate(...asked);
  };
  await keeper.run(AbortSignal.timeout(3_000));
  const moves = lines.filter((line) => line.startsWith("move"));
  assert.equal(moves.length, 1, lines.join("\n"));
});

test("who closes a broke position does not rest as long", async () => {
  const { chain, keeper, lines } = start((one) => void broke(one, 1));
  chain.refusal = "AccountNotFound";
  await keeper.run(AbortSignal.timeout(2_000));
  const tries = lines.filter((line) => /^close the position of .*: broke; refused: /.test(line)).length;
  // at once, and after at least 0.2, 0.4 and 0.8 seconds more
  assert.ok(tries === 3 || tries === 4, lines.join("\n"));
});

test("a node that does not answer is asked about once a second, and the log says so once", async () => {
  const { chain, keeper, lines } = start((one) => void one.launch());
  chain.failures = Array(100).fill("503 Service Unavailable");
  assert.equal(await keeper.run(AbortSignal.timeout(5_000)), 0);
  // at once, after 0.4 and 1.3 seconds, and then in every second
  const tries = chain.asked.length / 2;
  assert.ok(tries === 5 || tries === 6, `${tries} tries`);
  assert.deepEqual(lines, ["no look: Error: 503 Service Unavailable"]);
  chain.failures = [];
  assert.equal(await keeper.run(AbortSignal.timeout(500)), 1);
});

test("a transaction in a slot of the future does not stop him", async () => {
  const { chain, keeper } = start(old);
  chain.ahead = 1_000_000;
  void setTimeout(1_000).then(() => (chain.ahead = 0));
  // after the first look he asks six seconds long for an answer from that slot
  assert.ok((await keeper.run(AbortSignal.timeout(9_000))) > 1);
});

test("a line for the operator is there once, and not for every look", async () => {
  const { chain, keeper, lines } = start((one) => void one.launch());
  chain.others.clear();
  assert.ok((await keeper.run(AbortSignal.timeout(3_500))) > 1);
  assert.ok((await keeper.run(AbortSignal.timeout(200))) > 0);
  assert.deepEqual(lines, ["fees: the keeper has 0.000000 SOL left for them"]);
});

test("he stops at once, and what is on its way still comes to its end", async () => {
  const { chain, keeper, lines } = start(old);
  chain.delay = 700;
  const began = Date.now();
  await keeper.run(AbortSignal.timeout(300));
  assert.ok(Date.now() - began < 600);
  assert.deepEqual([chain.simulated.length, lines], [1, []]);
  await keeper.end(5_000);
  assert.ok(Date.now() - began < 2_000);
  assert.match(lines.join("\n"), /^tend \w+: the price is old; \w+$/);
  // but he does not wait for ever
  chain.delay = 3_000;
  await keeper.run(AbortSignal.timeout(700));
  await keeper.end(100);
  assert.ok(Date.now() - began < 3_000);
});

test("the log shows neither the address of the node nor a part of the key", () => {
  const url = "https://someone:password@node.example.com/v2/0123456789abcdef?api-key=fedcba98-7654&commitment=confirmed";
  const hide = hider(url);
  const text = `Error: 401 for ${url}, host node.example.com, path /v2/0123456789abcdef, key fedcba98-7654, someone`;
  assert.doesNotMatch(hide(text), /example|0123456789abcdef|fedcba98|password|someone/);
  const line = "tend: the price goes from 27.71 SOL to 28.12 SOL";
  assert.equal(hide(line), line);

  // in any spelling, and with a sign that is no valid code
  const address = "https://node.example.com:8443/v2/a-long-secret/?api-key=ab%2Bcdefgh%3D%3D&t=Zm9vYmFy&u=100%Zm9v";
  const spellings = [
    ...[address, address.toUpperCase(), "connect node.example.com:8443", "getaddrinfo ENOTFOUND node.example.com", "NODE.EXAMPLE.COM"],
    ...["key ab+cdefgh==", "key ab%2Bcdefgh%3D%3D", "/v2/a-long-secret/", "t Zm9vYmFy"],
  ];
  for (const one of spellings) assert.doesNotMatch(hider(address)(one), /example|secret|cdefgh|zm9v/i);

  const key = Keypair.generate();
  const json = JSON.stringify([...key.secretKey]);
  assert.ok(keyFrom(json).publicKey.equals(key.publicKey));
  for (const bad of ["", "{}", `x${json}`, json.slice(0, -5), JSON.stringify([...key.secretKey.with(40, key.secretKey[40]! ^ 1)])]) {
    assert.throws(() => keyFrom(bad), (problem: Error) => problem.message === "this is no key file" && problem.cause === undefined);
  }
});

test("a request that hangs ends after two and a half seconds", async () => {
  const server = createServer(() => {}).listen(0, "127.0.0.1");
  await new Promise((done) => server.once("listening", done));
  const { port } = server.address() as AddressInfo;
  const began = Date.now();
  await assert.rejects(connect(`http://127.0.0.1:${port}`).getSlot(), /timeout/);
  assert.ok(Date.now() - began < 4_000);
  server.closeAllConnections();
  server.close();
});
