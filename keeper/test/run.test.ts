/** The keeper at work against both real programs. Time passes by itself, and nobody but the keeper does anything. */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import {
  type Keypair,
  type PublicKey,
  type Refused,
  actions,
  core,
  equityOf,
  isTakeable,
  largestTrade,
  priceOf,
  readConfig,
  readDesk,
  readTrader,
  type SendRpc,
  tend,
  withdrawableOf,
} from "../../sdk/src/index.ts";
import { type Bank, act, startBank } from "../../sdk/test/bank.ts";
import { deeds } from "../decide.ts";
import { type Options, lookAround, run } from "../run.ts";

const USD = 1_000_000n;
const slippageBps = 300n;

let bank: Bank;
let ann: Keypair;
let keeper: Keypair;
let launches = 0;
const lines: string[] = [];

before(async () => {
  bank = await startBank();
  [ann, keeper] = [await bank.user(100_000), await bank.user(1_000)];
  await bank.clock(20);
});
after(() => bank.stop());

function ok<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) assert.fail(`refused: ${result.error}`);
  return result as T;
}

const desk = (user: Keypair, mint: PublicKey) => readDesk(bank.connection, bank.at, mint, user.publicKey);

async function launch(tier: number, dollars: bigint): Promise<PublicKey> {
  const salt = new Uint8Array(32).fill(++launches);
  const config = await readConfig(bank.connection, bank.at);
  const names = { name: "coin", symbol: "C", uri: "https://example.com" };
  const order = ok(actions.launch(bank.at, config, { creator: ann.publicKey, salt, tier, firstBuy: dollars * USD, ...names }));
  await act(bank, ann, order);
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, order.mint), { amount: dollars * USD, slippageBps })));
  return order.mint;
}

/** A position with `share` percent of the largest size. */
async function open(mint: PublicKey, buys: boolean, dollars: bigint, share: bigint, who: Keypair): Promise<void> {
  const seen = await desk(who, mint);
  const most = ok(largestTrade(seen.state, seen.trader.account, buys, dollars * USD));
  const order = { buys, quantity: (most.quantity * share) / 100n, deposit: dollars * USD, slippageBps };
  await act(bank, who, ok(actions.trade(bank.at, seen, order)));
}

async function dump(mint: PublicKey, percent: bigint): Promise<void> {
  const seen = await desk(ann, mint);
  await act(bank, ann, ok(actions.sell(bank.at, seen, { amount: (seen.coins! * percent) / 100n, slippageBps })));
}

const options = (more: Partial<Options> = {}): Options => ({
  ...{ rpc: bank.connection, at: bank.at, key: keeper, once: false, dryRun: false, priorityFee: 1n },
  ...{ log: (line: string) => void lines.push(line), stop: new AbortController().signal, ...more },
});
const due = async () => deeds(await lookAround(options(), 0)).map((deed) => `${deed.name}: ${deed.why}`);

/** Lets the keeper work until nothing is due, and says how often he did what. */
async function keep(more: Partial<Options> = {}): Promise<(what: string) => number> {
  const stop = new AbortController();
  const first = lines.length;
  const work = run(options({ stop: stop.signal, ...more }));
  const end = Date.now() + 40_000;
  try {
    while ((await due()).length > 0 || (await setTimeout(200, null).then(due)).length > 0) {
      assert.ok(Date.now() < end, `still due: ${(await due()).join("\n")}\n${lines.slice(first).join("\n")}`);
    }
  } finally {
    stop.abort();
    await work;
  }
  return (what) => lines.slice(first).filter((line) => line.includes(what)).length;
}

/** Everything is as it should be, computed without the decisions of the keeper. */
async function check(): Promise<void> {
  const { coins, folios } = await lookAround(options(), 0);
  const markets = new Map(coins.map((c) => [c.market!.marketId, c.market!]));
  for (const state of coins) {
    const [mark, exact] = [state.market!.markPrice, priceOf(state.coin)];
    const { waits } = ok(tend(state));
    const isThere = (mark > exact ? mark - exact : exact - mark) * 1000n <= mark;
    assert.ok(isThere || waits === "size" || waits === "money", `the price is ${mark}, the curve ${exact}`);
    const { totalPosPnl, realizedPool } = state.market!;
    assert.ok(totalPosPnl < realizedPool + USD, `winners wait for ${totalPosPnl - realizedPool}`);
  }
  for (const { portfolio } of folios) {
    for (const p of portfolio.positions) assert.ok(!isTakeable({ portfolio, markets }, p.marketId), `${portfolio.owner}`);
  }
}

const wealth = async () => {
  const { account, usdc } = await readTrader(bank.connection, bank.at, keeper.publicKey);
  assert.equal(account.portfolio.positions.length, 0, "the keeper has no position");
  return equityOf(account) + usdc!;
};

test("a slow fall: whoever is short of margin is taken over in time", async () => {
  const mint = await launch(1, 3_000n);
  const users = await Promise.all([1, 2, 3].map(() => bank.user(1_000)));
  await open(mint, true, 5n, 95n, users[0]!);
  await open(mint, true, 10n, 90n, users[1]!);
  await open(mint, false, 10n, 20n, users[2]!);
  const had = await wealth();
  let taken = 0;
  for (let n = 0; n < 12; n++) {
    await dump(mint, 5n);
    const did = await keep();
    assert.equal(did("close broke"), 0);
    taken += did("take over");
    await check();
  }
  assert.ok(taken > 4, `${taken} takeovers`);
  assert.ok((await wealth()) > had, "the keeper earns the fees");
});

test("a crash: prices follow step by step, and broke positions are closed", async () => {
  const [mint, other] = [await launch(2, 3_000n), await launch(1, 2_000n)];
  const users = await Promise.all([1, 2, 3, 4].map(() => bank.user(1_000)));
  await open(mint, true, 2n, 95n, users[0]!);
  await open(mint, true, 3n, 90n, users[1]!);
  await open(mint, true, 1n, 60n, users[2]!);
  await open(mint, false, 5n, 50n, users[3]!);
  await open(other, true, 3n, 80n, users[1]!);
  const had = await wealth();
  await dump(mint, 40n);
  const did = await keep();
  assert.ok(did("close broke") > 0 && did("tend") > 20);
  await check();
  assert.ok((await wealth()) >= had);
  // the winner gets his gain
  const { trader } = await desk(users[3]!, mint);
  assert.ok(ok(withdrawableOf(trader.account)) > 0n);
});

test("the only long goes broke: the tend behind it clears the vault's units, and others can trade again", async () => {
  const mint = await launch(1, 1_000n);
  const [ben, cat] = [await bank.user(1_000), await bank.user(1_000)];
  await open(mint, true, 5n, 98n, ben);
  await dump(mint, 95n);
  const did = await keep();
  assert.ok(did("close broke") === 1 && did("clear") === 0, lines.slice(-9).join("\n"));
  await check();
  assert.equal((await desk(cat, mint)).state.maker!.positions.length, 0);
  for (const buys of [true, false]) {
    await open(mint, buys, 5n, 50n, cat);
    await act(bank, cat, ok(actions.close(bank.at, await desk(cat, mint), { slippageBps })));
  }
});

test("gains that wait: the losses of users who do nothing are booked", async () => {
  const mint = await launch(1, 4_000n);
  const ben = await bank.user(1_000);
  await open(mint, true, 500n, 100n, ben);
  await dump(mint, 10n);
  const did = await keep();
  assert.ok(did("the losses of 1 are booked before") > 0, lines.slice(-9).join("\n"));
  await check();
});

test("a loser who goes from market to market does not hold up the price", async () => {
  const [mint, other] = [await launch(1, 4_000n), await launch(1, 1_000n)];
  const ben = await bank.user(1_000);
  await open(mint, true, 500n, 100n, ben);
  await dump(mint, 10n);
  // six times, just before the keeper settles him, he opens a position in the other coin or closes it
  let moves = 0;
  const portfolio = bank.at.portfolio(ben.publicKey);
  const simulateTransaction: SendRpc["simulateTransaction"] = async (transaction, config) => {
    const isFirstTry = config.minContextSlot === 0;
    if (isFirstTry && moves < 6 && transaction.message.staticAccountKeys.some((key) => key.equals(portfolio))) {
      if (moves++ % 2 === 0) await open(other, true, 5n, 20n, ben);
      else await act(bank, ben, ok(actions.close(bank.at, await desk(ben, other), { slippageBps })));
    }
    return bank.connection.simulateTransaction(transaction, config);
  };
  const did = await keep({ rpc: Object.assign(Object.create(bank.connection), { simulateTransaction }) });
  assert.equal(did("refused"), 6, lines.slice(-12).join("\n"));
  await check();
});

test("a crash with many longs: their losses are booked in several transactions at a time", async () => {
  const mint = await launch(1, 8_000n);
  const users = await Promise.all(Array.from({ length: 50 }, () => bank.user(1_000)));
  const seen = await desk(users[0]!, mint);
  const { quantity } = ok(largestTrade(seen.state, seen.trader.account, true, 1_000n * USD));
  const order = { buys: true, quantity: quantity / 55n, deposit: 20n * USD, slippageBps };
  for (const user of users) await act(bank, user, ok(actions.trade(bank.at, await desk(user, mint), order)));
  await dump(mint, 25n);
  const did = await keep();
  assert.ok(did("part 1: the price goes") > 3, lines.slice(-20).join("\n"));
  assert.equal(did("refused"), 0);
  await check();
});

test("a market that winds down is taken to its end, and the coin gets a new one", async () => {
  const mint = await launch(0, 2_000n);
  const users = await Promise.all([1, 2, 3].map(() => bank.user(1_000)));
  for (const [n, user] of users.entries()) await open(mint, n !== 1, 20n, 30n + 10n * BigInt(n), user);
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, mint), { amount: 200n * USD, slippageBps })));
  await keep();
  const { state } = await desk(ann, mint);
  await bank.next(1_512_100);
  await act(bank, ann, { instructions: [core.startWindDown(bank.at, { market: state.coin.market })] });
  const did = await keep();
  assert.ok(did("end the market") >= 4 && did("open") === 1, lines.slice(-12).join("\n"));
  await check();
  const now = await desk(users[0]!, mint);
  assert.ok(now.state.market!.marketId > state.market!.marketId);
  assert.equal(now.trader.account.portfolio.positions.length, 0);
  const free = ok(withdrawableOf(now.trader.account));
  assert.ok(free > 20n * USD, `the price rose, and the long has ${free}`);
  await act(bank, users[0]!, ok(actions.withdraw(bank.at, now.trader, free)));
  await open(mint, true, 5n, 50n, users[1]!);
});

test("old prices are renewed long before anybody could end a market", async () => {
  await keep();
  await bank.next(800_000);
  const did = await keep();
  assert.equal(did("tend"), launches);
});

test("the command line", async () => {
  const folder = mkdtempSync(join(tmpdir(), "keeper-"));
  const [good, bad] = [join(folder, "key.json"), join(folder, "bad.json")];
  writeFileSync(good, JSON.stringify([...keeper.secretKey]));
  writeFileSync(bad, `not a key, but ${JSON.stringify([...keeper.secretKey])}`);
  const call = async (key: string, ...args: string[]) => {
    const env = { ...process.env, KEEPER_KEY: key, KEEPER_RPC: bank.url };
    const child = spawn(process.execPath, [fileURLToPath(new URL("../main.ts", import.meta.url)), ...args], { env });
    let text = "";
    for (const stream of [child.stdout, child.stderr]) stream.on("data", (part) => (text += part));
    const code = await new Promise((done) => child.on("close", done));
    assert.ok(!text.replaceAll(" ", "").includes(keeper.secretKey.slice(0, 4).join()), "the key is not in the log");
    return { code, text };
  };
  try {
    const mint = await launch(1, 500n);
    await dump(mint, 50n);
    const sent = await bank.count();
    const dry = await call(good, "--network", "local", "--once", "--dry-run");
    assert.equal(dry.code, 0, dry.text);
    assert.match(dry.text, new RegExp(`keeper ${keeper.publicKey} on local, nothing is sent`));
    assert.equal(await bank.count(), sent);
    const real = await call(good, "--network", "local", "--once", "--priority-fee", "1000");
    assert.equal(real.code, 0, real.text);
    assert.deepEqual((await call(good)).code, 1);
    const broken = await call(bad, "--network", "local", "--once");
    assert.equal(broken.code, 1);
    assert.match(broken.text, /is no key file/);
    const lost = await call(good, "--network", "nowhere");
    assert.equal(lost.code, 1);
  } finally {
    rmSync(folder, { recursive: true });
  }
});
