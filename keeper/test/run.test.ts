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
  ACTIVE,
  type CoinState,
  type Keypair,
  LAMPORTS,
  NOBODY,
  PATIENCE,
  PORTFOLIO_SIZE,
  type PublicKey,
  RAYDIUM,
  WIND_DOWN,
  actions,
  core,
  equityOf,
  exitPrice,
  groups,
  isEmpty,
  isTakeable,
  largestTrade,
  liquidationPrice,
  pad,
  price,
  priceOf,
  raydium,
  readConfig,
  readDesk,
  readTrader,
  sizeIn,
  sizeOf,
  tend,
  unwrap,
  withdrawableOf,
  wrap,
} from "../../sdk/src/index.ts";
import { type Bank, act, startBank } from "../../sdk/test/bank.ts";
import { ok, skip } from "../../sdk/test/moved.ts";
import { type Look, NOTHING, deeds } from "../decide.ts";
import { Keeper, type Options, lookAround } from "../run.ts";
import type { SenderRpc } from "../sender.ts";
import { Watch } from "../watch.ts";

/** 0.01 SOL. */
const CENT = LAMPORTS / 100n;
const slippageBps = 300n;

let bank: Bank;
let ann: Keypair;
let key: Keypair;
/** The same one in all tests, with all that he remembers. */
let keeper: Keeper;
let launches = 0;
const lines: string[] = [];

before(async () => {
  bank = await startBank();
  [ann, key] = [await bank.user(100_000), await bank.user(1_000)];
  keeper = new Keeper(options());
  await bank.clock(20);
});
after(() => bank.stop());

const desk = (user: Keypair, mint: PublicKey) => readDesk(bank.connection, bank.at, mint, user.publicKey);

async function launch(tier: number, cents: bigint): Promise<PublicKey> {
  launches++;
  const salt = actions.freshSalt(bank.at, ann.publicKey);
  const config = await readConfig(bank.connection, bank.at);
  const names = { name: "coin", symbol: "C", uri: "https://example.com" };
  const order = ok(actions.launch(bank.at, config, { creator: ann.publicKey, salt, tier, firstBuy: cents * CENT, ...names }));
  await act(bank, ann, order);
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, order.mint), { amount: cents * CENT, slippageBps })));
  return order.mint;
}

/** A position with `share` percent of the largest size. */
async function open(mint: PublicKey, buys: boolean, cents: bigint, share: bigint, who: Keypair): Promise<void> {
  const seen = await desk(who, mint);
  const most = ok(largestTrade(seen.state, seen.trader.account, buys, cents * CENT));
  const order = { buys, quantity: (most.quantity * share) / 100n, deposit: cents * CENT, slippageBps };
  await act(bank, who, ok(actions.trade(bank.at, seen, order)));
}

async function dump(mint: PublicKey, percent: bigint): Promise<void> {
  const seen = await desk(ann, mint);
  await act(bank, ann, ok(actions.sell(bank.at, seen, { amount: (seen.coins! * percent) / 100n, slippageBps })));
}

const options = (more: Partial<Options> = {}): Options => ({
  ...{ rpc: bank.connection, at: bank.at, key, priorityFee: 1n, log: (line: string) => void lines.push(line), ...more },
});
const due = async () => deeds(await lookAround(options())).map((deed) => `${deed.name}: ${deed.why}`);

/** More than a minute without a price. Then the small things are due as well. */
const MINUTE = 280;
/** Lets the keeper work until nothing is due, also after a minute, and says how often he did what. Full lists show what is due. */
async function keep(who = keeper): Promise<(what: string) => number> {
  const stop = new AbortController();
  const first = lines.length;
  const work = who.run(stop.signal);
  const end = Date.now() + 120_000;
  try {
    while ((await due()).length > 0 || (await bank.next(MINUTE).then(due)).length > 0) {
      assert.ok(Date.now() < end, `still due: ${(await due()).join("\n")}\n${lines.slice(first).join("\n")}`);
    }
  } finally {
    stop.abort();
    await work;
    await who.end(10_000);
  }
  return (what) => lines.slice(first).filter((line) => line.includes(what)).length;
}

/** Everything is as it should be, computed without the decisions of the keeper. */
async function check(): Promise<void> {
  const { coins, folios } = await lookAround(options());
  const markets = new Map(coins.map((c) => [c.market!.marketId, c.market!]));
  for (const state of coins) {
    // the first position brings the price
    if (isEmpty(state.market!)) continue;
    const [mark, exit] = [state.market!.markPrice, exitPrice(state.coin)];
    const { waits } = ok(tend(state));
    const isThere = (mark > exit ? mark - exit : exit - mark) * 1000n <= mark;
    assert.ok(isThere || waits === "size" || waits === "money", `the price is ${mark}, and should be ${exit}`);
    const { totalPosPnl, realizedPool } = state.market!;
    assert.ok(totalPosPnl < realizedPool + CENT, `winners wait for ${totalPosPnl - realizedPool}`);
  }
  for (const { portfolio } of folios) {
    for (const p of portfolio.positions) assert.ok(!isTakeable({ portfolio, markets }, p.marketId), `${portfolio.owner}`);
  }
}

const wealth = async () => {
  const { account, lamports, wrapped } = await readTrader(bank.connection, bank.at, key.publicKey);
  assert.equal(account.portfolio.positions.length, 0, "the keeper has no position");
  assert.equal(wrapped, null, "and no account for wrapped SOL");
  return equityOf(account) + lamports;
};
/** What the network has taken at most since this line of the log: two signatures for each transaction, and the rent of a portfolio. */
const costs = (since: number) => BigInt(lines.length - since) * 10_000n + actions.rentOf(PORTFOLIO_SIZE);
/** What the keeper said that he would gain since then. */
const gained = (since: number) => {
  const gains = lines.slice(since).flatMap((line) => /^take over .*the keeper gains (\d+\.\d+) SOL; \w+$/.exec(line)?.[1] ?? []);
  return gains.reduce((all, one) => all + BigInt(Math.round(Number(one) * Number(LAMPORTS))), 0n);
};

test("a slow fall: whoever is short of margin is taken over in time", async () => {
  const mint = await launch(1, 3_000n);
  const users = await Promise.all([1, 2, 3].map(() => bank.user(1_000)));
  await open(mint, true, 5n, 95n, users[0]!);
  await open(mint, true, 10n, 90n, users[1]!);
  await open(mint, false, 10n, 20n, users[2]!);
  const [had, since] = [await wealth(), lines.length];
  let taken = 0;
  for (let n = 0; n < 12; n++) {
    await dump(mint, 5n);
    const did = await keep();
    assert.equal(did("close the position"), 0);
    taken += did("take over");
    await check();
  }
  assert.ok(taken > 4, `${taken} takeovers`);
  assert.ok(gained(since) > CENT / 10n, `${gained(since)}`);
  assert.ok((await wealth()) >= had + gained(since) / 2n - costs(since), "the keeper earns the fees");
});

test("a crash: prices follow step by step, and broke positions are closed", async () => {
  const [mint, other] = [await launch(2, 3_000n), await launch(1, 2_000n)];
  const users = await Promise.all([1, 2, 3, 4].map(() => bank.user(1_000)));
  await open(mint, true, 2n, 95n, users[0]!);
  await open(mint, true, 3n, 90n, users[1]!);
  await open(mint, true, 1n, 60n, users[2]!);
  await open(mint, false, 5n, 50n, users[3]!);
  await open(other, true, 3n, 80n, users[1]!);
  const [had, since] = [await wealth(), lines.length];
  await dump(mint, 40n);
  const did = await keep();
  assert.ok(did("close the position") > 0 && did("tend") > 20);
  await check();
  assert.ok((await wealth()) >= had + gained(since) / 2n - costs(since));
  // the winner gets his gain
  const { trader } = await desk(users[3]!, mint);
  assert.ok(ok(withdrawableOf(trader.account)) > 0n);
});

test("the only long goes broke: the next tend clears the vault's units, and others can trade again", async () => {
  const mint = await launch(1, 1_000n);
  const [ben, cat] = [await bank.user(1_000), await bank.user(1_000)];
  await open(mint, true, 5n, 98n, ben);
  await dump(mint, 95n);
  const did = await keep();
  assert.ok(did("close the position") === 1 && did("clear") === 0, lines.slice(-9).join("\n"));
  await check();
  assert.equal((await desk(cat, mint)).state.maker!.positions.length, 0);
  for (const buys of [true, false]) {
    await open(mint, buys, 5n, 50n, cat);
    await act(bank, cat, ok(actions.close(bank.at, await desk(cat, mint), { slippageBps })));
  }
});

test("gains that wait: the losses of users who do nothing are booked", async () => {
  const mint = await launch(1, 3_900n);
  const ben = await bank.user(1_000);
  await open(mint, true, 500n, 100n, ben);
  await dump(mint, 10n);
  const did = await keep();
  assert.ok(did("the losses of 1 are booked before") > 0, lines.slice(-9).join("\n"));
  await check();
});

test("a loser who goes from market to market does not hold up the price", async () => {
  const [mint, other] = [await launch(1, 3_900n), await launch(1, 1_000n)];
  const ben = await bank.user(1_000);
  await open(mint, true, 500n, 100n, ben);
  await dump(mint, 10n);
  // just before the keeper settles him, he opens a position in the other coin or closes it, and that up to six times
  let moves = 0;
  const portfolio = bank.at.portfolio(ben.publicKey);
  const simulateTransaction: SenderRpc["simulateTransaction"] = async (transaction, config) => {
    const isFirstTry = config.minContextSlot === 0;
    if (isFirstTry && moves < 6 && transaction.message.staticAccountKeys.some((key) => key.equals(portfolio))) {
      if (moves++ % 2 === 0) await open(other, true, 5n, 20n, ben);
      else await act(bank, ben, ok(actions.close(bank.at, await desk(ben, other), { slippageBps })));
    }
    return bank.connection.simulateTransaction(transaction, config);
  };
  const did = await keep(new Keeper(options({ rpc: Object.assign(Object.create(bank.connection), { simulateTransaction }) })));
  assert.ok(moves > 1 && did("refused") === moves, lines.slice(-12).join("\n"));
  await check();
});

test("many longs whom nobody has settled for long: their losses are booked in several transactions at a time", async () => {
  // sold out, so there is least money in the curve for so many coins
  const mint = await launch(0, 3_900n);
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, mint), { amount: 300n * CENT, slippageBps })));
  const users = await Promise.all(Array.from({ length: 90 }, () => bank.user(1_000)));
  const seen = await desk(users[0]!, mint);
  const { quantity } = ok(largestTrade(seen.state, seen.trader.account, true, 1_000n * CENT));
  const order = { buys: true, quantity: quantity / 95n, deposit: 20n * CENT, slippageBps };
  for (const some of groups(users, 15)) {
    await Promise.all(some.map(async (user) => act(bank, user, ok(actions.trade(bank.at, await desk(user, mint), order)))));
  }
  for (const percent of [4n, 5n, 6n]) {
    await dump(mint, percent);
    // while the keeper is away somebody else brings the prices, and no one books what the vault has won, until they wait for that
    while (ok(tend((await desk(ann, mint)).state)).waits !== "losers") {
      await act(bank, ann, { instructions: [pad.tend(bank.at, { mint })] });
    }
    const did = await keep();
    assert.ok(did("part 2: the price goes") > 0, lines.slice(-30).join("\n"));
    assert.equal(did("refused"), 0);
    await check();
  }
});

test("a market that winds down is taken to its end, and the coin gets a new one", async () => {
  const mint = await launch(0, 2_000n);
  const users = await Promise.all([1, 2, 3].map(() => bank.user(1_000)));
  for (const [n, user] of users.entries()) await open(mint, n !== 1, 20n, 30n + 10n * BigInt(n), user);
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, mint), { amount: 200n * CENT, slippageBps })));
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
  assert.ok(free > 20n * CENT, `the price rose, and the long has ${free}`);
  await act(bank, users[0]!, ok(actions.withdraw(bank.at, now.trader, free)));
  await open(mint, true, 5n, 50n, users[1]!);
});

/** Every coin that needs a keeper is in the look of the reader, with everybody in it, just as full lists show it. */
async function sameLook(watch: Watch, mints: readonly PublicKey[]): Promise<void> {
  // somebody new takes the reader a list, and he waits some seconds after the last one
  for (const end = Date.now() + 5_000; ; await setTimeout(200)) {
    try {
      return await compare(watch, mints);
    } catch (problem) {
      if (Date.now() > end) throw problem;
    }
  }
}

async function compare(watch: Watch, mints: readonly PublicKey[]): Promise<void> {
  const [seen, all] = [await watch.look(0, new Set()), await lookAround(options())];
  const needed = all.coins.filter(({ market: m }) => m && (m.status !== ACTIVE || !isEmpty(m) || m.totalPosPnl > 0n));
  assert.deepEqual(needed.map((c) => String(c.coin.mint)).sort(), mints.map(String).sort());
  // time passes between the two
  const plain = (coins: readonly CoinState[]) => new Map(coins.map((c) => [String(c.coin.mint), { ...c, slot: 0n }]));
  const shown = plain(seen.coins.filter((c) => needed.some((one) => one.coin.mint.equals(c.coin.mint))));
  assert.deepEqual(shown, plain(needed));
  const ids = new Set(needed.map((c) => c.market!.marketId));
  const people = (folios: Look["folios"]) => {
    const inThem = folios.filter((f) => f.portfolio.positions.some((p) => ids.has(p.marketId)));
    return new Map(inThem.map((f) => [String(f.address), f.portfolio]));
  };
  assert.deepEqual(people(seen.folios), people(all.folios));
  assert.deepEqual(seen.keeper.account, all.keeper.account);
}

test("the whole life of a position, as the reader and as full lists show it", async () => {
  const watch = new Watch(bank.connection, bank.at, key.publicKey, (name, text) => assert.fail(`${name}: ${text}`));
  // what the tests before have left open is there from the start
  const before = (await lookAround(options())).coins.filter((c) => c.market && !isEmpty(c.market)).map((c) => c.coin.mint);
  await sameLook(watch, before);
  const mint = await launch(1, 3_000n);
  await sameLook(watch, before);

  const [ben, cat] = [await bank.user(1_000), await bank.user(1_000)];
  await open(mint, true, 5n, 95n, ben);
  await sameLook(watch, [...before, mint]);
  await open(mint, false, 20n, 30n, cat);
  await sameLook(watch, [...before, mint]);
  // the price falls until ben is short of margin
  let taken = 0;
  for (let n = 0; n < 8 && taken === 0; n++) {
    await dump(mint, 5n);
    taken = (await keep())("take over");
    await sameLook(watch, [...before, mint]);
  }
  assert.ok(taken > 0, "a takeover");
  // and then so fast that nobody is there in time
  await dump(mint, 80n);
  assert.ok((await keep())("close the position") > 0, lines.slice(-20).join("\n"));
  assert.equal(sizeIn((await desk(ben, mint)).trader.account, (await desk(ben, mint)).state.coin.marketId), 0n);
  await sameLook(watch, [...before, mint]);

  // nobody brings a price for days, and somebody ends the market
  await bank.next(1_512_100);
  const { state } = await desk(ann, mint);
  await act(bank, ann, { instructions: [core.startWindDown(bank.at, { market: state.coin.market })] });
  const seen = await watch.look(0, new Set());
  assert.ok(seen.coins.some((c) => c.coin.mint.equals(mint) && c.market!.status === WIND_DOWN));
  const did = await keep();
  assert.ok(did("end the market") > 2 && did(`open ${mint}`) === 1, lines.slice(-12).join("\n"));
  const now = await desk(cat, mint);
  assert.ok(now.state.market!.marketId > state.market!.marketId);
  assert.ok(ok(withdrawableOf(now.trader.account)) > 20n * CENT, "the price fell, and the short has his gain");
  await sameLook(watch, before);
});

test("somebody whose gain in another coin is not paid yet keeps his position", async () => {
  const [large, small] = [await launch(1, 2_700n), await launch(1, 2_000n)];
  const [zoe, cat] = [await bank.user(1_000), await bank.user(1_000)];
  const trade = async (who: Keypair, mint: PublicKey, buys: boolean, cents: bigint, deposit: bigint) => {
    const seen = await desk(who, mint);
    const quantity = sizeOf(cents * CENT, priceOf(seen.state.coin));
    await act(bank, who, ok(actions.trade(bank.at, seen, { buys, quantity, deposit: deposit * CENT, slippageBps })));
  };
  await trade(cat, large, false, 10n, 50n);
  await trade(zoe, large, true, 10n, 10n);
  await trade(zoe, small, true, 4n, 0n);
  await keep();
  // she keeps no more than the margin, and then the small coin falls until she could hardly lose more
  const { trader } = await desk(zoe, small);
  await act(bank, zoe, ok(actions.withdraw(bank.at, trader, ok(withdrawableOf(trader.account)))));
  const { trader: poor, state: now } = await desk(zoe, small);
  const last = liquidationPrice(poor.account, now.coin.marketId)!;
  const fall = async (to: bigint) => {
    while (exitPrice((await desk(ann, small)).state.coin) > to) await dump(small, 1n);
  };
  await fall((last * 102n) / 100n);
  await keep();
  const sizes = async () => {
    const { account } = (await desk(zoe, small)).trader;
    return [...account.markets.keys()].map((id) => sizeIn(account, id));
  };
  const had = await sizes();
  // The large one rises, and after some steps the small one falls a little more. What cat owes her is next to nothing for the large coin,
  // so its price goes on without it, and until it has stopped nobody would book it.
  const { state } = await desk(ann, large);
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, large), { amount: (state.coin.x * 19n) / 100n, slippageBps })));
  const first = lines.length;
  for (let n = 0; n < 5; n++) await keeper.once();
  await fall((last * 92n) / 100n);
  let saved = 0;
  const isOver = (look: Look) => saved > 0 && !deeds(look).some((deed) => deed.mint === String(small));
  for (let look = await lookAround(options()); !isOver(look); look = await lookAround(options())) {
    if (deeds(look).some((deed) => deed.why.endsWith("has won and is short of margin until they pay"))) {
      saved++;
      // after some seconds the keeper waits no longer, and it is her turn
      const her = String(bank.at.portfolio(zoe.publicKey));
      const names = deeds(look, { ...NOTHING, waited: new Set([her]) }).map((deed) => deed.name);
      assert.ok(names.includes(`take over from ${her} in ${small}`), names.join("\n"));
    }
    await keeper.once();
  }
  const log = lines.slice(first).join("\n");
  assert.ok(saved > 0, log);
  assert.doesNotMatch(log, /take over|close|refused/);
  assert.deepEqual(await sizes(), had);

  // While the keeper is away the small coin falls to almost nothing. Somebody else brings its prices and books her losses, until she
  // has lost all that she has, but for the gain that cat has not paid.
  await dump(small, 90n);
  const her = { portfolio: bank.at.portfolio(zoe.publicKey), markets: [large, small].map((mint) => bank.at.of(mint).market) };
  let look = await lookAround(options());
  for (let n = 0; !deeds(look).some((deed) => deed.isUrgent); look = await lookAround(options())) {
    assert.ok(n++ < 100, "she is never in need");
    await act(bank, ann, { instructions: [core.refresh(bank.at, her), pad.tend(bank.at, { mint: small })] });
    await act(bank, ann, { instructions: [pad.tend(bank.at, { mint: large })] });
  }
  const urgent = (waited: string[]) => {
    return deeds(look, { ...NOTHING, waited: new Set(waited) }).filter((deed) => deed.isUrgent).map((deed) => deed.name);
  };
  assert.deepEqual(urgent([]), [`book losses in ${large}`]);
  assert.deepEqual(urgent([String(her.portfolio)]), [`close the position of ${her.portfolio} in ${small}`]);
  assert.equal((await keep())("close the position"), 0);
  assert.deepEqual(await sizes(), had);
});

/** A coin with a long, and then somebody buys the rest. Nobody moves it to Raydium but the keeper. */
async function soldOut(): Promise<PublicKey> {
  const mint = await launch(1, 3_500n);
  await open(mint, true, 10n, 50n, await bank.user(1_000));
  await act(bank, ann, ok(actions.buy(bank.at, await desk(ann, mint), { amount: 1_500n * CENT, slippageBps })));
  const { state } = await desk(ann, mint);
  assert.ok(state.coin.aside > 50n * LAMPORTS && state.coin.pool.equals(NOBODY));
  return mint;
}

test("a coin that is sold out moves to Raydium, its fees come back from there, and its two prices stay together", { skip }, async () => {
  const mint = await soldOut();
  const did = await keep();
  assert.equal(did(`move ${mint} to Raydium: `), 1, lines.slice(-9).join("\n"));
  const { state, raydium: pool } = await desk(ann, mint);
  assert.ok(state.coin.aside === 0n && pool!.sol > 50n * LAMPORTS);

  // ann buys there and sells half of it again, which brings her vault fees of 1.9 SOL
  const order = { user: ann.publicKey, least: 0n };
  const [wrapped, amount] = [null, 130n * LAMPORTS];
  await act(bank, ann, { instructions: wrap(bank.at, { user: ann.publicKey, wrapped, amount }) });
  await act(bank, ann, { instructions: [raydium.swap(bank.at, { pool: pool!, buys: true, amount, ...order })] });
  const coins = (await desk(ann, mint)).coins! / 8n;
  const since = lines.length;
  const had = await wealth();
  await act(bank, ann, { instructions: [raydium.swap(bank.at, { pool: pool!, buys: false, amount: coins, ...order })] });
  await keep();
  await act(bank, ann, { instructions: unwrap(bank.at, { user: ann.publicKey, wrapped, amount: null }) });
  const log = lines.slice(since).join("\n");
  assert.match(log, new RegExp(`^fetch the fees of ${mint} from Raydium: \\d\\.\\d{6} SOL wait there; \\w+$`, "m"));
  assert.match(log, new RegExp(`^level ${mint}: the prices are apart, the keeper gains \\d+\\.\\d{6} SOL; \\w+$`, "m"));
  const now = await desk(ann, mint);
  assert.ok(now.state.coin.creatorOwed > state.coin.creatorOwed + LAMPORTS / 2n);
  const [own, other] = [priceOf(now.state.coin), price(now.raydium!.sol, now.raydium!.coins)];
  assert.ok((own > other ? own - other : other - own) * 50n < own, `${own} and ${other}`);
  assert.ok((await wealth()) > had, "the keeper earns something by that");
  await check();
});

test("if Raydium refuses a coin for a week, its own pool gets part after part, and Raydium the rest", { skip }, async () => {
  const mint = await soldOut();
  const logs = [
    "Program log: AnchorError occurred. Error Code: NotApproved. Error Number: 6000. Error Message: Not approved.",
    `Program ${RAYDIUM} failed: custom program error: 0x1770`,
    `Program ${bank.at.pad} failed: custom program error: 0x1770`,
  ];
  const err = { InstructionError: [2, { Custom: 6000 }] };
  const simulateTransaction: SenderRpc["simulateTransaction"] = async (transaction, config) => {
    const answer = await bank.connection.simulateTransaction(transaction, config);
    const isMove = transaction.message.staticAccountKeys.some((key) => key.equals(RAYDIUM));
    return isMove ? { ...answer, value: { ...answer.value, err, logs } } : answer;
  };
  const rpc = Object.assign(Object.create(bank.connection), { simulateTransaction }) as Options["rpc"];
  const other = new Keeper(options({ rpc }));
  const since = lines.length;
  await other.run(AbortSignal.timeout(3_000));
  const said = lines.slice(since).filter((line) => line.startsWith(`move ${mint}`));
  assert.equal(said.length, 1, lines.slice(since).join("\n"));
  assert.match(said[0]!, /: \d+\.\d{6} SOL and [\d,]+ coins wait for it; refused: .* \(AnchorError .* Not approved\.\)$/);

  await bank.next(Number(PATIENCE));
  const { coin: before } = (await desk(ann, mint)).state;
  const [stop, late] = [new AbortController(), new Keeper(options({ rpc }))];
  const work = late.run(stop.signal);
  const start = `keep ${mint} in its own pool: Raydium has not taken it for a week, and `;
  const parts = () => lines.slice(since).filter((line) => line.startsWith(start));
  for (const end = Date.now() + 30_000; parts().length < 2; await setTimeout(50)) {
    assert.ok(Date.now() < end, lines.slice(since).join("\n"));
  }
  stop.abort();
  await work;
  await late.end(10_000);
  assert.doesNotMatch(parts().join("\n"), /refused/);
  const { coin } = (await desk(ann, mint)).state;
  assert.ok(coin.aside < before.aside && coin.x === before.x + before.aside - coin.aside);
  assert.equal((await keep())(`move ${mint} to Raydium: `), 1);
  const { state, raydium: pool } = await desk(ann, mint);
  assert.ok(state.coin.aside === 0n && pool!.sol > 50n * LAMPORTS);
  await check();
});

test("old prices are renewed long before anybody could end a market", async () => {
  await keep();
  await bank.next(800_000);
  const did = await keep();
  assert.equal(did("the price is old"), launches);
});

test("the command line", async () => {
  const folder = mkdtempSync(join(tmpdir(), "keeper-"));
  const [good, bad] = [join(folder, "key.json"), join(folder, "bad.json")];
  writeFileSync(good, JSON.stringify([...key.secretKey]));
  writeFileSync(bad, `not a key, but ${JSON.stringify([...key.secretKey])}`);
  const call = async (file: string, ...args: string[]) => {
    const env = { ...process.env, KEEPER_KEY: file, KEEPER_RPC: bank.url };
    const child = spawn(process.execPath, [fileURLToPath(new URL("../main.ts", import.meta.url)), ...args], { env });
    let text = "";
    for (const stream of [child.stdout, child.stderr]) stream.on("data", (part) => (text += part));
    const code = await new Promise((done) => child.on("close", done));
    assert.ok(!text.replaceAll(" ", "").includes(key.secretKey.slice(0, 4).join()), "the key is not in the log");
    return { code, text };
  };
  try {
    const mint = await launch(1, 500n);
    await dump(mint, 50n);
    const sent = await bank.count();
    const dry = await call(good, "--network", "local", "--once", "--dry-run");
    assert.equal(dry.code, 0, dry.text);
    assert.match(dry.text, new RegExp(`keeper ${key.publicKey} on local, nothing is sent`));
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
