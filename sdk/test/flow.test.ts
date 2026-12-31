/** The whole way of a client against both programs: read, compute, send, read again. The results must be the computed ones. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import {
  type CoinState,
  type Desk,
  type Keypair,
  type PublicKey,
  type Refused,
  type Seen,
  type Trader,
  actions,
  amountFor,
  bytesOf,
  claimable,
  isTrade,
  largestSale,
  largestTrade,
  listCoins,
  listPortfolios,
  newCoin,
  readCoins,
  readConfig,
  readCoinHistory,
  readDesk,
  readHoldings,
  readTrader,
  readTraderHistory,
  send,
  sharedAddresses,
  sizeIn,
  tend,
  walkCoins,
  withdrawableOf,
} from "../src/index.ts";
import { type Bank, act, signer, startBank } from "./bank.ts";

const USD = 1_000_000n;
const SLIPPAGE = 100n;

let bank: Bank;
let [ann, bob]: Keypair[] = [];
const mints: PublicKey[] = [];
const events: Seen[] = [];

before(async () => {
  bank = await startBank();
  [ann, bob] = [await bank.user(20_000), await bank.user(5_000)];
});
after(() => bank.stop());

function ok<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) assert.fail(`refused: ${result.error}`);
  return result as T;
}
const desk = (user: Keypair, n = 0, since?: number) => readDesk(bank.connection, bank.at, mints[n]!, user.publicKey, since);
const trader = (user: Keypair, since?: number) => readTrader(bank.connection, bank.at, user.publicKey, since);
/** The coin after a `tend` in the slot in which `act` sends. */
const tended = (state: CoinState) => ok(tend(state)).state;
const sameCoin = (found: CoinState, wanted: CoinState) => assert.deepEqual({ ...found, slot: 0n }, { ...wanted, slot: 0n });
const sameFolio = (found: Trader, wanted: Desk["trader"]["account"]) => {
  assert.deepEqual(found.account.portfolio, wanted.portfolio);
  for (const [id, market] of found.account.markets) assert.deepEqual(market, wanted.markets.get(id));
};

async function launch(tier: number, firstBuy?: bigint): Promise<void> {
  const { at, connection } = bank;
  const config = await readConfig(connection, at);
  const salt = new Uint8Array(32).fill(mints.length + 1);
  const names = { name: "Thirty two bytes are the longest", symbol: "TENLETTERS", uri: `https://example.com/${"x".repeat(180)}` };
  const order = ok(actions.launch(at, config, { creator: ann!.publicKey, salt, tier, ...names, ...(firstBuy && { firstBuy }) }));
  const { slot } = await act(bank, ann!, order);
  mints.push(order.mint);
  const [state] = await readCoins(connection, at, [order.mint], slot);
  const fresh = newCoin(at, config, tier, {
    mint: order.mint,
    creator: ann!.publicKey,
    slot: BigInt(slot),
    marketId: BigInt(mints.length),
  });
  const { bump, handBump } = state!.coin;
  const wanted = order.quote ? { ...fresh, coin: order.quote.state.coin, cash: order.quote.state.cash } : fresh;
  const known = { createdSlot: BigInt(slot), marketId: BigInt(mints.length), bump, handBump };
  sameCoin(state!, { ...wanted, coin: { ...wanted.coin, ...known } });
}

test("a launch with a first buy, and one without", async () => {
  await launch(1, 500n * USD);
  assert.equal((await desk(ann!)).coins, ok(actions.launch(bank.at, bank.config, {
    ...{ creator: ann!.publicKey, salt: new Uint8Array(32).fill(1), tier: 1, firstBuy: 500n * USD, name: "a", symbol: "b", uri: "c" },
  })).quote!.out);
  await launch(2);
});

test("spot buys, the second one without creating the account", async () => {
  for (const sum of [300n * USD, 40n * USD]) {
    const seen = await desk(bob!);
    const order = ok(actions.buy(bank.at, seen, { amount: amountFor(seen.state.coin, sum), slippageBps: SLIPPAGE }));
    const { slot } = await act(bank, bob!, order);
    const now = await desk(bob!, 0, slot);
    sameCoin(now.state, tended(order.quote.state));
    assert.equal(now.coins, (seen.coins ?? 0n) + order.quote.out);
    assert.equal(now.trader.usdc, seen.trader.usdc! - order.quote.pays);
    assert.ok(order.quote.pays <= sum);
  }
});

async function perp(user: Keypair, n: number, make: (seen: Desk) => ReturnType<typeof actions.trade>): Promise<void> {
  const seen = await desk(user, n);
  const order = ok(make(seen));
  const { slot } = await act(bank, user, order);
  const now = await desk(user, n, slot);
  sameCoin(now.state, order.quote.state);
  sameFolio(now.trader, order.quote.account);
}

test("the first long opens the portfolio and pays in", async () => {
  await perp(bob!, 0, (seen) => {
    assert.equal(seen.trader.exists, false);
    const most = ok(largestTrade(seen.state, seen.trader.account, true, 20n * USD));
    return actions.trade(bank.at, seen, { buys: true, quantity: most.quantity, deposit: 20n * USD, slippageBps: SLIPPAGE });
  });
});

test("a short in a second coin, with the first position settled on the way", async () => {
  const seen = await desk(bob!, 1);
  await act(bank, bob!, ok(actions.buy(bank.at, seen, { amount: 900n * USD, slippageBps: SLIPPAGE })));
  const first = await desk(ann!);
  await act(bank, ann!, ok(actions.buy(bank.at, first, { amount: 20n * USD, slippageBps: SLIPPAGE })));
  await perp(bob!, 1, (now) => {
    assert.equal(now.trader.account.portfolio.positions.length, 1);
    assert.deepEqual([...now.trader.mints.values()], [mints[0]]);
    return actions.trade(bank.at, now, { buys: false, quantity: 300_000n, deposit: 30n * USD, slippageBps: SLIPPAGE });
  });
  assert.equal((await trader(bob!)).mints.size, 2);
});

test("closing a part, then all", async () => {
  const size = sizeIn((await trader(bob!)).account, 1n);
  await perp(bob!, 0, (seen) => actions.close(bank.at, seen, { quantity: size / 4n, slippageBps: SLIPPAGE }));
  assert.equal(sizeIn((await trader(bob!)).account, 1n), size - size / 4n);
  await perp(bob!, 0, (seen) => actions.close(bank.at, seen, { slippageBps: SLIPPAGE }));
  await perp(bob!, 1, (seen) => actions.close(bank.at, seen, { slippageBps: SLIPPAGE }));
  assert.deepEqual(actions.close(bank.at, await desk(bob!), { slippageBps: SLIPPAGE }), { error: 125 });
});

test("a sale that the vault cannot pay brings its money back first", async () => {
  const seen = await desk(ann!);
  const order = ok(actions.sell(bank.at, seen, { amount: seen.coins!, slippageBps: SLIPPAGE }));
  const { slot } = await act(bank, ann!, order);
  const now = await desk(ann!, 0, slot);
  assert.equal(now.coins, 0n);
  assert.equal(now.trader.usdc, seen.trader.usdc! + order.quote.paid);
  sameCoin(now.state, tended(order.quote.state));
  const rest = await desk(bob!);
  const last = ok(actions.sell(bank.at, rest, { amount: rest.coins!, slippageBps: SLIPPAGE }));
  assert.equal(last.instructions.length, 3, "tend, sell, tend");
  await act(bank, bob!, last);
});

test("fees go to the creator and to the treasury", async () => {
  for (const n of [0, 1]) {
    const seen = await desk(ann!, n);
    const order = ok(actions.claimCreator(bank.at, seen.state, seen.trader));
    const { slot } = await act(bank, ann!, order);
    const now = await desk(ann!, n, slot);
    assert.equal(now.trader.usdc, seen.trader.usdc! + order.amount);
    assert.equal(now.state.coin.creatorOwed, seen.state.coin.creatorOwed - order.amount);
    await act(bank, bob!, ok(actions.claimProtocol(bank.at, now.state, bank.config.treasury)));
    assert.deepEqual(claimable((await desk(ann!, n)).state), { creator: 0n, protocol: 0n });
  }
  const { state, trader: stranger } = await desk(bob!);
  assert.deepEqual(actions.claimCreator(bank.at, state, stranger), { error: 1005 });
});

test("money in and out, also with a price that is too old for Core", async () => {
  await act(bank, ann!, ok(actions.deposit(bank.at, await trader(ann!), 50n * USD)));
  const seen = await desk(ann!, 1);
  await act(bank, ann!, ok(actions.trade(bank.at, seen, { buys: true, quantity: 200_000n, slippageBps: SLIPPAGE })));
  await bank.next(1_600_000);
  const old = await trader(ann!);
  const free = ok(withdrawableOf(old.account));
  const order = ok(actions.withdraw(bank.at, old, free));
  assert.equal(order.instructions.length, 3, "tend, refresh, withdraw");
  const { slot } = await act(bank, ann!, order);
  const now = await trader(ann!, slot);
  assert.equal(now.usdc, old.usdc! + free);
  assert.equal(ok(withdrawableOf(now.account)), 0n);
  assert.deepEqual(actions.withdraw(bank.at, now, 1n), { error: now.account.portfolio.capital > 0n ? 107 : 108 });
  // the same for a trade in another coin
  await bank.next(1_600_000);
  await act(bank, bob!, ok(actions.buy(bank.at, await desk(bob!), { amount: 700n * USD, slippageBps: SLIPPAGE })));
  await perp(ann!, 0, (one) => {
    const trade = ok(actions.trade(bank.at, one, { buys: true, quantity: 100_000n, deposit: 5n * USD, slippageBps: SLIPPAGE }));
    assert.equal(trade.instructions.length, 5, "deposit, tend of the other coin, tend, refresh, trade");
    return trade;
  });
});

test("a refusal names its reason, before the wallet is asked", async () => {
  const seen = await desk(bob!);
  const order = ok(actions.buy(bank.at, seen, { amount: 10n * USD, slippageBps: 0n }));
  await act(bank, ann!, ok(actions.buy(bank.at, await desk(ann!), { amount: 100n * USD, slippageBps: SLIPPAGE })));
  const sent = await bank.count();
  const steps: string[] = [];
  const answer = await send(bank.connection, order.instructions, {
    payer: bob!.publicKey,
    sign: signer(bob!),
    onStep: (step) => steps.push(step),
  });
  assert.ok("failure" in answer);
  assert.deepEqual([answer.failure.code, answer.failure.signature], [1021, undefined]);
  assert.match(answer.failure.sentence, /slippage/);
  assert.deepEqual([steps, await bank.count()], [["simulating"], sent]);
});

test("the list of coins, both ways, and all portfolios", async () => {
  const { connection, at } = bank;
  const all = await listCoins(connection, at);
  assert.deepEqual(all.map((c) => c.coin.mint), [mints[1], mints[0]]);
  assert.deepEqual(await walkCoins(connection, at, (await readConfig(connection, at)).newest, 10), all);
  assert.deepEqual(await walkCoins(connection, at, mints[1]!, 1), all.slice(0, 1));
  const wanted = [...all.map((c) => c.coin.maker), at.portfolio(ann!.publicKey), at.portfolio(bob!.publicKey)];
  const found = await listPortfolios(connection, at);
  const text = (keys: PublicKey[]) => keys.map((key) => key.toBase58()).sort();
  assert.deepEqual(text(found.map((p) => p.address)), text(wanted));
  const held = [(await desk(bob!)).coins, (await desk(bob!, 1)).coins];
  assert.deepEqual(await readHoldings(connection, at, bob!.publicKey, mints), held);
});

test("the history has every trade as it was quoted", async () => {
  const { connection, at } = bank;
  let page = await readCoinHistory(connection, at, mints[0]!, { limit: 7 });
  events.push(...page.events);
  const newest = page.newest;
  while (page.older) {
    page = await readCoinHistory(connection, at, mints[0]!, { limit: 7, before: page.older });
    events.unshift(...page.events);
  }
  const { state } = await desk(ann!);
  const trades = events.filter(isTrade);
  assert.equal(BigInt(trades.length), state.coin.seq);
  assert.equal(events[0]!.kind, "launch");
  assert.ok(events.every((one, n) => n === 0 || one.slot >= events[n - 1]!.slot));
  assert.equal(events.at(-1)!.kind, "price");
  const bobs = trades.filter((one) => one.who.equals(bob!.publicKey)).map((one) => one.kind);
  assert.deepEqual(bobs, ["buy", "buy", "long", "close long", "close long", "sell", "buy"]);
  assert.deepEqual((await readCoinHistory(connection, at, mints[0]!, { until: newest! })).events, []);
  // the same perp trades stand in the history of the trader
  const own = (await readTraderHistory(connection, at, ann!.publicKey)).events;
  assert.deepEqual(own.map((one) => [one.kind, one.coins]), [["long", 200_000n * 10_000n], ["long", 100_000n * 10_000n]]);
});

test("transactions with a lookup table work and are smaller", async () => {
  const { at } = bank;
  const tables = [await bank.table(sharedAddresses(at))];
  const seen = await desk(bob!, 1);
  const order = ok(actions.trade(at, seen, { buys: true, quantity: 150_000n, deposit: 10n * USD, slippageBps: SLIPPAGE }));
  const [without, withTable] = [bytesOf(order.instructions, bob!.publicKey), bytesOf(order.instructions, bob!.publicKey, tables)];
  const { slot, signature } = await act(bank, bob!, order, tables);
  assert.ok(withTable < without && without <= 1_232, `${without} and ${withTable} bytes`);
  const now = await desk(bob!, 1, slot);
  sameFolio(now.trader, order.quote.account);
  const [event] = (await readCoinHistory(bank.connection, at, mints[1]!, { limit: 1 })).events.filter(isTrade);
  assert.equal(event!.signature, signature);
  assert.deepEqual([event!.kind, event!.price, event!.who], ["long", order.quote.price, bob!.publicKey]);
});

test("the vault cuts a trade that is too large for it", async () => {
  await perp(bob!, 0, (seen) => {
    const quantity = 10n ** 10n;
    const order = ok(actions.trade(bank.at, seen, { buys: true, quantity, deposit: 1_000n * USD, slippageBps: SLIPPAGE }));
    assert.ok(order.quote.limit !== null && order.quote.quantity < quantity);
    return order;
  });
});

test("while its money carries longs and shorts, the vault pays the last seller only a part at once", async () => {
  const first = await desk(ann!);
  await act(bank, ann!, ok(actions.sell(bank.at, first, { amount: first.coins!, slippageBps: SLIPPAGE })));
  const seen = await desk(bob!);
  assert.deepEqual(actions.sell(bank.at, seen, { amount: seen.coins!, slippageBps: SLIPPAGE }), { error: 1022 });
  const amount = largestSale(seen.state);
  const order = ok(actions.sell(bank.at, seen, { amount, slippageBps: SLIPPAGE }));
  const { slot } = await act(bank, bob!, order);
  const now = await desk(bob!, 0, slot);
  assert.deepEqual([now.coins, now.trader.usdc], [seen.coins! - amount, seen.trader.usdc! + order.quote.paid]);
  // it takes the curve far below the price at which his own long is paid
  const last = (await readCoinHistory(bank.connection, bank.at, mints[0]!, { limit: 1 })).events;
  const extra = last.find((one) => one.kind === "extra");
  assert.ok(extra && extra.amount > 0n && extra.amount === order.quote.extra && extra.who.equals(bob!.publicKey));
  await act(bank, bob!, ok(actions.close(bank.at, await desk(bob!), { slippageBps: SLIPPAGE })));
  const rest = await desk(bob!);
  await act(bank, bob!, ok(actions.sell(bank.at, rest, { amount: rest.coins!, slippageBps: SLIPPAGE })));
});

test("a refusal counts only if the order is still refused in the slot that it was made for", async () => {
  await launch(1, 300n * USD);
  const n = mints.length - 1;
  await perp(bob!, n, (seen) => {
    return actions.trade(bank.at, seen, { buys: true, quantity: 100_000_000n, deposit: 5n * USD, slippageBps: SLIPPAGE });
  });
  await act(bank, ann!, ok(actions.buy(bank.at, await desk(ann!, n), { amount: 300n * USD, slippageBps: SLIPPAGE })));
  // the price for Core has just taken a step: in the next slot it can take half of one, and a slot later a whole one
  const order = ok(actions.close(bank.at, await desk(bob!, n), { slippageBps: SLIPPAGE }));
  const answer = await send(bank.connection, order.instructions, { payer: bob!.publicKey, sign: signer(bob!) });
  assert.ok("sent" in answer, "failure" in answer ? answer.failure.sentence : "");
  assert.equal(sizeIn((await trader(bob!, answer.sent.slot)).account, BigInt(mints.length)), 0n);
});
