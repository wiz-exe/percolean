/** The whole way of a client against both programs: read, compute, send, read again. The results must be the computed ones. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { SystemProgram } from "@solana/web3.js";
import {
  BPS,
  COIN_FILTERS,
  COIN_SIZE,
  type CoinState,
  type Desk,
  Keypair,
  LAMPORTS,
  MOST_BYTES,
  PATIENCE,
  PAUSE,
  POOL,
  PORTFOLIO,
  PORTFOLIO_SIZE,
  type PublicKey,
  type Refused,
  type Seen,
  SOL_MINT,
  TOKEN_ACCOUNT_SIZE,
  TOKEN_PROGRAM,
  type Trader,
  actions,
  amountFor,
  bytesOf,
  call,
  claimOf,
  claimable,
  isTrade,
  keep,
  largestSale,
  largestTrade,
  listCoins,
  listPortfolios,
  migrate,
  newCoin,
  pack,
  pad,
  price,
  priceOf,
  quoteTrade,
  raydium,
  readCoins,
  readConfig,
  readCoinHistory,
  readDesk,
  readHoldings,
  readTrader,
  readTraderHistory,
  send,
  sharedAddresses,
  simulate,
  sizeIn,
  sold,
  tend,
  unwrap,
  value,
  walkCoins,
  withdrawableOf,
  wrap,
} from "../src/index.ts";
import { type Bank, act, signer, startBank } from "./bank.ts";

const SOL = LAMPORTS;
const MILLI = SOL / 1_000n;
const SLIPPAGE = 100n;
/** What the network takes for the one signature of a transaction. */
const FEE = 5_000n;
/** What a new account takes from the wallet that makes it. */
const rent = (size: number) => (BigInt(size) + 128n) * 2_575n;
const ACCOUNT = rent(TOKEN_ACCOUNT_SIZE);

const NO_RAYDIUM = "there is no build/raydium, scripts/raydium.ts makes it";

let bank: Bank;
let [ann, bob, cat]: Keypair[] = [];
const mints: PublicKey[] = [];
const events: Seen[] = [];

before(async () => {
  bank = await startBank();
  [ann, bob, cat] = [await bank.user(200), await bank.user(50), await bank.user(400)];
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

async function launch(tier: number, firstBuy?: bigint): Promise<actions.Launch> {
  const { at, connection } = bank;
  const config = await readConfig(connection, at);
  const salt = actions.freshSalt(at, ann!.publicKey);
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
  return order;
}

test("a launch with a first buy, and one without", async () => {
  const { quote } = await launch(0, 5n * SOL);
  assert.equal((await desk(ann!)).coins, quote!.out);
  await launch(2);
});

test("spot buys, the second one without creating the account", async () => {
  for (const sum of [3n * SOL, 400n * MILLI]) {
    const seen = await desk(bob!);
    const order = ok(actions.buy(bank.at, seen, { amount: amountFor(seen.state.coin, sum), slippageBps: SLIPPAGE }));
    const { slot } = await act(bank, bob!, order);
    const now = await desk(bob!, 0, slot);
    sameCoin(now.state, tended(order.quote.state));
    assert.equal(now.coins, (seen.coins ?? 0n) + order.quote.out);
    assert.equal(now.trader.lamports, seen.trader.lamports - order.quote.pays - FEE - (seen.coins === null ? ACCOUNT : 0n));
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
    const most = ok(largestTrade(seen.state, seen.trader.account, true, 200n * MILLI));
    return actions.trade(bank.at, seen, { buys: true, quantity: most.quantity, deposit: 200n * MILLI, slippageBps: SLIPPAGE });
  });
});

test("a short in a second coin, with the first position settled on the way", async () => {
  const seen = await desk(bob!, 1);
  await act(bank, bob!, ok(actions.buy(bank.at, seen, { amount: 9n * SOL, slippageBps: SLIPPAGE })));
  const first = await desk(ann!);
  await act(bank, ann!, ok(actions.buy(bank.at, first, { amount: 200n * MILLI, slippageBps: SLIPPAGE })));
  await perp(bob!, 1, (now) => {
    assert.equal(now.trader.account.portfolio.positions.length, 1);
    assert.deepEqual([...now.trader.mints.values()], [mints[0]]);
    return actions.trade(bank.at, now, { buys: false, quantity: 300_000n, deposit: 300n * MILLI, slippageBps: SLIPPAGE });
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

/** The creator and the protocol take what they can get of a coin. */
async function claimAll(n: number): Promise<void> {
  const first = await desk(ann!, n);
  await act(bank, ann!, ok(actions.claimCreator(bank.at, first.state, first.trader, first.raydium)));
  const then = await desk(ann!, n);
  await act(bank, bob!, ok(actions.claimProtocol(bank.at, then.state, bank.config, then.raydium, bob!.publicKey)));
}

test("a sale that the vault cannot pay brings its money back first", async () => {
  const seen = await desk(ann!);
  const order = ok(actions.sell(bank.at, seen, { amount: seen.coins!, slippageBps: SLIPPAGE }));
  const { slot } = await act(bank, ann!, order);
  const now = await desk(ann!, 0, slot);
  assert.equal(now.coins, 0n);
  assert.equal(now.trader.lamports, seen.trader.lamports + order.quote.paid - FEE);
  sameCoin(now.state, tended(order.quote.state));
  const most = await desk(bob!);
  await act(bank, bob!, ok(actions.sell(bank.at, most, { amount: (most.coins! * 3n) / 4n, slippageBps: SLIPPAGE })));
  // the fees that it owes would pay for the last sale
  await claimAll(0);
  const rest = await desk(bob!);
  const last = ok(actions.sell(bank.at, rest, { amount: rest.coins!, slippageBps: SLIPPAGE }));
  assert.equal(last.instructions.length, 3, "tend, sell, tend");
  await act(bank, bob!, last);
});

test("fees go to the creator and to the treasury", async () => {
  for (const n of [0, 1]) {
    const seen = await desk(ann!, n);
    const order = ok(actions.claimCreator(bank.at, seen.state, seen.trader, seen.raydium));
    const { slot } = await act(bank, ann!, order);
    const now = await desk(ann!, n, slot);
    assert.equal(now.trader.lamports, seen.trader.lamports + order.amount - FEE);
    assert.equal(now.state.coin.creatorOwed, seen.state.coin.creatorOwed - order.amount);
    await act(bank, bob!, ok(actions.claimProtocol(bank.at, now.state, bank.config, now.raydium, bob!.publicKey)));
    assert.deepEqual(claimable((await desk(ann!, n)).state), { creator: 0n, protocol: 0n });
  }
  const { state, trader: stranger } = await desk(bob!);
  assert.deepEqual(actions.claimCreator(bank.at, state, stranger, null), { error: 1005 });
});

test("money in and out, also with a price that is too old for Core", async () => {
  await act(bank, ann!, ok(actions.deposit(bank.at, await trader(ann!), 500n * MILLI)));
  const seen = await desk(ann!, 1);
  await act(bank, ann!, ok(actions.trade(bank.at, seen, { buys: true, quantity: 200_000n, slippageBps: SLIPPAGE })));
  await bank.next(1_600_000);
  const old = await trader(ann!);
  const free = ok(withdrawableOf(old.account));
  const order = ok(actions.withdraw(bank.at, old, free));
  assert.equal(order.instructions.length, 5, "tend, an account for the SOL, refresh, withdraw, close the account");
  const { slot } = await act(bank, ann!, order);
  const now = await trader(ann!, slot);
  assert.equal(now.lamports, old.lamports + free - FEE);
  assert.equal(ok(withdrawableOf(now.account)), 0n);
  assert.deepEqual(actions.withdraw(bank.at, now, 1n), { error: now.account.portfolio.capital > 0n ? 107 : 108 });
  // the same for a trade in another coin
  await bank.next(1_600_000);
  await act(bank, bob!, ok(actions.buy(bank.at, await desk(bob!), { amount: 7n * SOL, slippageBps: SLIPPAGE })));
  await perp(ann!, 0, (one) => {
    const trade = ok(actions.trade(bank.at, one, { buys: true, quantity: 100_000n, deposit: 50n * MILLI, slippageBps: SLIPPAGE }));
    assert.equal(trade.instructions.length, 9, "five for the deposit, tend of the other coin, tend, refresh, trade");
    return trade;
  });
});

test("a refusal names its reason, before the wallet is asked", async () => {
  const seen = await desk(bob!);
  const order = ok(actions.buy(bank.at, seen, { amount: 100n * MILLI, slippageBps: 0n }));
  await act(bank, ann!, ok(actions.buy(bank.at, await desk(ann!), { amount: SOL, slippageBps: SLIPPAGE })));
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
  // anybody can make an account of this size for the pad
  const [payer, empty] = [ann!.publicKey, Keypair.generate()];
  const places = { fromPubkey: payer, newAccountPubkey: empty.publicKey, programId: at.pad };
  const create = SystemProgram.createAccount({ ...places, lamports: 10_000_000, space: COIN_SIZE });
  assert.ok("sent" in (await send(connection, [create], { payer, sign: signer(ann!, empty) })));
  for (const [filters, count] of [[COIN_FILTERS.slice(0, 1), 3], [COIN_FILTERS, 2]] as const) {
    assert.equal((await connection.getProgramAccounts(at.pad, { filters })).length, count);
  }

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
  assert.deepEqual(bobs, ["buy", "buy", "long", "close long", "close long", "sell", "sell", "buy"]);
  assert.deepEqual((await readCoinHistory(connection, at, mints[0]!, { until: newest! })).events, []);
  // the same perp trades stand in the history of the trader
  const own = (await readTraderHistory(connection, at, ann!.publicKey)).events;
  assert.deepEqual(own.map((one) => [one.kind, one.coins]), [["long", 200_000n * 10_000n], ["long", 100_000n * 10_000n]]);
});

test("transactions with a lookup table work and are smaller", async () => {
  const { at } = bank;
  const tables = [await bank.table(sharedAddresses(at, bank.config))];
  const seen = await desk(bob!, 1);
  const order = ok(actions.trade(at, seen, { buys: true, quantity: 150_000n, deposit: 100n * MILLI, slippageBps: SLIPPAGE }));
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
    const order = ok(actions.trade(bank.at, seen, { buys: true, quantity, deposit: 10n * SOL, slippageBps: SLIPPAGE }));
    assert.ok(order.quote.limit !== null && order.quote.quantity < quantity);
    return order;
  });
});

test("while its money carries longs and shorts, the vault pays the last seller only a part at once", async () => {
  // her small long becomes a small short: with both sides open the vault needs the initial margin
  await perp(ann!, 0, (one) => actions.trade(bank.at, one, { buys: false, quantity: 400_000n, slippageBps: SLIPPAGE }));
  for (const [user, part] of [[ann!, 1n], [bob!, 2n]] as const) {
    const first = await desk(user);
    await act(bank, user, ok(actions.sell(bank.at, first, { amount: first.coins! / part, slippageBps: SLIPPAGE })));
  }
  await claimAll(0);
  const seen = await desk(bob!);
  assert.deepEqual(actions.sell(bank.at, seen, { amount: seen.coins!, slippageBps: SLIPPAGE }), { error: 1022 });
  const amount = largestSale(seen.state);
  const order = ok(actions.sell(bank.at, seen, { amount, slippageBps: SLIPPAGE }));
  const { slot } = await act(bank, bob!, order);
  const now = await desk(bob!, 0, slot);
  assert.deepEqual([now.coins, now.trader.lamports], [seen.coins! - amount, seen.trader.lamports + order.quote.paid - FEE]);
  // it takes the exit price far below the price at which his own long is paid
  const last = (await readCoinHistory(bank.connection, bank.at, mints[0]!, { limit: 1 })).events;
  const extra = last.find((one) => one.kind === "extra");
  assert.ok(extra && extra.amount > 0n && extra.amount === order.quote.extra && extra.who.equals(bob!.publicKey));
  // Core's price is far above the curve. He can close at any price only against a vault that has at least as much on the other side.
  assert.deepEqual(actions.close(bank.at, await desk(bob!), { slippageBps: SLIPPAGE }), { error: 130 });
  for (const user of [ann!, bob!]) await act(bank, user, ok(actions.close(bank.at, await desk(user), { slippageBps: SLIPPAGE })));
  const rest = await desk(bob!);
  await act(bank, bob!, ok(actions.sell(bank.at, rest, { amount: rest.coins!, slippageBps: SLIPPAGE })));
});

test("a refusal counts only if the order is still refused in the slot that it was made for", async () => {
  await launch(1, 3n * SOL);
  const n = mints.length - 1;
  await perp(bob!, n, (seen) => {
    return actions.trade(bank.at, seen, { buys: true, quantity: 100_000_000n, deposit: 50n * MILLI, slippageBps: SLIPPAGE });
  });
  await act(bank, ann!, ok(actions.buy(bank.at, await desk(ann!, n), { amount: 1_190n * MILLI, slippageBps: SLIPPAGE })));
  // Core's price has just moved, and it is still too far below the exit price for a new short. In the next slot it can take a quarter of a
  // step, which is not enough, and a slot later half of one.
  const seen = await desk(ann!, n);
  const short = { buys: false, quantity: 1_000_000n, deposit: 50n * MILLI };
  const quoteAfter = (slots: bigint) => {
    return quoteTrade({ ...seen.state, slot: seen.state.market!.lastOracleSlot + slots }, seen.trader.account, short);
  };
  assert.deepEqual(quoteAfter(1n), { error: 1036 });
  ok(quoteAfter(2n));
  const order = ok(actions.trade(bank.at, seen, { ...short, slippageBps: SLIPPAGE }));
  assert.equal((await simulate(bank.connection, order.instructions, { payer: ann!.publicKey })).failure?.code, 1036);
  const answer = await send(bank.connection, order.instructions, { payer: ann!.publicKey, sign: signer(ann!) });
  assert.ok("sent" in answer, "failure" in answer ? answer.failure.sentence : "");
  sameFolio(await trader(ann!, answer.sent.slot), order.quote.account);
});

test("nothing is paid into a token account that somebody else has taken over", async () => {
  const { at, connection } = bank;
  const [eve, thief] = [await bank.user(2), Keypair.generate().publicKey];
  const n = mints.length - 1;
  const mint = mints[n]!;
  await act(bank, eve, ok(actions.buy(at, await desk(eve, n), { amount: 200n * MILLI, slippageBps: SLIPPAGE })));
  await act(bank, eve, ok(actions.deposit(at, await trader(eve), 300n * MILLI)));
  await act(bank, eve, { instructions: wrap(at, { user: eve.publicKey, wrapped: null, amount: 10n * MILLI }) });
  const before = await desk(eve, n);
  assert.deepEqual([before.trader.wrapped, before.foreign, before.trader.foreign], [10n * MILLI, [], []]);
  /** What a wallet is made to sign: Token's SetAuthority, for the owner of the account. */
  const lose = async (what: PublicKey) => {
    const keys = [[at.tokens(eve.publicKey, what), false], [eve.publicKey, true]] as const;
    const accounts = keys.map(([pubkey, isSigner]) => ({ pubkey, isSigner, isWritable: !isSigner }));
    await act(bank, eve, { instructions: [call(TOKEN_PROGRAM, accounts, pack(6, 2, 1, thief.toBytes()))] });
  };

  await lose(mint);
  const poorer = await desk(eve, n);
  assert.deepEqual([poorer.coins, poorer.foreign, poorer.trader.foreign], [0n, [mint], []]);
  assert.deepEqual(await readHoldings(connection, at, eve.publicKey, [mint]), [0n]);
  const order = { amount: 10n * MILLI, slippageBps: SLIPPAGE };
  assert.deepEqual(actions.buy(at, poorer, order), { error: "ForeignAccount" });

  await lose(SOL_MINT);
  const poor = await desk(eve, n);
  assert.deepEqual([poor.trader.wrapped, poor.foreign, poor.trader.foreign], [0n, [mint, SOL_MINT], [SOL_MINT]]);
  assert.deepEqual(actions.withdraw(at, poor.trader, 10n * MILLI), { error: "ForeignAccount" });
  assert.deepEqual(actions.deposit(at, poor.trader, 10n * MILLI), { error: "ForeignAccount" });
  // a sale pays into the wallet itself
  ok(actions.sell(at, { ...poor, coins: before.coins }, { amount: before.coins!, slippageBps: SLIPPAGE }));
});

test("a token account for SOL that a wallet has already keeps what was in it", async () => {
  const { at } = bank;
  for (const amount of [0n, 70n * MILLI]) {
    const eve = await bank.user(1);
    await act(bank, eve, { instructions: wrap(at, { user: eve.publicKey, wrapped: null, amount }) });
    const first = await trader(eve);
    await act(bank, eve, ok(actions.deposit(at, first, 300n * MILLI)));
    const then = await trader(eve);
    assert.deepEqual([then.wrapped, then.lamports], [amount, first.lamports - 300n * MILLI - rent(PORTFOLIO_SIZE) - FEE]);
    await act(bank, eve, ok(actions.withdraw(at, then, 200n * MILLI)));
    const now = await trader(eve);
    assert.deepEqual([now.wrapped, now.lamports], [amount, then.lamports + 200n * MILLI - FEE]);
  }
});

test("a wallet with too little SOL hears what is missing, and what it has at most goes through", async () => {
  const { at } = bank;
  const eve = await bank.user(1);
  const seen = await desk(eve);
  const buy = (budget: bigint) => actions.buy(at, seen, { amount: amountFor(seen.state.coin, budget), slippageBps: SLIPPAGE });
  const sums = [SOL + MILLI, SOL, SOL - ACCOUNT];
  const names = ["InsufficientFunds", "InsufficientFundsForRent", "InsufficientFundsForFee"];
  assert.deepEqual(sums.map(buy), names.map((error) => ({ error })));
  const both = ACCOUNT + rent(PORTFOLIO_SIZE);
  const deposits = [SOL + 1n, SOL + 1n - both, SOL + 1n - both - MILLI];
  assert.deepEqual(deposits.map((sum) => actions.deposit(at, seen.trader, sum)), names.map((error) => ({ error })));

  await act(bank, eve, ok(actions.deposit(at, seen.trader, actions.mostToDeposit(seen.trader) - 500n * MILLI)));
  const then = await desk(eve);
  assert.equal(then.trader.lamports, 501n * MILLI + ACCOUNT - FEE);
  await act(bank, eve, ok(actions.buy(at, then, { amount: amountFor(then.state.coin, actions.mostToBuy(then)), slippageBps: SLIPPAGE })));
  assert.ok((await trader(eve)).lamports - (MILLI - FEE) < 10n);
});

/** A new coin with a long that is open when somebody buys all that is left of the sale. */
async function sellOut(): Promise<number> {
  await launch(1, 10n * SOL);
  const n = mints.length - 1;
  await perp(cat!, n, (seen) => {
    return actions.trade(bank.at, seen, { buys: true, quantity: 50_000_000n, deposit: 50n * MILLI, slippageBps: SLIPPAGE });
  });
  const seen = await desk(cat!, n);
  assert.deepEqual(actions.migrate(bank.at, bank.config, seen.state, cat!.publicKey), { error: 1014 });
  const order = ok(actions.buy(bank.at, seen, { amount: 100n * SOL, slippageBps: SLIPPAGE }));
  const { slot } = await act(bank, cat!, order);
  const now = await desk(cat!, n, slot);
  const { coin } = now.state;
  sameCoin(now.state, tended(order.quote.state));
  assert.deepEqual([order.quote.last, coin.status, sold(coin), now.coins], [true, POOL, 10_000n, order.quote.out]);
  // at the last price of the sale, three parts for Raydium and one for the coin's own pool
  assert.ok(coin.aside > 60n * SOL && coin.x > 20n * SOL && coin.aside + coin.x < 81n * SOL);
  const end = price(bank.config.x0 + 80n * SOL, bank.config.y0 - bank.config.sale);
  for (const one of [priceOf(coin), price(coin.aside, coin.out)]) assert.ok(one >= end - 1n && one <= end + 1n, `${one} and ${end}`);
  return n;
}

test("after the sale the coin moves to Raydium, and its fees come back from there", async (t) => {
  const { at, config, connection } = bank;
  const n = await sellOut();
  const mint = mints[n]!;
  const sold = await desk(bob!, n);
  const order = ok(actions.migrate(at, config, sold.state, bob!.publicKey));
  const tables = [await bank.table(sharedAddresses(at, config))];
  const [without, withTable] = [bytesOf(order.instructions, bob!.publicKey), bytesOf(order.instructions, bob!.publicKey, tables)];
  assert.ok(withTable < without && without <= MOST_BYTES, `${without} and ${withTable} bytes`);
  if (!bank.hasRaydium) return t.skip(NO_RAYDIUM);

  const moved = await desk(bob!, n, (await act(bank, bob!, order, tables)).slot);
  sameCoin(moved.state, ok(migrate(at, sold.state)));
  assert.ok(moved.trader.lamports > sold.trader.lamports, "the vault pays for it");
  assert.deepEqual(actions.migrate(at, config, moved.state, bob!.publicKey), { error: 1014 });
  const pool = moved.raydium!;
  assert.deepEqual([pool.coins, pool.creatorFees, pool.collected, pool.isOpen], [sold.state.coin.out, 0n, 0n, true]);
  const cost = sold.state.coin.aside - pool.sol;
  assert.ok(cost > 150n * MILLI && cost < 200n * MILLI, `${cost}`);

  const trade = async (buys: boolean, amount: bigint) => {
    const { raydium: seen, trader: who } = await desk(cat!, n);
    const own = { user: cat!.publicKey, wrapped: who.wrapped };
    const swap = raydium.swap(at, { ...own, pool: seen!, buys, amount, least: 0n });
    const [before, after] = [wrap(at, { ...own, amount: buys ? amount : 0n }), unwrap(at, { ...own, amount: null })];
    await act(bank, cat!, { instructions: [...before, swap, ...after] });
  };
  await trade(true, 5n * SOL);
  await trade(false, 10n ** 12n);
  const seen = await desk(ann!, n);
  assert.ok(seen.raydium!.creatorFees > 40n * MILLI);
  const claim = ok(actions.claimCreator(at, seen.state, seen.trader, seen.raydium));
  assert.equal(claim.instructions.length, 3, "Raydium pays, the vault takes it, the creator gets his part");
  const poor = ok(actions.claimCreator(at, seen.state, { ...seen.trader, lamports: ACCOUNT }, seen.raydium));
  assert.ok(poor.instructions.length === 1 && poor.amount < claim.amount, "without the rent of the mover's account he gets what is there");
  const stepsFor = (creatorFees: bigint) => {
    return ok(actions.claimCreator(at, seen.state, seen.trader, { ...seen.raydium!, creatorFees })).instructions.length;
  };
  assert.deepEqual([stepsFor(2n * ACCOUNT), stepsFor(2n * ACCOUNT + 2n)], [1, 3], "his half has to be more than that account can cost him");
  const now = await desk(ann!, n, (await act(bank, ann!, claim)).slot);
  assert.equal(now.trader.lamports, seen.trader.lamports + claim.amount - FEE - ACCOUNT, "the mover had no account for SOL any more");
  assert.deepEqual([now.raydium!.creatorFees, now.raydium!.collected, now.state.coin.creatorOwed], [0n, 0n, 0n]);

  // somebody else has brought it out of the pool, but not into the vault
  await trade(true, SOL);
  await act(bank, bob!, { instructions: [raydium.collectFees(at, { payer: bob!.publicKey, mint, ammConfig: pool.ammConfig })] });
  const then = await desk(bob!, n);
  assert.ok(then.raydium!.creatorFees === 0n && then.raydium!.collected > 9n * MILLI);
  const rest = ok(actions.claimProtocol(at, then.state, config, then.raydium, bob!.publicKey));
  assert.equal(rest.instructions.length, 2);
  const treasury = async () => BigInt((await connection.getAccountInfo(config.treasury))!.lamports);
  const before = await treasury();
  await act(bank, bob!, rest);
  assert.equal(await treasury(), before + rest.amount);
  const { events: lines } = await readCoinHistory(connection, at, mint);
  const kinds = ["move", "collect", "claim", "collect", "claim"];
  assert.deepEqual(lines.map((one) => one.kind).filter((kind) => kinds.includes(kind)), kinds);
});

test("the buy that ends the sale can take the coin to Raydium at once", async (t) => {
  const { at, config } = bank;
  await launch(2, 10n * SOL);
  const n = mints.length - 1;
  const seen = await desk(cat!, n);
  const order = { amount: 100n * SOL, slippageBps: SLIPPAGE, move: config };
  const both = ok(actions.buy(at, seen, order));
  assert.ok(both.moves && bytesOf(both.instructions, cat!.publicKey) <= MOST_BYTES);
  const early = ok(actions.buy(at, seen, { ...order, amount: SOL }));
  // enough for the coins, but not for the two accounts that the way to Raydium needs for a moment
  const poor = { ...seen, trader: { ...seen.trader, lamports: both.quote.pays + ACCOUNT + MILLI } };
  const alone = ok(actions.buy(at, poor, order));
  assert.deepEqual([early.moves, alone.moves, alone.instructions.length], [false, false, 3]);
  if (!bank.hasRaydium) return t.skip(NO_RAYDIUM);

  const now = await desk(cat!, n, (await act(bank, cat!, both)).slot);
  sameCoin(now.state, ok(migrate(at, both.quote.state)));
  assert.equal(now.raydium!.coins, both.quote.state.coin.out);
  const costs = seen.trader.lamports - now.trader.lamports - both.quote.pays;
  assert.ok(costs < ACCOUNT + FEE - 8n * MILLI, `${costs}: he gets more back than the two accounts cost`);
});

test("gifts to the accounts that the move makes can be too much for one transaction, and then it follows the last buy", async (t) => {
  if (!bank.hasRaydium) return t.skip(NO_RAYDIUM);
  const { at, config, connection } = bank;
  await launch(1, 10n * SOL);
  const n = mints.length - 1;
  const seen = await desk(cat!, n);
  const order = { amount: 100n * SOL, slippageBps: SLIPPAGE };
  const both = ok(actions.buy(at, seen, { ...order, move: config }));
  const refusal = async () => (await simulate(connection, both.instructions, { payer: cat!.publicKey })).failure?.code;
  assert.deepEqual([both.moves, await refusal()], [true, undefined]);

  const places = [...new Map(both.instructions.flatMap(({ keys }) => keys.map(({ pubkey }) => [`${pubkey}`, pubkey]))).values()];
  const found = await connection.getMultipleAccountsInfo(places);
  const from = { fromPubkey: bob!.publicKey, lamports: rent(0) };
  const gifts = places.filter((_, k) => !found[k]).map((toPubkey) => SystemProgram.transfer({ ...from, toPubkey }));
  await act(bank, bob!, { instructions: gifts });
  assert.equal(await refusal(), "MaxInstructionTraceLengthExceeded", `${gifts.length} gifts`);

  const last = await desk(cat!, n, (await act(bank, cat!, ok(actions.buy(at, seen, order)))).slot);
  const { slot } = await act(bank, cat!, ok(actions.migrate(at, config, last.state, cat!.publicKey)));
  assert.equal((await desk(cat!, n, slot)).raydium!.coins, last.state.coin.out);
});

test("whoever is too late for the last coins does not pay for more than he was shown", async () => {
  const { at } = bank;
  await launch(0, 75n * SOL);
  const n = mints.length - 1;
  const order = { amount: 100n * SOL, slippageBps: SLIPPAGE };
  const late = ok(actions.buy(at, await desk(ann!, n), order));
  await act(bank, cat!, ok(actions.buy(at, await desk(cat!, n), order)));
  const { failure } = await simulate(bank.connection, late.instructions, { payer: ann!.publicKey });
  assert.equal(failure?.code, 1021, "for the price of the last coins the pool gives fewer");
});

test("the vault pays more than Core's price only out of what it has above its margins", async () => {
  const { at } = bank;
  const { mint } = await launch(1, 10n * SOL);
  const n = mints.length - 1;
  await act(bank, cat!, ok(actions.buy(at, await desk(cat!, n), { amount: 100n * SOL, slippageBps: SLIPPAGE })));
  // behind many longs the coins of a short bring more on the curve than Core's price
  await perp(cat!, n, (seen) => {
    const { quantity } = ok(largestTrade(seen.state, seen.trader.account, true, 2n * SOL));
    return actions.trade(at, seen, { buys: true, quantity, deposit: 2n * SOL, slippageBps: SLIPPAGE });
  });
  // the price follows, and then the vault's loss is booked
  for (let n = 0; n < 12; n++) await act(bank, bob!, { instructions: [pad.tend(at, { mint })] });
  const order = { buys: false, quantity: 10_000_000n, deposit: 100n * MILLI, slippageBps: SLIPPAGE };
  const { state, trader } = await desk(bob!, n);
  const { coin, cash, maker } = state;
  const mark = tended(state).coin.mark;
  const atMark = (mark * (BPS - coin.spreadBps)) / BPS;
  assert.ok(ok(quoteTrade(state, trader.account, order)).price > atMark);

  // the vault has the margins for both sides and a little more, and no other money
  const capital = (value(coin.longs, mark) * (coin.im + 20n)) / BPS + 10n - maker!.totalLockedMm;
  const least = coin.creatorOwed + coin.protocolOwed + coin.aside + (claimOf(coin) * 3n) / 4n;
  assert.ok(capital < maker!.capital && least < cash, `${capital} of ${maker!.capital}, ${least} of ${cash}`);
  await bank.write(at.of(mint).maker, PORTFOLIO.capital[1], [...pack(capital)]);
  await bank.write(at.of(mint).solVault, 64, [...pack(least)]);
  await perp(bob!, n, (seen) => {
    const sent = ok(actions.trade(at, seen, order));
    assert.equal(sent.quote.price, atMark);
    return sent;
  });
});

test("if nobody has moved the coin for a week, what waits goes into its own pool part by part", async () => {
  const { at, config } = bank;
  const n = await sellOut();
  assert.deepEqual(actions.keep(at, (await desk(ann!, n)).state), { error: 1015 });
  await bank.next(Number(PATIENCE));
  for (let part = 0; part < 3; part++) {
    const old = await desk(ann!, n);
    const now = await desk(ann!, n, (await act(bank, ann!, ok(actions.keep(at, old.state)))).slot);
    sameCoin(now.state, ok(keep(old.state)));
    const [before, after] = [old.state.coin, now.state.coin];
    assert.deepEqual([after.x + after.aside, after.y + after.out], [before.x + before.aside, before.y + before.out]);
    assert.ok(after.x > before.x && (after.x - before.x) * 512n <= before.x);
    assert.deepEqual(actions.keep(at, now.state), { error: 1015 });
    await bank.next(Number(PAUSE));
  }
  if (!bank.hasRaydium) return;

  // Raydium can still have the rest
  const seen = await desk(ann!, n);
  const { slot } = await act(bank, ann!, ok(actions.migrate(at, config, seen.state, ann!.publicKey)));
  const now = await desk(ann!, n, slot);
  sameCoin(now.state, ok(migrate(at, seen.state)));
  assert.equal(now.raydium!.coins, seen.state.coin.out);
  assert.deepEqual(actions.keep(at, now.state), { error: 1014 });
});

test("if many coins of a user had no price for days, the new prices go in front, in transactions of their own", async () => {
  const { at } = bank;
  const first = mints.length;
  for (let n = 0; n < 8; n++) await launch(1, 5n * SOL);
  const dan = await bank.user(10);
  for (let n = first; n < mints.length; n++) {
    await perp(dan, n, (seen) => {
      return actions.trade(at, seen, { buys: n % 2 === 0, quantity: 1_000_000n, deposit: 50n * MILLI, slippageBps: SLIPPAGE });
    });
  }
  const run = async ({ first: news = [], instructions }: actions.Action) => {
    assert.equal(news.flat().length, 7);
    for (const part of [...news, instructions]) assert.ok(bytesOf(part, dan.publicKey) <= MOST_BYTES);
    const { slot } = await act(bank, dan, { first: news, instructions });
    return { slot, fees: FEE * BigInt(news.length + 1) };
  };

  await bank.next(1_600_000);
  const closed = await run(ok(actions.close(at, await desk(dan, first), { slippageBps: SLIPPAGE })));
  assert.equal((await trader(dan, closed.slot)).account.portfolio.positions.length, 7);

  await bank.next(1_600_000);
  const old = await trader(dan);
  // the last trade in each coin has moved its price a little
  const amount = ok(withdrawableOf(old.account)) - 1_000n;
  const { slot, fees } = await run(ok(actions.withdraw(at, old, amount)));
  assert.equal((await trader(dan, slot)).lamports, old.lamports + amount - fees);
});
