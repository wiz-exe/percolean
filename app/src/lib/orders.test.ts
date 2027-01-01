import assert from "node:assert/strict";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";
import {
  type Account,
  ACTIVE,
  amountFor,
  type CoinState,
  decodeConfig,
  type Desk,
  emptyPortfolio,
  equityOf,
  exitPrice,
  explain,
  gainOf,
  largestSale,
  leverageOf,
  liquidationPrice,
  marginsOf,
  newCoin,
  NOBODY,
  POOL,
  price,
  priceOf,
  type PublicKey,
  quoteBuy,
  quoteSale,
  quoteSell,
  quoteTrade,
  type raydium,
  room,
  sizeIn,
  SOL_MINT,
  SU,
  tend,
  value,
  venues,
  WIND_DOWN,
} from "percolean-sdk";
import { at, type Bank, bank, numbers, records, stories } from "../../../sdk/test/vectors.ts";
import { EARLY } from "../components/types.ts";
import { compactCoins, exact, percent, sol, valueOf } from "./format.ts";
import {
  answer,
  type Answer,
  apartOf,
  far,
  freeOf,
  mostFor,
  partOf,
  positionRow,
  sidesOf,
  spendable,
  type Table,
  tableOf,
} from "./orders.ts";

/// The states are recorded from the real programs, so an answer is right if the SDK, which computes as they do, accepts its plan.

/// 0.001 SOL in lamports, and one coin in base units.
const MILLI = 1_000_000n;
const SOL = 1_000n * MILLI;
const COIN = 1_000_000n;
const NOTHING: Account = { portfolio: emptyPortfolio(NOBODY, NOBODY), markets: new Map() };
/// The coin has not moved.
const NOWHERE = { buy: null, sell: null };

/// Each coin of some states with every `nth` user, and with somebody new.
const tablesOf = (banks: Bank[], nth: number): Table[] =>
  banks.flatMap(({ coins, folios }, n) => {
    const markets = new Map(coins.flatMap(({ market }) => (market ? [[market.marketId, market] as const] : [])));
    const users = folios.filter((_, i) => i % nth === n % nth).flatMap((portfolio) => (portfolio ? [{ portfolio, markets }] : []));
    return coins.flatMap((coin): Table[] => {
      const state: CoinState = { ...coin, slot: coin.slot + 2n };
      const wallet = { symbol: "COIN", raydium: NOWHERE, lamports: 10n ** 15n, coins: 10_000_000n * COIN };
      return [NOTHING, ...users].map((account) => ({ ...wallet, state, account }));
    });
  });
const banksOf = (title: RegExp, nth: number): Bank[] =>
  stories.filter((s) => title.test(s.title)).flatMap((s) => s.states.filter((_, n) => n % nth === 0).map(bank));

/// Every seventh state of the random histories.
const desks = tablesOf(banksOf(/coin/, 7), 3);
assert.ok(desks.length > 200, `${desks.length}`);
/// Every state in which one side has very many of a coin.
const crowded = tablesOf(banksOf(/very many/, 1), 1);

/// Every coin in every fifth state of all stories.
const everyFifth = banksOf(/./, 5).flatMap((b) => b.coins);

const sides = ["long", "short"] as const;
const isOpen = ({ state }: Table) => state.market?.status === 0 && state.maker !== null;
/// The same coin with a curve to which Core's price still has to go this many steps, down if they are below 0.
const behind = (desk: Table, steps: bigint): Table => {
  const { coin } = desk.state;
  const calm = (coin.mark * (coin.y + (coin.netLong - coin.netShort) * SU)) / 10n ** 10n;
  return { ...desk, state: { ...desk.state, coin: { ...coin, x: (calm * (10_000n + steps * coin.step)) / 10_000n } } };
};
/// The same coin for somebody with nothing but this.
const alone = (state: CoinState, { lamports = 0n, coins = 0n }): Table => {
  return { symbol: "COIN", state, raydium: NOWHERE, account: NOTHING, lamports, coins };
};
const line = (a: Answer, name: string) => a.lines.find((l) => l.name === name);
const abs = (n: bigint) => (n < 0n ? -n : n);
const NAME = { mint: "", name: "Coin", symbol: "COIN" };

/// What the panel says about a price that is so much worse than the one on the page.
const worseBy = (by: bigint, shown: bigint) => percent(Number(((by > 0n ? by : 0n) * 10_000n) / shown) / 10_000, false);

/// The plan of a long or a short, checked against the programs' own arithmetic.
function checked(desk: Table, a: Answer): { quantity: bigint; deposit: bigint; size: bigint } {
  assert.ok(a.plan?.kind === "trade");
  const { buys, quantity, deposit } = a.plan;
  const q = quoteTrade(desk.state, desk.account, { buys, quantity, deposit });
  assert.ok(!("error" in q));
  assert.equal(q.quantity, quantity);
  return { quantity, deposit, size: value(quantity, q.state.market!.markPrice) };
}

test("a long or a short is answered with a plan that works, or with the reason", () => {
  const seen = { plans: 0, cut: 0, refused: 0 };
  for (const desk of desks.filter(isOpen).filter((_, n) => n % 6 === 0)) {
    for (const action of sides) {
      for (let leverage = 1; leverage <= leverageOf(desk.state.coin); leverage++) {
        for (const amount of [5n * MILLI, 150n * MILLI, 25_000n * MILLI]) {
          const a = answer(desk, { action, amount, leverage, slippage: 200 });
          assert.ok(!/Amount too small|Not enough/.test(a.blocked ?? ""), `${a.blocked} for ${amount} at ${leverage}x`);
          if (a.blocked) {
            if (a.blocked === "Not possible now") seen.refused++;
            continue;
          }
          const { deposit, size } = checked(desk, a);
          assert.ok(a.order.amount <= amount);
          assert.ok(size <= a.order.amount * BigInt(leverage) + 2n, `${size} with ${a.order.amount} at ${leverage}x`);
          // what is open already can ask for more than the margin of this one
          if (desk.account.portfolio.positions.length === 0) assert.ok(deposit <= a.order.amount + 1n, `${deposit} for ${a.order.amount}`);
          seen.plans++;
          if (a.note) seen.cut++;
        }
      }
    }
  }
  assert.ok(seen.plans > 100 && seen.cut > 50 && seen.refused > 10, JSON.stringify(seen));
});

test("the button for the most fills all that still fits, and a little less does not", () => {
  let seen = 0;
  for (const { state } of desks.filter((d) => isOpen(d) && d.account === NOTHING).filter((_, n) => n % 3 === 0)) {
    const desk = alone(state, { lamports: 10n ** 15n });
    for (const action of sides) {
      const rooms = sidesOf(state)[action === "long" ? "longs" : "shorts"];
      if (rooms.room < 5n * MILLI) continue;
      for (let leverage = 1; leverage <= leverageOf(state.coin); leverage++) {
        const at = (amount: bigint) => answer(desk, { action, amount, leverage, slippage: 200 });
        const most = mostFor(desk, action, leverage);
        const [a, more, less] = [at(most), at(most * 2n), at(most - most / 100n - MILLI / 20n)];
        if (a.blocked) {
          assert.equal(a.blocked, "Not possible now");
          continue;
        }
        const all = checked(desk, more).quantity;
        assert.ok(checked(desk, a).quantity * 10_000n >= all * 9_999n, `${checked(desk, a).quantity} of ${all}`);
        assert.ok(more.note && more.order.amount <= most + 2n, `${more.order.amount} of ${most}`);
        assert.ok(checked(desk, less).quantity < all);
        seen++;
      }
    }
  }
  assert.ok(seen > 50, `${seen}`);
});

test("the wallet's part is shown whenever it is not the margin that was typed in", () => {
  const seen = { less: 0, other: 0, open: 0 };
  const lacks = ({ account }: Table) => equityOf(account) < marginsOf(account).initial;
  const all = [...desks, ...tablesOf(banksOf(/keeper/, 7), 3)];
  for (const desk of all.filter((d) => isOpen(d) && d.account !== NOTHING).filter((d, n) => n % 9 === 0 || lacks(d))) {
    for (const action of sides) {
      const amount = 5n * MILLI;
      const a = answer(desk, { action, amount, leverage: 2, slippage: 200 });
      if (a.plan?.kind !== "trade") continue;
      const { deposit } = a.plan;
      const wallet = line(a, "From your wallet");
      assert.equal(wallet?.value, deposit === amount ? undefined : sol(deposit));
      const others = deposit - a.order.amount;
      assert.equal(wallet?.tone, others >= MILLI / 10n ? "warn" : undefined, `${others}`);
      if (wallet && others < 0n) seen.less++;
      if (a.blocked || others < MILLI / 10n) continue;
      const which = sizeIn(desk.account, desk.state.coin.marketId) === 0n ? "other" : "open";
      assert.ok(a.note?.startsWith(`Your ${which} positions need ${sol(others)} of it.`), a.note);
      seen[which]++;
    }
  }
  assert.ok(seen.less > 10 && seen.other > 5 && seen.open > 1, JSON.stringify(seen));
});

test("the cost to open is measured at the worst price, and the position begins with this loss", () => {
  const seen = { mark: 0, exit: 0, close: 0 };
  const open = desks.filter((d) => isOpen(d) && d.state.coin.mark > 0n);
  const onTheWay = open.filter((_, n) => n % 5 === 0).flatMap((d) => [behind(d, 3n), behind(d, -3n)]);
  for (const desk of [...open.filter((_, n) => n % 2 === 0), ...onTheWay]) {
    for (const action of sides) {
      for (const leverage of [1, leverageOf(desk.state.coin)]) {
        const a = answer(desk, { action, amount: 15n * MILLI, leverage, slippage: 200 });
        if (a.plan?.kind !== "trade") continue;
        const { buys, quantity, deposit } = a.plan;
        const q = quoteTrade(desk.state, desk.account, { buys, quantity, deposit });
        assert.ok(!("error" in q));
        const { coin, market } = q.state;
        const way = buys ? 1n : -1n;
        // Core's price, the one where it goes, and the average of the coins that a close trades on the curve
        const prices = { mark: market!.markPrice, exit: exitPrice(coin), close: price(coin.x, coin.y + way * quantity * SU) };
        const kinds = Object.keys(prices) as (keyof typeof prices)[];
        const worst = kinds.reduce((a, b) => (way * (prices[b] - prices[a]) < 0n ? b : a));
        const gap = way * (q.price - prices[worst]);
        assert.ok(gap > 0n, `${q.price} and ${prices[worst]}`);
        const cost = value(quantity, gap);
        assert.equal(line(a, "Cost to open")!.value, sol(cost));
        assert.equal(line(a, "Liquidation")!.title, EARLY);
        if (worst === "mark") assert.equal(cost, q.loss);
        else assert.ok(cost >= q.loss);
        seen[worst]++;

        // nobody opens a position that would be lost once Core's price is where it goes, if it is not a tiny one: Core asks at least
        // 0.001 SOL for the margin of any size, and no more to open it than to keep it
        const at = liquidationPrice(q.account, market!.marketId);
        const isTiny = marginsOf(q.account).initial <= MILLI;
        assert.ok(at === null || isTiny || way * (prices.exit - at) > 0n, `${at} and ${prices.exit}`);
        if (sizeIn(desk.account, market!.marketId) !== 0n) continue;
        const gain = positionRow(NAME, q.account, q.state, q.price)!.gain!;
        assert.ok(abs(gain + cost) <= 1n, `${gain} for ${cost}`);
      }
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 10, JSON.stringify(seen));
});

test("the panel shows what the programs have made of the same order", () => {
  const seen = { long: 0, short: 0 };
  const marketsOf = ({ coins }: Bank) => new Map(coins.flatMap(({ market }) => (market ? [[market.marketId, market] as const] : [])));
  for (const story of stories) {
    for (const { from, to, calls, error, events } of story.steps) {
      const fill = events.map(numbers).find(([kind]) => kind === 105n || kind === 106n);
      if (error || !fill || calls.length !== 2 || !calls[0]![1].startsWith("08")) continue;
      const [before, after] = [bank(story.states[from]!), bank(story.states[to]!)];
      const who = before.folios.findIndex((folio, n) => !isDeepStrictEqual(folio, after.folios[n]));
      const which = before.coins.findIndex(({ coin }, n) => coin.seq !== after.coins[n]!.coin.seq);
      const [portfolio, state] = [before.folios[who], before.coins[which]!];
      if (!portfolio || portfolio.positions.length > 0) continue;
      const [kind, quantity, entry] = [fill[0]!, fill[1]!, fill[2]!];
      const now = after.coins[which]!;
      const market = now.market!;
      const real: Account = { portfolio: after.folios[who]!, markets: marketsOf(after) };

      // the same size, paid out of the free money that the account has
      const action = kind === 105n ? "long" : "short";
      const size = value(quantity, market.markPrice);
      const desk = { ...alone(state, {}), account: { portfolio, markets: marketsOf(before) } };
      const orders = [5, 3, 2, 1].map((leverage) => ({ action, amount: size / BigInt(leverage) + 1n, leverage, slippage: 200 }) as const);
      const a = orders.map((order) => answer(desk, order)).find(({ plan }) => {
        return plan?.kind === "trade" && plan.deposit === 0n && abs(plan.quantity - quantity) * 10_000n <= quantity;
      });
      if (!a) continue;
      const near = (n: bigint) => [n - n / 10_000n - 2n, n, n + n / 10_000n + 2n].map(sol);
      const loss = -positionRow(NAME, real, now, entry)!.gain!;
      assert.ok(near(size).includes(line(a, "Size")!.value), `${line(a, "Size")!.value} for ${size}`);
      assert.ok(near(loss).includes(line(a, "Cost to open")!.value), `${line(a, "Cost to open")!.value} for ${loss}`);
      assert.equal(line(a, "Entry")!.value, sol(valueOf(entry)));
      assert.equal(line(a, "Liquidation")!.value, far(market.markPrice, liquidationPrice(real, market.marketId)));
      seen[action]++;
    }
  }
  assert.ok(seen.long > 10 && seen.short > 5, JSON.stringify(seen));
});

test("nobody opens what he could not close again, and the panel says why", () => {
  const seen = { long: 0, short: 0 };
  const notes = {
    long: "So many shorts are open that a new long could not be closed again. Room comes back when some of them close.",
    short: "So many longs are open that a new short could not be closed again. Room comes back when some of them close.",
  };
  for (const coin of everyFifth.filter(({ market, maker }) => market?.status === ACTIVE && maker)) {
    const state: CoinState = { ...coin, slot: coin.slot + 2n };
    for (const action of sides) {
      const full = room(state, action === "long");
      if ("error" in full || full.limit !== "other") continue;
      const order = { action, amount: 50n * MILLI, leverage: 2, slippage: 200 };
      const a = answer(alone(state, { lamports: 50n * MILLI }), order);
      assert.deepEqual(a, { order, lines: [], blocked: `No ${action}s fit right now`, note: notes[action] });
      assert.equal(sidesOf(state)[`${action}s`].room, 0n);
      seen[action]++;
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 5, JSON.stringify(seen));
});

test("while the price for longs and shorts is too far away, the panel says so", () => {
  const seen = { "long soon": 0, "short soon": 0, "long waits": 0, "short waits": 0 };
  for (const coin of everyFifth) {
    const state: CoinState = { ...coin, slot: coin.slot + 2n };
    const tended = tend(state);
    if ("error" in tended) continue;
    for (const action of sides) {
      const order = { action, amount: 50n * MILLI, leverage: 2, slippage: 200 };
      const q = quoteTrade(state, NOTHING, { buys: action === "long", quantity: 1n, deposit: 50n * MILLI });
      if (!("error" in q) || (q.error !== 1036 && q.error !== 130)) continue;
      const desk = alone(state, { lamports: 50n * MILLI });
      const a = answer(desk, order);
      // a smaller size, as the sentence for 130 proposes, would not help here
      const note: string = tended.waits ? `Nobody can open a ${action} until the price for longs and shorts goes on.` : explain(1036);
      assert.deepEqual(a, { order, lines: [], blocked: "Not possible now", note });
      assert.equal(mostFor(desk, action, 2), spendable(desk.lamports));
      seen[`${action} ${tended.waits ? "waits" : "soon"}`]++;
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 5, JSON.stringify(seen));
});

test("buy and sell say what the program pays", () => {
  for (const desk of desks) {
    const buy = answer(desk, { action: "buy", amount: 125n * MILLI, leverage: 1, slippage: 200 });
    if (buy.plan) {
      assert.ok(buy.plan.kind === "buy");
      const q = quoteBuy(desk.state, amountFor(desk.state.coin, buy.plan.budget));
      assert.ok(!("error" in q) && q.pays <= 125n * MILLI);
      assert.equal(line(buy, "You get")!.title, exact(q.out));
      assert.equal(line(buy, "Fee")!.value, sol(q.fee));
    }
    const sell = answer(desk, { action: "sell", amount: 1_000n * COIN, leverage: 1, slippage: 200 });
    if (sell.plan) assert.ok(!("error" in quoteSell({ ...desk.state, cash: 1n << 60n }, 1_000n * COIN)));
    // there is one place only
    assert.deepEqual([buy.route, sell.route], [undefined, undefined]);
  }
  const buy = { action: "buy", leverage: 1, slippage: 200 } as const;
  assert.equal(answer(desks[0]!, { ...buy, amount: 5n }).blocked, "Amount too small");
  assert.equal(answer({ ...desks[0]!, lamports: 20n * MILLI }, { ...buy, amount: 25n * MILLI }).blocked, "Not enough SOL");
});

test("there is an answer to every amount that can be typed in", () => {
  const rich = desks.filter((_, n) => n % 20 === 0).map((desk) => ({ ...desk, lamports: 10n ** 18n, coins: 10n ** 15n }));
  for (const desk of rich) {
    for (const action of ["buy", "sell", ...sides] as const) {
      for (const amount of action === "sell" ? [1n, 10n ** 15n - 1n] : [1n, 10n ** 18n - 1n]) {
        const a = answer(desk, { action, amount, leverage: 1, slippage: 200 });
        assert.ok(a.blocked || a.plan, `${action} ${amount}`);
      }
    }
  }
});

test("the last buy takes what is left of the curve, and says so", () => {
  const state = newCoin(at, decodeConfig(records.find((r) => r.kind === "Config")!.data), 1);
  const q = quoteBuy(state, 200_000n * MILLI);
  assert.ok(!("error" in q) && q.last);
  const order = { action: "buy", amount: 200_000n * MILLI, leverage: 1, slippage: 200 } as const;
  const a = answer(alone(state, { lamports: q.pays }), order);
  // more is typed in than there is, but the wallet has what it costs
  assert.equal(a.blocked, undefined);
  assert.equal(line(a, "You get")!.title, exact(q.out));
  assert.equal(a.note, `These are the last coins of the curve, for ${sol(q.pays)}. With them the coin moves to Raydium.`);
  assert.equal(answer(alone(state, { lamports: q.pays - 1n }), order).blocked, "Not enough SOL");
});

test("a coin on Raydium is traded where it gives more, and the panel says where that is", () => {
  const seen = { curve: 0, raydium: 0 };
  const routes = {
    curve: "Goes to the coin's own pool, the better price right now.",
    raydium: "Goes to Raydium, the better price right now.",
  };
  for (const desk of desks.filter((d) => d.account === NOTHING)) {
    const { x, y } = desk.state.coin;
    for (const percent of [90n, 100n, 110n]) {
      const fees = { tradeRate: 2_500n, creatorRate: 5_000n, creatorFees: 0n, collected: 0n, isOpen: true };
      const places = { address: NOBODY, mint: NOBODY, ammConfig: NOBODY };
      const pool: raydium.RaydiumPool = { ...places, ...fees, sol: (x * percent) / 50n, coins: y * 2n };
      const moved = { ...desk, raydium: { buy: pool, sell: pool } };
      const buy = answer(moved, { action: "buy", amount: 125n * MILLI, leverage: 1, slippage: 200 });
      const sell = answer(moved, { action: "sell", amount: 100_000n * COIN, leverage: 1, slippage: 200 });
      const [bought, sold] = [venues.buyAt(desk.state, pool, 125n * MILLI), venues.sellAt(desk.state, pool, 100_000n * COIN)];
      assert.ok(!("error" in bought) && !("error" in sold));
      assert.deepEqual([buy.route, sell.route], [routes[bought.venue], routes[sold.venue]]);
      assert.equal(line(buy, "You get")!.title, exact(bought.out));
      assert.equal(line(sell, "You get")!.value, sol(sold.paid));
      // on Raydium nothing goes to the vault
      if (bought.venue === "raydium") assert.equal(line(buy, "Left with the vault"), undefined);
      if (sold.venue === "raydium") assert.equal(line(sell, "Paid to the vault"), undefined);
      // the page shows the price of the coin's own pool, and what is worse than that one is the price impact, wherever the trade goes
      const shown = priceOf(desk.state.coin);
      const up = price(bought.pays - bought.fee, bought.out + bought.kept) - shown;
      const down = shown - price(sold.paid + sold.fee + sold.extra, 100_000n * COIN);
      assert.equal(line(buy, "Price impact")!.value, worseBy(up, shown));
      assert.equal(line(sell, "Price impact")!.value, worseBy(down, shown));
      seen[bought.venue]++;
      seen[sold.venue]++;
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 10, JSON.stringify(seen));

  const pool = {} as raydium.RaydiumPool;
  const poolsOf = (foreign: PublicKey[], lamports = SOL, wrapped: bigint | null = null) => {
    const trader = { account: NOTHING, lamports, wrapped } as Desk["trader"];
    const desk = { state: desks[0].state, trader, coins: null, foreign, raydium: pool };
    return tableOf("COIN", desk.state, pool, desk).raydium;
  };
  const both = { buy: pool, sell: pool };
  assert.deepEqual(tableOf("COIN", desks[0].state, pool).raydium, both);
  assert.deepEqual([poolsOf([]), poolsOf([NOBODY]), poolsOf([], 0n, 0n)], [both, both, both]);
  assert.deepEqual(poolsOf([SOL_MINT]), NOWHERE);
  // the coin's own pool pays plain SOL, also to somebody who cannot pay for the account that Raydium needs
  assert.deepEqual(poolsOf([], MILLI / 2n), { buy: pool, sell: null });
});

test("a sale that is too large for now becomes the largest that works", () => {
  const seen = { cut: 0, none: 0 };
  for (const { state } of desks.filter((d) => isOpen(d) && d.account === NOTHING)) {
    // What a holder of nearly everything meets while the money of the curve backs longs and shorts.
    for (const cash of [state.cash, state.cash / 3n, 0n]) {
      const desk = alone({ ...state, cash }, { coins: 1n << 60n });
      const most = largestSale(desk.state);
      const amount = most + 50_000n * COIN;
      const a = answer(desk, { action: "sell", amount, leverage: 1, slippage: 200 });
      if (a.blocked === "Too much for now") {
        assert.equal(most, 0n);
        assert.ok(a.note);
        seen.none++;
      } else if (a.plan && a.order.amount !== amount) {
        assert.ok(a.plan.kind === "sell" && a.plan.amount === most && a.order.amount === most);
        assert.match(a.note!, /^Only .* can be sold right now/);
        assert.ok(!("error" in quoteSale(desk.state, most)));
        seen.cut++;
      }
    }
  }
  assert.ok(seen.cut > 10, JSON.stringify(seen));
});

const sale = (state: CoinState, amount: bigint, coins = 1n << 60n) =>
  answer(alone(state, { coins }), { action: "sell", amount, leverage: 1, slippage: 200 });

test("the money of the vault comes back for a sale, however old the price for longs and shorts is", () => {
  let seen = 0;
  for (const { state } of desks.filter((d) => isOpen(d) && d.account === NOTHING)) {
    const { lastOracleSlot, maxStaleness } = state.market!;
    const old = { ...state, cash: state.cash / 3n, slot: lastOracleSlot + maxStaleness + 2n };
    const most = largestSale(old);
    if (most === 0n || !("error" in quoteSell(old, most))) continue;
    assert.equal(sale(old, most).blocked, undefined);
    seen++;
  }
  assert.ok(seen > 10, `${seen}`);
});

test("a sale says what goes to the vault, and offers the largest one that keeps it", () => {
  const seen = { much: 0, little: 0, offers: 0, none: 0 };
  const all = desks.filter((d) => d.account === NOTHING);
  const priced = all.filter((d) => d.state.coin.mark > 0n);
  const onTheWay = [...priced.map((d) => behind(d, 0n)), ...priced.map((d) => behind(d, -3n))];
  for (const one of [...[...all, ...onTheWay].map((d) => d.state), ...everyFifth]) {
    const state = { ...one, cash: 1n << 50n };
    for (const amount of [1_000_000n * COIN, 60_000_000n * COIN]) {
      const q = quoteSell(state, amount);
      assert.ok(!("error" in q));
      const a = sale(state, amount);
      const vault = line(a, "Paid to the vault");
      assert.equal(vault?.value, q.extra > 0n ? sol(q.extra) : undefined);
      if (!vault) {
        assert.equal(a.offer, undefined);
        continue;
      }
      assert.match(vault.title!, /^Longs are open/);
      assert.equal(vault.tone, q.extra * 100n >= q.gross ? "warn" : undefined);
      seen[vault.tone ? "much" : "little"]++;
      if (!a.offer) {
        // Nearly everything pays, because Core's price is not down yet.
        assert.ok(state.coin.mark > exitPrice(state.coin));
        assert.equal(a.note !== undefined, vault.tone === "warn");
        const small = quoteSell(state, (10n ** 10n * 5n * MILLI) / priceOf(state.coin));
        assert.ok("error" in small || small.extra > 0n || small.paid < 5n * MILLI);
        seen.none++;
        continue;
      }
      assert.ok(a.offer.amount < amount && a.offer.amount % COIN === 0n);
      const [less, more] = [quoteSell(state, a.offer.amount), quoteSell(state, a.offer.amount + COIN)];
      assert.ok(!("error" in less) && less.extra === 0n && less.paid >= 5n * MILLI);
      assert.ok("error" in more || more.extra > 0n);
      assert.equal(line(sale(state, a.offer.amount), "Paid to the vault"), undefined);
      // Nobody is offered more than he has.
      assert.ok((sale(state, amount, a.offer.amount / 2n).offer?.amount ?? 0n) <= a.offer.amount / 2n);
      seen.offers++;
    }
  }
  assert.ok(seen.much > 10 && seen.little > 0 && seen.offers > 5 && seen.none > 10, JSON.stringify(seen));
});

test("a buy says what it leaves with the vault, and offers the largest one that leaves nothing", () => {
  const seen = { much: 0, little: 0, offers: 0, none: 0, last: 0, all: 0 };
  const purchase = (state: CoinState, amount: bigint) =>
    answer(alone(state, { lamports: 1n << 60n }), { action: "buy", amount, leverage: 1, slippage: 200 });
  const all = [...desks, ...crowded].filter((d) => d.account === NOTHING && d.state.coin.netShort > 0n);
  const pools = all.filter((d) => d.state.coin.status === POOL);
  const states = [...all, ...pools.map((d) => behind(d, 0n)), ...pools.map((d) => behind(d, 3n))].map((d) => d.state);
  for (const state of [...states, ...everyFifth.filter((s) => s.coin.netShort > 0n)]) {
    for (const amount of [150n * MILLI, 20_000n * MILLI, 400_000n * MILLI]) {
      const q = quoteBuy(state, amountFor(state.coin, amount));
      const a = purchase(state, amount);
      const vault = line(a, "Left with the vault");
      if ("error" in q) {
        // so many shorts that they cost more than all that this buy brings
        assert.deepEqual([q.error, a.blocked, a.plan, vault?.value], [1020, "Too much at once", undefined, "All of it"]);
        assert.ok(a.offer ? purchase(state, a.offer.amount).plan : a.note);
        seen.all++;
        continue;
      }
      assert.equal(line(a, "You get")!.title, exact(q.out));
      assert.equal(vault?.value, q.kept > 0n ? `${compactCoins(q.kept)} COIN` : undefined);
      if (!vault) {
        assert.equal(a.offer, undefined);
        continue;
      }
      assert.match(vault.title!, /^Shorts are open, and a large buy /);
      assert.equal(vault.tone, q.kept * 100n >= q.out + q.kept ? "warn" : undefined);
      seen[vault.tone ? "much" : "little"]++;
      if (q.last) {
        assert.match(a.note!, /^These are the last coins of the curve/);
        seen.last++;
      }
      if (!a.offer) {
        // Nearly every buy leaves something, because Core's price is not up yet.
        assert.ok(state.coin.mark < exitPrice(state.coin));
        assert.equal(/once the price for longs and shorts has come up\.$/.test(a.note ?? ""), vault.tone === "warn");
        const small = quoteBuy(state, amountFor(state.coin, 5n * MILLI));
        assert.ok("error" in small || small.kept > 0n);
        seen.none++;
        continue;
      }
      assert.ok(a.offer.amount < amount && a.offer.amount >= 5n * MILLI && a.offer.amount % MILLI === 0n);
      const [less, more] = [0n, MILLI].map((n) => quoteBuy(state, amountFor(state.coin, a.offer!.amount + n)));
      assert.ok(!("error" in less) && less.kept === 0n && !("error" in more) && more.kept > 0n);
      assert.equal(line(purchase(state, a.offer.amount), "Left with the vault"), undefined);
      seen.offers++;
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 5, JSON.stringify(seen));
});

test("a sale of which nothing is left is either too small or too large", () => {
  const state = bank(stories.find((s) => s.title.includes("grown"))!.states.at(-1)!).coins[0]!;
  // Longs for thirty times the coins that the curve has. There is no market, so no tend can correct them.
  const netLong = (30n * state.coin.y) / SU;
  const large = (mark: bigint): CoinState => ({ ...state, cash: 1n << 50n, coin: { ...state.coin, market: NOBODY, mark, netLong } });
  const exit = exitPrice(large(1n).coin);
  for (const mark of [exit, exit * 2n]) {
    assert.equal(sale(large(mark), 1n).blocked, "Amount too small");
    const a = sale(large(mark), 5_000_000n * COIN);
    assert.equal(a.blocked, "Too much at once");
    assert.deepEqual([a.plan, line(a, "Paid to the vault")!.value, line(a, "Paid to the vault")!.tone], [undefined, "All of it", "warn"]);
    // Something fits as soon as Core's price is where it goes.
    if (mark === exit) assert.equal(sale(large(mark), a.offer!.amount).blocked, undefined);
    else assert.match(a.note!, /once the price for longs and shorts has come down/);
    assert.equal(a.offer === undefined, mark > exit);
  }
});

test("a part of a position", () => {
  assert.equal(partOf(1_000n, 25), 250n);
  assert.equal(partOf(-1_000n, 50), 500n);
  assert.equal(partOf(1_000n, 100), undefined);
  assert.equal(partOf(1n, 25), 1n);
});

test("a position is shown as Core has it, with the gain that would last", () => {
  const seen = { shown: 0, worse: 0, band: 0 };
  for (const { state, account } of [...desks, ...crowded]) {
    if (!state.market) continue;
    const { marketId, markPrice } = state.market;
    const size = sizeIn(account, marketId);
    const row = positionRow(NAME, account, state, markPrice);
    assert.equal(row === undefined, size === 0n);
    if (!row) continue;
    seen.shown++;
    assert.equal(row.side, size > 0n ? "long" : "short");
    assert.equal(row.coins, (size < 0n ? -size : size) * SU);
    // A gain at Core's price does not last if that one goes to a worse, or if a close gets less on the curve. Only the last price of a
    // market does.
    const markets = new Map(account.markets).set(marketId, { ...state.market, status: WIND_DOWN });
    const ended = positionRow(NAME, { ...account, markets }, state, markPrice)!;
    assert.equal(ended.gain, 0n);
    assert.match(ended.apart!, /^The market for longs and shorts has ended\./);
    if (state.market.status !== ACTIVE) continue;
    const { x, y, im, mm } = state.coin;
    const exit = exitPrice(state.coin);
    const gain = (p: bigint) => gainOf(size, markPrice, p);
    const band = ((exit * (im - mm)) / 10_000n) * (size > 0n ? -1n : 1n);
    const [there, onCurve, atBand] = [exit, price(x, y + size * SU), exit + band].map(gain);
    const closed = onCurve! > atBand! ? onCurve! : atBand!;
    const worst = there! < closed ? there! : closed;
    assert.equal(row.gain, worst < 0n ? worst : 0n);
    if (worst < 0n) seen.worse++;
    if (worst === atBand) seen.band++;
  }
  assert.ok(seen.shown > 50 && seen.worse > 20 && seen.band > 5, JSON.stringify(seen));
});

test("in calm a close brings the gain that is shown less the spread, or more", () => {
  const seen = { better: 0, same: 0, band: 0, parts: 0 };
  for (const { state: before, account } of [...desks, ...crowded]) {
    const now = tend(before);
    if ("error" in now || now.state.market?.status !== ACTIVE) continue;
    const { coin, market } = now.state;
    const size = sizeIn(account, market!.marketId);
    if (size === 0n || exitPrice(coin) !== coin.mark) continue;
    const user = { ...account, markets: new Map(account.markets).set(market!.marketId, market!) };
    const shown = positionRow(NAME, user, now.state, coin.mark)!.gain!;
    const close = (state: CoinState, share: number) => {
      return quoteTrade(state, user, { buys: size < 0n, quantity: partOf(size, share) ?? abs(size), reduce: true });
    };
    const q = close(now.state, 100);
    if ("error" in q) {
      // the fees so far cannot pay for all of it at once, and with what a coin keeps for it at most a part closes
      assert.equal(q.error, 130);
      assert.ok(!("error" in close({ ...now.state, coin: { ...coin, relief: coin.x } }, 50)));
      seen.parts++;
      continue;
    }
    const isBand = q.state.coin.relief < coin.relief;
    const more = gainOf(size, coin.mark, q.price) - (isBand ? shown : shown - q.spread);
    const error = 3n + abs(size) / 1_000_000n;
    assert.ok(more >= -error, `${more}`);
    if (shown < 0n) assert.ok(more <= error, `${more}`);
    seen[isBand ? "band" : shown < 0n ? "same" : "better"]++;
  }
  assert.ok(Math.min(...Object.values(seen)) > 2, JSON.stringify(seen));
});

/// An open coin after a rise that Core's price has not followed.
const risen = (() => {
  const { state } = behind(desks.find((d) => isOpen(d) && d.state.coin.longs > 0n && d.state.coin.shorts === 0n)!, 0n);
  return { ...state, market: state.market!, maker: state.maker!, coin: { ...state.coin, x: state.coin.x * 3n } };
})();

test("a price that waits says where and why", () => {
  const { market, maker, coin } = risen;
  const starts = `The price for longs and shorts waits at ${sol(valueOf(market.markPrice))}`;
  assert.equal(
    apartOf({ ...risen, market: { ...market, oiLong: coin.y / SU } }),
    `${starts}, because the open longs are large for this coin. It goes on when some of them close.`,
  );
  const poor = { ...risen, cash: 0n, maker: { ...maker, capital: 0n, totalLockedMm: 0n } };
  assert.equal(apartOf(poor), `${starts} until the vault has the margin for the next step.`);
  // on the last percent of its way nobody has to know that it waits
  const mark = (exitPrice(coin) * 995n) / 1_000n;
  const near = { ...risen, coin: { ...coin, mark }, market: { ...market, markPrice: mark, oiLong: coin.y / SU } };
  const tended = tend(near);
  assert.ok(!("error" in tended) && tended.waits === "size");
  assert.doesNotMatch(apartOf(near) ?? "", /waits/);
});

test("the page says when the price for longs and shorts is not the coin's", () => {
  const seen = { losers: 0, apart: 0, near: 0 };
  const isApart = (mark: bigint, other: bigint) => abs(other - mark) * 100n > mark;
  for (const state of everyFifth) {
    const tended = tend({ ...state, slot: state.slot + 2n });
    const text = apartOf({ ...state, slot: state.slot + 2n });
    if ("error" in tended || tended.state.market?.status !== ACTIVE) {
      assert.equal(text, undefined);
      continue;
    }
    const [{ mark }, curve, exit] = [tended.state.coin, priceOf(state.coin), exitPrice(tended.state.coin)];
    const [at, other] = [mark, curve].map((p) => sol(valueOf(p)));
    if (tended.waits && isApart(mark, exit)) {
      assert.ok(text!.startsWith(`The price for longs and shorts waits at ${at}`));
      if (tended.waits !== "losers") continue;
      assert.equal(text, `The price for longs and shorts waits at ${at} until the losses so far are collected.`);
      seen.losers++;
    } else if (isApart(mark, curve)) {
      assert.notEqual(at, other);
      assert.equal(text, `Longs and shorts are at ${at} now, the coin at ${other}.`);
      seen.apart++;
    } else {
      assert.equal(text, undefined);
      seen.near++;
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 10, JSON.stringify(seen));
});

test("a coin with two prices says so where somebody longs or shorts it", () => {
  const seen = { apart: 0, near: 0, closed: 0 };
  for (const state of everyFifth) {
    const { x, y } = state.coin;
    for (const part of [60n, 96n, 98n, 102n, 104n, 200n]) {
      const pool = { sol: (x * part) / 50n, coins: y * 2n, isOpen: true } as raydium.RaydiumPool;
      const [text, here] = [apartOf(state, pool), apartOf(state)];
      // while Raydium takes no trades nobody brings the prices together
      assert.equal(apartOf(state, { ...pool, isOpen: false }), here);
      const tended = tend(state);
      if ("error" in tended || tended.state.market?.status !== ACTIVE || tended.state.coin.mark === 0n) {
        assert.equal(text, undefined);
        seen.closed++;
      } else if (part === 98n || part === 102n) {
        assert.equal(text, here);
        seen.near++;
      } else {
        const at = sol(valueOf(price(pool.sol, pool.coins)));
        const there = `On Raydium the coin is at ${at}. Trades between the two pools bring the prices together.`;
        assert.equal(text, here ? `${here} ${there}` : there);
        seen.apart++;
      }
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 10, JSON.stringify(seen));
});

test("a full side says when there is room again", () => {
  const state = { ...risen, market: { ...risen.market, oiLong: risen.coin.y / SU } };
  const order = { action: "long", amount: 5n * MILLI, leverage: 2, slippage: 200 } as const;
  const a = answer(alone(state, { lamports: order.amount }), order);
  assert.equal(a.blocked, "No longs fit right now");
  assert.equal(a.note, "All longs together are at the limit of this coin. Room comes back when somebody closes.");
});

test("open longs and shorts are counted at the price for longs and shorts", () => {
  let seen = 0;
  for (const coin of everyFifth) {
    const state: CoinState = { ...coin, slot: coin.slot + 2n };
    const tended = tend(state);
    if ("error" in tended) continue;
    const { mark } = tended.state.coin;
    const { longs, shorts } = sidesOf(state);
    assert.ok(abs(longs.open - value(state.coin.longs, mark)) <= 1n && abs(shorts.open - value(state.coin.shorts, mark)) <= 1n);
    if (longs.open > 0n && mark !== priceOf(state.coin)) seen++;
    // before they have a price, at that of the coin
    const first = { ...state, market: null, maker: null, coin: { ...state.coin, mark: 0n, longs: 10n ** 8n } };
    assert.ok(abs(sidesOf(first).longs.open - value(10n ** 8n, priceOf(state.coin))) <= 1n);
  }
  assert.ok(seen > 100, `${seen}`);
});

test("the free money of an account is never below nothing", () => {
  for (const { account } of desks) assert.ok(freeOf(account) >= 0n);
});
