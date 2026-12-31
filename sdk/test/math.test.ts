/** The numbers for the user are answers to "how much at most" and "from which price on". So each is checked at its edge. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { withPrice, withWithdrawal, refresh } from "../src/engine.ts";
import {
  type Account,
  type CoinState,
  MAX_PRICE,
  NOBODY,
  SUPPLY,
  amountFor,
  attempt,
  depositFor,
  emptyPortfolio,
  equityOf,
  gainOf,
  isTakeable,
  largestSale,
  largestTrade,
  leverageOf,
  liquidationPrice,
  marginsOf,
  price,
  priceOf,
  quoteBuy,
  quoteSell,
  quoteTrade,
  sizeIn,
  sizeOf,
  sold,
  tend,
  value,
  valueOfAll,
  withdrawableOf,
  worstPrice,
} from "../src/index.ts";
import { type Bank, at, bank, stories } from "./vectors.ts";

/** Every third state of the random histories. */
const random = stories.filter((s) => /coin|side/.test(s.title));
const banks: Bank[] = random.flatMap((s) => s.states.filter((_, n) => n % 3 === 0).map(bank));
assert.ok(banks.length > 100);

const accountsOf = (b: Bank): Account[] => {
  const markets = new Map(b.coins.flatMap((c) => (c.market ? [[c.market.marketId, c.market] as const] : [])));
  return b.folios.flatMap((portfolio) => (portfolio ? [{ portfolio, markets }] : []));
};
const pairs = banks.flatMap((b) => {
  const coins = b.coins.map((coin) => ({ ...coin, slot: coin.slot + 2n }));
  return accountsOf(b).flatMap((account) => coins.map((coin) => ({ coin, account })));
});
const refused = (result: object | bigint) => typeof result === "object" && "error" in result;
const size = (n: bigint) => (n < 0n ? -n : n);

test("amountFor spends a budget to the last unit", () => {
  for (const { coins } of banks) {
    for (const { coin } of coins) {
      for (const budget of [0n, 9_999n, 10_001n, 1_010_000n, 123_456_789n, 50_000_000_000n]) {
        const amount = amountFor(coin, budget);
        const cost = (n: bigint) => {
          const fee = (n * coin.feeBps) / 10_000n;
          return n + (fee > coin.minFee ? fee : coin.minFee);
        };
        assert.ok(amount === 0n || cost(amount) <= budget);
        assert.ok(cost(amount + 1n) > budget);
      }
    }
  }
});

test("what one buys can be sold again for less, and the numbers of a coin hold together", () => {
  for (const { coins } of banks) {
    for (const state of coins) {
      const buy = quoteBuy(state, 25_000_000n);
      if ("error" in buy) continue;
      const sale = quoteSell(buy.state, buy.out);
      assert.ok("error" in sale || sale.paid < buy.pays);
      assert.ok(priceOf(buy.state.coin) > priceOf(state.coin));
      assert.ok(valueOfAll(priceOf(state.coin)) > 2_900_000_000n);
      assert.ok(sold(state.coin) >= 0n && sold(state.coin) <= 10_000n);
      assert.ok([2, 3, 5].includes(leverageOf(state.coin)));
    }
  }
});

test("largestTrade is the largest", () => {
  let [margin, vault] = [0, 0];
  for (const { coin, account } of pairs) {
    for (const buys of [true, false]) {
      const most = largestTrade(coin, account, buys, 3_000_000n);
      if ("error" in most) continue;
      const quote = (quantity: bigint) => quoteTrade(coin, account, { buys, quantity, deposit: 3_000_000n });
      if (most.quantity > 0n) {
        const best = quote(most.quantity);
        assert.ok(!("error" in best) && best.quantity === most.quantity && best.limit === null);
        assert.ok(!refused(quote(1n + most.quantity / 3n)));
      }
      const more = quote(most.quantity + 1n);
      if (most.limit === "margin") {
        assert.ok("error" in more, "a margin that is too small");
        margin++;
      } else {
        if ("error" in more) assert.deepEqual([more.error, most.quantity], [1035, 0n]);
        else assert.deepEqual([more.quantity, more.limit], [most.quantity, most.limit]);
        vault++;
      }
      assert.ok(refused(quote(2n * most.quantity + 1_000n)) === (most.limit === "margin" || most.quantity === 0n));
    }
  }
  assert.ok(margin > 50 && vault > 50, `${margin} by margin, ${vault} by the vault`);
});

test("a sale pays extra for the longs that it leaves without cover", () => {
  let [extra, free] = [0, 0];
  for (const { coins } of banks) {
    for (const state of coins) {
      const { coin } = state;
      for (const amount of [10n ** 10n, 10n ** 13n, 2n * 10n ** 14n]) {
        const sale = quoteSell({ ...state, cash: 10n ** 18n }, amount);
        if ("error" in sale) continue;
        assert.equal(sale.gross, sale.fee + sale.extra + sale.paid);
        const cover = (c: typeof coin) => value(c.netLong, c.mark > priceOf(c) ? c.mark - priceOf(c) : 0n);
        const more = cover(sale.state.coin) - cover(coin);
        assert.ok(sale.extra <= more && more <= sale.extra + (coin.x * 15n) / 10_000n);
        if (sale.extra > 0n) extra++;
        else free++;
        if (coin.netLong === 0n || coin.mark <= priceOf(sale.state.coin)) assert.equal(sale.extra, 0n);
      }
    }
  }
  assert.ok(extra > 50 && free > 50, `${extra} with extra, ${free} without`);
});

test("largestSale is the largest", () => {
  let short = 0;
  for (const { coins } of banks) {
    for (const coin of coins) {
      for (const cash of [coin.cash, coin.cash / 5n]) {
        const state = { ...coin, cash, slot: coin.slot + 2n };
        const most = largestSale(state);
        const brought = tend(state, true);
        const states = "error" in brought ? [state] : [state, brought.state];
        const sales = (amount: bigint) => states.map((s) => quoteSell(s, amount));
        const { y, yEnd, lp, stock } = states.at(-1)!.coin;
        const held = SUPPLY - (y - yEnd) - lp - stock;
        assert.ok(most === 0n || !sales(most).every(refused));
        if (most === held) continue;
        // 1022: the vault has no more. 1020: all that people hold is too small for a sale
        const error = most > 0n ? 1022 : 1020;
        for (const more of [most + 1n, (most + held + 1n) / 2n, held]) assert.deepEqual(sales(more), states.map(() => ({ error })));
        short++;
      }
    }
  }
  assert.ok(short > 50, `${short}`);
});

test("largestSale is the largest when a larger sale can pay less", () => {
  // coins so small that every amount can be tried, with more longs than a real one can have
  const real = banks.at(-1)!.coins[0]!.coin;
  let [less, more] = [0, 0];
  for (const y of [300n, 3_000n, 20_000n]) {
    for (const netLong of [1n, 2n, 5n]) {
      for (const percent of [70n, 100n, 180n]) {
        const x = 40n * y;
        const small = { x, y, yEnd: 0n, lp: 0n, stock: SUPPLY - y - 1_000n, netLong, mark: (price(x, y) * percent) / 100n };
        const coin = { ...real, ...small, feeBps: 100n, minFee: 5n, market: NOBODY };
        for (const cash of [x / 50n, x / 4n, x]) {
          const state: CoinState = { coin, market: null, maker: null, cash, slot: 0n };
          let [most, last] = [0n, 0n];
          for (let amount = 1n; amount <= 1_000n; amount++) {
            const sale = quoteSell(state, amount);
            if ("error" in sale) continue;
            if (sale.paid < last) less++;
            if (amount > most + 1n && most > 0n) more++;
            [most, last] = [amount, sale.paid];
          }
          assert.equal(largestSale(state), most);
        }
      }
    }
  }
  assert.ok(less > 100 && more > 1, `${less} sales paid less than a smaller one, ${more} times a larger one worked again`);
});

test("tend says why the price waits, and what ends it", () => {
  const seen = { size: 0, losers: 0, money: 0 };
  for (const b of stories.flatMap((s) => s.states.map(bank))) {
    const markets = new Map(b.coins.flatMap((c) => (c.market ? [[c.market.marketId, c.market] as const] : [])));
    for (const before of b.coins) {
      const state = { ...before, slot: before.slot + 2n };
      const now = tend(state);
      if ("error" in now || !now.price) continue;
      if (!now.waits) continue;
      seen[now.waits]++;
      assert.equal(now.price.next, state.market!.markPrice);
      assert.notEqual(now.price.next, now.price.exact);
      if (now.waits !== "losers") continue;
      // Core's op 10 for everybody in this market who is not broke
      let paid = markets;
      let broke = false;
      for (const folio of b.folios) {
        if (!folio?.positions.some((p) => p.marketId === state.market!.marketId)) continue;
        const after = attempt(() => refresh(folio, paid));
        if ("error" in after) broke = true;
        else paid = new Map([...paid, ...after.markets]);
      }
      const then = tend({ ...state, market: paid.get(state.market!.marketId)! });
      assert.ok(!("error" in then) && (broke || then.waits !== "losers"));
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 0, JSON.stringify(seen));
});

test("depositFor is the least deposit", () => {
  let asked = 0;
  for (const { coin, account } of pairs) {
    const order = { buys: true, quantity: 300_000n };
    const deposit = depositFor(coin, account, order);
    if (typeof deposit !== "bigint") continue;
    assert.ok(!refused(quoteTrade(coin, account, { ...order, deposit })));
    if (deposit === 0n) continue;
    assert.ok(refused(quoteTrade(coin, account, { ...order, deposit: deposit - 1n })));
    asked++;
  }
  assert.ok(asked > 50, `${asked}`);
});

test("liquidationPrice is the first price at which a position can be taken over", () => {
  let [found, never] = [0, 0];
  for (const b of banks) {
    for (const account of accountsOf(b)) {
      for (const p of account.portfolio.positions) {
        const m = account.markets.get(p.marketId)!;
        const amount = sizeIn(account, p.marketId);
        if (amount === 0n || m.status !== 0) continue;
        const dies = (price: bigint) => {
          const markets = new Map(account.markets).set(p.marketId, withPrice(m, price, m.lastOracleSlot));
          return isTakeable({ ...account, markets }, p.marketId);
        };
        const first = liquidationPrice(account, p.marketId);
        const back = amount > 0n ? 1n : -1n;
        if (first === null) {
          assert.ok(!dies(amount > 0n ? 1n : MAX_PRICE));
          never++;
          continue;
        }
        assert.ok(dies(first));
        assert.ok(first === m.markPrice || !dies(first + back), `${first} of ${m.markPrice}`);
        assert.ok(dies(amount > 0n ? 1n + first / 2n : first * 2n));
        found++;
      }
    }
  }
  assert.ok(found > 100, `${found} with a price, ${never} without`);
});

test("withdrawableOf is what Core pays out at most", () => {
  let paid = 0;
  for (const b of banks) {
    for (const account of accountsOf(b)) {
      const free = withdrawableOf(account);
      if (typeof free !== "bigint") continue;
      const { portfolio } = refresh(account.portfolio, account.markets);
      if (free > 0n) assert.equal(withWithdrawal(portfolio, free).capital, portfolio.capital - free);
      assert.ok(refused(attempt(() => withWithdrawal(portfolio, free + 1n))));
      assert.ok(free <= equityOf(account));
      paid++;
    }
  }
  assert.ok(paid > 100);
});

test("a round trip costs the spread, and the entry gives the gain", () => {
  for (const { coins } of banks) {
    for (const state of coins as CoinState[]) {
      const user = { portfolio: emptyPortfolio(at.dex, at.dex), markets: new Map() };
      const deposit = 100_000_000n;
      const coin = { ...state, slot: state.slot + 2n };
      const opened = quoteTrade(coin, user, { buys: true, quantity: 100_000_000n, deposit });
      if ("error" in opened) continue;
      const mark = opened.state.market!.markPrice;
      const id = opened.state.market!.marketId;
      // the difference to the mark is paid at once
      const paid = deposit - equityOf(opened.account);
      const cost = -gainOf(sizeIn(opened.account, id), opened.price, mark);
      assert.ok(size(paid - cost) <= 2n, `${paid} ${cost}`);
      const { initial, maintenance } = marginsOf(opened.account);
      assert.ok(maintenance === state.market!.minMm ? initial >= maintenance : initial > maintenance);
      const closed = quoteTrade(opened.state, opened.account, { buys: false, quantity: opened.quantity, reduce: true });
      if ("error" in closed) {
        // Core's price is still on its way to a curve that has fallen, and Core trades only near its price
        assert.equal(closed.error, 130);
        assert.ok(opened.impactBps > 1_000n);
        continue;
      }
      assert.equal(sizeIn(closed.account, id), 0n);
      assert.ok(equityOf(closed.account) < deposit);
    }
  }
});

test("prices and sizes for a slippage", () => {
  assert.equal(worstPrice(30_000n, true, 200n), 30_600n);
  assert.equal(worstPrice(30_000n, false, 200n), 29_400n);
  assert.equal(worstPrice(1n, false, 200n), 1n);
  assert.equal(worstPrice(MAX_PRICE, true, 200n), MAX_PRICE);
  assert.equal(sizeOf(3_000_000n, 30_000n), 100_000_000n);
  assert.equal(sizeOf(3_000_000n, 0n), 0n);
});
