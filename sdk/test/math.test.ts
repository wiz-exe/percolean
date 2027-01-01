/** The numbers for the user are answers to "how much at most" and "from which price on". So each is checked at its edge. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { withPrice, withWithdrawal, refresh } from "../src/engine.ts";
import {
  ACTIVE,
  type Account,
  BPS,
  CONTRACT,
  CURVE,
  type CoinState,
  LAMPORTS,
  MAX_PRICE,
  NOBODY,
  RESOLVED,
  type Refused,
  SU,
  SUPPLY,
  amountFor,
  attempt,
  depositFor,
  emptyPortfolio,
  equityOf,
  exitPrice,
  gainOf,
  isTakeable,
  isTooFar,
  largestSale,
  largestTrade,
  leverageOf,
  liquidationPrice,
  marginsOf,
  price,
  priceOf,
  quoteBuy,
  quoteSale,
  quoteSell,
  quoteTrade,
  room,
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

/** Every third state of some stories. */
const banksOf = (title: RegExp): Bank[] =>
  stories.filter((s) => title.test(s.title)).flatMap((s) => s.states.filter((_, n) => n % 3 === 0).map(bank));
/** The random histories. */
const banks = banksOf(/coin/);
assert.ok(banks.length > 100);

const accountsOf = (b: Bank): Account[] => {
  const markets = new Map(b.coins.flatMap((c) => (c.market ? [[c.market.marketId, c.market] as const] : [])));
  return b.folios.flatMap((portfolio) => (portfolio ? [{ portfolio, markets }] : []));
};
const pairsIn = (banks: Bank[]) =>
  banks.flatMap((b) => {
    const coins = b.coins.map((coin) => ({ ...coin, slot: coin.slot + 2n }));
    return accountsOf(b).flatMap((account) => coins.map((coin) => ({ coin, account })));
  });
const pairs = pairsIn(banks);
/** Every coin of every story, in all its states. */
const everyCoin = stories.flatMap((s) => s.states.flatMap((state) => bank(state).coins));
/** Those among them whose market trades and has a price, after a `tend`. */
const active = everyCoin.flatMap((coin) => {
  const now = coin.market?.status === ACTIVE && coin.maker ? tend(coin) : null;
  return now && !("error" in now) && now.state.coin.mark > 0n ? [now.state] : [];
});

const refused = (result: object | bigint) => typeof result === "object" && "error" in result;
const ok = <T extends object>(result: T | Refused): T => ("error" in result ? assert.fail(`refused: ${result.error}`) : result);
const size = (n: bigint) => (n < 0n ? -n : n);
const nobody: Account = { portfolio: emptyPortfolio(at.dex, at.dex), markets: new Map() };
/** The same coin while Core has another price. */
function withMark(state: CoinState, mark: bigint): CoinState {
  const market = withPrice(state.market!, mark, state.slot);
  return { ...state, coin: { ...state.coin, mark }, market };
}

test("amountFor spends a budget to the last unit", () => {
  for (const { coins } of banks) {
    for (const { coin } of coins) {
      for (const budget of [0n, 9_999n, 10_001n, 1_010_000n, 123_456_789n, 500n * LAMPORTS]) {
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
      const buy = quoteBuy(state, LAMPORTS / 4n);
      if ("error" in buy) continue;
      const sale = quoteSell(buy.state, buy.out);
      assert.ok("error" in sale || sale.paid < buy.pays);
      assert.ok(priceOf(buy.state.coin) > priceOf(state.coin));
      assert.ok(state.coin.lp === 0n || valueOfAll(priceOf(state.coin)) > 27n * LAMPORTS);
      assert.ok(sold(state.coin) >= 0n && sold(state.coin) <= 10_000n);
      assert.ok([2, 3, 5].includes(leverageOf(state.coin)));
    }
  }
});

test("the last buy splits the money of the sale and the coins that were kept, and nothing is lost", () => {
  let sales = 0;
  for (const state of everyCoin.filter(({ coin }) => coin.status === CURVE)) {
    const buy = quoteBuy(state, 1_000n * LAMPORTS);
    assert.ok(!("error" in buy) && buy.last);
    const [before, after] = [state.coin, buy.state.coin];
    assert.equal(after.aside + after.x, before.x + buy.used - before.x0);
    assert.equal(after.out + after.y + after.stock, before.out + before.lp + before.stock + buy.kept);
    assert.ok(after.stock >= before.stock && after.ended === state.slot);
    const last = price(before.x + buy.used, before.yEnd);
    for (const one of [priceOf(after), price(after.aside, after.out)]) assert.ok(size(one - last) <= 1n, `${one} and ${last}`);
    sales++;
  }
  assert.ok(sales > 100, `${sales}`);
});

test("the exit price is the average for which the vault can end all its contracts on the curve", () => {
  let [longs, shorts] = [0, 0];
  for (const { coin } of everyCoin) {
    const { x, y, netLong, netShort } = coin;
    const exit = exitPrice(coin);
    if (netLong + netShort === 0n) assert.equal(exit, priceOf(coin));
    // it sells the coins that it holds for net longs, or buys back those that it has sold for net shorts, and x * y stays as it is
    const [coins, product] = [(netLong + netShort) * SU, x * y];
    const money = netLong > 0n ? x - product / (y + coins) : product / (y - coins) - x;
    assert.ok(size(value(netLong + netShort, exit) - money) <= 2n + (netLong + netShort) / CONTRACT);
    if (netLong > 0n && exit < priceOf(coin)) longs++;
    if (netShort > 0n && exit > priceOf(coin)) shorts++;
  }
  assert.ok(longs > 100 && shorts > 100, `${longs} with net longs, ${shorts} with net shorts`);
});

test("the price for longs and shorts goes to the exit price, a quarter of a step for each slot and one step at most", () => {
  let [steps, arrived] = [0, 0];
  for (const { coins } of banks) {
    for (let state of coins) {
      for (;;) {
        const slot = state.slot + 1n + BigInt(steps % 6);
        const now = tend({ ...state, slot });
        if ("error" in now || !now.price || now.waits) break;
        const [mark, next, exit] = [state.market!.markPrice, now.price.next, exitPrice(now.state.coin)];
        if (next === exit) {
          arrived++;
          break;
        }
        const isUp = exit > mark;
        const slots = slot - state.market!.lastOracleSlot;
        assert.equal(size(next - mark), (mark * state.coin.step * (slots < 4n ? slots : 4n)) / (4n * BPS));
        assert.ok(isUp ? mark < next && next < exit : exit < next && next < mark);
        steps++;
        state = now.state;
      }
    }
  }
  assert.ok(steps > 50 && arrived > 50, `${steps} steps, ${arrived} times at the end`);
});

test("a new position is refused while the price is more than four steps on the wrong side, and a close is not", () => {
  const edges = { long: 0, short: 0 };
  let closed = 0;
  for (const state of active) {
    const { coin } = state;
    const [exit, far] = [exitPrice(coin), BPS + 4n * coin.step];
    for (const buys of [true, false]) {
      // the last price of Core at which it is not too far off, and the first at which it is
      const last = buys ? (exit * far) / BPS : (exit * BPS + far - 1n) / far;
      const first = buys ? last + 1n : last - 1n;
      const order = { buys, quantity: 1_000_000n, deposit: 10n * LAMPORTS };
      const errorAt = (mark: bigint) => {
        const quote = quoteTrade(withMark(state, mark), nobody, order);
        return "error" in quote ? quote.error : null;
      };
      assert.deepEqual([isTooFar(coin, buys, last), isTooFar(coin, buys, first)], [false, true]);
      const errors = [errorAt(last), errorAt(first)];
      // the vault's money is just enough at one of them
      if (errors.includes(1035)) continue;
      if (errors[1] === 1036) assert.notEqual(errors[0], 1036);
      if (errors[0] === null) {
        assert.equal(errors[1], 1036);
        assert.deepEqual(largestTrade(withMark(state, first), nobody, buys, order.deposit), { error: 1036 });
        edges[buys ? "long" : "short"]++;
      }
    }
  }
  for (const { coin: state, account } of pairs) {
    const held = sizeIn(account, state.coin.marketId);
    const buys = held < 0n;
    if (held === 0n || !isTooFar(state.coin, buys)) continue;
    const order = { buys, quantity: size(held), deposit: 10n * LAMPORTS };
    const [close, other] = [true, false].map((reduce) => quoteTrade(state, account, { ...order, reduce }));
    if ("error" in other! && other.error === 1036 && !("error" in close!)) closed++;
  }
  assert.ok(edges.long > 50 && edges.short > 50 && closed > 5, `${JSON.stringify(edges)}, ${closed} closed`);
});

test("the limit of a side: on the curve, in the pool, and while Core's price is above that of the pool", () => {
  const seen = { curve: 0, pool: 0, above: 0 };
  /** What the limit leaves, if the vault has plenty of money. */
  const freeIn = (state: CoinState, buys: boolean) => {
    const free = room({ ...state, maker: { ...state.maker!, capital: 10n * state.coin.x } }, buys);
    return "error" in free || free.limit !== "side" ? null : free.quantity;
  };
  for (const state of active) {
    for (const buys of [true, false]) {
      // in the same transaction a sale brings more coins into the pool, but no money, and Core keeps its price
      const sale = quoteSell({ ...state, cash: 2n * state.coin.x }, state.coin.y / 20n);
      const frees = [state, ...("error" in sale ? [] : [sale.state])].map((now) => {
        const { coin } = now;
        const phase = coin.lp > 0n ? "curve" : coin.mark > priceOf(coin) ? "above" : "pool";
        const free = freeIn(now, buys);
        if (!free) return { phase, free };
        const [open, bps] = buys ? [coin.longs, coin.maxLong] : [coin.shorts, coin.maxShort];
        // the coins for the pool, later those in it, or those that its money buys at Core's price if that is less
        const coins = { curve: coin.lp, pool: coin.y, above: (coin.x * 10n ** 10n) / coin.mark }[phase];
        assert.ok(size(free + open - (coins * bps) / (BPS * SU)) <= 1n, phase);
        seen[phase]++;
        return { phase, free };
      });
      const [before, after] = frees;
      if (!before!.free || !after?.free) continue;
      if (before!.phase === "curve") assert.equal(after.free, before!.free);
      if (before!.phase === "above") assert.ok(after.free < before!.free);
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 50, JSON.stringify(seen));
});

test("nobody gets a new position while the other side has a larger part of the coins than three quarters of Core's band", () => {
  const seen = { long: 0, short: 0 };
  for (const state of active) {
    for (const buys of [true, false]) {
      const { coin } = state;
      // the vault stands on that side itself
      if ((buys ? coin.netLong : coin.netShort) > 0n) continue;
      const most = (coin.y * (coin.im - coin.mm) * 3n) / (4n * BPS * SU);
      const withOther = (held: bigint) => room({ ...state, market: { ...state.market!, [buys ? "oiShort" : "oiLong"]: held } }, buys);
      const [last, first] = [withOther(most), withOther(most + 1n)];
      assert.ok(!("error" in last) && !("error" in first));
      assert.notEqual(last.limit, "other");
      assert.deepEqual(first, { quantity: 0n, limit: "other" });
      seen[buys ? "long" : "short"]++;
    }
  }
  assert.ok(seen.long > 50 && seen.short > 50, JSON.stringify(seen));
});

test("a market that has ended has nothing left for a new position", () => {
  const ended = everyCoin.filter(({ market, maker }) => market && market.status !== ACTIVE && maker);
  assert.ok(ended.length > 20, `${ended.length}`);
  for (const state of ended) {
    for (const buys of [true, false]) {
      const order = { buys, quantity: 1_000_000n, deposit: 10n * LAMPORTS };
      const all = [room(state, buys), largestTrade(state, nobody, buys, order.deposit), quoteTrade(state, nobody, order)];
      assert.deepEqual(all, all.map(() => ({ error: 1033 })));
    }
  }
});

test("a fill costs the average on the curve, more while the price is behind, and keeps within what Core and the vault can give", () => {
  const seen = { average: 0, behind: 0, best: 0, mark: 0, worst: 0 };
  const all = [...pairs, ...pairsIn(banksOf(/grown|very many/))];
  // without any other money the vault has nothing above its margins
  const poor = pairs.map(({ coin, account }) => ({ coin: { ...coin, cash: 0n }, account }));
  for (const { coin: state, account } of [...all, ...poor]) {
    const held = sizeIn(account, state.coin.marketId);
    const orders = [true, false].map((buys) => ({ buys, quantity: 30_000_000n, reduce: false }));
    for (const part of [1n, 2n, 30n]) {
      if (size(held) > part * 1_000_000n) orders.push({ buys: held < 0n, quantity: size(held) / part, reduce: true });
    }
    for (const order of orders) {
      const quoted = (from: CoinState) => quoteTrade(from, account, { ...order, deposit: 10n * LAMPORTS });
      const [now, quote] = [tend(state), quoted(state)];
      // the money of a very small one is too few units for an average
      if ("error" in now || "error" in quote || quote.quantity < 1_000_000n) continue;
      const { coin, maker } = now.state;
      const [mark, exit, after] = [Number(coin.mark), Number(exitPrice(coin)), quote.state.coin];
      const way = order.buys ? 1 : -1;
      const [band, spread] = [(way * Number(coin.im - coin.mm)) / 1e4, (way * Number(coin.spreadBps)) / 1e4];
      // what the coins cost or bring that the vault trades on the curve for it
      const average = (Number(after.x - coin.x) / Number(coin.y - after.y)) * 1e10;
      const behind = average * (way * (mark - exit) > 0 ? mark / exit : 1);
      let [kind, fair]: [keyof typeof seen, number] = [behind === average ? "average" : "behind", behind];
      if (way * (mark * (1 - band) - fair) > 0) [kind, fair] = ["best", mark * (1 - band)];
      // better than Core's price only if the vault has that money above its margin for the larger side
      const larger = after.longs > after.shorts ? after.longs : after.shorts;
      const rate = Number(after.longs === 0n || after.shorts === 0n ? coin.mm : coin.im) + 20;
      const margin = larger === 0n ? 0 : Math.max(1_000_000, (Number(larger) / 1e6) * mark * (rate / 1e4));
      const spare = Number(maker!.capital + maker!.totalLockedMm) - margin;
      const costs = (Number(quote.quantity) / 1e6) * way * (mark - fair);
      if (Math.abs(costs - Math.max(spare, 0)) < 10) continue; // too close to call with these numbers
      if (costs > 0 && costs > spare) [kind, fair] = ["mark", mark];
      let expected = fair * (1 + spread);
      const isNear = (order.buys ? exit / mark : mark / exit) <= 1 + (4 * Number(coin.step)) / 1e4;
      if (order.reduce && isNear && way * (expected - mark * (1 + band)) > 0) {
        [kind, expected] = ["worst", mark * (1 + band)];
        const paid = Number(coin.relief - after.relief);
        const earned = Number(quote.spread) * (1 - Number(coin.spreadCreatorBps + coin.spreadProtocolBps) / 1e4);
        const relief = Math.max(0, (Number(quote.quantity) / 1e6) * way * (fair - expected));
        assert.ok(Math.abs(paid + earned / 4 - relief) < 5 + relief * 1e-3, `${paid} paid instead of ${relief}`);
        // the least that the coin needs for it is spent to the last unit, and only the part of the new spread is there then
        let [few, least, left] = [-1n, coin.relief, after.relief];
        while (least - few > 1n) {
          const middle = (few + least) / 2n;
          const q = quoted({ ...state, coin: { ...state.coin, relief: middle } });
          if ("error" in q) few = middle;
          else [least, left] = [middle, q.state.coin.relief];
        }
        const parts = [coin.spreadCreatorBps, coin.spreadProtocolBps].map((bps) => (quote.spread * bps) / 10_000n);
        assert.equal(left, (quote.spread - parts[0]! - parts[1]!) / 4n);
      }
      assert.ok(Math.abs(Number(quote.price) / expected - 1) < 2e-4, `${kind}: ${quote.price} instead of ${expected}`);
      assert.ok(Math.abs(Number(quote.impactBps) - Math.abs(average / Number(priceOf(coin)) - 1) * 1e4) < 2);
      seen[kind]++;
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 3 && seen.behind > 20, JSON.stringify(seen));
});

test("largestTrade is the largest", () => {
  let [margin, vault] = [0, 0];
  for (const { coin, account } of pairs) {
    for (const buys of [true, false]) {
      const most = largestTrade(coin, account, buys, 30_000_000n);
      if ("error" in most) continue;
      const quote = (quantity: bigint) => quoteTrade(coin, account, { buys, quantity, deposit: 30_000_000n });
      const held = sizeIn(account, coin.coin.marketId);
      if (most.quantity > 0n) {
        const best = quote(most.quantity);
        assert.ok(!("error" in best) && best.quantity === most.quantity && best.limit === null);
        // a small part of the other side can be refused although a large one is not
        assert.ok((held !== 0n && held < 0n === buys) || !refused(quote(1n + most.quantity / 3n)));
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

test("largestTrade finds the part that somebody can close who cannot close all", () => {
  let found = 0;
  for (const { coin, account } of [...pairs, ...pairsIn(banksOf(/keeper/))]) {
    const held = sizeIn(account, coin.coin.marketId);
    for (const percent of held === 0n ? [] : [100n, 20n]) {
      // most need less money for it
      const capital = (account.portfolio.capital * percent) / 100n;
      const poor = { ...account, portfolio: { ...account.portfolio, capital } };
      const closed = (quantity: bigint) => {
        const quote = quoteTrade(coin, poor, { buys: held < 0n, quantity });
        return "error" in quote ? 0n : quote.quantity;
      };
      if (closed(size(held)) > 0n) continue;
      const parts = [99n, 97n, 94n, 90n, 80n, 60n, 40n, 20n, 10n, 5n, 1n].map((part) => closed((size(held) * part) / 100n));
      const best = parts.find((quantity) => quantity > 0n);
      if (best === undefined) continue;
      const most = largestTrade(coin, poor, held < 0n);
      assert.ok(!("error" in most) && most.quantity >= best && closed(most.quantity) === most.quantity, `${held}: ${best}`);
      found++;
    }
  }
  assert.ok(found > 20, `${found}`);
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
        // what the vault would lose if all longs ended now
        const lacks = (c: typeof coin) => value(c.netLong, c.mark > exitPrice(c) ? c.mark - exitPrice(c) : 0n);
        const [before, after] = [lacks(coin), lacks(sale.state.coin)];
        const nothing = (coin.x * 3n) / 10_000n;
        assert.equal(sale.extra, after > nothing && after > before ? after - (before > nothing ? before : nothing) : 0n);
        if (sale.extra > 0n) extra++;
        else free++;
        if (coin.netLong === 0n || coin.mark <= exitPrice(sale.state.coin)) assert.equal(sale.extra, 0n);
      }
    }
  }
  assert.ok(extra > 20 && free > 50, `${extra} with extra, ${free} without`);
});

test("a buy leaves coins with the vault for the shorts that it leaves without cover", () => {
  let [kept, free] = [0, 0];
  for (const state of [...banks, ...banksOf(/short/)].flatMap((b) => b.coins)) {
    const { coin } = state;
    for (const amount of [coin.x / 1_000n, coin.x / 20n, coin.x]) {
      const buy = quoteBuy(state, amount);
      if ("error" in buy || buy.last) continue;
      const now = buy.state.coin;
      assert.deepEqual([coin.y - now.y, now.stock - coin.stock], [buy.out + buy.kept, buy.kept]);
      // what the vault would lose if all shorts ended now
      const lacks = (c: typeof coin) => value(c.netShort, exitPrice(c) > c.mark ? exitPrice(c) - c.mark : 0n);
      const [before, after] = [lacks(coin), lacks(now)];
      const nothing = (coin.x * 3n) / 10_000n;
      const adds = after - (before > nothing ? before : nothing);
      const worth = (buy.kept * now.x) / now.y;
      assert.ok(adds > 0n ? worth - adds >= 0n && worth - adds <= 1n : buy.kept === 0n, `${adds}, and it keeps ${worth}`);
      if (buy.kept > 0n) kept++;
      else free++;
    }
  }
  assert.ok(kept > 20 && free > 50, `${kept} with kept coins, ${free} without`);
});

test("the last coins of a sale can always be bought, also if the vault would keep all of them", () => {
  let all = 0;
  for (const state of everyCoin.filter(({ coin }) => coin.status === CURVE && coin.netShort > 0n)) {
    const { coin } = state;
    for (const left of [1n, 10n ** 5n]) {
      const y = coin.yEnd + left;
      // one lamport more, and the exit price is a step higher for all shorts
      const coins = y - coin.netShort * SU;
      const next = price((coin.x * coin.y) / y, coins) + 1n;
      const x = (next * coins - 1n) / 10n ** 10n;
      const end = quoteBuy({ ...state, coin: { ...coin, x, y, mark: next / 2n } }, x);
      assert.ok(!("error" in end) && end.last && end.out >= 1n && end.out + end.kept === left);
      if (left > 1n && end.out === 1n) all++;
    }
  }
  assert.ok(all > 20, `${all}`);
});

test("the vault buys back the coins of net shorts that ended in Core, with no more than Core brings for them", () => {
  const ends = { all: 0, money: 0, sale: 0 };
  const over = everyCoin.filter(({ market, coin }) => market?.status === RESOLVED && coin.mark > 0n);
  assert.ok(over.length > 20, `${over.length}`);
  for (const state of [...active, ...over]) {
    const { coin } = state;
    if (coin.netLong > 0n) continue;
    for (const more of [1n, coin.y / SU / 100n, coin.y / SU / 3n]) {
      // the coin still counts contracts that Core has closed already
      const netShort = coin.netShort + more;
      const { coin: now } = ok(tend({ ...state, coin: { ...coin, netShort } }, true)).state;
      const gone = netShort - now.netShort;
      assert.equal(gone, over.includes(state) ? netShort : more, "after the end of a market all of them have ended");
      const [n, money] = [now.stock - coin.stock, (gone * coin.mark) / CONTRACT];
      assert.ok(now.y === coin.y - n && now.x - coin.x <= money, `${now.x - coin.x} of ${money}`);
      if (n === gone * SU) ends.all++;
      else if (n === coin.y - coin.yEnd - 1n) ends.sale++;
      else {
        assert.ok(coin.x * (n + 1n) > money * (coin.y - n - 1n), "one coin more would cost more than that");
        ends.money++;
      }
    }
  }
  assert.ok(Object.values(ends).every((times) => times > 20), JSON.stringify(ends));
});

test("largestSale is the largest", () => {
  let short = 0;
  for (const { coins } of banks) {
    for (const coin of coins) {
      const { aside, y, yEnd, lp, out, stock } = coin.coin;
      for (const cash of [coin.cash, aside + (coin.cash - aside) / 5n]) {
        const state = { ...coin, cash, slot: coin.slot + 2n };
        const most = largestSale(state);
        const held = SUPPLY - (y - yEnd) - lp - out - stock;
        assert.ok(most === 0n || !refused(quoteSale(state, most)));
        if (most === held) continue;
        // 1022: the vault has no more. 1020: all that people hold is too small for a sale
        const errors = most > 0n ? [1022] : [1020, 1022];
        for (const more of [most + 1n, (most + held + 1n) / 2n, held]) {
          const sale = quoteSale(state, more);
          assert.ok("error" in sale && errors.includes(Number(sale.error)), `${more} after ${most}`);
        }
        short++;
      }
    }
  }
  assert.ok(short > 50, `${short}`);
});

test("largestSale is the largest when a larger sale can pay less", () => {
  // coins so small that every amount can be tried, with many more longs than a real one can have
  const real = banks.at(-1)!.coins[0]!.coin;
  let [less, more] = [0, 0];
  for (const y of [300n, 3_000n, 20_000n]) {
    for (const netLong of [1n, 2n, 5n]) {
      for (const percent of [70n, 100n, 180n]) {
        const x = 40n * y;
        const mark = (price(x, y + netLong * SU) * percent) / 100n;
        const sizes = { x, y, yEnd: 0n, lp: 0n, out: 0n, aside: 0n, stock: SUPPLY - y - 1_000n, netLong, netShort: 0n, mark };
        const coin = { ...real, ...sizes, feeBps: 100n, minFee: 5n, market: NOBODY };
        const state: CoinState = { coin, market: null, maker: null, cash: x, slot: 0n };
        const sales = Array.from({ length: 1_000 }, (_, n) => quoteSell(state, BigInt(n + 1)));
        const paid = sales.map((sale) => ("error" in sale ? 0n : sale.paid));
        const top = paid.reduce((a, b) => (a > b ? a : b));
        for (const cash of [top, (top * 998n) / 1_000n, top / 2n, x / 50n]) {
          const works = paid.map((sum) => sum > 0n && sum <= cash);
          const most = works.lastIndexOf(true) + 1;
          assert.equal(largestSale({ ...state, cash }), BigInt(most));
          if (works.slice(works.indexOf(true), most).includes(false)) more++;
        }
        less += paid.filter((sum, n) => sum > 0n && sum < paid[n - 1]!).length;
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
      assert.notEqual(now.price.next, exitPrice(now.state.coin));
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
    for (const order of [true, false].map((buys) => ({ buys, quantity: 300_000n }))) {
      const deposit = depositFor(coin, account, order);
      if (typeof deposit !== "bigint") continue;
      assert.ok(!refused(quoteTrade(coin, account, { ...order, deposit })));
      if (deposit === 0n) continue;
      assert.ok(refused(quoteTrade(coin, account, { ...order, deposit: deposit - 1n })));
      asked++;
    }
  }
  assert.ok(asked > 20, `${asked}`);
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

test("a round trip costs the two spreads if the price has followed the curve at both ends, and more if it has not", () => {
  const seen = { atOnce: 0, gains: 0, calm: 0, late: 0 };
  const deposit = LAMPORTS;
  for (const state of [...banks, ...banksOf(/very many|grown/)].flatMap((b) => b.coins)) {
    for (const buys of [true, false]) {
      const start = tend({ ...state, slot: state.slot + 2n });
      if ("error" in start) continue;
      const opened = quoteTrade(start.state, nobody, { buys, quantity: 100_000_000n, deposit });
      if ("error" in opened || opened.limit) continue;
      const { markPrice: mark, marketId: id, minMm } = opened.state.market!;
      const close = (now: CoinState) => {
        const markets = new Map([[id, now.market!]]);
        const closed = quoteTrade(now, { ...opened.account, markets }, { buys: !buys, quantity: opened.quantity, reduce: true });
        assert.ok(!("error" in closed), "a close");
        assert.equal(sizeIn(closed.account, id), 0n);
        return { cost: deposit - equityOf(closed.account), spreads: opened.spread + closed.spread };
      };
      // the difference to Core's price is lost or won at once
      const paid = deposit - equityOf(opened.account);
      assert.equal(opened.loss, paid);
      assert.ok(size(paid + gainOf(sizeIn(opened.account, id), opened.price, mark)) <= 2n);
      if (paid < 0n) seen.gains++;
      const { initial, maintenance } = marginsOf(opened.account);
      assert.ok(maintenance === minMm ? initial >= maintenance : initial > maintenance);
      // a price is rounded to a lamport for each of the 100 contracts
      const atOnce = close(opened.state);
      assert.ok(atOnce.cost > atOnce.spreads + 300n);
      seen.atOnce++;
      const { coin } = start.state;
      const isBehind = buys ? coin.mark > exitPrice(coin) : coin.mark < exitPrice(coin);
      for (let now = opened.state; ; ) {
        const then = tend({ ...now, slot: now.slot + 2n });
        if ("error" in then || !then.price || then.waits) break;
        now = then.state;
        if (then.price.next !== exitPrice(now.coin)) continue;
        const { cost, spreads } = close(now);
        assert.ok(isBehind ? cost > spreads : size(cost - spreads) <= 300n, `${cost}, and the spreads are ${spreads}`);
        seen[isBehind ? "late" : "calm"]++;
        break;
      }
    }
  }
  assert.ok(Math.min(...Object.values(seen)) > 0 && seen.calm > 50, JSON.stringify(seen));
});

test("prices and sizes for a slippage", () => {
  assert.equal(worstPrice(30_000n, true, 200n), 30_600n);
  assert.equal(worstPrice(30_000n, false, 200n), 29_400n);
  assert.equal(worstPrice(1n, false, 200n), 1n);
  assert.equal(worstPrice(MAX_PRICE, true, 200n), MAX_PRICE);
  assert.equal(sizeOf(3_000_000n, 30_000n), 100_000_000n);
  assert.equal(sizeOf(3_000_000n, 0n), 0n);
});
