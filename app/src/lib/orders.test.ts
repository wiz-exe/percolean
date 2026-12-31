import assert from "node:assert/strict";
import { test } from "node:test";
import { type Account, type CoinState, emptyPortfolio, largestSale, leverageOf, NOBODY, quoteBuy, quoteSell, quoteTrade, sizeIn, SU, tend, value } from "percolean-sdk";
import { bank, stories } from "../../../sdk/test/vectors.ts";
import { answer, type Answer, freeOf, mostFor, partOf, positionRow, sidesOf, type Table } from "./orders.ts";

/// The states are recorded from the real programs, so an answer is right if the SDK, which computes as they do, accepts its plan.

const USD = 1_000_000n;
const NOTHING: Account = { portfolio: emptyPortfolio(NOBODY, NOBODY), markets: new Map() };

/// Every seventh state of the random histories: each coin with some of the users, and with somebody new.
const desks: Table[] = stories
  .filter((s) => /coin|side/.test(s.title))
  .flatMap((s) => s.states.filter((_, n) => n % 7 === 0).map(bank))
  .flatMap(({ coins, folios }, n) => {
    const markets = new Map(coins.flatMap(({ market }) => (market ? [[market.marketId, market] as const] : [])));
    const users = folios.filter((_, i) => i % 3 === n % 3).flatMap((portfolio) => (portfolio ? [{ portfolio, markets }] : []));
    return coins.flatMap((coin): Table[] => {
      const state: CoinState = { ...coin, slot: coin.slot + 2n };
      return [NOTHING, ...users].map((account) => ({ symbol: "COIN", state, account, usdc: 1_000_000n * USD, coins: 10_000_000n * USD }));
    });
  });
assert.ok(desks.length > 200, `${desks.length}`);

const sides = ["long", "short"] as const;
const isOpen = ({ state }: Table) => state.market?.status === 0 && state.maker !== null;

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
        for (const amount of [1n * USD, 30n * USD, 5_000n * USD]) {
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
  assert.ok(seen.plans > 400 && seen.cut > 100 && seen.refused > 10, JSON.stringify(seen));
});

test("the button for the most fills all that still fits, and one cent less does not", () => {
  let seen = 0;
  for (const { state } of desks.filter((d) => isOpen(d) && d.account === NOTHING).filter((_, n) => n % 3 === 0)) {
    const desk: Table = { symbol: "COIN", state, account: NOTHING, usdc: 1_000_000n * USD, coins: 0n };
    for (const action of sides) {
      const rooms = sidesOf(state)[action === "long" ? "longs" : "shorts"];
      if (rooms.room < USD) continue;
      for (let leverage = 1; leverage <= leverageOf(state.coin); leverage++) {
        const at = (amount: bigint) => answer(desk, { action, amount, leverage, slippage: 200 });
        const most = mostFor(desk, action, leverage);
        const [a, more, less] = [at(most), at(most * 2n), at(most - most / 100n - 10_000n)];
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

test("buy and sell say what the program pays", () => {
  for (const desk of desks) {
    const buy = answer(desk, { action: "buy", amount: 25n * USD, leverage: 1, slippage: 200 });
    if (buy.plan) {
      assert.ok(buy.plan.kind === "buy");
      const q = quoteBuy(desk.state, buy.plan.amount);
      assert.ok(!("error" in q) && q.pays <= 25n * USD);
    }
    const sell = answer(desk, { action: "sell", amount: 1_000n * USD, leverage: 1, slippage: 200 });
    if (sell.plan) assert.ok(!("error" in quoteSell({ ...desk.state, cash: 1n << 60n }, 1_000n * USD)));
  }
  assert.equal(answer(desks[0]!, { action: "buy", amount: 5n, leverage: 1, slippage: 200 }).blocked, "Amount too small");
  assert.equal(answer({ ...desks[0]!, usdc: 4n * USD }, { action: "buy", amount: 5n * USD, leverage: 1, slippage: 200 }).blocked, "Not enough USDC");
});

test("a sale that is too large for now becomes the largest that works", () => {
  const seen = { cut: 0, none: 0 };
  for (const { state } of desks.filter((d) => isOpen(d) && d.account === NOTHING)) {
    // What a holder of nearly everything meets while the money of the curve backs longs and shorts.
    for (const cash of [state.cash, state.cash / 3n, 0n]) {
      const desk: Table = { symbol: "COIN", state: { ...state, cash }, account: NOTHING, usdc: 0n, coins: 1n << 60n };
      const most = largestSale(desk.state);
      const a = answer(desk, { action: "sell", amount: most + 50_000n * USD, leverage: 1, slippage: 200 });
      if (a.blocked === "Too much for now") {
        assert.equal(most, 0n);
        assert.ok(a.note);
        seen.none++;
      } else if (a.note && a.plan) {
        assert.ok(a.plan.kind === "sell" && a.plan.amount === most && a.order.amount === most);
        const back = tend(desk.state, true);
        const paid = [desk.state, ...("error" in back ? [] : [back.state])].some((s) => !("error" in quoteSell(s, most)));
        assert.ok(paid);
        seen.cut++;
      }
    }
  }
  assert.ok(seen.cut > 10, JSON.stringify(seen));
});

test("a part of a position", () => {
  assert.equal(partOf(1_000n, 25), 250n);
  assert.equal(partOf(-1_000n, 50), 500n);
  assert.equal(partOf(1_000n, 100), undefined);
  assert.equal(partOf(1n, 25), 1n);
});

test("a position is shown as Core has it", () => {
  let shown = 0;
  for (const { state, account } of desks) {
    if (!state.market) continue;
    const { marketId, markPrice } = state.market;
    const size = sizeIn(account, marketId);
    const row = positionRow({ mint: "", name: "Coin", symbol: "COIN" }, account, marketId, markPrice);
    assert.equal(row === undefined, size === 0n);
    if (!row) continue;
    shown++;
    assert.equal(row.side, size > 0n ? "long" : "short");
    assert.equal(row.coins, (size < 0n ? -size : size) * SU);
    assert.equal(row.gain, 0n);
  }
  assert.ok(shown > 50, `${shown}`);
});

test("the free money of an account is never below nothing", () => {
  for (const { account } of desks) assert.ok(freeOf(account) >= 0n);
});
