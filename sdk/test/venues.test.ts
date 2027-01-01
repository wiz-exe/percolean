/** A coin with two pools: a trade goes to the one that gives more, and `level` earns what lies between them. */
import assert from "node:assert/strict";
import { after, before, describe, test } from "node:test";
import {
  type Desk,
  type Keypair,
  LAMPORTS,
  MOST_BYTES,
  type PublicKey,
  type Refused,
  SOL_MINT,
  actions,
  amountFor,
  bytesOf,
  closeTokens,
  createTokens,
  largestTrade,
  quoteBuy,
  quoteSale,
  raydium,
  readDesk,
  simulate,
  unwrap,
  venues,
  wrap,
} from "../src/index.ts";
import { type Bank, act, startBank } from "./bank.ts";
import { launched, move, ok, randoms, skip } from "./moved.ts";

const SOL = LAMPORTS;
const COIN = 1_000_000n;
const SIGNATURE = 5_000n;
/** What a token account holds on mainnet. */
const RENT = 754_475n;

/** What each pool gives on its own. 0: it refuses. */
const given = (quote: { out: bigint } | { paid: bigint } | Refused) => {
  return "out" in quote ? quote.out : "paid" in quote ? quote.paid : 0n;
};
const both = {
  buy: ({ state, raydium: pool }: Desk, budget: bigint) => ({
    curve: given(quoteBuy(state, amountFor(state.coin, budget))),
    raydium: given(raydium.quoteIn(pool!, budget)),
  }),
  sell: ({ state, raydium: pool }: Desk, coins: bigint) => {
    const sale = quoteSale(state, coins);
    return { curve: given("error" in sale ? sale : sale.quote), raydium: given(raydium.quoteOut(pool!, coins)) };
  },
};

/** The most that a round trip brings with one of many budgets up to `most`, whichever pool comes first. */
function bestTrip(desk: Desk, most: bigint): bigint {
  const gains = Array.from({ length: 1_000 }, (_, n) => (most * BigInt(n + 1)) / 1_000n).flatMap((budget) => {
    const bought = both.buy(desk, budget);
    return [both.sell(desk, bought.curve).raydium - budget, both.sell(desk, bought.raydium).curve - budget];
  });
  return gains.reduce((a, b) => (a > b ? a : b));
}

describe("a coin with two pools", { skip }, () => {
  let bank: Bank;
  let [ann, bob]: Keypair[] = [];
  let mint: PublicKey;
  const desk = (user: Keypair, since?: number) => readDesk(bank.connection, bank.at, mint, user.publicKey, since);
  const done = async (user: Keypair, action: actions.Action | Refused) => desk(user, (await act(bank, user, action)).slot);
  /** Trades of `ann` in one of the pools, which move its price away from the other one. */
  const buyOnCurve = async (amount: bigint) => done(ann!, actions.buy(bank.at, await desk(ann!), { amount, slippageBps: 0n }));
  const sellOnCurve = async (amount: bigint) => done(ann!, actions.sell(bank.at, await desk(ann!), { amount, slippageBps: 0n }));
  const sellOnRaydium = async (amount: bigint) => {
    const { raydium: pool, trader } = await desk(ann!);
    const sale = raydium.swap(bank.at, { pool: pool!, user: trader.user, buys: false, amount, least: 0n });
    const [made, closed] = [wrap(bank.at, { ...trader, amount: 0n }), unwrap(bank.at, { ...trader, amount: null })];
    await done(ann!, { instructions: [...made, sale, ...closed] });
  };
  /** Takes what lies between the two pools, until nothing is left. */
  const even = async (user: Keypair) => {
    for (let order; (order = venues.level(bank.at, await desk(user))); ) await done(user, order);
  };

  before(async () => {
    bank = await startBank();
    [ann, bob] = [await bank.user(1_000), await bank.user(300)];
    mint = await move(bank, ann);
    // with a long open, a large sale on the curve pays something extra, and the vault's money is not all at hand
    const now = await desk(ann);
    const { quantity } = ok(largestTrade(now.state, now.trader.account, true, 3n * SOL));
    await done(ann, actions.trade(bank.at, now, { buys: true, quantity, deposit: 3n * SOL, slippageBps: 100n }));
  });
  after(() => bank.stop());

  test("before the move there is only the curve, and its last buy can bring the move with it", async () => {
    const now = await launched(bank, ann!);
    const { config: move } = bank;
    const buy = (budget: bigint, more: Partial<venues.BuyOrder> = {}) => {
      return ok(venues.bestBuy(bank.at, now, { budget, slippageBps: 0n, ...more }));
    };
    const [first, last] = [buy(SOL, { move }), buy(81n * SOL, { move })];
    assert.deepEqual([first.venue, first.last, first.moves], ["curve", false, false]);
    assert.deepEqual([last.venue, last.last, last.moves], ["curve", true, true]);
    assert.equal(buy(81n * SOL).moves, false);
    assert.equal(venues.level(bank.at, now), null);
  });

  test("each trade is made where it gives more, and the wallet has exactly that", async () => {
    const { random, any } = randoms(5);
    const count = { curve: 0, raydium: 0, refused: 0 };
    let now = await desk(bob!);
    for (let n = 0; n < 120; n++) {
      const buys = now.coins === null || random(2) === 0;
      const amount = any(buys ? now.trader.lamports / 8n : now.coins!);
      const offers = both[buys ? "buy" : "sell"](now, amount);
      const most = offers.curve > offers.raydium ? offers.curve : offers.raydium;
      const order = buys
        ? venues.bestBuy(bank.at, now, { budget: amount, slippageBps: 0n })
        : venues.bestSell(bank.at, now, { amount, slippageBps: 0n });
      const what = `${n}: ${buys ? "buy" : "sell"} ${amount}`;
      if ("error" in order) {
        assert.deepEqual([order.error, most], [1020, 0n], what);
        count.refused++;
        continue;
      }
      assert.equal(offers[order.venue], most, what);
      assert.equal(order.least, most, what);
      const next = await done(bob!, order);
      const [sol, coins] = [next.trader.lamports - now.trader.lamports + SIGNATURE, next.coins! - (now.coins ?? 0n)];
      if ("out" in order) assert.deepEqual([sol, coins], [-order.pays - (now.coins === null ? RENT : 0n), order.out], what);
      else assert.deepEqual([sol, coins], [order.paid, -amount], what);
      assert.ok(!("pays" in order) || order.pays <= amount, what);
      assert.equal(next.trader.wrapped, null, "no account for SOL stays behind");
      count[order.venue]++;
      now = next;
    }
    assert.ok(count.curve > 10 && count.raydium > 50 && count.refused > 0, JSON.stringify(count));
  });

  test("an account for SOL that was there before keeps what it had", async () => {
    const { publicKey: user } = bob!;
    let now = await done(bob!, { instructions: wrap(bank.at, { user, wrapped: null, amount: 1_234_567n }) });
    const check = async (order: (venues.BuyAt | venues.SellAt) & actions.Action) => {
      assert.equal(order.venue, "raydium");
      now = await done(bob!, order);
      assert.equal(now.trader.wrapped, 1_234_567n);
    };
    await check(ok(venues.bestBuy(bank.at, now, { budget: 20n * SOL, slippageBps: 0n })));
    await check(ok(venues.bestSell(bank.at, now, { amount: now.coins! / 2n, slippageBps: 0n })));
    await done(bob!, { instructions: [closeTokens(bank.at, { owner: user, mint: SOL_MINT })] });
  });

  test("somebody who has spent all his SOL can sell again", async () => {
    const cat = await bank.user(3);
    const seen = await desk(cat);
    await done(cat, venues.bestBuy(bank.at, seen, { budget: actions.mostToBuy(seen), slippageBps: 0n }));
    await sellOnCurve(5_000_000n * COIN);
    const now = await desk(cat);
    assert.ok(now.trader.lamports < 2_000_000n);
    const sale = ok(venues.bestSell(bank.at, now, { amount: now.coins!, slippageBps: 0n }));
    assert.equal(sale.venue, "raydium");
    const end = await done(cat, sale);
    assert.equal(end.trader.lamports, now.trader.lamports + sale.paid - SIGNATURE);
  });

  test("what stops a trade, and what only keeps it away from Raydium", async () => {
    const now = await desk(bob!);
    const { trader, raydium: pool } = now;
    const buy = (other: Partial<Desk>, budget = 20n * SOL) => venues.bestBuy(bank.at, { ...now, ...other }, { budget, slippageBps: 0n });
    const sell = (other: Partial<Desk>, amount = now.coins!) => venues.bestSell(bank.at, { ...now, ...other }, { amount, slippageBps: 0n });
    const venueOf = (order: { venue: venues.Venue } | Refused) => ok(order).venue;
    assert.deepEqual([venueOf(buy({})), venueOf(sell({}))], ["raydium", "raydium"]);
    for (const other of [{ raydium: null }, { raydium: { ...pool!, isOpen: false } }, { foreign: [SOL_MINT] }]) {
      assert.deepEqual([venueOf(buy(other)), venueOf(sell(other))], ["curve", "curve"]);
    }
    const has = (lamports: bigint, wrapped: bigint | null = null) => ({ trader: { ...trader, lamports, wrapped } });
    assert.deepEqual(buy({ foreign: [mint] }), { error: "ForeignAccount" });
    assert.deepEqual(buy(has(20n * SOL - 1n)), { error: "InsufficientFunds" });
    assert.deepEqual(buy(has(20n * SOL + RENT - 1n)), { error: "InsufficientFundsForRent" });
    assert.deepEqual(buy(has(20n * SOL + RENT)), { error: "InsufficientFundsForFee" });
    assert.deepEqual(sell({}, now.coins! + 1n), { error: 1 });
    assert.equal(venueOf(sell(has(RENT + 99_999n))), "curve", "the coin's own pool pays without a token account");
    assert.equal(venueOf(sell(has(RENT + 100_000n))), "raydium");
    assert.equal(venueOf(sell(has(SIGNATURE, 0n))), "raydium");
  });

  test("level earns the most that lies between the two pools, and leaves nothing that pays", async () => {
    const cat = await bank.user(200);
    const moves = [
      ...[1n, 3n, 9n].map((sol) => () => buyOnCurve(sol * SOL)),
      ...[4n, 8n, 20n].map((millions) => () => sellOnCurve(millions * 1_000_000n * COIN)),
    ];
    await even(cat);
    for (const [n, make] of moves.entries()) {
      await make();
      const now = await desk(cat);
      // the account for the coin is there in the second half
      assert.equal(now.coins, n < 3 ? null : 0n);
      const order = venues.level(bank.at, now);
      assert.ok(order, `${n}: a gap`);
      const most = bestTrip(now, 30n * SOL);
      assert.ok(order.gain + SIGNATURE >= most, `${n}: ${order.gain} of ${most}`);
      assert.ok(bytesOf(order.instructions, cat.publicKey) <= MOST_BYTES);
      const next = await done(cat, order);
      assert.equal(next.trader.lamports - now.trader.lamports, order.gain);
      assert.deepEqual([next.coins, next.trader.wrapped], [now.coins, null]);
      assert.equal(venues.level(bank.at, next), null);
      assert.ok(bestTrip(next, 5n * SOL) <= SIGNATURE, `${n}: what is left`);
      if (n === 2) await done(cat, { instructions: [createTokens(bank.at, { owner: cat.publicKey, mint })] });
    }
  });

  test("when somebody was faster level fails as soon as it would lose, and not much earlier", async () => {
    const { random } = randoms(3);
    const cat = await bank.user(200);
    /** The part of the gain that was left, where it went through. */
    const left: number[] = [];
    let refused = 0;
    for (let n = 0; n < 24; n++) {
      await even(cat);
      // the last sale of `level` is on the curve if somebody has bought there, else on Raydium
      const isDear = n % 2 === 0;
      await (isDear ? buyOnCurve(2n * SOL) : sellOnCurve(5_000_000n * COIN));
      const now = await desk(cat);
      const order = venues.level(bank.at, now)!;
      // up to a tenth of what the pool has
      const other = ((isDear ? now.state.coin.y : now.raydium!.coins) * BigInt(1 + random(1_000))) / 10_000n;
      await (isDear ? sellOnCurve(other) : sellOnRaydium(other));
      const { failure } = await simulate(bank.connection, order.instructions, { payer: cat.publicKey });
      if (failure) {
        assert.equal(failure.code, isDear ? 1021 : 6005, failure.sentence);
        refused++;
        continue;
      }
      const gain = (await done(cat, order)).trader.lamports - now.trader.lamports;
      assert.ok(gain >= 0n, `${n}: ${gain} of ${order.gain}`);
      left.push(Number(gain) / Number(order.gain));
    }
    assert.ok(left.length > 4 && refused > 4, `${left.length} and ${refused}`);
    assert.ok(Math.min(...left) < 0.3, `it gives up too early: ${left}`);
  });

  test("level does nothing when nothing is to be earned", async () => {
    const cat = await bank.user(200);
    await sellOnCurve(5_000_000n * COIN);
    const now = await desk(cat);
    const gainOf = (other: Partial<Desk>, costs?: bigint) => venues.level(bank.at, { ...now, ...other }, costs)?.gain ?? null;
    const gain = gainOf({})!;
    assert.ok(gain > 0n);
    // the priority fee of the sender counts, up to the point where nothing is left
    assert.equal(gainOf({}, 105_000n), gain - 100_000n);
    assert.deepEqual([gainOf({}, gain + SIGNATURE), gainOf({}, gain + SIGNATURE - 1n)], [null, 1n]);
    const closed = { ...now.raydium!, isOpen: false };
    for (const other of [{ raydium: null }, { raydium: closed }, { foreign: [SOL_MINT] }, { foreign: [mint] }]) {
      assert.equal(gainOf(other), null);
    }
    assert.equal(gainOf({ trader: { ...now.trader, lamports: 2_000_000n } }), null);
    // with little money it takes a part
    const few = gainOf({ trader: { ...now.trader, lamports: SOL / 10n } })!;
    assert.ok(few > 0n && few < gain);
    assert.equal(venues.level(bank.at, await done(cat, venues.level(bank.at, now)!)), null);
    // and so it does if the vault cannot pay for more at this moment
    await buyOnCurve(5n * SOL);
    const dear = await desk(cat);
    const gainWith = (cash: bigint) => venues.level(bank.at, { ...dear, state: { ...dear.state, cash } })!.gain;
    const part = gainWith(SOL / 2n);
    assert.ok(part > 0n && part < gainWith(dear.state.cash));
  });
});
