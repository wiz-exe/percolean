import assert from "node:assert/strict";
import { test } from "node:test";
import { inspect } from "node:util";
import {
  CURVE,
  decodeConfig,
  eventOf,
  isTrade,
  NOBODY,
  type PadEvent,
  POOL,
  priceOf,
  PublicKey,
  type Seen,
  SUPPLY,
  type Traded,
} from "percolean-sdk";
import { bank, records, stories } from "../../../sdk/test/vectors.ts";
import { exact, sol, valueOf } from "./format.ts";
import { fillsOf, pointsOf, rowOf, termsOf, tradesOf } from "./rows.ts";

/// States and events as the real programs have written them.

const config = decodeConfig(records.find((r) => r.kind === "Config")!.data);
const NAME = { mint: "", name: "Coin", symbol: "COIN" };

const events: Seen[] = stories
  .flatMap((s) => s.steps)
  .flatMap((step) => step.events)
  .flatMap((numbers) => {
    const event = eventOf(numbers.map((n) => BigInt(String(n).replace(/n$/, ""))), NOBODY);
    return event ? [event] : [];
  })
  .map((event: PadEvent, n) => ({ ...event, coin: NOBODY, signature: `s${n}`, index: 0, slot: n, time: 1_000 + n }) as Seen);

test("a coin of the list", () => {
  const states = stories.flatMap((s) => s.states.filter((_, n) => n % 40 === 0).map(bank)).flatMap((b) => b.coins);
  assert.ok(states.length > 20, `${states.length}`);
  for (const state of states) {
    const row = rowOf(state, NAME, config, 5);
    assert.equal(row.value, valueOf(priceOf(state.coin)));
    assert.ok(row.sold >= 0 && row.sold <= 1, `${row.sold}`);
    assert.equal(row.stage === "curve", row.sold < 1);
    if (row.stage === "curve") {
      assert.ok(row.raised >= 0n && row.raised < row.goal, `${row.raised} of ${row.goal}`);
      assert.equal(sol(row.goal), "80 SOL");
    }
    assert.ok([2, 3, 5].includes(row.leverage));
    assert.equal(row.closed, state.maker === null || state.market?.status !== 0);
    assert.ok(row.longs.open >= 0n && row.shorts.open >= 0n && row.longs.room >= 0n && row.shorts.room >= 0n);
    assert.equal(row.launched, 5);
  }
});

test("where a coin is traded", () => {
  const state = bank(stories[0]!.states.at(-1)!).coins[0]!;
  const stageOf = (coin: object) => rowOf({ ...state, coin: { ...state.coin, ...coin } }, NAME, config).stage;
  const pool = new PublicKey(new Uint8Array(32).fill(7));
  assert.equal(stageOf({ status: CURVE, aside: 0n, pool: NOBODY }), "curve");
  assert.equal(stageOf({ status: POOL, aside: 60n, pool: NOBODY }), "waiting");
  assert.equal(stageOf({ status: POOL, aside: 0n, pool }), "raydium");
  // Raydium took none for a week, and the coin has kept all of it
  assert.equal(stageOf({ status: POOL, aside: 0n, pool: NOBODY }), "pool");
});

test("trades are shown newest first, and nothing but trades", () => {
  const rows = tradesOf(events);
  assert.ok(rows.length > 50, `${rows.length}`);
  assert.ok(rows.length < events.length);
  for (let n = 1; n < rows.length; n++) assert.ok(rows[n]!.time! < rows[n - 1]!.time!);
  for (const row of rows) assert.ok(row.value > 0n && row.coins > 0n && row.money >= 0n, inspect(row));
});

test("the chart follows the price after every event", () => {
  const points = pointsOf(events);
  assert.ok(points.length > 50);
  for (let n = 1; n < points.length; n++) assert.ok(points[n]!.time >= points[n - 1]!.time);
  for (const p of points) assert.ok(p.value > 0 && p.volume >= 0 && Number.isFinite(p.value));
});

test("a block without a time yet is as late as the one before it", () => {
  const [a, b] = events.filter((e): e is Seen<Traded> => isTrade(e) && e.after > 0n);
  const points = pointsOf([{ ...a!, time: 77 }, { ...b!, time: null }]);
  assert.deepEqual(points.map((p) => p.time), [77, 77]);
  assert.equal(pointsOf([{ ...b!, time: null }]).length, 0);
  // the list says nothing, and not that it was in 1970
  assert.equal(tradesOf([{ ...b!, time: null }])[0]!.time, undefined);
});

test("an event that cannot be shown takes nothing else with it", () => {
  const [a, b] = events.filter((e): e is Seen<Traded> => isTrade(e) && e.after > 0n && !["buy", "sell"].includes(e.kind));
  // what is left of a transaction that somebody has written to break the page
  const nothing = { who: undefined, coin: undefined, price: undefined, after: undefined };
  const mixed = [a!, { ...a!, ...nothing } as unknown as Seen<Traded>, b!];
  assert.deepEqual(tradesOf(mixed), tradesOf([a!, b!]));
  assert.deepEqual(pointsOf(mixed), pointsOf([a!, b!]));
  assert.deepEqual(fillsOf(mixed, NOBODY.toBase58()), fillsOf([a!, b!], NOBODY.toBase58()));
});

test("longs and shorts as fills", () => {
  const trades = events.filter((e): e is Seen<Traded> => isTrade(e) && !["buy", "sell"].includes(e.kind));
  const fills = fillsOf(trades, NOBODY.toBase58());
  assert.equal(fills.length, trades.length);
  assert.equal(fillsOf(trades, "another").length, 0);
  trades.reverse().forEach((e, n) => assert.equal(fills[n]!.size > 0n, e.kind === "long" || e.kind === "close short"));
});

test("what every coin has in common", () => {
  const terms = Object.fromEntries(termsOf({ ...config, feeBps: 100n, feeCreatorBps: 5_000n }).map((l) => [l.name, l.value]));
  assert.deepEqual(terms, {
    Coins: exact(SUPPLY),
    "Sold on the curve": "75%",
    "Sold out at": "80 SOL",
    "Pool on Raydium": "15%",
    "Its own pool": "4.9%",
    "Backs longs and shorts": "5%",
    "Fee of a trade": "1%",
    "Yours of it": "0.5%",
  });
});
