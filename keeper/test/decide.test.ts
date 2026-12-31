/**
 * The decisions of the keeper on recorded states of both programs. The replay applies them as the programs would, and the tests of
 * the SDK show that it computes exactly what they do.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  ACTIVE,
  type CoinState,
  FLAT,
  MOST_BYTES,
  type Market,
  NOBODY,
  type Portfolio,
  PublicKey,
  RESOLVED,
  type Tended,
  type Trader,
  WIND_DOWN,
  bytesOf,
  claimOf,
  emptyPortfolio,
  equityOf,
  isTakeable,
  priceOf,
  tend,
} from "../../sdk/src/index.ts";
import { positionIn, resultOf, under, withPrice } from "../../sdk/src/engine.ts";
import { type Program, Replay, isComputed } from "../../sdk/test/replay.ts";
import { type Bank, type Story, at, bank, stories } from "../../sdk/test/vectors.ts";
import { type Deed, type Folio, type Look, apart, deeds } from "../decide.ts";

const keyOf = (n: number) => new PublicKey(new Uint8Array(32).fill(n));
const KEEPER = keyOf(7);

const folioOf = new Map(stories.flatMap((s) => s.users).map((user) => [user, at.portfolio(new PublicKey(user))]));
const OWN = at.portfolio(KEEPER);

/** What the keeper sees. His own portfolio is the last one of the bank. */
function lookAt({ coins, folios, slot }: Bank, addresses: readonly PublicKey[], user = KEEPER): Look {
  const own = folios.at(-1) ?? null;
  const portfolio = own ?? emptyPortfolio(at.dex, user);
  const held = coins.filter((c) => c.market && portfolio.positions.some((p) => p.marketId === c.market!.marketId));
  const keeper: Trader = {
    ...{ user, exists: own !== null, slot, lamports: 10n ** 10n, usdc: 10n ** 12n },
    account: { portfolio, markets: new Map(held.map((c) => [c.market!.marketId, c.market!])) },
    mints: new Map(held.map((c) => [c.market!.marketId, c.coin.mint])),
  };
  const users = folios.flatMap((folio, n) => (folio ? [{ address: addresses[n]!, portfolio: folio }] : []));
  const vaults = coins.flatMap((c) => (c.maker ? [{ address: c.coin.maker, portfolio: c.maker }] : []));
  return { at, coins, folios: [...users, ...vaults], keeper };
}

/** The addresses and a state of a story, with a keeper who has no portfolio yet. */
function sceneOf(story: Story, state: Story["states"][number]): { addresses: PublicKey[]; first: Bank } {
  const first = bank(state);
  const addresses = [...story.users.map((user) => folioOf.get(user)!), OWN];
  return { addresses, first: { ...first, folios: [...first.folios, null] } };
}

const callsOf = (deed: Deed) => {
  return deed.instructions.map(({ programId, keys, data }) => {
    const program: Program = programId.equals(at.pad) ? "pad" : "core";
    return { program, data, keys: keys.map((key) => key.pubkey.toBase58()), name: `${program} ${data[0]}` };
  });
};
const namesOf = (deed: Deed) => callsOf(deed).map((call) => call.name);
/** Everything that this deed changes, but for the portfolios that it settles and their markets. */
const writtenBy = (deed: Deed) => {
  const others = deed.instructions.filter((_, n) => !["core 10", "core 12"].includes(namesOf(deed)[n]!));
  const keys = others.flatMap((one) => one.keys.filter((key) => key.isWritable).map((key) => String(key.pubkey)));
  return [...new Set(keys)].filter((key) => ![at.coreVault, KEEPER].map(String).includes(key));
};

const later = (b: Bank): Bank => ({
  ...{ slot: b.slot + 2n, folios: b.folios },
  coins: b.coins.map((c) => ({ ...c, slot: c.slot + 2n })),
});

/** What a `tend` alone would do. */
function tended(state: CoinState): Tended {
  const after = tend(state);
  assert.ok(!("error" in after));
  return after;
}
const isFar = (a: bigint, b: bigint) => (a > b ? a - b : b - a) * 1000n > a;
const isAway = ({ coin, market }: CoinState) => isFar(market!.markPrice, priceOf(coin));
const owed = ({ market }: CoinState) => under(market!.totalPosPnl, market!.realizedPool);

const wealth = (look: Look) => equityOf(look.keeper.account);
const paidIn = (deed: Deed) => {
  const deposit = callsOf(deed).find(({ name }) => name === "core 6");
  return deposit ? new DataView(deposit.data.buffer).getBigUint64(1, true) : 0n;
};

const EVERY = 13;
/** Some states of a story, all of them with open markets. States that follow each other have almost the same future. */
function* scenesOf(n: number) {
  const story = stories[n]!;
  for (let k = n % EVERY; k < story.states.length; k += EVERY) {
    const scene = sceneOf(story, story.states[k]!);
    if (scene.first.coins.every((c) => !c.market || c.market.status === ACTIVE)) yield { k, ...scene };
  }
}

/**
 * One look after the other, and what is due in it. Everything that the keeper sends is accepted, and at some time there is nothing
 * left to do. It ends earlier if a market has ended, because the replay does not compute the steps behind that.
 */
function* rounds(addresses: readonly PublicKey[], first: Bank): Generator<{ look: Look; due: Deed[] }> {
  const names = addresses.map(String);
  let now = first;
  let quiet = false;
  for (let round = 0; round < 200; round++) {
    const look = lookAt(now, addresses);
    const due = apart(deeds(look), [], look);
    yield { look, due };
    if (due.length === 0 && quiet) return;
    quiet = due.length === 0;
    const written = due.flatMap(writtenBy);
    assert.equal(new Set(written).size, written.length, "no account is written by two of them");
    const replay = new Replay(names, now);
    for (const deed of due) {
      assert.ok(bytesOf(deed.instructions, KEEPER) <= MOST_BYTES);
      const calls = callsOf(deed);
      if (calls.some(({ program, data }) => !isComputed(program, data[0]!))) return;
      const before = wealth(lookAt(replay.bank, addresses));
      try {
        for (const { program, data, keys } of calls) replay.run(program, data, keys);
      } catch (problem) {
        assert.fail(`${deed.name}: ${deed.why}: ${problem}`);
      }
      const after = wealth(lookAt(replay.bank, addresses));
      if (deed.name.startsWith("take over")) assert.ok(after > before + paidIn(deed), "a takeover earns money");
    }
    now = later(replay.bank);
  }
  assert.fail(`still due: ${deeds(lookAt(now, addresses)).map((deed) => `${deed.name}: ${deed.why}`).join("; ")}`);
}

const seen = { steps: 0, stepsBehindLosers: 0, rests: new Set<string | null>() };

/** SPEC 6.9, step 5: only the size of the positions and the money of the vault keep a price where it is. Losers are settled. */
function takesStep(before: CoinState, after: CoinState): void {
  if (before.market?.status !== ACTIVE || after.market?.status !== ACTIVE || !isAway(before)) return;
  const { price, waits } = tended(before);
  if (!price || waits === "size" || waits === "money") return;
  assert.notEqual(after.market.markPrice, before.market.markPrice, `the price stands still, it waits for ${waits}`);
  seen.steps++;
  if (waits === "losers") seen.stepsBehindLosers++;
}

for (const [n, story] of stories.entries()) {
  test(`${story.title}: every state comes to rest`, () => {
    for (const { k, addresses, first } of scenesOf(n)) {
      const looks = [...rounds(addresses, first)];
      // with more coins somebody who is taken over in one of them holds up the others for a round
      if (first.coins.length === 1) {
        for (const [i, { look }] of looks.slice(1).entries()) takesStep(looks[i]!.look.coins[0]!, look.coins[0]!);
      }
      const { look: end, due } = looks.at(-1)!;
      if (due.length > 0) continue;
      for (const one of end.coins) if (one.market && isAway(one)) seen.rests.add(tended(one).waits);
      const markets = new Map(end.coins.flatMap((c) => (c.market ? [[c.market.marketId, c.market]] : [])));
      const users = end.folios.slice(0, -end.coins.length);
      for (const { portfolio } of users) {
        const short = portfolio.positions.filter((p) => isTakeable({ portfolio, markets }, p.marketId));
        assert.equal(short.length, 0, `state ${k}: ${portfolio.owner}`);
      }
    }
  });
}

test("prices have waited, and gone on behind losers", () => {
  assert.deepEqual([...seen.rests].sort(), ["money", "size"]);
  assert.ok(seen.steps > 1_000 && seen.stepsBehindLosers > 5, `${seen.steps} steps, ${seen.stepsBehindLosers} behind losers`);
});

test("a tend is due when it changes something, and only then", () => {
  const count = { something: 0, nothing: 0 };
  const books = ({ coin: c }: CoinState) => [c.netLong, c.netShort, c.longs, c.shorts].join();
  for (const story of stories) {
    for (const state of story.states) {
      const { addresses, first } = sceneOf(story, state);
      const look = lookAt(later(first), addresses);
      const due = deeds(look);
      for (const one of look.coins) {
        const { coin, market: m, maker, cash, slot } = one;
        if (!m || !maker) continue;
        const { state: after } = tended(one);
        const isOld = m.status === ACTIVE && slot > m.lastOracleSlot + m.maxStaleness / 2n;
        const moves = isFar(m.markPrice, after.market!.markPrice) || after.cash !== cash || books(after) !== books(one);
        const address = String(at.of(coin.mint).coin);
        const mine = due.filter((deed) => callsOf(deed).some(({ name, keys }) => name === "pad 8" && keys[0] === address));
        const all = `${story.title}: ${due.map((deed) => `${deed.name}: ${deed.why}`).join("; ")}`;
        if (moves || isOld) assert.ok(mine.length > 0, all);
        else if (owed(one) === 0n) assert.ok(mine.every((deed) => !deed.name.startsWith("tend")), all);
        count[moves || isOld ? "something" : "nothing"]++;
      }
    }
  }
  assert.ok(count.something > 500 && count.nothing > 500, JSON.stringify(count));
});

/** The first look of all stories in which something with this name is due. */
function firstDue(start: string): { look: Look; deed: Deed } {
  for (const n of stories.keys()) {
    for (const { addresses, first } of scenesOf(n)) {
      for (const { look, due } of rounds(addresses, first)) {
        const deed = due.find((one) => one.name.startsWith(start));
        if (deed) return { look, deed };
      }
    }
  }
  assert.fail(start);
}

/** A fall in which nobody has been settled for so long that the price waits. */
function waiting(): { addresses: PublicKey[]; first: Bank; state: CoinState } {
  const story = stories.find((one) => one.title === "a fall into longs, tier 1")!;
  for (const one of story.states) {
    const { addresses, first } = sceneOf(story, one);
    const next = later(first);
    const [state] = next.coins;
    if (state?.market && tended(state).waits === "losers") return { addresses, first: next, state };
  }
  assert.fail();
}
const lossOf = ({ portfolio }: Folio, { coin, market }: CoinState) => {
  const place = positionIn(portfolio, coin.marketId);
  return place ? -resultOf(place, market!) : 0n;
};

test("the largest losers are settled in front of a tend, and no more of them than the price needs", () => {
  const { addresses, first, state } = waiting();
  const look = lookAt(first, addresses);
  const [deed] = deeds(look);
  const calls = callsOf(deed!);
  assert.equal(calls.at(-1)!.name, "pad 8");
  const losses = look.folios.map((f) => lossOf(f, state)).sort((a, b) => Number(b - a));
  const replay = new Replay(addresses.map(String), first);
  for (const [n, { name, program, data, keys }] of calls.slice(0, -1).entries()) {
    assert.equal(name, "core 10");
    assert.equal(lossOf(look.folios.find((f) => String(f.address) === keys[1])!, state), losses[n]);
    // a third of what makes the price wait
    assert.ok(owed(replay.bank.coins[0]!) * 10_000n > 5n * state.coin.x);
    replay.run(program, data, keys);
  }
  assert.ok(owed(replay.bank.coins[0]!) * 10_000n <= 5n * state.coin.x);
});

/** Many of them are settled in several transactions at the same time, and the last one moves the price. */
function areInParts(look: Look, crowd: readonly Folio[], due: readonly Deed[], settling: string): void {
  assert.ok(due.length > 2);
  assert.deepEqual(apart(due, [], look), due);
  const kinds = due.map((deed) => [...new Set(namesOf(deed))].join());
  assert.deepEqual(kinds, due.map((_, n) => (n < due.length - 1 ? settling : `${settling},pad 8`)));
  const settled = due.flatMap((deed) => callsOf(deed).flatMap(({ name, keys }) => (name === settling ? [keys[1]] : [])));
  assert.deepEqual(settled, crowd.slice(0, settled.length).map((f) => String(f.address)));
  const [first, last] = [due[0]!.instructions, due.at(-1)!.instructions];
  // one more has one more address, and there must be room for the tend
  const more = bytesOf([first[0]!, ...first, last.at(-1)!], KEEPER) + 32;
  assert.ok(more > MOST_BYTES, `${first.length} in the first`);
  assert.ok(due.every((deed) => bytesOf(deed.instructions, KEEPER) <= MOST_BYTES));
}

test("many losers are settled in several transactions", () => {
  const { addresses, first, state } = waiting();
  const look = lookAt(first, addresses);
  const [loser] = look.folios.toSorted((a, b) => Number(lossOf(b, state) - lossOf(a, state)));
  const { portfolio } = loser!;
  const small = { ...portfolio, positions: portfolio.positions.map((p) => ({ ...p, rawBasis: p.rawBasis / 60n })) };
  const crowd = Array.from({ length: 100 }, (_, n) => ({ address: keyOf(100 + n), portfolio: small }));
  const vault = { address: state.coin.maker, portfolio: state.maker! };
  const all = { ...look, folios: [...crowd, vault] };
  areInParts(all, crowd, deeds(all), "core 10");

  // and nobody twice, if a broke position is to be closed at the same time
  const positions = small.positions.map((p) => ({ ...p, lockedMm: 0n }));
  const broke = { address: keyOf(99), portfolio: { ...small, capital: 0n, totalLockedMm: 0n, positions } };
  const more = { ...look, folios: [...crowd, vault, broke] };
  const calls = apart(deeds(more), [], more).flatMap(callsOf);
  const who = calls.flatMap(({ program, keys }) => (program === "core" ? [keys[1]] : []));
  assert.equal(who[0], String(broke.address));
  assert.ok(who.length > 20 && new Set(who).size === who.length);
});

test("a price that waits for losers goes on in the transaction that closes a broke position", () => {
  const { addresses, first, state } = waiting();
  const loser = first.folios.find((f) => f && positionIn(f, state.coin.marketId))!;
  const positions = loser.positions.map((p) => ({ ...p, rawBasis: p.rawBasis / 1000n, lockedMm: 0n }));
  const broke = { ...loser, capital: 0n, totalLockedMm: 0n, positions };
  const free = first.folios.findIndex((f) => !f?.positions.length);
  const [one, two] = rounds(addresses, { ...first, folios: first.folios.with(free, broke) });
  assert.deepEqual(one!.due.map((deed) => [...new Set(namesOf(deed))]), [["core 12", "core 10", "pad 8"]]);
  assert.ok(two!.look.coins[0]!.market!.markPrice < state.market!.markPrice);
});

test("a price that waits for losers goes on before somebody is taken over", () => {
  const { addresses, first, state } = waiting();
  // the curve is just below the price, or nobody could close the position with a gain
  const x = (state.coin.x * state.market!.markPrice * 995n) / (priceOf(state.coin) * 1000n);
  const near = { ...state, coin: { ...state.coin, x } };
  assert.equal(tended(near).waits, "losers");
  const thin = first.folios.map((portfolio) => {
    const place = portfolio && positionIn(portfolio, state.coin.marketId);
    if (!place || place.side === FLAT) return portfolio;
    // what is left after the loss is half of the maintenance margin
    const capital = -resultOf(place, state.market!) + place.cachedMm / 2n;
    return { ...portfolio, capital, totalLockedMm: 0n, positions: [{ ...place, lockedMm: 0n }] };
  });
  const [one, two] = rounds(addresses, { ...first, coins: [near], folios: thin });
  assert.deepEqual([one, two].map((round) => round!.due.map((deed) => deed.name.split(" ")[0])), [["tend"], ["take"]]);
});

test("a price that waits for money goes on when losers have paid the vault", () => {
  const { addresses, first, state } = waiting();
  // the curve is above the price now, the vault has nothing to spare, and its portfolio little more than the margins need
  const coin = { ...state.coin, x: 2n * state.coin.x };
  const cash = (3n * claimOf(coin)) / 4n + coin.creatorOwed + coin.protocolOwed;
  const poor = { ...state, coin, cash, maker: { ...state.maker!, capital: state.maker!.capital / 12n } };
  assert.equal(tended(poor).waits, "money");
  const [one, two, three] = rounds(addresses, { ...first, coins: [poor] });
  // the first tend brings the vault what it has won, and the second one the next price
  assert.deepEqual(namesOf(one!.due[0]!), ["core 10", "core 10", "pad 8"]);
  assert.match(one!.due[0]!.why, /^the price can go on after it/);
  assert.equal(two!.look.coins[0]!.market!.markPrice, state.market!.markPrice);
  assert.ok(three!.look.coins[0]!.market!.markPrice > state.market!.markPrice);
});

test("whoever has lost in two coins keeps neither of them waiting", () => {
  const { addresses, first, state } = waiting();
  const [id, market, maker] = [100n, keyOf(100), keyOf(101)];
  const moved = (portfolio: Portfolio) => portfolio.positions.map((p) => ({ ...p, marketId: id, market }));
  const other = {
    ...{ ...state, coin: { ...state.coin, mint: keyOf(102), marketId: id, market, maker } },
    ...{ market: { ...state.market!, marketId: id }, maker: { ...state.maker!, positions: moved(state.maker!) } },
  };
  const both = first.folios.map((f) => {
    const second = f ? moved(f).map((p) => ({ ...p, place: p.place + 1 })) : [];
    return f && { ...f, capital: 4n * f.capital, positions: [...f.positions, ...second] };
  });
  const look = lookAt({ ...first, coins: [state, other], folios: both }, addresses);
  const due = deeds(look);
  const settled = due.map((deed) => callsOf(deed).flatMap(({ name, keys }) => (name === "core 10" ? [keys[1]] : [])));
  assert.deepEqual(settled[0], settled[1]);
  assert.ok(settled[0]!.length > 0 && due.length === 2);
  assert.deepEqual(apart(due, [], look), due);
});

test("losses that no price needs are booked when nothing else is due", () => {
  const { look, deed } = firstDue("book losses");
  assert.deepEqual([...new Set(namesOf(deed))], ["core 10"]);
  assert.ok(look.coins.every((one) => !one.market || !isAway(one) || tended(one).waits));
});

test("many broke positions are closed in several transactions", () => {
  const { look, deed } = firstDue("close broke");
  const { portfolio } = look.folios.find((f) => f.address.toBase58() === callsOf(deed)[0]!.keys[1])!;
  const crowd = Array.from({ length: 60 }, (_, n) => ({ address: keyOf(100 + n), portfolio }));
  const all = { ...look, folios: crowd };
  areInParts(all, crowd, apart(deeds(all), [], all), "core 12");
});

test("a broke vault is closed only if there is no money for it", () => {
  const { addresses, first } = stories
    .flatMap((story) => story.states.map((state) => sceneOf(story, state)))
    .find(({ first: { coins } }) => coins[0]?.market?.status === ACTIVE && coins[0].coin.netLong > 10n ** 8n)!;
  const [state] = first.coins;
  const [place] = state!.maker!.positions;
  const left = 100_000n;
  const maker = { ...state!.maker!, capital: 0n, totalLockedMm: left, positions: [{ ...place!, lockedMm: left }] };
  const market = withPrice(state!.market!, (state!.market!.markPrice * 11n) / 10n, state!.slot - 2n);
  const dueWith = (cash: bigint) => {
    const coins = [{ ...state!, maker, market, cash }, ...first.coins.slice(1)];
    return { coins, due: deeds(lookAt({ ...first, coins }, addresses)) };
  };
  assert.ok(dueWith(10n ** 12n).due.every((deed) => !deed.name.startsWith("close broke")));
  const { coins, due } = dueWith(0n);
  const calls = callsOf(due[0]!);
  assert.deepEqual(calls.map((call) => call.name), ["core 12", "pad 8"]);
  assert.equal(calls[0]!.keys[1], state!.coin.maker.toBase58());
  const replay = new Replay(addresses.map(String), { ...first, coins });
  for (const { program, data, keys } of calls) replay.run(program, data, keys);
  assert.equal(replay.bank.coins[0]!.coin.netLong, 0n);
});

test("the takeover from somebody in eight markets fits, also the first one of a keeper", () => {
  const { look, deed } = firstDue("take over");
  const address = callsOf(deed).find((call) => call.name === "core 15")!.keys[1]!;
  const loser = look.folios.find((f) => f.address.toBase58() === address)!;
  const { positions } = loser.portfolio;
  const state = look.coins.find((c) => c.market?.marketId === positions[0]!.marketId)!;
  assert.equal(look.keeper.exists, false);

  // in all other places a gain that waits
  const gain = { side: FLAT, rawBasis: 0n, entryK: 0n, posPnl: 1n, cachedMm: 0n, cachedIm: 0n, lockedMm: 0n };
  const free = Array.from({ length: 8 }, (_, n) => n).filter((n) => positions.every((p) => p.place !== n));
  const more = free.map((place) => {
    const [id, key] = [100n + BigInt(place), keyOf(100 + place)];
    const coin = { ...state.coin, mint: keyOf(120 + place), market: key, marketId: id };
    const market = { ...state.market!, marketId: id, totalPosPnl: 10n ** 12n, realizedPool: 0n };
    return { state: { ...state, coin, market, maker: null }, position: { ...gain, place, market: key, marketId: id } };
  });
  const portfolio = { ...loser.portfolio, positions: [...positions, ...more.map((one) => one.position)] };
  const coins = [...look.coins, ...more.map((one) => one.state)];
  const crowded = { ...look, coins, folios: [{ address: loser.address, portfolio }] };
  const largest = deeds(crowded).find((one) => one.name === deed.name)!;
  assert.deepEqual(namesOf(largest), ["pad 9", "core 6", "pad 8", "core 10", "core 15", "core 23"]);
  assert.equal(callsOf(largest)[4]!.keys.length, 4 + 8);
  assert.ok(bytesOf(largest.instructions, KEEPER) <= MOST_BYTES);
});

test("a market in wind-down is taken to its end step by step, and the coin gets a new one", () => {
  const story = stories.find((one) => one.title === "an old market ends, tier 1")!;
  const steps: string[] = [];
  for (const state of story.states) {
    const { addresses, first } = sceneOf(story, state);
    if (steps.length === 0 && first.coins[0]?.market?.status !== WIND_DOWN) continue;
    const step = deeds(lookAt(first, addresses)).map((deed) => [...new Set(namesOf(deed))].join(" + ")).join(", ");
    if (step !== steps.at(-1)) steps.push(step);
  }
  assert.deepEqual(steps, [
    "core 10 + core 13", // every position is closed at the last price
    "pad 8, core 10 + core 13", // the vault's was among them, so the books of the coin have changed
    "pad 8", // the next step needs a later slot
    "pad 8, core 16",
    "pad 8, core 17", // the gains are paid
    "pad 8", // and what is left goes to the vault
    "core 26",
    "pad 5",
    "pad 8", // the first price of the new market, and money for its first position
    "", // and then nothing
  ]);
});

test("the last money of a market that is over is fetched, also if there is nothing else to do", () => {
  const story = stories.find((one) => one.title === "an old market ends, tier 1")!;
  const { addresses, first } = story.states.map((state) => sceneOf(story, state)).find(({ first: { coins } }) => {
    return coins[0]?.market?.status === RESOLVED && !coins[0].market.totalPosPnl;
  })!;
  const { state } = tended(first.coins[0]!);
  const dueWith = (pots: Partial<Market>) => {
    return deeds(lookAt({ ...first, coins: [{ ...state, market: { ...state.market!, ...pots } }] }, addresses));
  };
  for (const [pot, why] of [["bankruptcyBuffer", "$1.50 come back from the buffer"], ["rewardAccrued", "$1.50 of rewards"]] as const) {
    assert.deepEqual(dueWith({ [pot]: 1_500_000n }).map((deed) => [...namesOf(deed), deed.why]), [["pad 8", why]]);
  }
  assert.deepEqual(dueWith({}).map(namesOf), [["core 26"]]);
});

test("a coin that has never had a market is left to its creator", () => {
  const { look } = firstDue("tend");
  const coins = look.coins.map((c) => ({ ...c, coin: { ...c.coin, market: NOBODY, maker: NOBODY }, market: null, maker: null }));
  assert.deepEqual(deeds({ ...look, coins, folios: [] }), []);
});

test("a portfolio in a market that is too new for the list of coins waits for the next look", () => {
  const { look } = firstDue("close broke");
  assert.deepEqual(deeds({ ...look, coins: [] }), []);
});

test("what writes the same account waits", () => {
  const { look, deed } = firstDue("tend");
  assert.deepEqual(apart([deed], [], look), [deed]);
  assert.deepEqual(apart([deed, deed], [], look), [deed]);
  assert.deepEqual(apart([deed], [deed], look), []);
});
