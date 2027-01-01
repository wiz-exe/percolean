/**
 * The decisions of the keeper on recorded states of both programs. The replay applies them as the programs would, and the tests of
 * the SDK show that it computes exactly what they do.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  ACTIVE,
  ATA_PROGRAM,
  type CoinState,
  type Config,
  FLAT,
  LAMPORTS,
  LONG,
  MOST_BYTES,
  type Market,
  NOBODY,
  PATIENCE,
  type Portfolio,
  type Position,
  PublicKey,
  RAYDIUM,
  RESOLVED,
  SOL_MINT,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
  type Tended,
  type Trader,
  WIND_DOWN,
  attempt,
  bytesOf,
  claimOf,
  contractsOf,
  emptyPortfolio,
  equityOf,
  exitPrice,
  isEmpty,
  isTakeable,
  priceOf,
  tend,
  value,
} from "../../sdk/src/index.ts";
import { positionIn, refresh, resultOf, under, withPrice } from "../../sdk/src/engine.ts";
import { type Program, Replay, isComputed } from "../../sdk/test/replay.ts";
import { type Bank, type Story, at, bank, stories } from "../../sdk/test/vectors.ts";
import { type Deed, type Folio, type Look, NOTHING, type Pool, apart, deeds, refusedIn, slotsLeft, warn, whoWaits } from "../decide.ts";

/** What a takeover must bring at least, in lamports. */
const LEAST_GAIN = 50_000n;
/** 0.01 SOL. */
const CENT = LAMPORTS / 100n;
const keyOf = (n: number) => new PublicKey(new Uint8Array(32).fill(n));
const KEEPER = keyOf(7);
const CONFIG = { ammConfig: keyOf(8) } as Config;

const folioOf = new Map(stories.flatMap((s) => s.users).map((user) => [user, at.portfolio(new PublicKey(user))]));
const [OWN, PURSE] = [at.portfolio(KEEPER), at.tokens(KEEPER, SOL_MINT)];
// every look needs these two, and to search for them takes longer than everything else in it
Object.assign(at, { portfolio: () => OWN, tokens: () => PURSE });

/** What the keeper sees. His own portfolio is the last one of the bank. */
function lookAt({ coins, folios, slot }: Bank, addresses: readonly PublicKey[], user = KEEPER): Look {
  const own = folios.at(-1) ?? null;
  const portfolio = own ?? emptyPortfolio(at.dex, user);
  const held = coins.filter((c) => c.market && portfolio.positions.some((p) => p.marketId === c.market!.marketId));
  const keeper: Trader = {
    ...{ user, exists: own !== null, slot, lamports: 1_000n * LAMPORTS, wrapped: null, foreign: [] },
    account: { portfolio, markets: new Map(held.map((c) => [c.market!.marketId, c.market!])) },
    mints: new Map(held.map((c) => [c.market!.marketId, c.coin.mint])),
  };
  const users = folios.flatMap((folio, n) => (folio ? [{ address: addresses[n]!, portfolio: folio }] : []));
  const vaults = coins.flatMap((c) => (c.maker ? [{ address: c.coin.maker, portfolio: c.maker }] : []));
  return { at, coins, folios: [...users, ...vaults], keeper, config: CONFIG, pools: new Map() };
}

/** The addresses and a state of a story, with a keeper who has no portfolio yet. */
function sceneOf(story: Story, state: Story["states"][number]): { addresses: PublicKey[]; first: Bank } {
  const first = bank(state);
  const addresses = [...story.users.map((user) => folioOf.get(user)!), OWN];
  return { addresses, first: { ...first, folios: [...first.folios, null] } };
}

/** What the two programs are asked. What only carries SOL from the wallet to Core and back is left out. */
const callsOf = (deed: Deed) => {
  return deed.instructions.flatMap(({ programId, keys, data }) => {
    const program: Program | null = programId.equals(at.pad) ? "pad" : programId.equals(at.core) ? "core" : null;
    return program ? [{ program, data, keys: keys.map((key) => key.pubkey.toBase58()), name: `${program} ${data[0]}` }] : [];
  });
};
const namesOf = (deed: Deed) => callsOf(deed).map((call) => call.name);
/** All that this deed changes, but for the portfolios that it settles and their markets. What closes a position or is late is free. */
const writtenBy = (deed: Deed) => {
  if (deed.isLate || namesOf(deed).includes("core 12")) return [];
  const others = deed.instructions.filter((one) => !(one.programId.equals(at.core) && one.data[0] === 10));
  const keys = others.flatMap((one) => one.keys.filter((key) => key.isWritable).map((key) => String(key.pubkey)));
  return [...new Set(keys)].filter((key) => ![at.coreVault, KEEPER].map(String).includes(key));
};

/** After this time the price can take a whole step again. */
const WHOLE = 4n;
/** After a minute without a price the small things are due as well. */
const MINUTE = 277n;
const later = (b: Bank, slots = WHOLE): Bank => ({
  ...{ ...b, slot: b.slot + slots },
  coins: b.coins.map((c) => ({ ...c, slot: c.slot + slots })),
});

/** What a `tend` alone would do. */
function tended(state: CoinState): Tended {
  const after = tend(state);
  assert.ok(!("error" in after));
  return after;
}
const isFar = (a: bigint, b: bigint, bps = 10n) => (a > b ? a - b : b - a) * 10_000n > bps * a;
const isAway = ({ coin, market }: CoinState, bps?: bigint) => isFar(market!.markPrice, exitPrice(coin), bps);
const owed = ({ market }: CoinState) => under(market!.totalPosPnl, market!.realizedPool);

const wealth = (look: Look) => equityOf(look.keeper.account);
/** What a takeover takes from the wallet, less what it brings back. */
const paidIn = (deed: Deed) => {
  const amounts = callsOf(deed).map(({ name, data }) => {
    const sign = { "core 6": 1n, "core 7": -1n }[name];
    return sign ? sign * new DataView(data.buffer).getBigUint64(1, true) : 0n;
  });
  return amounts.reduce((a, b) => a + b, 0n);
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
 * left to do, also after a minute. It ends earlier if a market has ended, because the replay does not compute the steps behind that.
 */
function* rounds(addresses: readonly PublicKey[], first: Bank): Generator<{ look: Look; due: Deed[] }> {
  const names = addresses.map(String);
  // a transaction runs some slots after the last price, and a story can stop right behind one
  let now = later(first);
  let quiet = false;
  for (let round = 0; round < 400; round++) {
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
    now = later(replay.bank, quiet ? MINUTE : WHOLE);
  }
  assert.fail(`still due: ${deeds(lookAt(now, addresses)).map((deed) => `${deed.name}: ${deed.why}`).join("; ")}`);
}

type Round = { readonly look: Look; readonly due: readonly Deed[] };
const played = new Map<string, readonly Round[]>();
/** All rounds of the scenes of a story. They are played once, because several tests go through all of them. */
function* playsOf(n: number): Generator<{ k: number; first: Bank; looks: readonly Round[] }> {
  for (const { k, addresses, first } of scenesOf(n)) {
    const name = `${n} ${k}`;
    if (!played.has(name)) played.set(name, [...rounds(addresses, first)]);
    yield { k, first, looks: played.get(name)! };
  }
}
/** The same of all stories in one list. */
function* everyRound(): Generator<Round> {
  for (const n of stories.keys()) for (const { looks } of playsOf(n)) yield* looks;
}

const seen = { steps: 0, stepsBehindLosers: 0, rests: new Set<string | null>() };

/** SPEC 6.9, step 5: only the size of the positions and the money of the vault keep a price a whole step behind. Losers are settled. */
function takesStep(before: CoinState, after: CoinState): void {
  if (before.market?.status !== ACTIVE || after.market?.status !== ACTIVE || isEmpty(before.market)) return;
  if (!isAway(before, before.coin.step)) return;
  const { price, waits } = tended(before);
  if (!price || waits === "size" || waits === "money") return;
  assert.notEqual(after.market.markPrice, before.market.markPrice, `the price stands still, it waits for ${waits}`);
  seen.steps++;
  if (waits === "losers") seen.stepsBehindLosers++;
}

for (const [n, story] of stories.entries()) {
  test(`${story.title}: every state comes to rest`, () => {
    for (const { k, first, looks } of playsOf(n)) {
      // with more coins somebody who is taken over in one of them holds up the others for a round
      if (first.coins.length === 1) {
        for (const [i, { look }] of looks.slice(1).entries()) takesStep(looks[i]!.look.coins[0]!, look.coins[0]!);
      }
      const { look: end, due } = looks.at(-1)!;
      if (due.length > 0) continue;
      for (const one of end.coins) if (one.market && !isEmpty(one.market) && isAway(one)) seen.rests.add(tended(one).waits);
      const markets = new Map(end.coins.flatMap((c) => (c.market ? [[c.market.marketId, c.market]] : [])));
      const users = end.folios.slice(0, -end.coins.length);
      for (const { portfolio } of users) {
        // for a smaller one the fee of a takeover can be less than its transaction costs
        const isWorthIt = (p: Position, m: Market) => value(contractsOf(p, m), m.markPrice) > CENT;
        const short = portfolio.positions.filter((p) => {
          return isTakeable({ portfolio, markets }, p.marketId) && isWorthIt(p, markets.get(p.marketId)!);
        });
        assert.equal(short.length, 0, `state ${k}: ${portfolio.owner}`);
      }
    }
  });
}

test("prices have waited, and gone on behind losers", () => {
  assert.deepEqual([...seen.rests].sort(), ["money", "size"]);
  assert.ok(seen.steps > 1_000 && seen.stepsBehindLosers > 0, `${seen.steps} steps, ${seen.stepsBehindLosers} behind losers`);
});

test("a tend is due when it is worth its fee, and only then", () => {
  const count = { something: 0, nothing: 0, later: 0 };
  const books = ({ coin: c }: CoinState) => [c.netLong, c.netShort, c.longs, c.shorts].join();
  const scenes = stories.flatMap((story) => story.states.map((state) => ({ story, ...sceneOf(story, state) })));
  for (const [{ story, addresses, first }, slots] of scenes.flatMap((one) => [WHOLE, MINUTE].map((n) => [one, n] as const))) {
    const look = lookAt(later(first, slots), addresses);
    const due = deeds(look);
    for (const one of look.coins) {
      const { coin, market: m, maker, cash, slot } = one;
      if (!m || !maker) continue;
      const { state: after, waits } = tended(one);
      const isActive = m.status === ACTIVE;
      const isOld = isActive && slot > m.lastOracleSlot + m.maxStaleness / 2n;
      const isQuiet = !isActive || slot >= m.lastOracleSlot + MINUTE;
      const isLate = isQuiet || isAway({ ...one, coin: after.coin }, coin.step);
      // what one brings the vault can be what the next one needs
      const second = waits ? tended({ ...after, slot: slot + WHOLE }).state : after;
      const isMoved = isLate && (isFar(m.markPrice, after.market!.markPrice) || isFar(m.markPrice, second.market!.markPrice));
      // whoever opens the first position in an empty market brings the price and the money
      const moves = (!(isActive && isEmpty(m)) && (isMoved || (isQuiet && after.cash !== cash))) || books(after) !== books(one);
      const address = String(at.of(coin.mint).coin);
      const mine = due.filter((deed) => callsOf(deed).some(({ name, keys }) => name === "pad 8" && keys[0] === address));
      const all = `${story.title}: ${due.map((deed) => `${deed.name}: ${deed.why}`).join("; ")}`;
      if (moves || isOld) assert.ok(mine.length > 0, all);
      else if (owed(one) === 0n) assert.ok(mine.every((deed) => !deed.name.startsWith("tend")), all);
      count[moves || isOld ? "something" : "nothing"]++;
      // less than a step, or money alone, waits until the last price is a minute old
      if (!moves && !isOld && !isEmpty(m) && (after.cash !== cash || isFar(m.markPrice, after.market!.markPrice))) count.later++;
    }
  }
  assert.ok(Object.values(count).every((n) => n > 500), JSON.stringify(count));
});

/** The first look of all stories in which something with this name is due. */
function firstDue(start: string): { look: Look; deed: Deed } {
  for (const { look, due } of everyRound()) {
    const deed = due.find((one) => one.name.startsWith(start));
    if (deed) return { look, deed };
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

/** So much may be owed to the vault when the price moves: 15 bps of the curve's money, and not what three more steps add to it. */
const roomIn = ({ coin, market }: CoinState) => {
  return under((15n * coin.x) / 10_000n, value(coin.netLong + coin.netShort, (market!.markPrice * 3n * coin.step) / 10_000n));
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
    assert.ok(owed(replay.bank.coins[0]!) > roomIn(state));
    replay.run(program, data, keys);
  }
  assert.ok(owed(replay.bank.coins[0]!) <= roomIn(state));
  // so this price and the two after it do not wait, also if nobody settles anybody until then
  const price = calls.at(-1)!;
  for (let [n, mark] = [0, state.market!.markPrice]; n < 3; n++) {
    replay.run(price.program, price.data, price.keys);
    const [then] = replay.bank.coins;
    assert.ok(then!.market!.markPrice < mark, `price ${n + 1}`);
    mark = then!.market!.markPrice;
    replay.bank = later(replay.bank);
  }
});

/** Many of them are settled in several transactions at the same time. `behind`: what the first one does then. */
function areInParts(look: Look, crowd: readonly Folio[], due: readonly Deed[], settling: string, behind: readonly string[]): void {
  assert.ok(due.length > 2);
  assert.deepEqual(apart(due, [], look), due);
  const kinds = due.map((deed) => [...new Set(namesOf(deed))]);
  assert.deepEqual(kinds, due.map((_, n) => (n === 0 ? [settling, ...behind] : [settling])));
  const settled = due.flatMap((deed) => callsOf(deed).flatMap(({ name, keys }) => (name === settling ? [keys[1]] : [])));
  assert.deepEqual(settled, crowd.slice(0, settled.length).map((f) => String(f.address)));
  const first = due[0]!.instructions;
  const end = first.slice(first.length - behind.length);
  for (const [n, { instructions }] of due.entries()) {
    // each has room for what is behind the first one, and none for the next step
    const part = n === 0 ? instructions : [...instructions, ...end];
    assert.ok(bytesOf(part, KEEPER) <= MOST_BYTES, `${part.length} in part ${n + 1}`);
    const next = due[n + 1]?.instructions[0];
    if (next) assert.ok(bytesOf([...part, next], KEEPER) > MOST_BYTES, `only ${part.length} in part ${n + 1}`);
  }
}

test("many losers are settled in several transactions", () => {
  const { addresses, first, state } = waiting();
  const look = lookAt(first, addresses);
  const [loser] = look.folios.toSorted((a, b) => Number(lossOf(b, state) - lossOf(a, state)));
  const { portfolio } = loser!;
  const small = { ...portfolio, positions: portfolio.positions.map((p) => ({ ...p, rawBasis: p.rawBasis / 150n })) };
  const crowd = Array.from({ length: 100 }, (_, n) => ({ address: keyOf(100 + n), portfolio: small }));
  const vault = { address: state.coin.maker, portfolio: state.maker! };
  const all = { ...look, folios: [...crowd, vault] };
  areInParts(all, crowd, deeds(all), "core 10", ["pad 8"]);

  // whoever has places in other coins as well takes more room
  const others = [100, 105, 110].map((n) => twinOf(state, n));
  const positions = [small, ...others.map(({ moved }) => moved(small))].flatMap((f) => f.positions);
  const wide = crowd.map((_, n) => ({ address: keyOf(120 + n), portfolio: { ...small, positions } }));
  const vaults = others.map(({ state: { coin, maker } }) => ({ address: coin.maker, portfolio: maker! }));
  const several = { ...look, coins: [state, ...others.map((one) => one.state)], folios: [...wide, vault, ...vaults] };
  areInParts(several, wide, deeds(several).filter((deed) => deed.mint === String(state.coin.mint)), "core 10", ["pad 8"]);

  // and nobody twice, if a broke position is to be closed at the same time
  const bare = small.positions.map((p) => ({ ...p, lockedMm: 0n }));
  const broke = { address: keyOf(99), portfolio: { ...small, capital: 0n, totalLockedMm: 0n, positions: bare } };
  const more = { ...look, folios: [...crowd, vault, broke] };
  const calls = apart(deeds(more), [], more).flatMap(callsOf);
  const who = calls.flatMap(({ program, keys }) => (program === "core" ? [keys[1]] : []));
  assert.equal(who[0], String(broke.address));
  assert.ok(who.length > 20 && new Set(who).size === who.length);
});

test("a price that waits for losers does not wait for broke positions as well", () => {
  const { addresses, first, state } = waiting();
  const loser = first.folios.find((f) => f && positionIn(f, state.coin.marketId))!;
  const positions = loser.positions.map((p) => ({ ...p, rawBasis: p.rawBasis / 1000n, lockedMm: 0n }));
  const broke = { ...loser, capital: 0n, totalLockedMm: 0n, positions };
  const free = first.folios.findIndex((f) => !f?.positions.length);
  const [one, two] = rounds(addresses, { ...first, folios: first.folios.with(free, broke) });
  assert.deepEqual(one!.due.map((deed) => [...new Set(namesOf(deed))]), [["core 12"], ["core 10", "pad 8"]]);
  assert.ok(two!.look.coins[0]!.market!.markPrice < state.market!.markPrice);
});

test("a price that waits for losers goes on before somebody is taken over", () => {
  const { addresses, first, state } = waiting();
  // the curve is just below the price, or nobody could close the position with a gain
  const y = (state.coin.y * priceOf(state.coin) * 1000n) / (state.market!.markPrice * 990n);
  const near = { ...state, coin: { ...state.coin, y } };
  assert.equal(tended(near).waits, "losers");
  const thin = first.folios.map((portfolio) => {
    const place = portfolio && positionIn(portfolio, state.coin.marketId);
    if (!place || place.side === FLAT) return portfolio;
    // what is left after the loss is half of the maintenance margin
    const capital = -resultOf(place, state.market!) + place.cachedMm / 2n;
    return { ...portfolio, capital, totalLockedMm: 0n, positions: [{ ...place, lockedMm: 0n }] };
  });
  const [one, two] = rounds(addresses, { ...first, coins: [near], folios: thin });
  assert.deepEqual(one!.due.map(namesOf).map((names) => names.at(-1)), ["pad 8"]);
  assert.match(two!.due[0]!.name, /^take over/);
});

test("a price that waits for money goes on when losers have paid the vault", () => {
  const { addresses, first, state } = waiting();
  // the curve is above the price now, the vault has nothing to spare, and its portfolio little more than the margins need
  const coin = { ...state.coin, x: 4n * state.coin.x };
  const cash = (3n * claimOf(coin)) / 4n + coin.creatorOwed + coin.protocolOwed;
  const poor = { ...state, coin, cash, maker: { ...state.maker!, capital: state.maker!.capital / 32n } };
  assert.equal(tended(poor).waits, "money");
  const [one, two, three] = rounds(addresses, { ...first, coins: [poor] });
  // the first tend brings the vault what it has won, and the second one the next price
  assert.deepEqual([...new Set(namesOf(one!.due[0]!))], ["core 10", "pad 8"]);
  assert.match(one!.due[0]!.why, /^the price can go on after it/);
  assert.equal(two!.look.coins[0]!.market!.markPrice, state.market!.markPrice);
  assert.ok(three!.look.coins[0]!.market!.markPrice > state.market!.markPrice);
});

/** The same coin once more, and a portfolio with its positions there. */
function twinOf(state: CoinState, n = 100): { state: CoinState; moved: (portfolio: Portfolio) => Portfolio } {
  const [id, market, maker] = [BigInt(n), keyOf(n), keyOf(n + 1)];
  const moved = (f: Portfolio) => ({ ...f, positions: f.positions.map((p) => ({ ...p, marketId: id, market })) });
  const coin = { ...state.coin, mint: keyOf(n + 2), marketId: id, market, maker };
  return { moved, state: { ...state, coin, market: { ...state.market!, marketId: id }, maker: moved(state.maker!) } };
}

test("whoever has lost in two coins keeps neither of them waiting", () => {
  const { addresses, first, state } = waiting();
  const other = twinOf(state);
  const both = first.folios.map((f) => {
    const second = f ? other.moved(f).positions.map((p) => ({ ...p, place: p.place + 1 })) : [];
    return f && { ...f, capital: 4n * f.capital, positions: [...f.positions, ...second] };
  });
  const look = lookAt({ ...first, coins: [state, other.state], folios: both }, addresses);
  const due = deeds(look);
  const settled = due.map((deed) => callsOf(deed).flatMap(({ name, keys }) => (name === "core 10" ? [keys[1]] : [])));
  assert.deepEqual(settled[0], settled[1]);
  assert.ok(settled[0]!.length > 0 && due.length === 2);
  assert.deepEqual(apart(due, [], look), due);
});

test("losses that no price needs are booked when nothing else is due, and once in a minute", () => {
  let count = 0;
  for (const { look, due } of everyRound()) {
    for (const deed of due.filter((one) => one.why.startsWith("gains wait for"))) {
      count++;
      assert.deepEqual([...new Set(namesOf(deed))], ["core 10"]);
      const one = look.coins.find((c) => String(c.coin.mint) === deed.mint)!;
      assert.ok(!isAway(one, one.coin.step) || tended(one).waits, `${one.market!.markPrice} and ${exitPrice(one.coin)}`);
      const namesAfter = (slots: bigint) => {
        return deeds(look, { ...NOTHING, done: new Map([[deed.name, one.slot - slots]]) }).map(({ name }) => name);
      };
      const names = deeds(look).map(({ name }) => name);
      assert.deepEqual([MINUTE, MINUTE - 1n].map(namesAfter), [names, names.filter((name) => name !== deed.name)]);
    }
  }
  assert.ok(count > 20, `${count} bookings`);
});

/** Whose positions are closed because they are broke, and the first of them. */
const allClosedBy = (deed: Deed) => callsOf(deed).flatMap(({ name, keys }) => (name === "core 12" ? [keys[1]!] : []));
const closedBy = (deed: Deed) => allClosedBy(deed)[0]!;

/** A look with a broke position, its coin and its owner, and what he would be with this share of it. */
function broke() {
  const { look, deed } = firstDue("close the position");
  const state = look.coins.find((c) => String(c.coin.mint) === deed.mint)!;
  const { portfolio } = look.folios.find((f) => String(f.address) === closedBy(deed))!;
  const shareOf = (percent: number): Portfolio => {
    const positions = portfolio.positions.map((p) => ({ ...p, rawBasis: (p.rawBasis * BigInt(percent)) / 100n, lockedMm: 0n }));
    return { ...portfolio, capital: 0n, totalLockedMm: 0n, positions };
  };
  return { look, deed, state, shareOf };
}

/** All looks in which the next price makes somebody broke. */
function soonBroke(): { look: Look; deed: Deed }[] {
  const found = [...everyRound()].flatMap(({ look, due }) => {
    return due.filter((one) => namesOf(one).join() === "pad 8,core 12").map((deed) => ({ look, deed }));
  });
  assert.ok(found.length > 5, `${found.length} looks`);
  return found;
}

test("the largest broke positions have a transaction each, and the others share theirs", () => {
  const { look, shareOf } = broke();
  const crowd = Array.from({ length: 60 }, (_, n) => ({ address: keyOf(100 + n), portfolio: shareOf(100 - n) }));
  const all = { ...look, folios: crowd.toReversed() };
  const due = apart(deeds(all), [], all).filter((one) => !one.name.startsWith("tend"));
  const largest = due.slice(0, 4);
  assert.deepEqual(largest.map(closedBy), crowd.slice(0, 4).map((f) => String(f.address)));
  assert.ok(largest.every((one) => one.instructions.length === 1));
  areInParts(all, crowd.slice(4), due.slice(4), "core 12", []);
});

test("whoever makes Core refuse what closes him and others is alone the next time", () => {
  const { look, shareOf } = broke();
  const crowd = Array.from({ length: 40 }, (_, n) => ({ address: keyOf(100 + n), portfolio: shareOf(100 - n) }));
  const all = { ...look, folios: crowd };
  const shared = deeds(all).find((deed) => allClosedBy(deed).length > 5)!;
  // op 12 of two others went through before it, and a price, which calls Core as well
  const log = [`Program ${at.pad} invoke [1]`, `Program ${at.core} invoke [2]`, ...Array(3).fill(`Program ${at.core} invoke [1]`)];
  const culprit = allClosedBy(shared)[2]!;
  assert.deepEqual(refusedIn(shared, at, log), [culprit]);
  // the chain does not say at which of them it ended
  assert.deepEqual(refusedIn(shared, at, []), allClosedBy(shared));

  const due = deeds(all, { ...NOTHING, refused: new Set([culprit]) });
  assert.deepEqual(due.filter((deed) => allClosedBy(deed).includes(culprit)).map(namesOf), [["core 12"]]);
  assert.deepEqual(due.flatMap(allClosedBy).sort(), crowd.map((f) => String(f.address)).sort());
});

test("what a price waits for, this price, and the end of whom it makes broke are one transaction", () => {
  const { addresses, first, state } = waiting();
  const n = first.folios.findIndex((f) => f && positionIn(f, state.coin.marketId)?.side);
  const place = positionIn(first.folios[n]!, state.coin.marketId)!;
  // the price after this one could bring him below nothing
  const step = (value(contractsOf(place, state.market!), state.market!.markPrice) * state.coin.step) / 10_000n;
  const capital = (3n * step) / 2n - resultOf(place, state.market!);
  const near = { ...first.folios[n]!, capital, totalLockedMm: 0n, positions: [{ ...place, lockedMm: 0n }] };
  const look = lookAt({ ...first, folios: first.folios.with(n, near) }, addresses);
  const [deed, ...others] = deeds(look);
  assert.deepEqual([...new Set(namesOf(deed!))], ["core 10", "pad 8", "core 12"]);
  assert.deepEqual(allClosedBy(deed!), [String(addresses[n])]);
  const { replay } = replayOf(look);
  for (const { program, data, keys } of callsOf(deed!)) replay.run(program, data, keys);
  assert.notEqual(replay.bank.coins[0]!.market!.markPrice, state.market!.markPrice);

  // a second price in the same look would go further than this one, and while it is on its way nobody sends any of it again
  const running = deeds(look, { ...NOTHING, running: [deed!] });
  for (const one of [...others, ...running]) assert.deepEqual([...new Set(namesOf(one))], ["core 10"]);
});

test("the next price goes in front of every transaction that needs it", () => {
  const { look, deed } = soonBroke()[0]!;
  const { portfolio } = look.folios.find((f) => String(f.address) === closedBy(deed))!;
  const crowd = Array.from({ length: 50 }, (_, n) => ({ address: keyOf(100 + n), portfolio }));
  const due = deeds({ ...look, folios: crowd }).filter((one) => !one.name.startsWith("tend"));
  assert.ok(due.length > 5);
  for (const one of due) assert.match(namesOf(one).join(), /^pad 8(,core 12)+$/);
  const closed = due.flatMap((one) => callsOf(one).slice(1).map((call) => call.keys[1]));
  assert.deepEqual(closed.toSorted(), crowd.map((f) => String(f.address)).toSorted());
});

test("the largest broke position comes first, whatever coin it is in", () => {
  const { look, state, shareOf } = broke();
  const other = twinOf(state);
  const small = { address: keyOf(103), portfolio: shareOf(50) };
  const large = { address: keyOf(104), portfolio: other.moved(shareOf(100)) };
  const due = deeds({ ...look, coins: [state, other.state], folios: [small, large] });
  assert.deepEqual(due.slice(0, 2).map(closedBy), [large, small].map((f) => String(f.address)));
});

test("whom the next price makes broke is closed right behind it, and could not be closed before", () => {
  for (const { look, deed } of soonBroke()) {
    const [price, close] = callsOf(deed);
    const openAfter = (...calls: (typeof close)[]) => {
      const { replay, addresses } = replayOf(look);
      for (const { program, data, keys } of calls as Required<typeof calls>) replay.run(program, data, keys);
      const { positions } = replay.bank.folios[addresses.findIndex((one) => String(one) === closedBy(deed))]!;
      return positions.filter((p) => p.side !== FLAT).length;
    };
    const had = openAfter();
    assert.ok(openAfter(price, close) < had);
    // op 12 is refused then, or it takes his money and leaves the position
    const before = attempt(() => openAfter(close));
    assert.ok(typeof before !== "number" || before === had);
  }
});

test("a broke vault is closed only if there is no money for it", () => {
  const { addresses, first } = stories
    .flatMap((story) => story.states.map((state) => sceneOf(story, state)))
    .find(({ first: { coins } }) => coins[0]?.market?.status === ACTIVE && coins[0].coin.netLong > 10n ** 8n)!;
  const [state] = first.coins;
  const [place] = state!.maker!.positions;
  const left = 1_000_000n;
  const maker = { ...state!.maker!, capital: 0n, totalLockedMm: left, positions: [{ ...place!, lockedMm: left }] };
  const market = withPrice(state!.market!, (state!.market!.markPrice * 11n) / 10n, state!.slot - 2n);
  const dueWith = (cash: bigint) => {
    const coins = [{ ...state!, maker, market, cash }, ...first.coins.slice(1)];
    return { coins, due: deeds(lookAt({ ...first, coins }, addresses)) };
  };
  assert.ok(dueWith(10n ** 12n).due.every((deed) => !deed.name.startsWith("close")));
  const { coins, due } = dueWith(0n);
  const calls = due.flatMap(callsOf);
  assert.deepEqual(calls.map((call) => call.name), ["core 12", "pad 8"]);
  assert.equal(calls[0]!.keys[1], state!.coin.maker.toBase58());
  const replay = new Replay(addresses.map(String), { ...first, coins });
  for (const { program, data, keys } of calls) replay.run(program, data, keys);
  assert.equal(replay.bank.coins[0]!.coin.netLong, 0n);
});

/** The look with nobody but him, and in all places that he has free a gain that nobody pays. */
function inEightMarkets(look: Look, { address, portfolio }: Folio): Look {
  const { positions } = portfolio;
  const state = look.coins.find((c) => c.market?.marketId === positions[0]!.marketId)!;
  const gain = { side: FLAT, rawBasis: 0n, entryK: 0n, posPnl: 1n, cachedMm: 0n, cachedIm: 0n, lockedMm: 0n };
  const free = Array.from({ length: 8 }, (_, n) => n).filter((n) => positions.every((p) => p.place !== n));
  const more = free.map((place) => {
    const [id, key] = [100n + BigInt(place), keyOf(100 + place)];
    const coin = { ...state.coin, mint: keyOf(120 + place), market: key, marketId: id };
    const market = { ...state.market!, marketId: id, totalPosPnl: 10n ** 12n, realizedPool: 0n };
    return { state: { ...state, coin, market, maker: null }, position: { ...gain, place, market: key, marketId: id } };
  });
  const folios = [{ address, portfolio: { ...portfolio, positions: [...positions, ...more.map((one) => one.position)] } }];
  return { ...look, coins: [...look.coins, ...more.map((one) => one.state)], folios };
}

test("what closes a broke position in eight markets fits, also behind a price", () => {
  const { look, shareOf } = broke();
  const loser = { address: keyOf(99), portfolio: shareOf(100) };
  const soon = soonBroke()[0]!;
  const next = soon.look.folios.find((f) => String(f.address) === closedBy(soon.deed))!;
  const due = [inEightMarkets(look, loser), inEightMarkets(soon.look, next)].map((one) => deeds(one)[0]!);
  assert.deepEqual(due.map(namesOf), [["core 12"], ["pad 8", "core 12"]]);
  for (const deed of due) {
    assert.equal(callsOf(deed).at(-1)!.keys.length, 2 + 8);
    assert.ok(bytesOf(deed.instructions, KEEPER) <= MOST_BYTES);
  }
});

test("the takeover from somebody in eight markets fits, also the first one of a keeper", () => {
  const { look, deed } = firstDue("take over");
  const loser = look.folios.find((f) => String(f.address) === loserIn(deed))!;
  assert.equal(look.keeper.exists, false);
  const largest = deeds(inEightMarkets(look, loser)).find((one) => one.name === deed.name)!;
  assert.deepEqual(namesOf(largest), ["pad 9", "core 6", "pad 8", "core 10", "core 15", "core 23", "core 7"]);
  assert.equal(callsOf(largest)[4]!.keys.length, 4 + 8);
  assert.ok(bytesOf(largest.instructions, KEEPER) <= MOST_BYTES);
});

const loserIn = (deed: Deed) => callsOf(deed).find((call) => call.name === "core 15")!.keys[1]!;

/** Some takeovers, each with the state that it is for. `isPart`: the keeper takes less than all of the position. */
function* takeovers(): Generator<{ look: Look; deed: Deed; state: CoinState; isPart: boolean }> {
  for (const { look, due } of everyRound()) {
    for (const deed of due.filter((one) => one.name.startsWith("take over"))) {
      const { portfolio } = look.folios.find((f) => String(f.address) === loserIn(deed))!;
      const { data } = callsOf(deed).find((call) => call.name === "core 15")!;
      // a number for each market, and all but one are 0
      const numbers = new BigUint64Array(data.slice(1).buffer);
      const state = look.coins.find((c) => String(c.coin.mint) === deed.mint)!;
      const held = contractsOf(positionIn(portfolio, state.coin.marketId)!, state.market!);
      yield { look, deed, state, isPart: numbers.every((n) => n < held) };
    }
  }
}

/** Both programs in the state of this look. `change`: what has happened since. */
function replayOf(look: Look, change = (b: Bank) => b): { replay: Replay; addresses: PublicKey[] } {
  const users = look.folios.slice(0, look.folios.length - look.coins.length);
  const own = look.keeper.exists ? [] : [null];
  const folios = [...users.map((f) => f.portfolio), ...own];
  const first: Bank = { slot: look.keeper.slot, coins: look.coins, waits: look.coins.map(() => 0n), folios };
  const addresses = [...users.map((f) => f.address), ...(look.keeper.exists ? [] : [OWN])];
  return { replay: new Replay(addresses.map(String), change(first)), addresses };
}

/** What the keeper has gained in the end, or null if the programs refuse it. */
function gainOf(look: Look, deed: Deed, change: (b: Bank) => Bank): bigint | null {
  const { replay, addresses } = replayOf(look, change);
  try {
    for (const { program, data, keys } of callsOf(deed)) replay.run(program, data, keys);
  } catch {
    return null;
  }
  return wealth(lookAt(replay.bank, addresses)) - wealth(look) - paidIn(deed);
}

test("a takeover that somebody spoils is refused, or it still brings half of what it should", () => {
  const seen = { done: 0, refused: 0 };
  for (const { look, deed } of takeovers()) {
    const full = gainOf(look, deed, (b) => b)!;
    for (const bps of [-100n, -50n, -20n, 0n, 20n, 50n, 100n]) {
      // somebody has traded just before it, so the curve is not where it was
      const moved = ({ coin, ...rest }: CoinState) => ({ ...rest, coin: { ...coin, y: (coin.y * (10_000n + bps)) / 10_000n } });
      const gain = gainOf(look, deed, (b) => ({ ...b, coins: b.coins.map(moved) }));
      if (gain === null) seen.refused++;
      else assert.ok(gain >= LEAST_GAIN && 2n * gain >= full - 1n, `${deed.name}: ${gain} of ${full}`);
      if (gain !== null) seen.done++;
      if (bps === 0n) assert.ok(gain !== null, deed.name);
    }
  }
  assert.ok(seen.done > 50 && seen.refused > 50, JSON.stringify(seen));
});

test("a loser who pays in a little does not stop the takeover of a part", () => {
  let parts = 0;
  for (const { look, deed, state, isPart } of takeovers()) {
    if (!isPart) continue;
    const loser = look.folios.findIndex((f) => String(f.address) === loserIn(deed));
    const markets = new Map(look.coins.map((c) => [c.coin.marketId, (c === state ? tended(c).state : c).market!]));
    const { portfolio } = look.folios[loser]!;
    const place = positionIn(refresh(portfolio, markets).portfolio, state.coin.marketId)!;
    // nothing, or half a percent of what he lacks
    for (const amount of [1n, (place.cachedMm - place.lockedMm) / 200n]) {
      const paid = (f: Portfolio) => ({ ...f, capital: f.capital + amount });
      // that can be all he needs
      if (!isTakeable({ portfolio: paid(portfolio), markets }, state.coin.marketId)) continue;
      const gain = gainOf(look, deed, (b) => ({ ...b, folios: b.folios.map((f, n) => (f && n === loser ? paid(f) : f)) }));
      assert.ok(gain !== null, `${deed.name} after ${amount}`);
      parts++;
    }
  }
  assert.ok(parts > 20, `${parts} parts`);
});

test("with little money the keeper takes over a smaller piece, and nothing if his account for SOL belongs to somebody else", () => {
  const takes = (look: Look) => deeds(look).filter((deed) => deed.name.startsWith("take over"));
  let smaller = 0;
  for (const { look, deed } of takeovers()) {
    const { data } = callsOf(deed).find((call) => call.name === "core 6") ?? {};
    assert.deepEqual(takes({ ...look, keeper: { ...look.keeper, wrapped: 0n, foreign: [SOL_MINT] } }), []);
    if (!data) continue;
    const needs = new DataView(data.buffer).getBigUint64(1, true);
    // a cent stays in the wallet for fees and rents
    const [less] = takes({ ...look, keeper: { ...look.keeper, lamports: CENT + needs / 2n } }).filter((one) => one.name === deed.name);
    if (!less) continue;
    smaller++;
    assert.ok(gainOf(look, less, (b) => b)! >= LEAST_GAIN);
  }
  assert.ok(smaller > 0);
});

test("the SOL for a takeover goes through a token account, and all of it comes back into the wallet", () => {
  const { look, deed } = firstDue("take over");
  const others = (one: Deed) => one.instructions.filter(({ programId }) => !programId.equals(at.pad) && !programId.equals(at.core));
  const [ATA, SYSTEM, TOKEN] = [ATA_PROGRAM, SYSTEM_PROGRAM, TOKEN_PROGRAM].map(String);
  const asked = (one: Deed) => others(one).map(({ programId, data }) => `${programId} ${data[0]}`);
  // it is made in front of the deposit, and closed at the end with what is in it
  assert.deepEqual(asked(deed), [`${ATA} 1`, `${SYSTEM} 2`, `${TOKEN} 17`, `${TOKEN} 9`]);
  const amountIn = (data: Uint8Array, place: number) => new DataView(Uint8Array.from(data).buffer).getBigUint64(place, true);
  const [pays, takes] = ["core 6", "core 7"].map((name) => amountIn(callsOf(deed).find((call) => call.name === name)!.data, 1));
  assert.equal(amountIn(others(deed)[1]!.data, 4), pays);
  // one that was there before stays, with what was in it
  const older = { ...look, keeper: { ...look.keeper, wrapped: 7n } };
  const then = deeds(older).find((one) => one.name === deed.name)!;
  assert.deepEqual(asked(then), [`${SYSTEM} 2`, `${TOKEN} 17`, `${TOKEN} 45`]);
  assert.equal(amountIn(others(then).at(-1)!.data, 2), takes);
});

/** A thousand and more with a part of this portfolio each, the largest first. */
function crowdOf(portfolio: Portfolio, count: number): Folio[] {
  return Array.from({ length: count }, (_, n) => {
    const part = (units: bigint) => (units * BigInt(3_000 - n)) / 3_000n;
    const positions = portfolio.positions.map((p) => ({ ...p, rawBasis: part(p.rawBasis), lockedMm: part(p.lockedMm) }));
    const totalLockedMm = positions.reduce((all, p) => all + p.lockedMm, 0n);
    const address = new PublicKey(new Uint8Array(32).fill(1).with(0, n % 256).with(1, n >> 8));
    return { address, portfolio: { ...portfolio, positions, totalLockedMm } };
  });
}

test("of a crowd with tiny positions only the largest are looked at", () => {
  const { look, deed } = firstDue("take over");
  const { portfolio } = look.folios.find((f) => String(f.address) === loserIn(deed))!;
  const crowd = crowdOf(portfolio, 2_000);
  const began = performance.now();
  const names = deeds({ ...look, folios: [...crowd, ...look.folios.slice(-look.coins.length)] }).map((one) => one.name);
  assert.ok(performance.now() - began < 2_000, `${performance.now() - began} ms`);
  const taken = names.filter((name) => name.startsWith("take over"));
  const largest = crowd.slice(0, 4).map((f) => `take over from ${f.address}`);
  assert.ok(taken.length > 0 && taken.every((name) => largest.some((start) => name.startsWith(start))), taken.join("\n"));
});

test("two thousand broke positions do not hide the large ones, and the next look goes on where this one ends", () => {
  const { look, shareOf } = broke();
  const crowd = crowdOf(shareOf(100), 2_000);
  const began = performance.now();
  const due = deeds({ ...look, folios: crowd.toReversed() });
  assert.ok(performance.now() - began < 2_000, `${performance.now() - began} ms`);
  const closed = due.flatMap(allClosedBy);
  assert.deepEqual(closed, crowd.slice(0, 200).map((f) => String(f.address)));
  const next = deeds({ ...look, folios: crowd.toReversed() }, { ...NOTHING, running: due.filter((deed) => deed.isUrgent) });
  assert.deepEqual(next.flatMap(allClosedBy), crowd.slice(200, 400).map((f) => String(f.address)));
});

test("how soon so much can be at nothing that the buffer of a market does not pay for it", () => {
  const count = { soon: 0, never: 0 };
  for (const { look } of everyRound()) {
    const [state, other] = look.coins;
    // a look in every fourth round is enough
    if (state?.market?.status !== ACTIVE || other || look.keeper.slot % 4n > 0n) continue;
    const { coin, market: m } = state;
    const users = look.folios.slice(0, -1).filter((f) => positionIn(f.portfolio, m.marketId)?.side);
    /** How many slots the fastest price takes if it goes up or down all the time. */
    const slotsOf = (sign: bigint) => {
      for (let [slots, mark] = [0, m.markPrice]; slots < 200; slots++) {
        const markets = new Map([[m.marketId, withPrice(m, mark, m.lastOracleSlot)]]);
        const broke = users.filter(({ portfolio }) => equityOf({ portfolio, markets }) <= 0n);
        const sizes = broke.map((f) => value(contractsOf(positionIn(f.portfolio, m.marketId)!, m), m.markPrice));
        if (sizes.reduce((a, b) => a + b, 0n) > m.bankruptcyBuffer) return slots;
        mark += (sign * mark * coin.step) / 40_000n;
      }
      return Infinity;
    };
    const [left, slots] = [slotsLeft(look), Math.min(slotsOf(1n), slotsOf(-1n))];
    assert.ok(left <= 1.02 * slots + 1, `${left} and not ${slots} slots`);
    // somebody who has won can lose that first
    const hasGain = users.some((f) => lossOf(f, state) < 0n || positionIn(f.portfolio, m.marketId)!.posPnl > 0n);
    if (!hasGain) assert.ok(left > Math.min(0.98 * slots - 1, 190), `${left} and not ${slots} slots`);
    count[slots === Infinity ? "never" : "soon"]++;
  }
  assert.ok(Object.values(count).every((n) => n > 100), JSON.stringify(count));
});

test("the log says whom nobody takes over, because it does not pay", () => {
  const { look, deed } = firstDue("take over");
  const { side } = look.folios.find((f) => String(f.address) === loserIn(deed))!.portfolio.positions[0]!;
  // to sell brings 20% less there now, and to buy takes as much more
  const moved = ({ coin, ...rest }: CoinState) => ({ ...rest, coin: { ...coin, y: (coin.y * (side === LONG ? 5n : 3n)) / 4n } });
  const said: unknown[] = [];
  const names = deeds({ ...look, coins: look.coins.map(moved) }, NOTHING, (...line) => void said.push(line)).map(({ name }) => name);
  assert.ok(!names.includes(deed.name), names.join("\n"));
  const why = "it is under its maintenance margin, and a takeover would not pay";
  assert.deepEqual(said, [[`position of ${loserIn(deed)} in ${deed.mint}`, why, 600_000]]);
});

test("one coin or portfolio with something wrong in it stops nobody else", () => {
  const { look } = firstDue("take over");
  const names = deeds(look).map((deed) => deed.name);
  const nonsense = (): never => {
    throw new RangeError("Division by zero");
  };
  const [first] = look.coins;
  const other = { ...first!.coin, mint: keyOf(90), marketId: 90n, market: keyOf(91) };
  const coin = { ...first!, coin: other, get market(): never { return nonsense(); } };
  const folio = { address: keyOf(92), portfolio: { ...look.folios[0]!.portfolio, get positions(): never { return nonsense(); } } };
  const said: string[] = [];
  const more = { ...look, coins: [coin, ...look.coins], folios: [folio, ...look.folios] };
  assert.deepEqual(deeds(more, NOTHING, (name, text) => void said.push(`${name}: ${text}`)).map((deed) => deed.name), names);
  assert.ok(said.includes(`coin ${keyOf(90)}: RangeError: Division by zero`), said.join("\n"));
  assert.ok(said.includes(`portfolio ${keyOf(92)}: RangeError: Division by zero`), said.join("\n"));
});

test("the log says when a price is old, and when the keeper has too little of something", () => {
  const { look } = firstDue("take over");
  const linesOf = (seen: Look) => {
    const lines: string[] = [];
    warn(seen, (name, text) => void lines.push(`${name}: ${text}`));
    return lines;
  };
  assert.deepEqual(linesOf(look), []);

  const [state] = look.coins;
  const old = (market: Partial<Market>, slots: bigint): Look => {
    return { ...look, coins: [{ ...state!, slot: state!.market!.lastOracleSlot + slots, market: { ...state!.market!, ...market } }] };
  };
  const line = `price of ${state!.coin.mint}: there has been none for 1.5 days, and somebody has a position`;
  assert.deepEqual(linesOf(old({}, 398_000n)), []);
  assert.deepEqual(linesOf(old({}, 597_000n)), [line]);
  assert.deepEqual(linesOf(old({ oiLong: 0n, oiShort: 0n, rawBasisLong: 0n, rawBasisShort: 0n }, 597_000n)), []);
  assert.deepEqual(linesOf(old({ status: WIND_DOWN }, 597_000n)), []);

  const little = linesOf({ ...look, keeper: { ...look.keeper, lamports: 10_000_000n } });
  assert.equal(little[0], "fees: the keeper has 0.010000 SOL left for them");
  assert.match(little[1]!, /^takeovers: the keeper has 0\.000000 SOL for them, and the largest position needs 0\.\d{6} SOL$/);
  assert.equal(little.length, 2);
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
    "", // the first price and the money come with the first position
  ]);
});

test("somebody waits for the money of others until nothing is due for him, and the next time as long again", () => {
  const { look, deed } = firstDue("take over");
  const [her, other] = [loserIn(deed), String(keyOf(3))];
  const book = { ...deed, name: "book", instructions: [], helps: her };
  const first = whoWaits(new Map(), [book, { ...book, helps: other }], at, 1_000);
  assert.deepEqual([...first], [[her, 1_000], [other, 1_000]]);
  // also while she is taken over, because she has waited long enough
  for (const due of [book, deed]) assert.deepEqual([...whoWaits(first, [due], at, 4_500)], [[her, 1_000]]);
  assert.deepEqual([...whoWaits(first, [], at, 5_000)], []);
  // whoever is in need without a debtor does not wait
  assert.deepEqual([...whoWaits(new Map(), [deed], look.at, 5_000)], []);
});

test("whoever is broke and owes somebody something is closed before the other one is", () => {
  const { look, state, shareOf } = broke();
  const other = twinOf(state);
  const debtor = { address: keyOf(110), portfolio: shareOf(50) };
  // she has won twice what she loses in the other coin, and the buffer of the market pays it when he is closed
  const [place] = shareOf(20).positions;
  const gain = -2n * resultOf(place!, state.market!);
  const [lost] = other.moved(shareOf(20)).positions;
  const positions = [{ ...place!, side: FLAT, rawBasis: 0n, posPnl: gain }, { ...lost!, place: place!.place + 1 }];
  const winner = { address: keyOf(111), portfolio: { ...shareOf(20), positions } };
  const market = { ...state.market!, totalPosPnl: gain, realizedPool: 0n, bankruptcyBuffer: 10n * gain };
  const both = { ...look, coins: [{ ...state, market }, other.state], folios: [debtor, winner] };
  const [his, hers] = [debtor, winner].map((f) => String(f.address));
  const closings = deeds(both).filter((deed) => allClosedBy(deed).length > 0);
  assert.deepEqual([...new Set(closings.flatMap(allClosedBy))], [his]);
  assert.ok(closings.some((deed) => deed.helps === hers && deed.isUrgent));
  // but she does not wait for it for ever
  const waited = deeds(both, { ...NOTHING, waited: new Set([hers!]) }).flatMap(allClosedBy);
  assert.deepEqual(new Set(waited), new Set([his, hers]));
});

test("the oldest price comes first, whatever coin it is", () => {
  const { look, deed } = firstDue("tend");
  const state = look.coins.find((one) => String(one.coin.mint) === deed.mint)!;
  const coins = [30n, 10n, 40n, 20n].map((age, n) => {
    const twin = twinOf(state, 100 + 5 * n).state;
    return { ...twin, market: { ...twin.market!, lastOracleSlot: state.market!.lastOracleSlot - age } };
  });
  const due = deeds({ ...look, coins, folios: coins.map(({ coin, maker }) => ({ address: coin.maker, portfolio: maker! })) });
  const tends = due.filter((one) => one.name.startsWith("tend"));
  assert.deepEqual(tends.map((one) => state.market!.lastOracleSlot - one.markSlot), [40n, 30n, 20n, 10n]);
});

test("a vault without a portfolio gets one, if people have bought the coin", () => {
  const { look } = firstDue("tend");
  const dueWith = (money: bigint, market = look.coins[0]!.market) => {
    const [{ coin, ...rest }] = look.coins as [CoinState];
    const coins = [{ ...rest, coin: { ...coin, x: coin.x0 + money }, market, maker: null }];
    return deeds({ ...look, coins, folios: [] }).map((one) => [one.name.split(" ")[0], one.why]);
  };
  const half = LAMPORTS / 2n;
  assert.deepEqual(dueWith(half), [["open", "the vault needs a new portfolio"]]);
  assert.deepEqual(dueWith(half, null), [["open", "the old market has ended"]]);
  assert.deepEqual(dueWith(half - 1n, null), []);
  assert.ok(dueWith(half - 1n).every(([name]) => name !== "open"));
});

/** The first look with a coin that waits for its move to Raydium. */
function soldOut(): { look: Look; deed: Deed; state: CoinState } {
  const { look, deed } = firstDue("move");
  return { look, deed, state: look.coins.find((one) => String(one.coin.mint) === deed.mint)! };
}
const lateIn = (look: Look, memory = NOTHING) => deeds(look, memory).filter((deed) => deed.isLate);

test("a coin that is sold out moves to Raydium, and nothing waits for that", () => {
  let count = 0;
  for (const { look, due } of everyRound()) {
    const waits = look.coins.filter(({ coin }) => coin.aside > 0n).map(({ coin }) => `move ${coin.mint} to Raydium`);
    const late = due.filter((deed) => deed.isLate);
    assert.deepEqual(late.map((deed) => deed.name), waits);
    // behind everything else
    assert.deepEqual(due.slice(due.length - late.length), late);
    count += late.length;
  }
  assert.ok(count > 10, `${count} moves`);

  const { look, deed, state } = soldOut();
  assert.deepEqual(namesOf(deed), ["pad 14"]);
  // the vault's money can be out as collateral, and a price in front brings it back
  const lent = state.cash - state.coin.aside / 2n;
  const maker = { ...state.maker!, capital: state.maker!.capital + lent };
  const [short] = lateIn({ ...look, coins: [{ ...state, cash: state.cash - lent, maker }] });
  assert.deepEqual(namesOf(short!), ["pad 8", "pad 14"]);

  const { mover } = at.of(state.coin.mint);
  const keys = deed.instructions.at(-1)!.keys.map(({ pubkey }) => String(pubkey));
  for (const key of [KEEPER, CONFIG.ammConfig, mover]) assert.ok(keys.includes(String(key)));
  const price = { ...deed, name: `tend ${deed.mint}`, isLate: false };
  assert.deepEqual(apart([deed], [price], look), [deed]);
  assert.deepEqual(apart([price], [deed], look), [price]);
  assert.deepEqual(apart([deed], [deed], look), []);
  assert.deepEqual(lateIn({ ...look, config: null }), []);
});

test("if Raydium refuses a coin for a week, what waits for it goes into the coin's own pool", () => {
  const { look, deed, state } = soldOut();
  const { coin } = state;
  const namesAfter = (slots: bigint, ...refused: string[]) => {
    const slot = coin.ended + slots;
    const coins = [{ ...state, slot, market: { ...state.market!, lastOracleSlot: slot - WHOLE } }];
    return lateIn({ ...look, coins }, { ...NOTHING, refused: new Set(refused) }).map((one) => [one.name, namesOf(one).at(-1)]);
  };
  const [move, keep] = [[deed.name, "pad 14"], [`keep ${coin.mint} in its own pool`, "pad 16"]];
  assert.deepEqual(namesAfter(PATIENCE - 1n, deed.mint), [move]);
  // also then it is tried once more before
  assert.deepEqual(namesAfter(PATIENCE), [move]);
  assert.deepEqual(namesAfter(PATIENCE, deed.mint), [keep]);

  const failed = (program: PublicKey) => [`Program ${program} failed: custom program error: 0x1770`];
  assert.deepEqual(refusedIn(deed, at, [...failed(RAYDIUM), ...failed(at.pad)]), [deed.mint]);
  // the keeper could not pay for it, which says nothing about Raydium
  assert.deepEqual(refusedIn(deed, at, failed(SYSTEM_PROGRAM)), []);
});

/** A coin that has moved, and its pool on Raydium with three times as much money as its own and the same price. */
function moved(): { look: Look; state: CoinState; pool: Pool; withPool: (change: Partial<Pool["raydium"]>) => Look } {
  for (const { look } of everyRound()) {
    const state = look.coins.find(({ coin }) => !coin.pool.equals(NOBODY));
    if (!state || look.coins.length > 1) continue;
    const { mint, pool: address, x, y } = state.coin;
    const rates = { tradeRate: 2_500n, creatorRate: 7_500n, creatorFees: 0n, collected: 0n };
    const raydium = { address, mint, ammConfig: CONFIG.ammConfig, sol: 3n * x, coins: 3n * y, ...rates, isOpen: true };
    const withPool = (change: Partial<Pool["raydium"]>) => {
      return { ...look, pools: new Map([[String(mint), { raydium: { ...raydium, ...change }, coins: null }]]) };
    };
    return { look, state, pool: { raydium, coins: null }, withPool };
  }
  assert.fail();
}

test("the fees of a pool on Raydium are fetched when they are worth it", () => {
  const { look, state, withPool } = moved();
  const calls = (creatorFees: bigint, collected: bigint) => {
    return lateIn(withPool({ creatorFees, collected })).map((deed) => {
      const programs = deed.instructions.map(({ programId }) => (programId.equals(RAYDIUM) ? "raydium" : ""));
      return [deed.name, deed.why, ...programs, ...namesOf(deed)];
    });
  };
  const name = `fetch the fees of ${state.coin.mint} from Raydium`;
  assert.deepEqual(calls(30_000_000n, 20_000_000n), [[name, "0.050000 SOL wait there", "raydium", "", "pad 15"]]);
  // somebody has let Raydium pay already
  assert.deepEqual(calls(0n, 50_000_000n), [[name, "0.050000 SOL wait there", "", "pad 15"]]);
  assert.deepEqual(calls(30_000_000n, 19_999_999n), []);
  assert.deepEqual(lateIn(look), []);
});

test("the two pools of a coin are brought together when that pays", () => {
  const { state, pool, withPool } = moved();
  const apartBy = (bps: bigint) => withPool({ sol: (pool.raydium.sol * (10_000n + bps)) / 10_000n });
  const gainAt = (look: Look) => {
    const [deed, ...others] = lateIn(look);
    assert.equal(others.length, 0);
    if (!deed) return null;
    assert.equal(deed.name, `level ${state.coin.mint}`);
    assert.ok(bytesOf(deed.instructions, KEEPER) <= MOST_BYTES);
    return Number(/the keeper gains (\d+\.\d{6}) SOL$/.exec(deed.why)![1]);
  };
  // both pools take 1%
  for (const bps of [-199n, 0n, 199n]) assert.equal(gainAt(apartBy(bps)), null, `${bps}`);
  for (const bps of [-400n, 400n]) assert.ok(gainAt(apartBy(bps))! > 0.001, `${bps}`);
  assert.ok(gainAt(apartBy(1_000n))! > gainAt(apartBy(400n))!);
  // with little money less of it, and with none nothing
  const poor = (lamports: bigint) => ({ ...apartBy(1_000n), keeper: { ...apartBy(1_000n).keeper, lamports } });
  assert.ok(gainAt(poor(LAMPORTS / 4n))! < gainAt(apartBy(1_000n))!);
  assert.equal(gainAt(poor(1_000_000n)), null);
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
  const pots = [["bankruptcyBuffer", "0.015000 SOL come back from the buffer"], ["rewardAccrued", "0.015000 SOL of rewards"]] as const;
  for (const [pot, why] of pots) {
    assert.deepEqual(dueWith({ [pot]: 15_000_000n }).map((deed) => [...namesOf(deed), deed.why]), [["pad 8", why]]);
  }
  assert.deepEqual(dueWith({}).map(namesOf), [["core 26"]]);
});

test("a coin that has never had a market is left to its creator", () => {
  const { look } = firstDue("tend");
  const coins = look.coins.map((c) => ({ ...c, coin: { ...c.coin, market: NOBODY, maker: NOBODY }, market: null, maker: null }));
  assert.deepEqual(deeds({ ...look, coins, folios: [] }), []);
});

test("a portfolio in a market that is too new for the list of coins waits for the next look", () => {
  const { look } = firstDue("close the position");
  assert.deepEqual(deeds({ ...look, coins: [] }), []);
});

test("what writes the same account waits", () => {
  const { look, deed } = firstDue("tend");
  assert.deepEqual(apart([deed], [], look), [deed]);
  assert.deepEqual(apart([deed, deed], [], look), [deed]);
  assert.deepEqual(apart([deed], [deed], look), []);
});

test("what closes a broke position waits for no price, and no price for it", () => {
  const { look, deed } = firstDue("close the position");
  const price = { ...firstDue("tend").deed, name: `tend ${deed.mint}` };
  assert.deepEqual(apart([deed, price], [], look), [deed, price]);
  assert.deepEqual(apart([deed], [price], look), [deed]);
  assert.deepEqual(apart([deed], [deed], look), []);
});
