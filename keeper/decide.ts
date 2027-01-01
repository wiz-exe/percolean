/**
 * What there is to do, decided from the accounts and from what the keeper remembers. No network and no key here.
 *
 * Anybody may send all of this, and the programs check it again. So a wrong decision costs a fee and nothing else. Money of the keeper
 * moves only in a takeover and between the two pools of a coin, and the last instruction there is refused if he would not gain from it.
 */
import {
  ACTIVE,
  type Account,
  type Addresses,
  BPS,
  type Coin,
  type CoinState,
  type Config,
  FLAT,
  LAMPORTS,
  LONG,
  MAX_PRICE,
  MOST_BYTES,
  type Market,
  NOBODY,
  PATIENCE,
  type Portfolio,
  type Position,
  type PublicKey,
  type Refused,
  SHORT,
  SOL_MINT,
  SU,
  type Tended,
  type Trader,
  type TransactionInstruction,
  WIND_DOWN,
  type Wait,
  actions,
  attempt,
  bytesOf,
  contractsOf,
  core,
  equityOf,
  exitPrice,
  explain,
  isEmpty,
  isTakeable,
  pad,
  price,
  priceOf,
  quoteFill,
  raydium,
  tend,
  unwrap,
  usable,
  value,
  valueOfAll,
  venues,
  wrap,
} from "../sdk/src/index.ts";
import {
  liquidate,
  marginOf,
  marketOf,
  max,
  min,
  positionIn,
  refresh,
  resultOf,
  takeover,
  under,
  withDeposit,
  withdrawable,
} from "../sdk/src/engine.ts";

export type Folio = { readonly address: PublicKey; readonly portfolio: Portfolio };
/** A coin's pool on Raydium, and what the keeper has of the coin. null: no token account. */
export type Pool = { readonly raydium: raydium.RaydiumPool; readonly coins: bigint | null };

/** The accounts at one moment, or almost: a decision from two moments that do not fit together is refused by the programs. */
export type Look = {
  readonly at: Addresses;
  readonly coins: readonly CoinState[];
  /** Everybody who has a place in one of these coins, also the vaults. */
  readonly folios: readonly Folio[];
  readonly keeper: Trader;
  /** null: it cannot be read. */
  readonly config: Config | null;
  /** By the mint, of coins that have moved to Raydium. Not every look has all of them. */
  readonly pools: ReadonlyMap<string, Pool>;
};

/** One transaction. `name` stays the same as long as the same thing is to be done. `mint`: the coin that it is for. */
type Plan = {
  readonly name: string;
  readonly mint: string;
  readonly why: string;
  readonly instructions: readonly TransactionInstruction[];
  /** It is for a broke position. Every price until this is done can cost somebody money. */
  readonly isUrgent?: boolean;
  /** Nobody is in need because of it, so it takes no place of anything else. */
  readonly isLate?: boolean;
  /** The portfolio of somebody who is left alone until this is done, because it brings him money. */
  readonly helps?: string;
  /** Only for a price. true: there is more than a step to go behind it, so the next one does not wait until this one is through. */
  readonly goesOn?: boolean;
};
/** `mark`: Core's price for the coin when this was decided, and the slot that it is from. */
export type Deed = Plan & { readonly mark: bigint; readonly markSlot: bigint };

/** What the keeper remembers of the last seconds. */
export type Memory = {
  /** What is on its way for broke positions. */
  readonly running: readonly Deed[];
  /** The portfolios for which op 12 was refused, and the coins that could not move to Raydium. */
  readonly refused: ReadonlySet<string>;
  /** Those whose owners have waited long enough for the money of others. */
  readonly waited: ReadonlySet<string>;
  /** In which slot something with this name went through the last time. */
  readonly done: ReadonlyMap<string, bigint>;
};
export const NOTHING: Memory = { running: [], refused: new Set(), waited: new Set(), done: new Map() };

/** For the log. Nobody needs the same `name` in every look. `lasting`: only if it has been so for this long, in ms. */
export type Say = (name: string, text: string, lasting?: number) => void;

/** A portfolio with its markets. */
type Owned = Folio & Account;

type Step = readonly TransactionInstruction[];

/** The next price of a coin. */
type Next = {
  /** The coin as this price leaves it. */
  readonly after: Tended | Refused;
  /** The `tend` that brings it. In front of it op 10 for the losers whom it would wait for, if they are few. */
  readonly first: Step;
  /** Everybody whom it makes broke, as he is then. Not the vault: the `tend` brings it the money. */
  readonly broke: readonly Owned[];
};

type Scene = Omit<Look, "folios"> & {
  /** All by the number of the market: its coin, everybody who has a place in it, and for whom op 12 would close this one first. */
  readonly coinOf: ReadonlyMap<bigint, CoinState>;
  readonly holders: ReadonlyMap<bigint, readonly Owned[]>;
  readonly broke: ReadonlyMap<bigint, readonly Owned[]>;
  /** The keeper's portfolio, and the token account through which his SOL goes to Core and back. */
  readonly own: PublicKey;
  readonly purse: PublicKey;
  readonly memory: Memory;
  readonly say: Say;
};
type View = Scene & {
  readonly next: ReadonlyMap<CoinState, Next>;
  /** Whose positions are being closed, and the coins that get a new price with that. */
  readonly closed: ReadonlySet<string>;
  readonly moved: ReadonlySet<string>;
};

/** `find` for each of them. If something is wrong with one, the log says so and the others go on. */
function each<T, R>(say: Say, all: Iterable<T>, nameOf: (one: T) => string, find: (one: T) => readonly R[]): R[] {
  return [...all].flatMap((one) => {
    try {
      return find(one);
    } catch (problem) {
      say(nameOf(one), String(problem));
      return [];
    }
  });
}
const ofCoin = ({ coin }: CoinState) => `coin ${coin.mint}`;
const ofFolio = ({ address }: Folio) => `portfolio ${address}`;

/** So many slots after a price the next one can take a whole step. */
const WHOLE = 4n;
/** A minute in slots. Traders bring prices, and with them the money that the vault needs. So for this long a coin is left to them. */
const MINUTE = 276n;

/** A coin at the time when a transaction runs that is made now. That is never sooner than a whole step after the last price. */
function inTime(state: CoinState): CoinState {
  const { market, slot } = state;
  return market?.status === ACTIVE ? { ...state, slot: max(slot, market.lastOracleSlot + WHOLE) } : state;
}

/** Everything that is due, the most urgent first. */
export function deeds(look: Look, memory = NOTHING, say: Say = () => {}): Deed[] {
  const { at, keeper } = look;
  const tended = new Map(each(say, look.coins, ofCoin, (c) => [inTime(c)].map((state) => [state, tend(state)] as const)));
  // the oldest price first, or the same coins would get all places again and again
  const coins = [...tended.keys()].sort((a, b) => Number(markSlotOf(a) - markSlotOf(b)));
  const coinOf = new Map(coins.flatMap((c) => (c.market ? [[c.market.marketId, c] as const] : [])));
  const holders = new Map([...coinOf.keys()].map((id) => [id, [] as Owned[]]));
  const broke = new Map([...coinOf.keys()].map((id) => [id, [] as Owned[]]));
  each(say, look.folios, ofFolio, (f) => {
    const ids = f.portfolio.positions.map((p) => p.marketId);
    // a market can be so new that only the portfolio shows it
    if (!ids.every((id) => coinOf.has(id))) return [];
    const one = { ...f, markets: new Map(ids.map((id) => [id, coinOf.get(id)!.market!])) };
    const first = brokeIn(one, keeper.slot);
    for (const id of ids) holders.get(id)!.push(one);
    if (first !== undefined) broke.get(first)!.push(one);
    return [];
  });
  const [own, purse] = [at.portfolio(keeper.user), at.tokens(keeper.user, SOL_MINT)];
  const scene = { ...look, coins, coinOf, holders, broke, own, purse, memory, say };
  const next = new Map(each(say, tended, ([c]) => ofCoin(c), ([c, after]) => [[c, nextOf(scene, c, after)] as const]));
  const closings = largestFirst(each(say, next, ([c]) => ofCoin(c), ([c, then]) => closeBroke(scene, c, then)));

  // where op 12 was refused it can be refused again, and nobody else may wait for it
  const isSure = (plan: Plan) => !closedBy(plan, at).some((address) => memory.refused.has(address));
  const sent = [...memory.running, ...closings.filter(isSure)];
  const closed = new Set(sent.flatMap((plan) => closedBy(plan, at)));
  const moved = new Set(sent.flatMap((plan) => (plan.instructions.some((one) => one.programId.equals(at.pad)) ? [plan.mint] : [])));
  const v: View = { ...scene, next, closed, moved };
  const inCoins = <R>(find: (v: View, state: CoinState) => readonly R[]) => each(say, coins, ofCoin, (c) => find(v, c));
  const plans = [...closings, ...largestFirst(inCoins(takeOver)), ...[tendCoin, clearDead, endMarket].flatMap(inCoins)];
  const late = [moveCoin, fetchFees, levelPools].flatMap(inCoins).map((plan) => ({ ...plan, isLate: true }));
  const marks = new Map(coins.map((c) => [c.coin.mint.toBase58(), { mark: c.market?.markPrice ?? 0n, markSlot: markSlotOf(c) }]));
  return [...plans, ...late].map((plan) => ({ ...plan, ...marks.get(plan.mint)! }));
}
const markSlotOf = ({ market }: CoinState) => market?.lastOracleSlot ?? 0n;

/** Something for one portfolio. The largest `weight` comes first, over all coins. */
type Found = { readonly plan: Plan; readonly weight: bigint };
const largestFirst = (found: readonly Found[]) => found.toSorted((a, b) => Number(b.weight - a.weight)).map(({ plan }) => plan);

const isCore = (at: Addresses, one: TransactionInstruction, op: number) => one.programId.equals(at.core) && one.data[0] === op;
/** The portfolio that op 10 or 12 settles. */
const settledBy = ({ keys }: TransactionInstruction) => keys[1]!.pubkey.toBase58();
/** The portfolios in which this closes what is broke. */
const closedBy = ({ instructions }: Plan, at: Addresses) => instructions.filter((one) => isCore(at, one, 12)).map(settledBy);

/**
 * Since when somebody waits for the money of others, in ms, by his portfolio. He begins when something is due that helps him. When nothing
 * is due for him any more he is forgotten, so the next time he can wait as long again.
 */
export function whoWaits(before: ReadonlyMap<string, number>, due: readonly Plan[], at: Addresses, now: number): Map<string, number> {
  const after = new Map<string, number>();
  for (const { helps, instructions } of due) {
    if (helps) after.set(helps, before.get(helps) ?? now);
    // whoever has waited long enough is closed or taken over
    const others = helps ? [] : instructions.filter((one) => isCore(at, one, 12) || isCore(at, one, 15)).map(settledBy);
    for (const one of others) if (before.has(one)) after.set(one, before.get(one)!);
  }
  return after;
}

/**
 * For whom op 12 was refused: the last one that the log of a simulation shows. If it shows something else it can be any of them. Or the
 * coin, if the pad or Raydium has refused its move. It does not count if the keeper could not pay for it.
 */
export function refusedIn(deed: Plan, at: Addresses, logs: readonly string[]): string[] {
  if (deed.name === moveOf(deed.mint)) return logs.some((line) => line.startsWith(`Program ${at.pad} failed`)) ? [deed.mint] : [];
  const ran = logs.filter((line) => line === `Program ${at.core} invoke [1]`).length;
  const last = deed.instructions.filter(({ programId }) => programId.equals(at.core))[ran - 1];
  return last && isCore(at, last, 12) ? [settledBy(last)] : closedBy(deed, at);
}

/**
 * The first of these deeds that can run at the same time: no two of them, and none with a running one, write the same account.
 * What op 10 and 12 write does not count. They settle portfolios in any order, and a coin must not wait for another one because
 * somebody has lost in both. So what closes a broke position waits for nothing, and nothing waits for it. The same goes for what is
 * late: no price waits until a coin has moved to Raydium.
 */
export function apart<T extends Plan>(due: readonly T[], running: Iterable<Plan>, { at, keeper }: Look): T[] {
  const shared = new Set([at.coreVault, at.dex, keeper.user].map(String));
  const claims = (deed: Plan) => {
    if (deed.isLate || closedBy(deed, at).length > 0) return [deed.name];
    const others = deed.instructions.filter((one) => !isCore(at, one, 10));
    const keys = others.flatMap((one) => one.keys.filter((key) => key.isWritable).map((key) => key.pubkey.toBase58()));
    return [deed.name, ...keys.filter((key) => !shared.has(key))];
  };
  const busy = new Set([...running].flatMap(claims));
  return due.filter((deed) => {
    const wanted = claims(deed);
    if (wanted.some((one) => busy.has(one))) return false;
    for (const one of wanted) busy.add(one);
    return true;
  });
}

const sol = (n: bigint) => `${(Number(n) / Number(LAMPORTS)).toFixed(6)} SOL`;
/** All coins of a launch at this price. */
const worth = (price: bigint) => `${(Number(valueOfAll(price)) / Number(LAMPORTS)).toFixed(2)} SOL`;
const coins = (su: bigint) => `${(su / 100n).toLocaleString("en-US")} coins`;

const isOpen = (p: Position | undefined) => p !== undefined && p.side !== FLAT;

/** So many portfolios are settled for a coin in one look. That takes about ten transactions. The others are due again next time. */
const MOST_STEPS = 200;
/** So many of them mostly fit into a transaction that ends with a `tend`. */
const MOSTLY = 16;
/** So many positions are closed or taken over one by one, the largest first. Somebody can open thousands of tiny ones. */
const LARGEST = 4;

type Part = { readonly from: number; readonly size: number; readonly instructions: Step };

/** These steps in as few transactions as they fit into, each with `first` in front and room for `last`, without what is too large. */
function packed(v: Scene, steps: readonly Step[], first: Step, last: Step = []): Part[] {
  const partOf = (from: number, size: number) => [...first, ...steps.slice(from, from + size).flat()];
  const fits = (from: number, size: number) => bytesOf([...partOf(from, size), ...last], v.keeper.user) <= MOST_BYTES;
  const parts: Part[] = [];
  // To see whether they fit takes as long as to make the transaction. So it begins with as many as there are in the part before.
  for (let [from, size] = [0, MOSTLY]; from < steps.length; from += size) {
    size = Math.min(size, steps.length - from);
    while (size > 1 && !fits(from, size)) size--;
    while (from + size < steps.length && fits(from, size + 1)) size++;
    if (size > 1 || fits(from, size)) parts.push({ from, size, instructions: partOf(from, size) });
  }
  return parts;
}

type Work = { readonly mint: PublicKey; readonly what: string; readonly why: string; readonly steps: readonly Step[] };

/**
 * These steps in as many transactions as they need. The first one has `last` at its end, so that it always finds room. The others have
 * the same names whatever they belong to, so that `apart` lets only one list of settlements for a coin through. What it holds back is
 * due again later.
 */
function inParts(v: Scene, { mint, what, why, steps }: Work, ...last: Step): Plan[] {
  const [first = [], ...parts] = packed(v, steps.slice(0, MOST_STEPS), [], last).map(({ instructions }) => instructions);
  const plan = (name: string, instructions: Step): Plan => ({ name, mint: mint.toBase58(), why, instructions });
  return [plan(`${what} ${mint}`, [...first, ...last]), ...parts.map((part, n) => plan(`settle in ${mint}, part ${n + 2}`, part))];
}

const refreshOf = ({ at }: Scene, f: Folio) => {
  return core.refresh(at, { portfolio: f.address, markets: core.marketsOf([f.portfolio]) });
};
const canRefresh = (f: Owned) => !("error" in attempt(() => refresh(f.portfolio, f.markets)));

/** A coin and these portfolios after op 10 for all of them. */
function settled(state: CoinState, folios: readonly Owned[]): { state: CoinState; folios: ReadonlyMap<Owned, Owned> } {
  const { marketId } = state.coin;
  let market = state.market!;
  const after = folios.map((f) => {
    const { portfolio, markets } = refresh(f.portfolio, new Map(f.markets).set(marketId, market));
    market = marketOf(markets, marketId);
    return [f, { ...f, portfolio, markets }] as const;
  });
  return { state: { ...state, market }, folios: new Map(after) };
}

// broke portfolios

/** The market of the first position that op 12 would close. */
function brokeIn({ portfolio, markets }: Owned, slot: bigint): bigint | undefined {
  // Core refuses it while free money is left. To see that for most people here saves most of the time.
  const debts = portfolio.positions.map((p) => under(-p.posPnl - resultOf(p, marketOf(markets, p.marketId)), p.lockedMm));
  if (portfolio.capital > debts.reduce((a, b) => a + b, 0n)) return undefined;
  const after = attempt(() => liquidate(portfolio, markets, slot));
  if ("error" in after) return undefined;
  return portfolio.positions.find((p) => isOpen(p) && !isOpen(positionIn(after.portfolio, p.marketId)))?.marketId;
}

/** `after`: what a `tend` alone would do. */
function nextOf(v: Scene, state: CoinState, after: Tended | Refused): Next {
  const { coin, market } = state;
  const price = pad.tend(v.at, { mint: coin.mint });
  if (!market) return { after, first: [price], broke: [] };
  const gone = new Set(v.broke.get(market.marketId));
  const others = v.holders.get(market.marketId)!.filter((f) => !gone.has(f) && !f.address.equals(coin.maker));
  const isHeld = !("error" in after) && after.waits === "losers";
  const losers = isHeld ? losersIn(v, state, leftIn(state, 1n)) : [];
  const first = [...losers.map((f) => refreshOf(v, f)), price];
  // if there are more than fit in front of op 12, `tendCoin` settles them in several transactions
  if (losers.length === 0 || losers.length > MOSTLY || bytesOf(first, v.keeper.user) > MOST_BYTES) {
    return { after, first: [price], broke: brokeAt(after, market, others) };
  }
  const now = settled(state, losers);
  const then = tend(now.state);
  return { after: then, first, broke: brokeAt(then, market, others.map((f) => now.folios.get(f) ?? f)) };
}

/** Who of these is broke at the next price of a market, as he is then. */
function brokeAt(after: Tended | Refused, before: Market, folios: readonly Owned[]): Owned[] {
  if ("error" in after || after.state.market!.markPrice === before.markPrice) return [];
  const { market, slot } = after.state;
  const then = folios.map((f) => ({ ...f, markets: new Map(f.markets).set(before.marketId, market!) }));
  return then.filter((f) => brokeIn(f, slot) !== undefined);
}

/** A broke position. `isSoon`: it is broke at the next price. */
type Broke = { readonly f: Owned; readonly weight: bigint; readonly isSoon: boolean };

/**
 * Op 12 for everybody who cannot pay his losses. If it is the next price that makes one broke, this price goes in front of it, so
 * that there is no other one in between. What the vault loses of its own position with that is booked by the next `tend`.
 *
 * Whoever pays in a little just before can make Core refuse it, and with it all that is in the same transaction. So the largest
 * positions have one each, and so does everybody for whom it was refused.
 *
 * The portfolio of a vault is closed only if a `tend` alone cannot bring it the money.
 */
function closeBroke(v: Scene, { coin, market }: CoinState, { after, first, broke: soon }: Next): Found[] {
  if (!market) return [];
  const running = new Set(v.memory.running.flatMap((deed) => closedBy(deed, v.at)));
  const isHelped = (f: Owned) => f.address.equals(coin.maker) && !("error" in after);
  const sizeOf = (f: Owned) => value(contractsOf(positionIn(f.portfolio, coin.marketId)!, market), market.markPrice);
  const listed = (some: readonly Owned[], isSoon: boolean) => some.map((f): Broke => ({ f, weight: sizeOf(f), isSoon }));
  const all = [...listed(v.broke.get(coin.marketId)!.filter((f) => !isHelped(f)), false), ...listed(soon, true)];
  const largest = new Set(all.sort((a, b) => Number(b.weight - a.weight)).slice(0, LARGEST));
  const broke = all.filter(({ f }) => !running.has(f.address.toBase58())).slice(0, MOST_STEPS);

  const found: Found[] = [];
  const shared: Broke[] = [];
  for (const one of broke) {
    const { f, weight, isSoon } = one;
    const isRefused = v.memory.refused.has(f.address.toBase58());
    const { debts, isEnough } = debtsTo(v, f, (then) => brokeIn(then, v.keeper.slot) === undefined);
    if (isEnough && !v.memory.waited.has(f.address.toBase58())) {
      found.push(...collect(v, f, debts).map((plan) => ({ plan: { ...plan, isUrgent: true }, weight })));
      continue;
    }
    // if what others owe him is not enough, he can at least pay more of his own debt with it
    const payers = isEnough || isRefused ? [] : debts.flatMap(({ losers }) => losers).slice(0, LARGEST);
    const help = payers.map((loser) => refreshOf(v, loser));
    const alone = (some: Step) => close(v, coin, [one], [...some, ...(isSoon ? first : [])]);
    if (!largest.has(one) && !isRefused && help.length === 0) shared.push(one);
    else found.push(...([help, []].map(alone).find((plans) => plans.length > 0) ?? []));
  }
  const rest = [false, true].map((isSoon) => shared.filter((one) => one.isSoon === isSoon));
  return [...found, ...close(v, coin, rest[0]!, []), ...close(v, coin, rest[1]!, first)];
}

/** Op 12 for these, in as few transactions as they fit into, each with `first` in front. */
function close(v: Scene, { mint }: Coin, some: readonly Broke[], first: Step): Found[] {
  const steps = some.map(({ f }) => [core.liquidate(v.at, { portfolio: f.address, markets: core.marketsOf([f.portfolio]) })]);
  return packed(v, steps, first).map(({ from, size, instructions }) => {
    const { f, weight, isSoon } = some[from]!;
    const name = `close the position of ${f.address}${size > 1 ? ` and ${size - 1} smaller ones` : ""} in ${mint}`;
    const why = isSoon ? "broke at the next price" : "broke";
    return { plan: { name, mint: mint.toBase58(), why, instructions, isUrgent: true }, weight };
  });
}

/** What these losers of a coin have to pay, and whoever is broke in it: his lock pays when he is closed, and the buffer of the market. */
type Debt = { readonly state: CoinState; readonly losers: readonly Owned[]; readonly broke: readonly Owned[] };

/** The market when all of this is paid. */
function paid(v: Scene, { state, losers, broke }: Debt): Market {
  const { marketId } = state.coin;
  let market = settled(state, losers).state.market!;
  for (const { portfolio, markets } of broke) {
    const closed = attempt(() => liquidate(portfolio, new Map(markets).set(marketId, market), v.keeper.slot));
    if (!("error" in closed)) market = marketOf(closed.markets, marketId);
  }
  return market;
}

/**
 * What others owe him. A gain in another coin counts for nothing as long as the losers there have not paid it. Core would close a
 * position of somebody who has the money, or let others take it over. `isEnough`: when these losses are booked he is safe.
 */
function debtsTo(v: Scene, f: Owned, isSafe: (after: Owned) => boolean): { debts: Debt[]; isEnough: boolean } {
  const debts: Debt[] = [];
  const isOther = (one: Owned) => !one.address.equals(f.address);
  let after = f;
  for (const p of f.portfolio.positions) {
    const state = v.coinOf.get(p.marketId)!;
    const result = resultOf(p, state.market!);
    if (p.posPnl + result <= 0n) continue;
    const losers = losersIn(v, state, 0n, max(result, 0n)).filter(isOther);
    const debt = { state, losers, broke: v.broke.get(p.marketId)!.filter(isOther) };
    if (losers.length === 0 && debt.broke.length === 0) continue;
    debts.push(debt);
    after = { ...after, markets: new Map(after.markets).set(p.marketId, paid(v, debt)) };
    if (isSafe(after)) return { debts, isEnough: true };
  }
  return { debts, isEnough: false };
}

function collect(v: Scene, { address }: Folio, debts: readonly Debt[]): Plan[] {
  const why = `${address} has won and is short of margin until they pay`;
  const plans = debts.flatMap(({ state, losers, broke }) => {
    const closings = close(v, state.coin, broke.map((f) => ({ f, weight: 0n, isSoon: false })), []);
    return [...book(v, state, losers, why), ...closings.map(({ plan }) => plan)];
  });
  return plans.map((plan) => ({ ...plan, helps: address.toBase58() }));
}

// short locks

/** More money than any takeover needs. */
const PLENTY = 10n ** 6n * LAMPORTS;
/** What brings less than this, in lamports, does not pay: a transaction costs about 10,000 of it, and somebody else can be faster. */
const LEAST_GAIN = 50_000n;
/** So much stays in the keeper's wallet for fees, and for the rent of the accounts that a transaction makes on its way. */
const KEPT = LAMPORTS / 100n;
const moneyOf = ({ lamports }: Trader) => under(lamports, KEPT);
/** What does not pass by itself in this time, in ms, is for the log. */
const LONG_TIME = 600_000;

/**
 * Positions under the maintenance margin. The largest gain comes first, because it belongs to the largest risk. A price that waits
 * for losers goes on first, see `tendCoin`.
 */
function takeOver(v: View, state: CoinState): Found[] {
  const { maker, marketId, mint } = state.coin;
  const { after, first } = v.next.get(state)!;
  if ("error" in after || after.waits === "losers" || first.length > 1) return [];
  // the account that his SOL goes through belongs to somebody else
  if (v.keeper.foreign.length > 0) return [];
  const isShort = (f: Owned) => isTakeable({ ...f, markets: new Map(f.markets).set(marketId, after.state.market!) }, marketId);
  const unitsOf = (f: Owned) => positionIn(f.portfolio, marketId)!.rawBasis;
  const others = (v.holders.get(marketId) ?? []).filter(({ address }) => {
    return !address.equals(v.own) && !address.equals(maker) && !v.closed.has(address.toBase58());
  });
  return [LONG, SHORT].flatMap((side) => {
    const short = others.filter((f) => positionIn(f.portfolio, marketId)!.side === side && isShort(f));
    const largest = short.sort((a, b) => (unitsOf(a) > unitsOf(b) ? -1 : 1)).slice(0, LARGEST);
    return largest.flatMap((f): Found[] => {
      const { debts, isEnough } = debtsTo(v, f, (then) => !isTakeable(then, marketId));
      const isWaiting = isEnough && !v.memory.waited.has(f.address.toBase58());
      if (isWaiting) return collect(v, f, debts).map((plan) => ({ plan, weight: 0n }));
      const one = takeoverOf(v, f, after.state);
      if (one) return [one];
      v.say(`position of ${f.address} in ${mint}`, "it is under its maintenance margin, and a takeover would not pay", LONG_TIME);
      return [];
    });
  });
}

/** A part of a position that the keeper takes over and closes. */
type Piece = {
  readonly quantity: bigint;
  /** The keeper buys to close a short. */
  readonly buys: boolean;
  /** What he has to pay into his portfolio before. */
  readonly deposit: bigint;
  /** His portfolio afterwards. */
  readonly after: Portfolio;
  /** What he has more then. Not above 0 if the piece does not pay for itself. */
  readonly gain: bigint;
};

/**
 * Takes over `asked` contracts, or as many as Core allows, and closes them against the vault. The keeper gets Core's fee. He pays the
 * vault's spread, his own effect on the price, and the distance between Core's price and the curve.
 */
function pieceOf(v: View, loser: Owned, state: CoinState, asked: bigint): Piece {
  const { coin, market, slot } = state;
  const { marketId } = coin;
  const { portfolio: own, markets: ownMarkets } = v.keeper.account;
  const settled = refresh(loser.portfolio, new Map([...ownMarkets, ...loser.markets, [marketId, market!]]));
  const take = (deposit: bigint) => {
    const mine = refresh(deposit > 0n ? withDeposit(own, deposit) : own, settled.markets);
    return takeover(settled.portfolio, mine.portfolio, mine.markets, { marketId, asked, slot });
  };
  // what the keeper lacks shows in what is left of plenty
  const { taker: rich } = take(PLENTY);
  const lacks = under(PLENTY + rich.totalIm, rich.capital + rich.totalLockedMm);
  const deposit = lacks + lacks / 10n;

  const { taker, markets, quantity } = take(deposit);
  const buys = positionIn(loser.portfolio, marketId)!.side === SHORT;
  const account = { portfolio: taker, markets };
  const closed = quoteFill({ ...state, market: marketOf(markets, marketId) }, account, { buys, quantity, reduce: true });
  if ("error" in closed) return { quantity, buys, deposit, after: taker, gain: 0n };
  const gain = equityOf(closed.account) - equityOf({ portfolio: own, markets: settled.markets }) - deposit;
  return { quantity, buys, deposit, after: closed.account.portfolio, gain };
}

/**
 * The largest piece that pays for itself and that the keeper has the money for: all that Core allows, half of it, and so on. null:
 * there is none.
 *
 * If a part is enough, he takes 1% less of it, or a half if Core does not allow what that would leave. Core counts again when the
 * transaction is executed, and if the loser has paid in a little by then, he would have to close more than he has taken over.
 */
function takeoverOf(v: View, loser: Owned, state: CoinState): Found | null {
  const pieceFor = (asked: bigint) => attempt(() => pieceOf(v, loser, state, asked));
  const held = contractsOf(positionIn(loser.portfolio, state.coin.marketId), state.market!);
  let piece = pieceFor(core.EVERYTHING);
  if (!("error" in piece) && piece.quantity < held) {
    const less = [piece.quantity - piece.quantity / 100n, piece.quantity / 2n].map(pieceFor);
    piece = less.find((one) => !("error" in one)) ?? piece;
  }
  const isGood = ({ gain, deposit }: Piece) => gain >= LEAST_GAIN && deposit <= moneyOf(v.keeper);
  while (!("error" in piece) && !isGood(piece)) piece = pieceFor(piece.quantity / 2n);
  if ("error" in piece) return null;

  const { at, keeper, own, purse } = v;
  const { user, account, wrapped } = keeper;
  const { mint, marketId, market } = state.coin;
  const { quantity, buys, deposit, after, gain } = piece;
  const places = account.portfolio.positions;
  // All but half of the gain goes back. If there is less, because the price has moved since the look or somebody has moved it for
  // this, Core refuses it and the takeover with it. The next look counts anew, so nobody stays there because this asks too much.
  const back = withdrawable(after) - gain + max(LEAST_GAIN, gain / 2n);
  const instructions = [
    ...(keeper.exists ? [] : [pad.openPortfolio(at, { user })]),
    ...wrap(at, { user, wrapped, amount: deposit }),
    ...(deposit > 0n ? [core.deposit(at, { portfolio: own, signer: user, from: purse, amount: deposit })] : []),
    pad.tend(at, { mint }),
    refreshOf(v, loser),
    ...(places.length > 0 ? [refreshOf(v, { address: own, portfolio: account.portfolio })] : []),
    core.takeover(at, {
      ...{ loser: loser.address, taker: own, owner: user },
      ...{ market, quantity, markets: core.marketsOf([loser.portfolio, account.portfolio]) },
    }),
    core.trade(at, {
      ...{ user, mint, order: { buys, quantity, limit: buys ? MAX_PRICE : 1n, reduce: true } },
      markets: core.marketsOf([account.portfolio], { marketId, market }),
    }),
    core.withdraw(at, { ...{ portfolio: own, owner: user, to: purse, markets: core.marketsOf([after]) }, amount: back }),
    ...unwrap(at, { user, wrapped, amount: back }),
  ];
  const why = `a ${buys ? "short" : "long"} of ${coins(quantity)}, the keeper gains ${sol(gain)}`;
  return { plan: { name: `take over from ${loser.address} in ${mint}`, mint: mint.toBase58(), why, instructions }, weight: gain };
}

// prices and money

/** In bps. A price that is this close is left alone also after a minute, because a `tend` costs a fee. */
const CLOSE = 10n;
/** In bps of the curve's money: the price waits if the vault is owed more than this. */
const LATE = 15n;
/**
 * So many steps the price can go on behind a `tend` without waiting. Until the losses that are booked then are through it takes two,
 * and if somebody brings a price in every slot one more.
 */
const AHEAD = 3n;
/** Smaller losses, in lamports, are not worth a transaction that does nothing else. It costs about a hundredth of this. */
const WORTH_BOOKING = LAMPORTS / 1_000n;
/**
 * So much money must be on the curve before the keeper pays 0.0042 SOL of rent for a market and a vault's portfolio. To put 0.5 SOL
 * there and take it back costs 0.005 SOL in fees, also for the creator, so nobody makes the keeper pay more than he pays himself.
 */
const WORTH_OPENING = LAMPORTS / 2n;
export const isWorthOpening = ({ x, x0 }: Coin) => x - x0 >= WORTH_OPENING;

const WAITS: Readonly<Record<Wait, string>> = {
  size: "longs have more than 12% of the coins",
  losers: "what the vault has won is not collected from the losers",
  money: "the vault has too little money for the next one",
};

/**
 * What a market needs: a `tend`, or to be made again. A coin that never had a market is left to its creator.
 *
 * Core pays a gain from losses that are booked, and for a user who does nothing somebody else has to book them with op 10. This
 * goes in front of the `tend` as soon as the price could have to wait for it. Winners wait for the rest, but no more than a minute.
 */
function tendCoin(v: View, state: CoinState): Plan[] {
  const { coin, market, maker } = state;
  const { mint } = coin;
  if (coin.market.equals(NOBODY)) return [];
  if ((!market || !maker) && isWorthOpening(coin)) {
    const why = market ? "the vault needs a new portfolio" : "the old market has ended";
    return [{ name: `open ${mint}`, mint: mint.toBase58(), why, instructions: [pad.open(v.at, { payer: v.keeper.user, mint })] }];
  }
  if (!market) return [];
  const { losers, after } = soonIn(v, state);
  if (!("error" in after) && after.waits) v.say(`price of ${mint}`, `it waits, because ${WAITS[after.waits]}`, LONG_TIME);
  const why = reasons(state, after);
  // a second `tend` would take the price further than the first one, and nobody has looked who is broke there
  if (why.length > 0 && v.moved.has(mint.toBase58())) return book(v, state, losers, "the next price would wait for them");
  if (why.length > 0) {
    if (losers.length > 0) why.push(`the losses of ${losers.length} are booked before`);
    const work = { mint, what: "tend", why: why.join(", "), steps: losers.map((f) => [refreshOf(v, f)]) };
    const [price, ...parts] = inParts(v, work, pad.tend(v.at, { mint }));
    const goesOn = !("error" in after) && after.price !== null && isFar(after.price.next, exitPrice(after.state.coin), coin.step);
    return [{ ...price!, goesOn }, ...parts];
  }
  const last = v.memory.done.get(`${BOOKING} ${mint}`);
  if (last !== undefined && state.slot <= last + MINUTE) return [];
  const all = losersIn(v, state, 0n);
  const booked = owed(market) - owed(settled(state, all).state.market!);
  return booked < WORTH_BOOKING ? [] : book(v, state, all, `gains wait for ${sol(booked)}`);
}

const BOOKING = "book losses in";
/** Op 10 for these, and nothing else. */
function book(v: Scene, { coin: { mint } }: CoinState, losers: readonly Owned[], why: string): Plan[] {
  return losers.length === 0 ? [] : inParts(v, { mint, what: BOOKING, why, steps: losers.map((f) => [refreshOf(v, f)]) });
}

/** What Core cannot pay to winners yet. */
const owed = (m: Market) => under(m.totalPosPnl, m.realizedPool);

/** So much may be owed to the vault if the price is to go on for so many steps, or to the exit price if that is nearer. */
function leftIn({ coin, market }: CoinState, steps: bigint): bigint {
  const mark = market!.markPrice;
  const exit = exitPrice(coin);
  const way = min(max(mark, exit) - min(mark, exit), (mark * steps * coin.step) / BPS);
  return under((coin.x * LATE) / BPS, value(coin.netLong + coin.netShort, way));
}

/** Whose losses are to be booked in front of the next `tend`, and what it does then. Whoever is closed with that price is left out. */
function soonIn(v: View, state: CoinState): { losers: Owned[]; after: Tended | Refused } {
  const settle = (left: bigint) => {
    const losers = losersIn(v, state, left).filter((f) => !v.closed.has(f.address.toBase58()));
    return { losers, after: tend(settled(state, losers).state) };
  };
  const few = settle(leftIn(state, AHEAD));
  // all that the vault has won is money for it
  return !("error" in few.after) && few.after.waits === "money" ? settle(0n) : few;
}

/** The largest losers, until no more than `left` is owed. `more`: a gain that is not booked. Core refuses op 10 for a broke one. */
function losersIn(v: Scene, { market }: CoinState, left: bigint, more = 0n): Owned[] {
  const m = market!;
  const found: Owned[] = [];
  let waiting = under(m.totalPosPnl + more, m.realizedPool);
  if (m.status !== ACTIVE || waiting <= left) return found;
  const losses = v.holders.get(m.marketId)!.map((f) => ({ f, loss: -resultOf(positionIn(f.portfolio, m.marketId)!, m) }));
  for (const { f, loss } of losses.sort((a, b) => (a.loss > b.loss ? -1 : 1))) {
    if (loss <= 0n || waiting <= left || found.length === MOST_STEPS) break;
    if (!canRefresh(f)) continue;
    found.push(f);
    waiting -= loss;
  }
  return found;
}

const isFar = (mark: bigint, price: bigint, bps: bigint) => (max(mark, price) - min(mark, price)) * BPS > bps * mark;

/** What a `tend` would change, if that is worth one now. */
function reasons({ coin, market, slot }: CoinState, after: Tended | Refused): string[] {
  if ("error" in after) return ["something is wrong with this coin"];
  const { markPrice: mark, lastOracleSlot: last, maxStaleness, status } = market!;
  const found: string[] = [];
  const books = (c: typeof coin) => [c.netLong, c.netShort, c.longs, c.shorts].join();
  if (books(coin) !== books(after.state.coin)) found.push("the vault's position has changed");
  // with an older price than maxStaleness anybody could end the market
  if (status === ACTIVE && slot > last + maxStaleness / 2n) found.push("the price is old");
  // an empty market takes any price at once, and whoever opens the first position brings it, and the money
  if (status === ACTIVE && isEmpty(market!)) return found;

  const isQuiet = status !== ACTIVE || slot > last + MINUTE;
  // whom one more step makes broke or short of margin is closed or taken over, with a `tend` in front, so the last step can wait
  const isLate = isQuiet || isFar(mark, exitPrice(after.state.coin), coin.step);
  if (isLate && after.price && isFar(mark, after.price.next, CLOSE)) {
    const { next, exact } = after.price;
    found.push(`the price goes from ${worth(mark)} to ${worth(next)} and the curve is at ${worth(exact)}`);
  }
  if (isLate && after.waits) {
    // this one can book for the vault what the next one needs
    const then = tend({ ...after.state, slot: slot + WHOLE });
    if (!("error" in then) && then.price && isFar(mark, then.price.next, CLOSE)) found.push("the price can go on after it");
  }
  if (!isQuiet) return found;
  if (after.buffer > 0n) found.push(`${sol(after.buffer)} for the buffer`);
  if (after.margin > 0n) found.push(`${sol(after.margin)} for the vault's portfolio`);
  if (after.back > 0n) found.push(`${sol(after.back)} come back`);
  if (after.bufferBack > 0n) found.push(`${sol(after.bufferBack)} come back from the buffer`);
  if (after.reward > 0n) found.push(`${sol(after.reward)} of rewards`);
  return found;
}

// positions without a contract

/**
 * When a broke position has taken its whole side of the market with it, everybody on the other side has units that are worth
 * nothing. As long as they are there nobody can open a position on that side. Those of the vault are cleared by `tend`.
 */
function clearDead(v: View, { coin, market }: CoinState): Plan[] {
  if (market?.status !== ACTIVE) return [];
  const id = market.marketId;
  const dead = v.holders.get(id)!.filter((f) => {
    const p = positionIn(f.portfolio, id);
    return isOpen(p) && contractsOf(p, market) === 0n && canRefresh(f) && !f.address.equals(coin.maker);
  });
  if (dead.length === 0) return [];
  const steps = dead.map((f) => [refreshOf(v, f), core.clearDeadLeg(v.at, { market: coin.market, portfolio: f.address })]);
  return inParts(v, { mint: coin.mint, what: "clear positions in", why: `${dead.length} are worth nothing`, steps });
}

// the end of a market

/** Step by step: close every position, fix what the gains are worth, pay them, remove the market. Then `tendCoin` makes a new one. */
function endMarket(v: View, state: CoinState): Plan[] {
  const { coin, market } = state;
  if (!market || market.status === ACTIVE) return [];
  const [why, steps] = market.status === WIND_DOWN ? windDown(v, state) : payOut(v, state);
  return steps.length > 0 ? inParts(v, { mint: coin.mint, what: "end the market of", why, steps }) : [];
}

type Steps = readonly [why: string, steps: readonly Step[]];

function windDown(v: View, { coin, market, slot }: CoinState): Steps {
  const m = market!;
  const open = v.holders.get(m.marketId)!.filter((f) => isOpen(positionIn(f.portfolio, m.marketId)) && canRefresh(f));
  const steps = open.map((f) => [refreshOf(v, f), core.clearDeadLeg(v.at, { market: coin.market, portfolio: f.address })]);
  if (steps.length > 0) return [`${steps.length} positions are closed at the last price`, steps];
  const isOver = isEmpty(m) && m.activeLegs === 0n && slot > m.windDownSlot;
  return ["nobody has a position any more", isOver ? [[core.resolveMarket(v.at, { market: coin.market })]] : []];
}

function payOut(v: View, { coin, market }: CoinState): Steps {
  const m = market!;
  const waiting = v.holders.get(m.marketId)!.map(({ address, portfolio }) => {
    const { place } = positionIn(portfolio, m.marketId)!;
    return [core.claimResolved(v.at, { market: coin.market, portfolio: address, place })];
  });
  if (waiting.length > 0) return [`${waiting.length} gains are paid`, waiting];
  const isPaid = !(m.totalPosPnl || m.realizedPool || m.crossMarginBuffer || m.bankruptcyBuffer || m.rewardAccrued);
  return ["everything is paid", isPaid ? [[core.closeMarket(v.at, { market: coin.market, rentTo: m.rentTo })]] : []];
}

// Raydium

const moveOf = (mint: string) => `move ${mint} to Raydium`;
export const hasMoved = ({ pool }: Coin) => !pool.equals(NOBODY);

/** After the sale what waits for Raydium moves there. If that is refused for a week, it goes into the coin's own pool, part by part. */
function moveCoin(v: View, state: CoinState): Plan[] {
  const { coin, slot } = state;
  if (coin.aside === 0n || !v.config) return [];
  const mint = coin.mint.toBase58();
  const isHopeless = slot >= coin.ended + PATIENCE && v.memory.refused.has(mint);
  const found = isHopeless ? actions.keep(v.at, state) : actions.migrate(v.at, v.config, state, v.keeper.user);
  if ("error" in found) {
    v.say(`${mint} cannot move to Raydium`, explain(found.error));
    return [];
  }
  const waits = `${sol(coin.aside)} and ${coins(coin.out / SU)} wait`;
  const why = isHopeless ? `Raydium has not taken it for a week, and ${waits}` : `${waits} for it`;
  return [{ name: isHopeless ? `keep ${mint} in its own pool` : moveOf(mint), mint, why, instructions: found.instructions }];
}

/** Fees of a pool on Raydium, in lamports, that are worth a transaction. They go into the coin's vault for its creator and the protocol. */
const WORTH_FETCHING = LAMPORTS / 20n;
export const isWorthFetching = ({ creatorFees, collected }: raydium.RaydiumPool) => creatorFees + collected >= WORTH_FETCHING;

function fetchFees(v: View, { coin }: CoinState): Plan[] {
  const pool = v.pools.get(coin.mint.toBase58())?.raydium;
  if (!pool || !isWorthFetching(pool)) return [];
  const { mint, ammConfig, creatorFees, collected } = pool;
  // anybody can have let Raydium pay already, and then only the second step is left
  const first = creatorFees > 0n ? [raydium.collectFees(v.at, { payer: v.keeper.user, mint, ammConfig })] : [];
  const why = `${sol(creatorFees + collected)} wait there`;
  const name = `fetch the fees of ${mint} from Raydium`;
  return [{ name, mint: mint.toBase58(), why, instructions: [...first, pad.collect(v.at, { mint })] }];
}

/** In bps. Both pools take 1% of a trade, so nobody earns anything from a smaller gap between them. */
const GAP = 200n;
export const isApart = (coin: Coin, { sol, coins }: raydium.RaydiumPool) => isFar(priceOf(coin), price(sol, coins), GAP);

/** Buys in the cheaper of the two pools of a coin, and sells in the other. */
function levelPools(v: View, state: CoinState): Plan[] {
  const { mint } = state.coin;
  const pool = v.pools.get(mint.toBase58());
  if (!pool || !isApart(state.coin, pool.raydium)) return [];
  const found = venues.level(v.at, { state, trader: v.keeper, foreign: v.keeper.foreign, ...pool }, LEAST_GAIN);
  if (!found) return [];
  const why = `the prices are apart, the keeper gains ${sol(found.gain + LEAST_GAIN)}`;
  return [{ name: `level ${mint}`, mint: mint.toBase58(), why, instructions: found.instructions }];
}

// how soon to look again

/**
 * In how many slots the fastest price can bring so much to nothing that it matters: positions of a coin that are worth more together
 * than the buffer of its market. Smaller ones cannot end it, however late they are closed. Infinity: there is nothing like that.
 */
export function slotsLeft({ coins, folios }: Look): number {
  const markets = new Map(coins.flatMap(({ market }) => (market?.status === ACTIVE ? [[market.marketId, market] as const] : [])));
  const vaults = new Set(coins.map(({ coin }) => coin.maker.toBase58()));
  const open = new Map<bigint, { readonly left: number; readonly size: bigint }[]>();
  for (const { address, portfolio } of folios) {
    if (vaults.has(address.toBase58())) continue;
    for (const p of usable(() => portfolio.positions) ?? []) {
      const m = markets.get(p.marketId);
      const size = m ? value(contractsOf(p, m), m.markPrice) : 0n;
      if (!m || size === 0n) continue;
      // what others owe him does not count
      const money = max(0n, portfolio.capital + p.lockedMm + min(0n, p.posPnl + resultOf(p, m)));
      const part = Number(money) / Number(size);
      const way = Math.abs(Math.log(p.side === LONG ? Math.max(0, 1 - part) : 1 + part));
      if (!open.has(p.marketId)) open.set(p.marketId, []);
      open.get(p.marketId)!.push({ left: (way * Number(WHOLE * BPS)) / Number(m.maxMoveBps), size });
    }
  }
  const first = [...open].map(([id, all]) => {
    let sum = 0n;
    return all.sort((a, b) => a.left - b.left).find(({ size }) => (sum += size) > markets.get(id)!.bankruptcyBuffer)?.left;
  });
  return Math.min(Infinity, ...first.filter((left) => left !== undefined));
}

// what the operator has to know

/** Slots in a day, a little less: one takes 0.217 seconds on mainnet. */
const DAY = 398_000n;
/** This is enough for about 7,000 transactions, which is two hours with one coin that moves all the time. */
const LITTLE = LAMPORTS / 20n;

/** What no transaction of the keeper can put right. */
export function warn({ coins, folios, keeper }: Look, say: Say): void {
  const markets = new Map(coins.flatMap(({ market }) => (market ? [[market.marketId, market] as const] : [])));
  for (const { coin, market: m, slot } of coins) {
    if (m?.status !== ACTIVE || isEmpty(m) || slot <= m.lastOracleSlot + DAY) continue;
    const days = (Number(slot - m.lastOracleSlot) / Number(DAY)).toFixed(1);
    say(`price of ${coin.mint}`, `there has been none for ${days} days, and somebody has a position`);
  }
  if (keeper.lamports < LITTLE) say("fees", `the keeper has ${sol(keeper.lamports)} left for them`);
  const vaults = new Set(coins.map(({ coin }) => coin.maker.toBase58()));
  const margins = folios.flatMap(({ address, portfolio }) => {
    if (vaults.has(address.toBase58())) return [];
    return portfolio.positions.flatMap((p) => {
      const m = markets.get(p.marketId);
      return m ? [marginOf(p, m, m.imBps)] : [];
    });
  });
  const needs = max(0n, ...margins);
  const has = moneyOf(keeper) + withdrawable(keeper.account.portfolio);
  if (has < needs) say("takeovers", `the keeper has ${sol(has)} for them, and the largest position needs ${sol(needs)}`);
}
