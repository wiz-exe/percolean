/**
 * What there is to do, decided from the accounts alone. No network and no key here.
 *
 * Anybody may send all of this, and the programs check it again. So a wrong decision costs a fee and nothing else. Only a takeover
 * moves money of the keeper, and its result is computed before it is sent.
 */
import {
  ACTIVE,
  type Account,
  type Addresses,
  BPS,
  CONTRACT,
  type CoinState,
  FLAT,
  MAX_PRICE,
  MOST_BYTES,
  type Market,
  NOBODY,
  type Portfolio,
  type Position,
  type PublicKey,
  type Refused,
  SHORT,
  type Tended,
  type Trader,
  type TransactionInstruction,
  WIND_DOWN,
  attempt,
  bytesOf,
  contractsOf,
  core,
  equityOf,
  isEmpty,
  pad,
  quoteFill,
  tend,
} from "../sdk/src/index.ts";
import {
  liquidate,
  marketOf,
  max,
  min,
  positionIn,
  refresh,
  resultOf,
  takeover,
  under,
  withDeposit,
} from "../sdk/src/engine.ts";

export type Folio = { readonly address: PublicKey; readonly portfolio: Portfolio };

/** The accounts at one moment, or almost: a decision from two moments that do not fit together is refused by the programs. */
export type Look = {
  readonly at: Addresses;
  readonly coins: readonly CoinState[];
  /** Every portfolio, also those of the vaults. */
  readonly folios: readonly Folio[];
  readonly keeper: Trader;
};

/** One transaction. `name` stays the same as long as the same thing is to be done. */
export type Deed = { readonly name: string; readonly why: string; readonly instructions: readonly TransactionInstruction[] };

/** A portfolio with its markets. */
type Owned = Folio & Account;

type View = Omit<Look, "folios"> & {
  readonly folios: readonly Owned[];
  /** Both by the number of the market: its coin, and everybody who has a place in it. */
  readonly coinOf: ReadonlyMap<bigint, CoinState>;
  readonly holders: ReadonlyMap<bigint, readonly Owned[]>;
  /** A coin as a `tend` in the next transaction leaves it. */
  readonly tended: ReadonlyMap<CoinState, Tended | Refused>;
};

/** Everything that is due, the most urgent first. */
export function deeds(look: Look): Deed[] {
  const coinOf = new Map(look.coins.flatMap((c) => (c.market ? [[c.market.marketId, c] as const] : [])));
  const holders = new Map([...coinOf.keys()].map((id) => [id, [] as Owned[]]));
  const folios = look.folios.flatMap((f): Owned[] => {
    const ids = f.portfolio.positions.map((p) => p.marketId);
    // a market can be so new that only the portfolio shows it
    if (!ids.every((id) => coinOf.has(id))) return [];
    const one = { ...f, markets: new Map(ids.map((id) => [id, coinOf.get(id)!.market!])) };
    for (const id of ids) holders.get(id)!.push(one);
    return [one];
  });
  const view: View = { ...look, folios, coinOf, holders, tended: new Map(look.coins.map((c) => [c, tend(c)])) };
  return [closeBroke, takeOver, tendCoins, clearDead, endMarkets].flatMap((find) => find(view));
}

/**
 * The first of these deeds that can run at the same time: no two of them, and none with a running one, write the same account.
 * What op 10 and 12 write does not count. They settle portfolios in any order, and a coin must not wait for another one because
 * somebody has lost in both.
 */
export function apart(due: readonly Deed[], running: Iterable<Deed>, { at, keeper }: Look): Deed[] {
  const shared = new Set([at.coreVault, at.dex, keeper.user].map(String));
  const claims = ({ name, instructions }: Deed) => {
    const others = instructions.filter((one) => !(one.programId.equals(at.core) && [10, 12].includes(one.data[0]!)));
    const keys = others.flatMap((one) => one.keys.filter((key) => key.isWritable).map((key) => key.pubkey.toBase58()));
    return [name, ...keys.filter((key) => !shared.has(key))];
  };
  const busy = new Set([...running].flatMap(claims));
  return due.filter((deed) => {
    const wanted = claims(deed);
    if (wanted.some((one) => busy.has(one))) return false;
    for (const one of wanted) busy.add(one);
    return true;
  });
}

const dollars = (n: bigint) => `$${(Number(n) / 1e6).toFixed(2)}`;
/** All coins of a launch at this price. */
const worth = (price: bigint) => `$${(price / 10n).toLocaleString("en-US")}`;
const coins = (su: bigint) => `${(su / 100n).toLocaleString("en-US")} coins`;

const isOpen = (p: Position | undefined) => p !== undefined && p.side !== FLAT;

type Step = readonly TransactionInstruction[];

type Plan = { readonly mint: PublicKey; readonly what: string; readonly why: string; readonly steps: readonly Step[] };

/**
 * These steps in as many transactions as they need, with `last` behind all of them. The first parts have the same names whatever
 * they belong to, so that `apart` lets only one list of settlements for a coin through. What it holds back is due again later.
 */
function inParts(v: View, { mint, what, why, steps }: Plan, ...last: TransactionInstruction[]): Deed[] {
  const parts: TransactionInstruction[][] = [];
  let part: TransactionInstruction[] = [];
  for (const step of steps) {
    if (bytesOf([...part, ...step, ...last], v.keeper.user) > MOST_BYTES) {
      parts.push(part);
      part = [];
    }
    part.push(...step);
  }
  const first = parts.map((instructions, n) => ({ name: `settle in ${mint}, part ${n + 1}`, why, instructions }));
  return [...first, { name: `${what} ${mint}`, why, instructions: [...part, ...last] }];
}

const refreshOf = (v: View, f: Folio) => core.refresh(v.at, { portfolio: f.address, markets: core.marketsOf([f.portfolio]) });
const canRefresh = (f: Owned) => !("error" in attempt(() => refresh(f.portfolio, f.markets)));

// broke portfolios

/** The market of the first position that op 12 would close. */
function brokeIn(v: View, { portfolio, markets }: Owned): bigint | undefined {
  const after = attempt(() => liquidate(portfolio, markets, v.keeper.slot));
  if ("error" in after) return undefined;
  return portfolio.positions.find((p) => isOpen(p) && !isOpen(positionIn(after.portfolio, p.marketId)))?.marketId;
}

/**
 * Op 12 for everybody who cannot pay his losses. The `tend` behind it books what the vault has lost of its position, and moves the
 * price on. The portfolio of a vault is closed only if a `tend` alone cannot bring it the money.
 */
function closeBroke(v: View): Deed[] {
  const broke = new Map<bigint, Folio[]>();
  for (const f of v.folios) {
    const id = brokeIn(v, f);
    if (id === undefined) continue;
    const state = v.coinOf.get(id)!;
    if (f.address.equals(state.coin.maker) && !("error" in v.tended.get(state)!)) continue;
    broke.set(id, [...(broke.get(id) ?? []), f]);
  }
  return [...broke].flatMap(([id, folios]) => {
    const state = v.coinOf.get(id)!;
    const { mint } = state.coin;
    const closing = folios.map((f) => [core.liquidate(v.at, { portfolio: f.address, markets: core.marketsOf([f.portfolio]) })]);
    const steps = [...closing, ...soonIn(v, state).map((f) => [refreshOf(v, f)])];
    const why = `portfolio ${folios.map((f) => f.address).join(", ")}`;
    return inParts(v, { mint, what: "close broke positions in", why, steps }, pad.tend(v.at, { mint }));
  });
}

// short locks

/** More money than any takeover needs. */
const PLENTY = 10n ** 12n;

type Found = { readonly deed: Deed; readonly gain: bigint };

/**
 * Positions under the maintenance margin. The largest gain comes first, because it belongs to the largest risk. A price that waits
 * for losers goes on first, see `tendCoins`.
 */
function takeOver(v: View): Deed[] {
  const vaults = new Set(v.coins.map((c) => c.coin.maker.toBase58()));
  const own = v.at.portfolio(v.keeper.user);
  const others = v.folios.filter((f) => !f.address.equals(own) && !vaults.has(f.address.toBase58()));
  const found = others.flatMap((f) =>
    f.portfolio.positions.flatMap((p) => {
      const after = v.tended.get(v.coinOf.get(p.marketId)!)!;
      if (!isOpen(p) || "error" in after || after.waits === "losers") return [];
      const one = takeoverOf(v, f, after.state);
      return one ? [one] : [];
    }),
  );
  return found.sort((a, b) => (a.gain > b.gain ? -1 : 1)).map((one) => one.deed);
}

/** A part of a position that the keeper takes over and closes. */
type Piece = {
  readonly quantity: bigint;
  /** The keeper buys to close a short. */
  readonly buys: boolean;
  /** What he has to pay into his portfolio before. */
  readonly deposit: bigint;
  readonly price: bigint;
  /** What he has more afterwards. Not above 0 if the piece does not pay for itself. */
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
  if ("error" in closed) return { quantity, buys, deposit, price: 0n, gain: 0n };
  const gain = equityOf(closed.account) - equityOf({ portfolio: own, markets: settled.markets }) - deposit;
  return { quantity, buys, deposit, price: closed.price, gain };
}

/** The largest piece that pays for itself: all that Core allows, half of it, and so on. null: there is none. */
function takeoverOf(v: View, loser: Owned, state: CoinState): Found | null {
  let piece = attempt(() => pieceOf(v, loser, state, core.EVERYTHING));
  while (!("error" in piece) && piece.gain <= 0n) {
    const half = piece.quantity / 2n;
    piece = attempt(() => pieceOf(v, loser, state, half));
  }
  if ("error" in piece) return null;

  const { at, keeper } = v;
  const { mint, marketId, market } = state.coin;
  const { portfolio: own } = keeper.account;
  const { quantity, buys, deposit, price, gain } = piece;
  // at this price nothing would be left of the gain
  const slack = (gain * CONTRACT) / quantity;
  const limit = buys ? min(MAX_PRICE, price + slack) : max(1n, price - slack);
  const mine = at.portfolio(keeper.user);
  const instructions = [
    ...(keeper.exists ? [] : [pad.openPortfolio(at, { user: keeper.user })]),
    ...(deposit > 0n ? [payIn(v, deposit)] : []),
    pad.tend(at, { mint }),
    refreshOf(v, loser),
    ...(own.positions.length > 0 ? [refreshOf(v, { address: mine, portfolio: own })] : []),
    core.takeover(at, {
      ...{ loser: loser.address, taker: mine, owner: keeper.user },
      ...{ market, quantity, markets: core.marketsOf([loser.portfolio, own]) },
    }),
    core.trade(at, {
      ...{ user: keeper.user, mint, order: { buys, quantity, limit, reduce: true } },
      markets: core.marketsOf([own], { marketId, market }),
    }),
  ];
  const why = `a ${buys ? "short" : "long"} of ${coins(quantity)}, the keeper gains ${dollars(gain)}`;
  return { deed: { name: `take over from ${loser.address} in ${mint}`, why, instructions }, gain };
}

function payIn({ at, keeper: { user } }: View, amount: bigint): TransactionInstruction {
  return core.deposit(at, { portfolio: at.portfolio(user), signer: user, from: at.tokens(user, at.quoteMint), amount });
}

// prices and money

/** A price that is this close is left alone, because a `tend` costs a fee. */
const CLOSE_BPS = 10n;
/** Smaller losses are not worth a transaction that does nothing else. */
const WORTH_BOOKING = 1_000_000n;
/** Of the curve's money. The price waits when the vault is owed more than 15, and one step of it can add 10. */
const SOON_BPS = 5n;

/**
 * The coins whose market needs a `tend`, or has to be made again. A coin that never had a market is left to its creator.
 *
 * Core pays a gain from losses that are booked, and for a user who does nothing somebody else has to book them with op 10. This
 * goes in front of the `tend` as soon as the price could have to wait for it. Winners wait for the rest until nothing else is due.
 */
function tendCoins(v: View): Deed[] {
  return v.coins.flatMap((state) => {
    const { coin, market, maker } = state;
    const { mint } = coin;
    if (coin.market.equals(NOBODY)) return [];
    if (!market || !maker) {
      const why = market ? "the vault needs a new portfolio" : "the old market has ended";
      return [{ name: `open ${mint}`, why, instructions: [pad.open(v.at, { payer: v.keeper.user, mint })] }];
    }
    const soon = soonIn(v, state);
    const why = reasons(state, tend(settled(state, soon)));
    if (why.length > 0) {
      if (soon.length > 0) why.push(`the losses of ${soon.length} are booked before`);
      const steps = soon.map((f) => [refreshOf(v, f)]);
      return inParts(v, { mint, what: "tend", why: why.join(", "), steps }, pad.tend(v.at, { mint }));
    }
    const losers = losersIn(v, state, 0n);
    const booked = owed(market) - owed(settled(state, losers).market!);
    if (booked < WORTH_BOOKING) return [];
    const steps = losers.map((f) => [refreshOf(v, f)]);
    return inParts(v, { mint, what: "book losses in", why: `gains wait for ${dollars(booked)}`, steps });
  });
}

/** What Core cannot pay to winners yet. */
const owed = (m: Market) => under(m.totalPosPnl, m.realizedPool);

/** Whose losses are to be booked in front of the next `tend`. */
const soonIn = (v: View, state: CoinState) => losersIn(v, state, (state.coin.x * SOON_BPS) / BPS);

/** The largest losers, until no more than `left` is owed. Core refuses op 10 for a broke one. */
function losersIn(v: View, { market }: CoinState, left: bigint): Owned[] {
  const m = market!;
  const found: Owned[] = [];
  let waiting = owed(m);
  if (m.status !== ACTIVE || waiting <= left) return found;
  const losses = v.holders.get(m.marketId)!.map((f) => ({ f, loss: -resultOf(positionIn(f.portfolio, m.marketId)!, m) }));
  for (const { f, loss } of losses.sort((a, b) => (a.loss > b.loss ? -1 : 1))) {
    if (loss <= 0n || waiting <= left) break;
    if (!canRefresh(f)) continue;
    found.push(f);
    waiting -= loss;
  }
  return found;
}

/** A coin after op 10 for these. */
function settled(state: CoinState, folios: readonly Owned[]): CoinState {
  const { marketId } = state.coin;
  let market = state.market!;
  for (const f of folios) market = marketOf(refresh(f.portfolio, new Map(f.markets).set(marketId, market)).markets, marketId);
  return { ...state, market };
}

/** What a `tend` would change. While the price waits that can be nothing. */
function reasons({ coin, market, slot }: CoinState, after: Tended | Refused): string[] {
  if ("error" in after) return ["something is wrong with this coin"];
  const { markPrice: mark, lastOracleSlot: last, maxStaleness, status } = market!;
  const isFar = (price: bigint) => (price > mark ? price - mark : mark - price) * BPS > CLOSE_BPS * mark;
  const found: string[] = [];
  if (after.price) {
    const { next, exact } = after.price;
    if (isFar(next)) found.push(`the price goes from ${worth(mark)} to ${worth(next)} and the curve is at ${worth(exact)}`);
  }
  if (after.waits) {
    // this one can book for the vault what the next one needs
    const then = tend({ ...after.state, slot: slot + 2n });
    if (!("error" in then) && then.price && isFar(then.price.next)) found.push("the price can go on after it");
  }
  if (after.buffer > 0n) found.push(`${dollars(after.buffer)} for the buffer`);
  if (after.margin > 0n) found.push(`${dollars(after.margin)} for the vault's portfolio`);
  if (after.back > 0n) found.push(`${dollars(after.back)} come back`);
  if (after.bufferBack > 0n) found.push(`${dollars(after.bufferBack)} come back from the buffer`);
  if (after.reward > 0n) found.push(`${dollars(after.reward)} of rewards`);
  const books = (c: typeof coin) => [c.netLong, c.netShort, c.longs, c.shorts].join();
  if (books(coin) !== books(after.state.coin)) found.push("the vault's position has changed");
  // with an older price than maxStaleness anybody could end the market
  if (status === ACTIVE && slot > last + maxStaleness / 2n) found.push("the price is old");
  return found;
}

// positions without a contract

/**
 * When a broke position has taken its whole side of the market with it, everybody on the other side has units that are worth
 * nothing. As long as they are there nobody can open a position on that side. Those of the vault are cleared by `tend`.
 */
function clearDead(v: View): Deed[] {
  return [...v.coinOf].flatMap(([id, { coin, market }]) => {
    if (market!.status !== ACTIVE) return [];
    const dead = v.holders.get(id)!.filter((f) => {
      const p = positionIn(f.portfolio, id);
      return isOpen(p) && contractsOf(p, market!) === 0n && canRefresh(f) && !f.address.equals(coin.maker);
    });
    if (dead.length === 0) return [];
    const steps = dead.map((f) => [refreshOf(v, f), core.clearDeadLeg(v.at, { market: coin.market, portfolio: f.address })]);
    return inParts(v, { mint: coin.mint, what: "clear positions in", why: `${dead.length} are worth nothing`, steps });
  });
}

// the end of a market

/** Step by step: close every position, fix what the gains are worth, pay them, remove the market. Then `tendCoins` opens a new one. */
function endMarkets(v: View): Deed[] {
  return [...v.coinOf.values()].flatMap((state) => {
    const { coin, market } = state;
    if (!market || market.status === ACTIVE) return [];
    const [why, steps] = market.status === WIND_DOWN ? windDown(v, state) : payOut(v, state);
    return steps.length > 0 ? inParts(v, { mint: coin.mint, what: "end the market of", why, steps }) : [];
  });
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
