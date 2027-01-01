/**
 * What the keeper sees, with few requests: he remembers which coins there are and who has a position.
 *
 * A look is one request for up to 100 addresses, so all of it is from one moment: the config, what the keeper has, everything of
 * the busy coins, and the portfolios with a position. A coin is busy while somebody has a position in it, or something is due.
 * The rest of the addresses goes to the markets of the quiet coins, in turn. A market shows by itself that somebody has a position
 * in it. No price needs anything else of a quiet coin: an empty market takes any price at once, and whoever trades brings it. What is
 * left to do with Raydium shows in the account of the coin and in its pool there. Both are read now and then.
 *
 * What the memory lacks shows as well:
 * - a new coin: the config names the newest one, and every coin the one before it
 * - a new portfolio: the positions that are known do not add up to what the market counts
 * - and anything else in a list of everything now and then
 */
import { setTimeout } from "node:timers/promises";
import {
  ACTIVE,
  type AccountRpc,
  type Addresses,
  COIN_FILTERS,
  CURVE,
  type Coin,
  type CoinState,
  type Config,
  type Found,
  LAMPORTS,
  LONG,
  MOST_KEYS,
  type Market,
  NOBODY,
  type Portfolio,
  type PublicKey,
  SHORT,
  SOL_MINT,
  TOKEN_PROGRAM,
  caughtUp,
  decodeCoin,
  decodeConfig,
  decodeMarket,
  decodePortfolio,
  decodeTokenAccount,
  groups,
  isEmpty,
  listPortfolios,
  raydiumKeys,
  raydiumOf,
  read,
  stateOf,
  traderOf,
  usable,
} from "../sdk/src/index.ts";
import { type Folio, type Look, type Pool, type Say, hasMoved, isApart, isWorthFetching, isWorthOpening } from "./decide.ts";

/**
 * In this time, in ms, every quiet coin is looked at once. The fastest price needs 29 slots from the opening of a position to its
 * maintenance margin, which are 6.3 seconds, and 41 more until somebody has to close it. So whoever pushes the price himself is seen
 * before the keeper can do anything about him. From then on his coin is in every look.
 *
 * So a look gets one more request when there are more coins than it has room for. With a look in every three seconds 90 coins are in
 * each of them, 300 need two requests, and 2,000 need twelve.
 */
const ROUND = 6_000;
/**
 * The account of a quiet coin is read after this time, in ms, and its pool on Raydium with it. If so many lamports are on its curve that
 * the sale can be over soon, it is read in every round: then the coin has to move to Raydium.
 */
const MINUTE = 60_000;
const NEAR = 10n * LAMPORTS;
/** So many pools on Raydium are read in a look, those of busy coins first. Each has six addresses, so together they are one request. */
const MOST_POOLS = 16;
/** But so many at most, or many coins would use up what the node allows. A round through 4,000 takes 12 seconds: just enough. */
const MOST_QUIET = 1_000;
/**
 * So many busy coins are read in a look: first those in which something is due, then the others in turn. They take 20 requests.
 * Without an end somebody with tiny positions in thousands of coins could make the looks so large that the node refuses them all.
 */
const MOST_BUSY = 500;
/**
 * So many portfolios are read in a look: first those in which something is due and the largest ones, then the others in turn. Until
 * then their last record counts: what somebody has who does nothing follows from the prices. A thousand in every look would take the
 * processor half of the time, and the transactions that are on their way would wait for it.
 */
const SOME_FOLIOS = 300;
const LARGEST = 100;
/** If the sums of a market show that somebody has traded, so many are read. */
const MOST_FOLIOS = 1_000;
/** So many slots may lie between two answers of the same look. */
const APART = 2;
/** If more coins than this are new, a list is cheaper than a request for each of them. */
const MOST_STEPS = 5;
/**
 * The portfolios are not listed more often than this, in ms. Whoever is not in the last list has come after it, so he is found as
 * soon as a round would have shown him. A look waits for the list, but not for long.
 */
const AGAIN = 3_000;
const PATIENCE = 1_000;
/**
 * Everything is listed after this time, in ms. The looks find nearly all by themselves. This is for what nobody has thought of, and
 * for two things that no market shows: a vault without a portfolio, and a coin whose market has ended and that people buy again.
 * The two lists cost as much as 20 other requests, which is little next to the looks of that time. After a failure, or if many
 * coins are new, it does not take as long.
 */
const LISTS = 600_000;
const SOONER = 10_000;

/** The accounts of one look. What is read later comes from the same slot as the first part, or from a later one. */
class Accounts implements Found {
  slot: number;
  readonly #rpc: AccountRpc;
  /** By the address. What was read last counts. */
  readonly #parts = new Map<string, Found>();

  constructor(rpc: AccountRpc, since: number) {
    [this.#rpc, this.slot] = [rpc, since];
  }

  /**
   * As many requests at the same time as it takes. They can reach different nodes, and one that is behind is asked again. A slot or
   * two between them do no harm: the programs refuse what does not fit together, and the simulation shows that before it costs a fee.
   */
  async add(keys: readonly PublicKey[]): Promise<void> {
    const lists = groups(keys, MOST_KEYS);
    const parts = await Promise.all(lists.map((list) => read(this.#rpc, list, this.slot)));
    this.slot = Math.max(this.slot, ...parts.map((part) => part.slot));
    const oldest = this.slot - APART;
    const even = await Promise.all(parts.map((part, n) => (part.slot < oldest ? read(this.#rpc, lists[n]!, oldest) : part)));
    for (const [n, list] of lists.entries()) for (const key of list) this.#parts.set(key.toBase58(), even[n]!);
  }

  #partWith(key: PublicKey): Found | undefined {
    return this.#parts.get(key.toBase58());
  }
  has(key: PublicKey): boolean {
    return this.#partWith(key) !== undefined;
  }
  record<T>(key: PublicKey, owner: PublicKey, decode: (data: Uint8Array) => T): T | null {
    return this.#partWith(key)?.record(key, owner, decode) ?? null;
  }
  lamports(key: PublicKey): bigint {
    return this.#partWith(key)?.lamports(key) ?? 0n;
  }
}

/** A decoder that gives null for what is something else. */
const orNull = <T>(decode: (data: Uint8Array) => T) => (data: Uint8Array) => usable(() => decode(data));

type Places = { readonly coin: PublicKey; readonly market: PublicKey; readonly maker: PublicKey; readonly solVault: PublicKey };
const placesIn = (address: PublicKey, { market, maker, solVault }: Coin): Places => ({ coin: address, market, maker, solVault });

type Known = {
  readonly mint: string;
  readonly key: PublicKey;
  places: Places;
  /** Whether it had a market the last time, whether its sale can be over soon, and whether it has a pool on Raydium. */
  hasMarket: boolean;
  isNear: boolean;
  isMoved: boolean;
  /** When that was read the last time, in ms, or its pool if it has one. */
  checked: number;
  /** Everything of a busy coin. undefined: it is not in this look, or not yet. null: it cannot be read. */
  state: CoinState | null | undefined;
};

const keysOf = ({ places: p }: Known) => [p.coin, p.market, p.maker, p.solVault];
/** Until somebody has made its market, a coin has none of these addresses in its account. */
const isBare = ({ market }: Pick<Coin, "market">) => market.equals(NOBODY);

/** Nobody has a position, and nobody waits for a gain. */
const isAtRest = (m: Market) => m.status === ACTIVE && isEmpty(m) && m.totalPosPnl === 0n;

/**
 * One text for each market whose positions are not all in the look. In Core this is exact: a side counts the units of all its
 * positions, and a market the gains that wait in all places. While only others trade, the text stays the same.
 */
function gapsOf({ coins, folios }: Look): string[] {
  const sums = new Map<bigint, { long: bigint; short: bigint; gain: bigint }>();
  const none = { long: 0n, short: 0n, gain: 0n };
  for (const p of folios.flatMap((f) => f.portfolio.positions)) {
    const sum = { ...(sums.get(p.marketId) ?? none) };
    if (p.side === LONG) sum.long += p.rawBasis;
    if (p.side === SHORT) sum.short += p.rawBasis;
    sum.gain += p.posPnl;
    sums.set(p.marketId, sum);
  }
  return coins.flatMap(({ market: m }) => {
    if (!m) return [];
    const { long, short, gain } = sums.get(m.marketId) ?? none;
    const gap = [m.rawBasisLong - long, m.rawBasisShort - short, m.totalPosPnl - gain];
    return gap.some((n) => n !== 0n) ? [`${m.marketId}: ${gap}`] : [];
  });
}

export class Watch {
  readonly #rpc: AccountRpc;
  readonly #at: Addresses;
  readonly #user: PublicKey;
  readonly #say: Say;
  /** The config, and what the keeper has. They are four, so that the four of a coin always come in one answer. */
  readonly #own: readonly PublicKey[];

  /** By the mint. */
  readonly #busy = new Map<string, Known>();
  /** Here and above the one that was read longest ago comes first. */
  readonly #quiet = new Map<string, Known>();
  /** All of them by the address of the market, as the places of a portfolio name it. */
  readonly #byMarket = new Map<string, Known>();
  /** Everybody else with a position or a gain that waits. The vaults belong to their coins. The one read longest ago comes first. */
  readonly #folios = new Map<string, Folio>();

  /** The last one that could be read. */
  #config: Config | null = null;
  /** All coins up to this one are known. */
  #newest = NOBODY;
  /** No answer may be older than the last one. */
  #slot = 0;
  /** In ms: the last look, the last list of everything and when the next one is due, the last list of the portfolios. */
  #looked = 0;
  #listed = 0;
  #nextList = 0;
  #asked = 0;
  /** When a gap is worth a list: at once, and then after twice the time whenever a list has not closed it. */
  #gaps = new Map<string, { readonly until: number; readonly ms: number }>();

  constructor(rpc: AccountRpc, at: Addresses, user: PublicKey, say: Say) {
    [this.#rpc, this.#at, this.#user, this.#say] = [rpc, at, user, say];
    this.#own = [at.config, user, at.portfolio(user), at.tokens(user, SOL_MINT)];
  }

  /** `since`: a slot that the answer must have reached. `due`: the coins and portfolios in which something is due or on its way. */
  async look(since: number, due: ReadonlySet<string>): Promise<Look> {
    if (this.#listed === 0) await this.#listAll();
    else if (Date.now() >= this.#nextList) void this.#orSay(this.#listAll());
    try {
      let look = await this.#glance(since, due, SOME_FOLIOS);
      let gaps = gapsOf(look);
      if (gaps.some((gap) => !this.#gaps.has(gap))) {
        // somebody can trade between two requests, or before it is his turn, so a gap counts only if a second look has it too
        look = await this.#glance(since, due, MOST_FOLIOS);
        const still = new Set(gapsOf(look));
        gaps = gaps.filter((gap) => still.has(gap));
      }
      this.#gaps = new Map(gaps.map((gap) => [gap, this.#gaps.get(gap) ?? { until: 0, ms: AGAIN }]));
      if (!this.#isListDue()) return look;
      await Promise.race([this.#orSay(this.#listFolios()), setTimeout(PATIENCE, undefined, { ref: false })]);
      // that has taken some time, and all of a look is from one moment
      return await this.#glance(since, due, MOST_FOLIOS);
    } catch (problem) {
      // a node that has once named a slot of the future would stop everything
      this.#slot = 0;
      throw problem;
    }
  }

  // one look

  async #glance(since: number, due: ReadonlySet<string>, most: number): Promise<Look> {
    for (const c of [...this.#busy.values()]) {
      const isRead = c.state !== undefined;
      const market = c.state?.market;
      if (isRead && !due.has(c.mint) && (!market || isAtRest(market))) this.#rest(c);
      c.state = undefined;
    }
    const seen = new Accounts(this.#rpc, Math.max(since, this.#slot));
    await this.#read(seen, due, most);
    await this.#findCoins(seen);
    await this.#complete(seen);
    this.#slot = seen.slot;
    return this.#lookOf(seen);
  }

  /** The busy coins and the portfolios, and as many quiet coins as there is room for, or as it is time for. */
  async #read(seen: Accounts, due: ReadonlySet<string>, most: number): Promise<void> {
    const now = Date.now();
    const isDue = (c: Known) => Number(due.has(c.mint));
    const busy = [...this.#busy.values()].sort((a, b) => isDue(b) - isDue(a)).slice(0, MOST_BUSY);
    const folios = this.#foliosFor(due, most);
    const moved = busy.filter((c) => c.isMoved).sort((a, b) => isDue(b) - isDue(a) || a.checked - b.checked).slice(0, MOST_POOLS);
    for (const c of moved) c.checked = now;
    const pools = moved.flatMap((c) => this.#poolKeys(c));
    const wanted = [...this.#own, ...busy.flatMap(keysOf), ...folios.map((f) => f.address), ...pools];
    const share = Math.min(MOST_QUIET, (this.#quiet.size * (now - this.#looked)) / ROUND);
    this.#looked = now;
    const { quiet, signs } = this.#quietFor(share, wanted.length, MOST_POOLS - moved.length);
    await seen.add([...wanted, ...signs]);

    for (const c of busy) this.#take(c, seen);
    for (const { address } of folios) this.#keep(address, seen.record(address, this.#at.core, orNull(decodePortfolio)));
    for (const c of quiet) {
      // to the end, so that the others come first
      if (this.#quiet.delete(c.mint)) this.#quiet.set(c.mint, c);
      if (this.#stirs(c, seen)) this.#wake(c);
    }
    const own = seen.record(this.#own[2]!, this.#at.core, orNull(decodePortfolio));
    if (own) this.#wakeAll(own);
  }

  /**
   * The next quiet coins, and what is read of them: at least `share` coins, and as many more as the last request has room for. It has
   * `used` addresses already. `pools`: so many of them can come with what they have on Raydium.
   */
  #quietFor(share: number, used: number, pools: number): { quiet: Known[]; signs: PublicKey[] } {
    const quiet: Known[] = [];
    const signs: PublicKey[] = [];
    for (const c of this.#quiet.values()) {
      const { coin, market } = c.places;
      const isWhole = (c.isNear || this.#looked >= c.checked + MINUTE) && (!c.isMoved || pools > 0);
      const keys = isBare(c.places) ? [coin] : isWhole ? [market, coin] : [market];
      if (isWhole && c.isMoved) keys.push(...this.#poolKeys(c));
      const [before, after] = [used + signs.length, used + signs.length + keys.length];
      if (quiet.length >= share && Math.ceil(after / MOST_KEYS) > Math.ceil(before / MOST_KEYS)) break;
      if (isWhole && c.isMoved) [c.checked, pools] = [this.#looked, pools - 1];
      quiet.push(c);
      signs.push(...keys);
    }
    return { quiet, signs };
  }

  /** The pool of a coin on Raydium, and the keeper's account for the coin. */
  #poolKeys({ key }: Known): PublicKey[] {
    return [...raydiumKeys(this.#at, key, this.#config?.ammConfig), this.#at.tokens(this.#user, key)];
  }
  /** null: there is none, or it is not in this look. */
  #poolIn({ key, isMoved }: Known, seen: Found): Pool | null {
    const raydium = isMoved ? usable(() => raydiumOf(seen, this.#at, key)) : null;
    if (!raydium) return null;
    const own = seen.record(this.#at.tokens(this.#user, key), TOKEN_PROGRAM, orNull(decodeTokenAccount));
    return { raydium, coins: own?.amount ?? null };
  }

  /** `time`: when this was read, in ms. */
  #noteSale(c: Known, coin: Coin, time = this.#looked): void {
    c.isNear = coin.status === CURVE && coin.x - coin.x0 >= NEAR;
    c.isMoved = hasMoved(coin);
    if (!c.isMoved) c.checked = time;
  }

  /** Whether everything of a quiet coin has to be read. */
  #stirs(c: Known, seen: Found): boolean {
    const { places, hasMarket } = c;
    const coin = seen.record(places.coin, this.#at.pad, orNull(decodeCoin));
    if (coin) {
      this.#noteSale(c, coin);
      const pool = this.#poolIn(c, seen)?.raydium;
      if (coin.aside > 0n || (pool && (isWorthFetching(pool) || isApart(coin, pool)))) return true;
    }
    if (isBare(places)) return coin !== null && !isBare(coin);
    const m = seen.record(places.market, this.#at.core, orNull(decodeMarket));
    if (!m || !hasMarket) return (m !== null) !== hasMarket;
    // with an older price than maxStaleness anybody could end the market
    return !isAtRest(m) || BigInt(seen.slot) > m.lastOracleSlot + m.maxStaleness / 2n;
  }

  /** What has been read of a busy coin. It goes to the end, so that the others come first. */
  #take(c: Known, seen: Found): void {
    this.#busy.delete(c.mint);
    this.#busy.set(c.mint, c);
    c.state = usable(() => stateOf(seen, this.#at, c.places));
    if (!c.state) return this.#say(`coin ${c.mint}`, "its accounts cannot be read");
    const { coin, market } = c.state;
    c.hasMarket = market !== null;
    this.#noteSale(c, coin);
    if (coin.market.equals(c.places.market) && coin.maker.equals(c.places.maker)) return;
    // it has got its first market since its places were noted, or it has none yet
    this.#note(c, placesIn(c.places.coin, coin));
    c.state = undefined;
  }

  /** The busy coins that are not in this look yet, if there is room: new ones, and those that were quiet until now. */
  async #complete(seen: Accounts): Promise<void> {
    // the first time can show that the places of a coin are others
    for (let tries = 0; tries < 2; tries++) {
      const missing = [...this.#busy.values()].filter((c) => c.state === undefined);
      const rest = missing.slice(0, Math.max(0, MOST_BUSY - (this.#busy.size - missing.length)));
      if (rest.length === 0) return;
      await seen.add(rest.flatMap(keysOf));
      for (const c of rest) this.#take(c, seen);
    }
  }

  #lookOf(seen: Accounts): Look {
    const coins = [...this.#busy.values()].flatMap((c) => c.state ?? []);
    const vaults = coins.flatMap(({ coin, maker }) => (maker ? [{ address: coin.maker, portfolio: maker }] : []));
    const keeper = traderOf(seen, this.#at, this.#user);
    const own = keeper.exists ? [{ address: this.#own[2]!, portfolio: keeper.account.portfolio }] : [];
    const found = [...this.#busy.values()].map((c) => [c.mint, this.#poolIn(c, seen)] as const);
    const pools = new Map(found.flatMap(([mint, pool]) => (pool ? [[mint, pool] as const] : [])));
    return { at: this.#at, coins, folios: [...this.#folios.values(), ...own, ...vaults], keeper, config: this.#config, pools };
  }

  // coins

  #knows(mint: PublicKey): boolean {
    return this.#busy.has(mint.toBase58()) || this.#quiet.has(mint.toBase58());
  }

  #add(mint: PublicKey, places: Places): Known {
    const sale = { isNear: false, isMoved: false, checked: 0 };
    const c: Known = { mint: mint.toBase58(), key: mint, places, hasMarket: !isBare(places), ...sale, state: undefined };
    this.#quiet.set(c.mint, c);
    this.#note(c, places);
    return c;
  }

  #note(c: Known, places: Places): void {
    c.places = places;
    if (!isBare(places)) this.#byMarket.set(places.market.toBase58(), c);
  }

  #wake(c: Known): void {
    if (!this.#quiet.delete(c.mint)) return;
    c.state = undefined;
    this.#busy.set(c.mint, c);
  }

  /** The coins in which this portfolio has a place. */
  #wakeAll({ positions }: Portfolio): void {
    for (const { market } of positions) {
      const c = this.#byMarket.get(market.toBase58());
      if (c) this.#wake(c);
    }
  }

  #rest(c: Known): void {
    this.#busy.delete(c.mint);
    this.#quiet.set(c.mint, c);
  }

  /** Walks back from the newest coin to the first one that is known. */
  async #findCoins(seen: Accounts): Promise<void> {
    const config = seen.record(this.#at.config, this.#at.pad, orNull(decodeConfig));
    this.#config = config ?? this.#config;
    if (!config || config.newest.equals(this.#newest)) return;
    const missing = Number(config.launches) - this.#busy.size - this.#quiet.size;
    if (missing > MOST_STEPS && !this.#knows(config.newest)) {
      this.#nextList = Math.min(this.#nextList, this.#listed + SOONER);
      return;
    }
    let mint = config.newest;
    for (let steps = 0; steps < MOST_STEPS && !mint.equals(NOBODY) && !this.#knows(mint); steps++) {
      const c = this.#add(mint, this.#at.of(mint));
      this.#wake(c);
      await seen.add(keysOf(c));
      this.#take(c, seen);
      mint = seen.record(this.#at.coin(mint), this.#at.pad, orNull(decodeCoin))?.older ?? NOBODY;
    }
    // also if one on the way cannot be read, or every look would begin here again
    this.#newest = config.newest;
  }

  // portfolios

  /** Those that are read in a look. */
  #foliosFor(due: ReadonlySet<string>, most: number): Folio[] {
    const all = [...this.#folios];
    const marginOf = ([, { portfolio }]: (typeof all)[0]) => portfolio.totalLockedMm;
    const largest = new Set([...all].sort((a, b) => Number(marginOf(b) - marginOf(a))).slice(0, LARGEST));
    const isFirst = (one: (typeof all)[0]) => Number(due.has(one[0]) || largest.has(one));
    return all.sort((a, b) => isFirst(b) - isFirst(a)).slice(0, most).map(([, folio]) => folio);
  }

  /** Whoever has no position any more is forgotten. */
  #keep(address: PublicKey, portfolio: Portfolio | null): void {
    const key = address.toBase58();
    this.#folios.delete(key);
    if (!portfolio?.positions.length) return;
    this.#folios.set(key, { address, portfolio });
    this.#wakeAll(portfolio);
  }

  /** Whether the portfolios are to be listed now because of a gap. */
  #isListDue(): boolean {
    const now = Date.now();
    const due = [...this.#gaps].filter(([, { until }]) => until <= now);
    if (due.length === 0 || now < this.#asked + AGAIN) return false;
    for (const [gap, { ms }] of due) this.#gaps.set(gap, { until: now + ms, ms: Math.min(2 * ms, LISTS) });
    return true;
  }

  // lists

  #orSay(list: Promise<unknown>): Promise<unknown> {
    return list.catch((problem) => this.#say("no list", String(problem)));
  }

  /** Adds who is not known, and gives the addresses of all. Of the others the looks have read a record that is as new, or newer. */
  async #listFolios(): Promise<ReadonlySet<string>> {
    this.#asked = Date.now();
    const all = new Set<string>();
    for (const { address, portfolio } of await listPortfolios(this.#rpc, this.#at, this.#slot)) {
      const key = address.toBase58();
      all.add(key);
      // only the launchpad can name a context, and it does so for the vaults
      const isVault = !portfolio.matcherCtx.equals(NOBODY);
      if (!isVault && !this.#folios.has(key) && !address.equals(this.#own[2]!)) this.#keep(address, portfolio);
    }
    return all;
  }

  async #listAll(): Promise<void> {
    const isFirst = this.#listed === 0;
    this.#listed = Date.now();
    this.#nextList = this.#listed + LISTS;
    try {
      const config = { commitment: "confirmed", minContextSlot: this.#slot, filters: COIN_FILTERS } as const;
      const coins = caughtUp(() => this.#rpc.getProgramAccounts(this.#at.pad, config));
      const [found, folios] = await Promise.all([coins, this.#listFolios()]);
      for (const { pubkey, account } of found) {
        const coin = usable(() => decodeCoin(account.data));
        if (!coin) continue;
        if (!this.#knows(coin.mint)) this.#add(coin.mint, placesIn(pubkey, coin));
        const c = this.#quiet.get(coin.mint.toBase58());
        if (!c) continue;
        this.#noteSale(c, coin, this.#listed);
        const isWhole = c.hasMarket && folios.has(coin.maker.toBase58());
        // what it lacks is made again
        if (coin.aside > 0n || (!isWhole && !isBare(coin) && isWorthOpening(coin))) this.#wake(c);
      }
    } catch (problem) {
      if (isFirst) this.#listed = 0;
      this.#nextList = Date.now() + SOONER;
      throw problem;
    }
  }
}
