/**
 * Everything that a client reads from a node. What belongs together is read in one request, so it is from one moment.
 *
 * Addresses are computed, not searched for: `getMultipleAccounts` is enough for all but the list of coins and of portfolios.
 */
import type { PublicKey } from "@solana/web3.js";
import { Addresses, METADATA_PROGRAM, RAYDIUM, SOL_MINT, TOKEN_PROGRAM } from "./addresses.ts";
import {
  COIN_MAGIC,
  COIN_SIZE,
  type Coin,
  type Config,
  type Market,
  type Metadata,
  PORTFOLIO_SIZE,
  type Portfolio,
  decodeCoin,
  decodeConfig,
  decodeMarket,
  decodeMetadata,
  decodePool,
  decodePortfolio,
  decodeTokenAccount,
} from "./layout.ts";
import { type Account, type CoinState, emptyPortfolio } from "./math.ts";
import { type RaydiumPool, decodeAmmConfig } from "./raydium.ts";
import { base58 } from "./wire.ts";

type Bytes = { readonly owner: PublicKey; readonly lamports: number; readonly data: Uint8Array };

type Filter = { dataSize: number } | { memcmp: { offset: number; bytes: string } };

/** The part of a web3.js Connection that is used to read accounts. */
export type AccountRpc = {
  getMultipleAccountsInfoAndContext(
    keys: PublicKey[],
    config: { commitment: "confirmed"; minContextSlot?: number },
  ): Promise<{ readonly context: { readonly slot: number }; readonly value: readonly (Bytes | null)[] }>;
  getProgramAccounts(
    program: PublicKey,
    config: { commitment: "confirmed"; minContextSlot?: number; filters: Filter[] },
  ): Promise<readonly { readonly pubkey: PublicKey; readonly account: Bytes }[]>;
};

/** Accounts by address. */
export type Found = {
  readonly slot: number;
  has(key: PublicKey): boolean;
  /** The record at this address, or null if the account does not exist or belongs to another program. */
  record<T>(key: PublicKey, owner: PublicKey, decode: (data: Uint8Array) => T): T | null;
  lamports(key: PublicKey): bigint;
};

/** A node takes at most this many addresses in one request. */
export const MOST_KEYS = 100;

/** `since`: a slot that the answer must have reached. A node that is behind is asked again. */
const from = (since?: number) => ({ commitment: "confirmed", ...(since === undefined ? {} : { minContextSlot: since }) }) as const;

/** One request. */
export async function read(rpc: AccountRpc, keys: PublicKey[], since?: number): Promise<Found> {
  const answer = await caughtUp(() => rpc.getMultipleAccountsInfoAndContext(keys, from(since)));
  const accounts = new Map(keys.map((key, n) => [key.toBase58(), answer.value[n] ?? null]));
  return {
    slot: answer.context.slot,
    has: (key) => accounts.has(key.toBase58()),
    record: (key, owner, decode) => {
      const account = accounts.get(key.toBase58());
      return account?.owner.equals(owner) && account.data.length > 0 ? decode(account.data) : null;
    },
    lamports: (key) => BigInt(accounts.get(key.toBase58())?.lamports ?? 0),
  };
}

/** Reads `keys` and then what `more` names after that, until all of it comes from the same request. */
async function readAll(rpc: AccountRpc, keys: PublicKey[], more: (found: Found) => PublicKey[], since?: number): Promise<Found> {
  for (;;) {
    const found = await read(rpc, keys, since);
    const missing = new Map(more(found).flatMap((key) => (found.has(key) ? [] : [[key.toBase58(), key] as const])));
    if (missing.size === 0) return found;
    keys = [...keys, ...missing.values()];
  }
}

/** Behind one address stand many nodes, and one can be some slots behind the node that confirmed a transaction. */
export async function caughtUp<T>(ask: () => Promise<T>): Promise<T> {
  for (let tries = 1; ; tries++) {
    try {
      return await ask();
    } catch (problem) {
      if (tries === 20 || !/minimum context slot/i.test(String(problem))) throw problem;
      await new Promise((done) => setTimeout(done, 300));
    }
  }
}

export const groups = <T>(list: readonly T[], size: number) =>
  Array.from({ length: Math.ceil(list.length / size) }, (_, n) => list.slice(n * size, (n + 1) * size));

/** For a list: null if this entry is not what it should be. It is left out then, because it must not hide the others. */
export function usable<T>(make: () => T): T | null {
  try {
    return make();
  } catch {
    return null;
  }
}

// coins

/** The launchpad of a network: its addresses and its config. The two programs name it. */
export async function openLaunchpad(rpc: AccountRpc, pad: PublicKey, core: PublicKey): Promise<{ at: Addresses; config: Config }> {
  const at = new Addresses(pad, core);
  return { at, config: await readConfig(rpc, at) };
}

export async function readConfig(rpc: AccountRpc, at: Addresses): Promise<Config> {
  const config = (await read(rpc, [at.config])).record(at.config, at.pad, decodeConfig);
  if (!config) throw new Error(`the launchpad ${at.pad.toBase58()} has no config`);
  return config;
}

/** The accounts of a coin that change. */
type Places = { readonly coin: PublicKey; readonly market: PublicKey; readonly maker: PublicKey; readonly solVault: PublicKey };

/** A transaction that is sent now is executed about this many slots after the read. */
export const LATER = 2;

/** The coin at this address. A node, or a cache in front of it, can answer with another one, and then the user would trade that. */
function coinAt(found: Found, at: Addresses, address: PublicKey): Coin | null {
  const coin = found.record(address, at.pad, decodeCoin);
  if (coin && !at.coin(coin.mint).equals(address)) throw new Error(`the node answered with another coin for ${address.toBase58()}`);
  return coin;
}

export function stateOf(found: Found, at: Addresses, p: Places): CoinState | null {
  const coin = coinAt(found, at, p.coin);
  if (!coin) return null;
  const market = found.record(p.market, at.core, decodeMarket);
  const maker = found.record(p.maker, at.core, decodePortfolio);
  const cash = found.record(p.solVault, TOKEN_PROGRAM, decodeTokenAccount)?.amount ?? 0n;
  return { coin, market, maker, cash, slot: BigInt(found.slot + LATER) };
}

type Make = (found: Found, p: Places) => CoinState | null;

async function statesOf(rpc: AccountRpc, all: readonly Places[], make: Make, since?: number): Promise<(CoinState | null)[]> {
  const states = groups(all, MOST_KEYS / 4).map(async (some) => {
    const found = await read(rpc, some.flatMap((p) => [p.coin, p.market, p.maker, p.solVault]), since);
    return some.map((p) => make(found, p));
  });
  return (await Promise.all(states)).flat();
}

/** These coins, in this order. null: there is no such coin. */
export function readCoins(
  rpc: AccountRpc,
  at: Addresses,
  mints: readonly PublicKey[],
  since?: number,
): Promise<(CoinState | null)[]> {
  return statesOf(rpc, mints.map((mint) => at.of(mint)), (found, p) => stateOf(found, at, p), since);
}

const byNumber = (a: CoinState, b: CoinState) => (a.coin.number > b.coin.number ? -1 : 1);

/** Anybody can make an account of this size for the pad, but it stays empty: only the pad can write the magic number into it. */
export const COIN_FILTERS: Filter[] = [
  { dataSize: COIN_SIZE },
  { memcmp: { offset: COIN_MAGIC.offset, bytes: base58(new TextEncoder().encode(COIN_MAGIC.text)) } },
];

/** All coins, the newest first. A few nodes do not answer `getProgramAccounts`: then use `walkCoins`. */
export async function listCoins(rpc: AccountRpc, at: Addresses, since?: number): Promise<CoinState[]> {
  const found = await caughtUp(() => rpc.getProgramAccounts(at.pad, { ...from(since), filters: COIN_FILTERS }));
  const places = found.flatMap(({ pubkey, account }): Places[] => {
    const coin = usable(() => decodeCoin(account.data));
    return coin ? [{ coin: pubkey, market: coin.market, maker: coin.maker, solVault: coin.solVault }] : [];
  });
  const states = await statesOf(rpc, places, (now, p) => usable(() => stateOf(now, at, p)), since);
  return states.filter((state) => state !== null).sort(byNumber);
}

/** Up to `most` coins from `newest` backwards, one request for each. `newest` is the one of the config, or `older` of a coin. */
export async function walkCoins(rpc: AccountRpc, at: Addresses, newest: PublicKey, most: number): Promise<CoinState[]> {
  const coins: CoinState[] = [];
  for (let mint = newest; coins.length < most; ) {
    const [state] = await readCoins(rpc, at, [mint]);
    if (!state) break;
    coins.push(state);
    mint = state.coin.older;
  }
  return coins;
}

/** Name, symbol and address of the picture from Metaplex. null: the coin has none. */
export async function readNames(rpc: AccountRpc, at: Addresses, mints: readonly PublicKey[]): Promise<(Metadata | null)[]> {
  const names = groups(mints.map((mint) => at.metadata(mint)), MOST_KEYS).map(async (keys) => {
    const found = await read(rpc, keys);
    return keys.map((key) => usable(() => found.record(key, METADATA_PROGRAM, decodeMetadata)));
  });
  return (await Promise.all(names)).flat();
}

// Raydium

/** Raydium's record with the fees of a pool, by the coin. A pool names the same one for ever. */
const feesOf = new Map<string, PublicKey>();

/**
 * What `raydiumOf` needs. `ammConfig`: the one of the config, a guess for a pool that nobody has read yet. Without it, or if it is another
 * one, the pool itself has to be read first.
 */
export function raydiumKeys(at: Addresses, mint: PublicKey, ammConfig?: PublicKey): PublicKey[] {
  const { pool, mover } = at.of(mint);
  const { solVault, coinVault } = at.poolPlaces(mint);
  const fees = feesOf.get(mint.toBase58()) ?? ammConfig;
  return [pool, solVault, coinVault, at.tokens(mover, SOL_MINT), ...(fees ? [fees] : [])];
}

function feesIn(found: Found, at: Addresses, mint: PublicKey): PublicKey[] {
  const pool = found.record(at.of(mint).pool, RAYDIUM, decodePool);
  return pool ? [pool.ammConfig] : [];
}

/**
 * The pool as a trade counts it: without the fees that wait in its vaults. null: the coin has not moved there, or its fees are not among
 * what was read. `raydiumKeys` knows them the next time.
 */
export function raydiumOf(found: Found, at: Addresses, mint: PublicKey): RaydiumPool | null {
  const { pool: address, mover } = at.of(mint);
  const pool = found.record(address, RAYDIUM, decodePool);
  if (!pool) return null;
  feesOf.set(mint.toBase58(), pool.ammConfig);
  const fees = found.record(pool.ammConfig, RAYDIUM, decodeAmmConfig);
  if (!fees) return null;
  const { solVault, coinVault } = at.poolPlaces(mint);
  const held = (tokens: PublicKey) => found.record(tokens, TOKEN_PROGRAM, decodeTokenAccount)?.amount ?? 0n;
  const keeps = (pool.creatorSol * fees.shareRate) / 1_000_000n;
  return {
    address,
    mint,
    ammConfig: pool.ammConfig,
    sol: held(solVault) - pool.protocolSol - pool.fundSol - pool.creatorSol,
    coins: held(coinVault) - pool.protocolCoins - pool.fundCoins - pool.creatorCoins,
    tradeRate: fees.tradeRate,
    creatorRate: fees.creatorRate,
    creatorFees: pool.creatorSol - keeps,
    collected: held(at.tokens(mover, SOL_MINT)),
    // a bit of the status that Raydium can set stops all trades
    isOpen: (pool.status & 4) === 0,
  };
}

/** The pools of these coins on Raydium, in this order. null: the coin has not moved there. */
export async function readRaydium(
  rpc: AccountRpc,
  at: Addresses,
  mints: readonly PublicKey[],
  since?: number,
): Promise<(RaydiumPool | null)[]> {
  const pools = groups(mints, MOST_KEYS / 5).map(async (some) => {
    const keys = some.flatMap((mint) => raydiumKeys(at, mint));
    const found = await readAll(rpc, keys, (now) => some.flatMap((mint) => feesIn(now, at, mint)), since);
    return some.map((mint) => raydiumOf(found, at, mint));
  });
  return (await Promise.all(pools)).flat();
}

// users

/** A user: his wallet and his portfolio with all its markets. */
export type Trader = {
  readonly user: PublicKey;
  /** false: he has no portfolio yet, and `account` is an empty one. */
  readonly exists: boolean;
  readonly account: Account;
  /** The coin of each market of the portfolio, by the number of the market. */
  readonly mints: ReadonlyMap<bigint, PublicKey>;
  /** The SOL in his wallet. */
  readonly lamports: bigint;
  /** What he has in his token account for SOL. null: there is none, as in most wallets. */
  readonly wrapped: bigint | null;
  /** `SOL_MINT`, if this token account belongs to somebody else by now. Then `wrapped` is 0, and nothing may be paid into it. */
  readonly foreign: readonly PublicKey[];
  /** As in `CoinState`. */
  readonly slot: bigint;
};

/** What the page of a coin and every action needs, all from one moment. */
export type Desk = {
  readonly state: CoinState;
  readonly trader: Trader;
  /** Coins in the wallet. null: there is no token account. */
  readonly coins: bigint | null;
  /** The mints whose token account belongs to somebody else by now: this coin, `SOL_MINT`, or both. They count as 0. */
  readonly foreign: readonly PublicKey[];
  /** The coin's pool on Raydium. null: it has not moved there. */
  readonly raydium: RaydiumPool | null;
};

/** The markets and coins that the portfolio leads to. */
function marketsIn(found: Found, at: Addresses, user: PublicKey): PublicKey[] {
  const positions = found.record(at.portfolio(user), at.core, decodePortfolio)?.positions ?? [];
  return positions.flatMap(({ market }) => {
    const coin = found.record(market, at.core, decodeMarket)?.oracleAuth;
    return coin ? [market, coin] : [market];
  });
}

const walletOf = (at: Addresses, user: PublicKey) => [user, at.portfolio(user), at.tokens(user, SOL_MINT)];

/** What a user has in his token account. A thief can take the account over, and then its address is still the one of the user. */
function holding(found: Found, user: PublicKey, tokens: PublicKey): { amount: bigint | null; isForeign: boolean } {
  const account = found.record(tokens, TOKEN_PROGRAM, decodeTokenAccount);
  if (!account) return { amount: null, isForeign: false };
  const isForeign = !account.owner.equals(user);
  return { amount: isForeign ? 0n : account.amount, isForeign };
}

export function traderOf(found: Found, at: Addresses, user: PublicKey): Trader {
  const portfolio = found.record(at.portfolio(user), at.core, decodePortfolio);
  const markets = new Map<bigint, Market>();
  const mints = new Map<bigint, PublicKey>();
  for (const { market, marketId } of portfolio?.positions ?? []) {
    const record = found.record(market, at.core, decodeMarket)!;
    markets.set(marketId, record);
    mints.set(marketId, coinAt(found, at, record.oracleAuth)!.mint);
  }
  const wrapped = holding(found, user, at.tokens(user, SOL_MINT));
  return {
    user,
    exists: portfolio !== null,
    account: { portfolio: portfolio ?? emptyPortfolio(at.dex, user), markets },
    mints,
    lamports: found.lamports(user),
    wrapped: wrapped.amount,
    foreign: wrapped.isForeign ? [SOL_MINT] : [],
    slot: BigInt(found.slot + LATER),
  };
}

export async function readTrader(rpc: AccountRpc, at: Addresses, user: PublicKey, since?: number): Promise<Trader> {
  return traderOf(await readAll(rpc, walletOf(at, user), (found) => marketsIn(found, at, user), since), at, user);
}

/** `since`: the slot in which the user's last transaction was confirmed, so that its effect is in the answer. */
export async function readDesk(rpc: AccountRpc, at: Addresses, mint: PublicKey, user: PublicKey, since?: number): Promise<Desk> {
  const { coin, market, maker, solVault } = at.of(mint);
  const tokens = at.tokens(user, mint);
  const keys = [coin, market, maker, solVault, tokens, ...walletOf(at, user), ...raydiumKeys(at, mint)];
  const found = await readAll(rpc, keys, (now) => [...marketsIn(now, at, user), ...feesIn(now, at, mint)], since);
  const state = stateOf(found, at, { coin, market, maker, solVault });
  if (!state) throw new Error(`there is no coin ${mint.toBase58()}`);
  const trader = traderOf(found, at, user);
  const coins = holding(found, user, tokens);
  const foreign = coins.isForeign ? [mint, ...trader.foreign] : trader.foreign;
  return { state, trader, coins: coins.amount, foreign, raydium: raydiumOf(found, at, mint) };
}

/** How many of these coins a wallet holds. null: it has no account for the coin. 0 if the account belongs to somebody else by now. */
export async function readHoldings(
  rpc: AccountRpc,
  at: Addresses,
  user: PublicKey,
  mints: readonly PublicKey[],
): Promise<(bigint | null)[]> {
  const amounts = groups(mints.map((mint) => at.tokens(user, mint)), MOST_KEYS).map(async (keys) => {
    const found = await read(rpc, keys);
    return keys.map((key) => holding(found, user, key).amount);
  });
  return (await Promise.all(amounts)).flat();
}

/** Every portfolio of the exchange, also those of the vaults. For a keeper. */
export async function listPortfolios(
  rpc: AccountRpc,
  at: Addresses,
  since?: number,
): Promise<{ readonly address: PublicKey; readonly portfolio: Portfolio }[]> {
  const filters = [{ dataSize: PORTFOLIO_SIZE }, { memcmp: { offset: 8, bytes: at.dex.toBase58() } }];
  const found = await caughtUp(() => rpc.getProgramAccounts(at.core, { ...from(since), filters }));
  return found.flatMap(({ pubkey, account }) => {
    const portfolio = usable(() => decodePortfolio(account.data));
    return portfolio ? [{ address: pubkey, portfolio }] : [];
  });
}
