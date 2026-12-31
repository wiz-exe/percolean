/**
 * Everything that a client reads from a node. What belongs together is read in one request, so it is from one moment.
 *
 * Addresses are computed, not searched for: `getMultipleAccounts` is enough for all but the list of coins and of portfolios.
 */
import type { PublicKey } from "@solana/web3.js";
import { Addresses, METADATA_PROGRAM, NOBODY, TOKEN_PROGRAM } from "./addresses.ts";
import {
  COIN_SIZE,
  type Config,
  type Market,
  type Metadata,
  PORTFOLIO_SIZE,
  type Portfolio,
  decodeCoin,
  decodeConfig,
  decodeMarket,
  decodeMetadata,
  decodePortfolio,
  decodeTokenAccount,
} from "./layout.ts";
import { type Account, type CoinState, emptyPortfolio } from "./math.ts";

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
type Found = {
  readonly slot: number;
  has(key: PublicKey): boolean;
  /** The record at this address, or null if the account does not exist or belongs to another program. */
  record<T>(key: PublicKey, owner: PublicKey, decode: (data: Uint8Array) => T): T | null;
  lamports(key: PublicKey): bigint;
};

/** A node takes at most this many addresses in one request. */
const MOST_KEYS = 100;

/** `since`: a slot that the answer must have reached. A node that is behind is asked again. */
const from = (since?: number) => ({ commitment: "confirmed", ...(since === undefined ? {} : { minContextSlot: since }) }) as const;

/** One request. */
async function read(rpc: AccountRpc, keys: PublicKey[], since?: number): Promise<Found> {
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

const groups = <T>(list: readonly T[], size: number) =>
  Array.from({ length: Math.ceil(list.length / size) }, (_, n) => list.slice(n * size, (n + 1) * size));

const amountIn = (found: Found, tokens: PublicKey) => found.record(tokens, TOKEN_PROGRAM, decodeTokenAccount)?.amount ?? null;

// coins

/** The launchpad of a network: its addresses and its config. Two programs name it, the quote token stands in the config. */
export async function openLaunchpad(rpc: AccountRpc, pad: PublicKey, core: PublicKey): Promise<{ at: Addresses; config: Config }> {
  const config = await readConfig(rpc, new Addresses(pad, core, NOBODY));
  return { at: new Addresses(pad, core, config.quoteMint), config };
}

export async function readConfig(rpc: AccountRpc, at: Addresses): Promise<Config> {
  const config = (await read(rpc, [at.config])).record(at.config, at.pad, decodeConfig);
  if (!config) throw new Error(`the launchpad ${at.pad.toBase58()} has no config`);
  return config;
}

/** The accounts of a coin that change. */
type Places = { readonly coin: PublicKey; readonly market: PublicKey; readonly maker: PublicKey; readonly usdcVault: PublicKey };

/** A transaction that is sent now is executed about this many slots after the read. */
export const LATER = 2;

function stateOf(found: Found, at: Addresses, p: Places): CoinState | null {
  const coin = found.record(p.coin, at.pad, decodeCoin);
  if (!coin) return null;
  const market = found.record(p.market, at.core, decodeMarket);
  const maker = found.record(p.maker, at.core, decodePortfolio);
  return { coin, market, maker, cash: amountIn(found, p.usdcVault) ?? 0n, slot: BigInt(found.slot + LATER) };
}

async function statesOf(rpc: AccountRpc, at: Addresses, all: readonly Places[], since?: number): Promise<(CoinState | null)[]> {
  const states = groups(all, MOST_KEYS / 4).map(async (some) => {
    const found = await read(rpc, some.flatMap((p) => [p.coin, p.market, p.maker, p.usdcVault]), since);
    return some.map((p) => stateOf(found, at, p));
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
  return statesOf(rpc, at, mints.map((mint) => at.of(mint)), since);
}

const byNumber = (a: CoinState, b: CoinState) => (a.coin.number > b.coin.number ? -1 : 1);

/** All coins, the newest first. A few nodes do not answer `getProgramAccounts`: then use `walkCoins`. */
export async function listCoins(rpc: AccountRpc, at: Addresses, since?: number): Promise<CoinState[]> {
  const found = await caughtUp(() => rpc.getProgramAccounts(at.pad, { ...from(since), filters: [{ dataSize: COIN_SIZE }] }));
  const places = found.map(({ pubkey, account }): Places => {
    const { market, maker, usdcVault } = decodeCoin(account.data);
    return { coin: pubkey, market, maker, usdcVault };
  });
  return (await statesOf(rpc, at, places, since)).filter((state) => state !== null).sort(byNumber);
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
    return keys.map((key) => found.record(key, METADATA_PROGRAM, decodeMetadata));
  });
  return (await Promise.all(names)).flat();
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
  readonly lamports: bigint;
  /** USDC in the wallet. null: there is no token account. */
  readonly usdc: bigint | null;
  /** As in `CoinState`. */
  readonly slot: bigint;
};

/** What the page of a coin and every action needs, all from one moment. `coins`: in the wallet, null if there is no account. */
export type Desk = { readonly state: CoinState; readonly trader: Trader; readonly coins: bigint | null };

/** Reads `keys` and then the markets and coins that the portfolio leads to, until all of them come from the same request. */
async function withMarkets(rpc: AccountRpc, at: Addresses, user: PublicKey, keys: PublicKey[], since?: number): Promise<Found> {
  for (;;) {
    const found = await read(rpc, keys, since);
    const positions = found.record(at.portfolio(user), at.core, decodePortfolio)?.positions ?? [];
    const named = positions.flatMap(({ market }) => {
      const coin = found.record(market, at.core, decodeMarket)?.oracleAuth;
      return coin ? [market, coin] : [market];
    });
    const missing = named.filter((key) => !found.has(key));
    if (missing.length === 0) return found;
    keys = [...keys, ...missing];
  }
}

const walletOf = (at: Addresses, user: PublicKey) => [user, at.portfolio(user), at.tokens(user, at.quoteMint)];

function traderOf(found: Found, at: Addresses, user: PublicKey): Trader {
  const portfolio = found.record(at.portfolio(user), at.core, decodePortfolio);
  const markets = new Map<bigint, Market>();
  const mints = new Map<bigint, PublicKey>();
  for (const { market, marketId } of portfolio?.positions ?? []) {
    const record = found.record(market, at.core, decodeMarket)!;
    markets.set(marketId, record);
    mints.set(marketId, found.record(record.oracleAuth, at.pad, decodeCoin)!.mint);
  }
  return {
    user,
    exists: portfolio !== null,
    account: { portfolio: portfolio ?? emptyPortfolio(at.dex, user), markets },
    mints,
    lamports: found.lamports(user),
    usdc: amountIn(found, at.tokens(user, at.quoteMint)),
    slot: BigInt(found.slot + LATER),
  };
}

export async function readTrader(rpc: AccountRpc, at: Addresses, user: PublicKey, since?: number): Promise<Trader> {
  return traderOf(await withMarkets(rpc, at, user, walletOf(at, user), since), at, user);
}

/** `since`: the slot in which the user's last transaction was confirmed, so that its effect is in the answer. */
export async function readDesk(rpc: AccountRpc, at: Addresses, mint: PublicKey, user: PublicKey, since?: number): Promise<Desk> {
  const { coin, market, maker, usdcVault } = at.of(mint);
  const tokens = at.tokens(user, mint);
  const found = await withMarkets(rpc, at, user, [coin, market, maker, usdcVault, tokens, ...walletOf(at, user)], since);
  const state = stateOf(found, at, { coin, market, maker, usdcVault });
  if (!state) throw new Error(`there is no coin ${mint.toBase58()}`);
  return { state, trader: traderOf(found, at, user), coins: amountIn(found, tokens) };
}

/** How many of these coins a wallet holds. null: it has no account for the coin. */
export async function readHoldings(
  rpc: AccountRpc,
  at: Addresses,
  user: PublicKey,
  mints: readonly PublicKey[],
): Promise<(bigint | null)[]> {
  const amounts = groups(mints.map((mint) => at.tokens(user, mint)), MOST_KEYS).map(async (keys) => {
    const found = await read(rpc, keys);
    return keys.map((key) => amountIn(found, key));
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
  return found.map(({ pubkey, account }) => ({ address: pubkey, portfolio: decodePortfolio(account.data) }));
}
