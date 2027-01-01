/** A node without a chain: a test says which coins and positions there are, and the node counts what it was asked. */
import {
  type AccountRpc,
  Addresses,
  COIN,
  COIN_MAGIC,
  COIN_SIZE,
  CONFIG,
  CONFIG_SIZE,
  type Coin,
  type Config,
  LAMPORTS,
  LONG,
  MARKET,
  MARKET_SIZE,
  type Market,
  NOBODY,
  POOL,
  POOL_RECORD,
  POOL_SIZE,
  PORTFOLIO,
  PORTFOLIO_SIZE,
  POSITION,
  type PoolRecord,
  type Portfolio,
  PublicKey,
  RAYDIUM,
  RAYDIUM_AUTHORITY,
  SHORT,
  SOL_MINT,
  TOKEN_ACCOUNT,
  TOKEN_ACCOUNT_SIZE,
  TOKEN_PROGRAM,
  base58,
  newCoin,
} from "../../sdk/src/index.ts";
import { TERMS } from "../../scripts/terms.ts";

type Table = Readonly<Record<string, readonly [string, number]>>;
/** What is used here of Raydium's record with the fees of a pool. */
const FEES = { tradeRate: ["u64", 12], creatorRate: ["u64", 108] } as const;
type Fields<T extends Table> = Partial<Record<keyof T, bigint | number | PublicKey>>;
type Account = { readonly owner: PublicKey; readonly lamports: number; readonly data: Uint8Array };

/** Writes these fields where the decoders of the SDK read them. */
function write<T extends Table>(data: Uint8Array, table: T, fields: Fields<T>, base = 0): Uint8Array {
  const view = new DataView(data.buffer);
  for (const [name, [kind, at]] of Object.entries(table)) {
    const value = fields[name];
    if (value instanceof PublicKey) data.set(value.toBytes(), base + at);
    else if (kind === "u64") view.setBigUint64(base + at, BigInt(value ?? 0), true);
    else if (kind === "u8") view.setUint8(base + at, Number(value ?? 0));
  }
  return data;
}

function record<T extends Table>(size: number, magic: string, at: number, table: T, fields: Fields<T>): Uint8Array {
  const data = new Uint8Array(size);
  data.set(new TextEncoder().encode(magic), at);
  return write(data, table, fields);
}

let keys = 0;
export function newKey(): PublicKey {
  const bytes = new Uint8Array(32).fill(1);
  new DataView(bytes.buffer).setUint32(0, ++keys);
  return new PublicKey(bytes);
}

/** A pool on Raydium: its record, what is in its two vaults, and what it has paid out for the coin already. */
export type FakePool = { record: Partial<PoolRecord>; sol: bigint; coins: bigint; collected: bigint };

export type FakeCoin = {
  readonly mint: PublicKey;
  /** What is different from a coin right after its launch. null: there is no such account. */
  coin: Partial<Coin>;
  market: Partial<Market> | null;
  maker: Partial<Portfolio> | null;
  pool: FakePool | null;
  /** The units of everybody by his address, above 0 for a long. The vault has the other side. */
  readonly held: Map<string, bigint>;
};

export class FakeNode implements AccountRpc {
  readonly at: Addresses;
  readonly coins: FakeCoin[] = [];
  /** Everybody, with the address of his portfolio: to search for it in every answer would take longer than all the rest. */
  readonly #users = new Map<PublicKey, PublicKey>();
  readonly others = new Map<string, Account>();
  slot = 10_000_000;
  /** How many slots the next answers are behind, one after the other. */
  behind: number[] = [];
  /** Each of these is thrown once. */
  failures: string[] = [];
  /** What no list shows. */
  readonly hidden = new Set<string>();
  /** false: a list has everything that belongs to the program. */
  filters = true;
  /** What everybody has in his trading balance, and who has a margin in it that is not 0. */
  capital = LAMPORTS;
  readonly margins = new Map<string, bigint>();
  /** What it was asked for: so many addresses, or one of the two lists. */
  asked: (number | "coins" | "portfolios")[] = [];
  /** What happens between two requests: one of these after each answer. */
  then: (() => void)[] = [];
  /** The record with the fees of all pools on Raydium. */
  readonly ammConfig = newKey();
  #shared: Map<string, Account> | null = null;

  constructor(at = new Addresses(newKey(), newKey())) {
    this.at = at;
  }

  /** A coin with an empty market. */
  launch(more: Partial<FakeCoin> = {}): FakeCoin {
    const market = { lastOracleSlot: BigInt(this.slot), markPrice: 277_077n };
    const coin = { mint: newKey(), coin: {}, market, maker: {}, pool: null, held: new Map(), ...more };
    this.coins.push(coin);
    return coin;
  }

  /** A coin right after its sale, with 60 SOL and 147 million coins for Raydium. */
  sell(): FakeCoin {
    const own = { x: 20n * LAMPORTS, y: 49_000_000_000_000n, x0: 0n, yEnd: 0n, lp: 0n, status: POOL, ended: BigInt(this.slot) };
    return this.launch({ coin: { ...own, aside: 60n * LAMPORTS, out: 147_000_000_000_000n } });
  }

  /** The coin gets a pool on Raydium with the price of its own one: 20 SOL and 49 million coins, and three times as much there. */
  move(coin: FakeCoin): FakePool {
    const own = { x: 20n * LAMPORTS, y: 49_000_000_000_000n, x0: 0n, yEnd: 0n, lp: 0n, aside: 0n, out: 0n, status: POOL };
    coin.coin = { ...coin.coin, ...own, pool: this.at.of(coin.mint).pool };
    return (coin.pool = { record: {}, sol: 3n * own.x, coins: 3n * own.y, collected: 0n });
  }

  user(user = newKey()): PublicKey {
    this.#users.set(user, this.at.portfolio(user));
    return user;
  }

  hold(user: PublicKey, { held }: FakeCoin, units: bigint): void {
    held.set(user.toBase58(), units);
  }

  /** All accounts as they are now. */
  accounts(): Map<string, Account> {
    const { at } = this;
    const found = new Map(this.others);
    const add = (key: PublicKey, owner: PublicKey, data: Uint8Array) => found.set(key.toBase58(), { owner, lamports: 10 ** 9, data });
    const newest = this.coins.at(-1)?.mint ?? NOBODY;
    const config = { newest, launches: this.coins.length, quoteMint: SOL_MINT, ammConfig: this.ammConfig };
    add(at.config, at.pad, record(CONFIG_SIZE, "plconf01", 0, CONFIG, config));
    add(this.ammConfig, RAYDIUM, write(new Uint8Array(236), FEES, { tradeRate: 300, creatorRate: 9_700 }));
    const hold = (key: PublicKey, mint: PublicKey, owner: PublicKey, amount: bigint) => {
      add(key, TOKEN_PROGRAM, write(new Uint8Array(TOKEN_ACCOUNT_SIZE), TOKEN_ACCOUNT, { mint, owner, amount, state: 1 }));
    };
    for (const [n, { mint, coin, market, maker, pool, held }] of this.coins.entries()) {
      const places = at.of(mint);
      const config = { ...TERMS, newest: this.coins[n - 1]?.mint ?? NOBODY, launches: BigInt(n) };
      const first = newCoin(at, config as unknown as Config, 1, { mint, marketId: BigInt(n + 1) });
      add(places.coin, at.pad, record(COIN_SIZE, COIN_MAGIC.text, COIN_MAGIC.offset, COIN, { ...first.coin, ...coin }));
      hold(places.solVault, SOL_MINT, places.coin, 100n * LAMPORTS);
      if (pool) {
        const there = at.poolPlaces(mint);
        add(places.pool, RAYDIUM, write(new Uint8Array(POOL_SIZE), POOL_RECORD, { ammConfig: this.ammConfig, ...pool.record }));
        hold(there.solVault, SOL_MINT, RAYDIUM_AUTHORITY, pool.sol);
        hold(there.coinVault, mint, RAYDIUM_AUTHORITY, pool.coins);
        hold(at.tokens(places.mover, SOL_MINT), SOL_MINT, places.mover, pool.collected);
      }
      const sum = (sign: bigint) => [...held.values()].reduce((all, units) => (units * sign > 0n ? all + units * sign : all), 0n);
      const [longs, shorts] = [sum(1n), sum(-1n)];
      const vault = { owner: places.hand, matcherCtx: places.coin, ...maker };
      if (maker) add(places.maker, at.core, this.#folio(vault, [[n, shorts - longs]]));
      const most = longs > shorts ? longs : shorts;
      const sides = { oiLong: most, rawBasisLong: most, oiShort: most, rawBasisShort: most };
      if (market) add(places.market, at.core, record(MARKET_SIZE, "MKTP", 0, MARKET, { ...first.market, ...sides, ...market }));
    }
    for (const [user, address] of this.#users) {
      const name = user.toBase58();
      const held = this.coins.map((coin, n): [number, bigint] => [n, coin.held.get(name) ?? 0n]);
      const totalLockedMm = this.margins.get(name) ?? 0n;
      add(address, at.core, this.#folio({ owner: user, totalLockedMm }, held));
    }
    return found;
  }

  #folio({ positions: _, ...more }: Partial<Portfolio>, held: readonly [coin: number, units: bigint][]): Uint8Array {
    const fields = { dex: this.at.dex, capital: this.capital, ...more };
    const data = record(PORTFOLIO_SIZE, "PFLO", 0, PORTFOLIO, fields);
    for (const [place, [n, units]] of held.filter(([, units]) => units !== 0n).entries()) {
      const base = 136 + 96 * place;
      data[base] = 1;
      const { market } = this.at.of(this.coins[n]!.mint);
      const rawBasis = units > 0n ? units : -units;
      write(data, POSITION, { side: units > 0n ? LONG : SHORT, market, marketId: n + 1, rawBasis, entryK: 2n ** 62n }, base);
    }
    return data;
  }

  /** The same for all requests that come at the same time, or hundreds of coins would take a minute. */
  #sharedAccounts(): Map<string, Account> {
    if (!this.#shared) queueMicrotask(() => void (this.#shared = null));
    return (this.#shared ??= this.accounts());
  }

  /** The slot of the next answer, if there is one. */
  #answer(since = 0): number {
    const failure = this.failures.shift();
    if (failure) throw new Error(failure);
    const slot = this.slot - (this.behind.shift() ?? 0);
    if (slot < since) throw new Error("Minimum context slot has not been reached");
    return slot;
  }

  async getMultipleAccountsInfoAndContext(list: PublicKey[], { minContextSlot }: { minContextSlot?: number }) {
    this.asked.push(list.length);
    const slot = this.#answer(minContextSlot);
    const accounts = this.#sharedAccounts();
    const next = this.then.shift();
    if (next) {
      next();
      this.#shared = null;
    }
    return { context: { slot }, value: list.map((key) => accounts.get(key.toBase58()) ?? null) };
  }

  async getProgramAccounts(...[program, { minContextSlot, filters }]: Parameters<AccountRpc["getProgramAccounts"]>) {
    this.asked.push(program.equals(this.at.pad) ? "coins" : "portfolios");
    this.#answer(minContextSlot);
    const fits = ({ data }: Account) => {
      return filters.every((f) => {
        if ("dataSize" in f) return data.length === f.dataSize;
        // a magic number or a key
        const { offset, bytes } = f.memcmp;
        return [8, 32].some((length) => base58(data.slice(offset, offset + length)) === bytes);
      });
    };
    const all = [...this.accounts()].filter(([key, account]) => {
      return account.owner.equals(program) && (!this.filters || fits(account)) && !this.hidden.has(key);
    });
    this.then.shift()?.();
    return all.map(([key, account]) => ({ pubkey: new PublicKey(key), account }));
  }
}
