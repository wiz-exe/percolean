/** Where everything is (SPEC 5.1). Every address follows from the two programs, a mint and a few keys. */
import { PublicKey } from "@solana/web3.js";

export const SYSTEM_PROGRAM = new PublicKey("11111111111111111111111111111111");
export const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
export const ATA_PROGRAM = new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const METADATA_PROGRAM = new PublicKey("metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s");
export const INSTRUCTIONS_SYSVAR = new PublicKey("Sysvar1nstructions1111111111111111111111111");
/** SOL as a token: what Core and Raydium count with. The pad itself takes and pays plain SOL. */
export const SOL_MINT = new PublicKey("So11111111111111111111111111111111111111112");
/** Raydium's program for pools with a constant product (CPMM). */
export const RAYDIUM = new PublicKey("CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C");
/** Gets what Raydium asks for a new pool. */
export const RAYDIUM_FEES = new PublicKey("DNXgeM9EiiaAbaWvwjHj9fQQLAX5ZsfHyvmYUNRAdNC8");
/** 32 zero bytes: no key. */
export const NOBODY = PublicKey.default;

/** The accounts of one coin. `mover` and `pool` are for Raydium: who makes the pool there, and its address, whether it exists or not. */
export type Places = {
  readonly mint: PublicKey;
  readonly coin: PublicKey;
  readonly coinVault: PublicKey;
  readonly solVault: PublicKey;
  readonly hand: PublicKey;
  readonly market: PublicKey;
  readonly maker: PublicKey;
  readonly mover: PublicKey;
  readonly pool: PublicKey;
};

/** What belongs to the pool of a coin on Raydium: the mint of its LP tokens, its SOL, its coins, and its record of prices. */
export type PoolPlaces = {
  readonly lpMint: PublicKey;
  readonly solVault: PublicKey;
  readonly coinVault: PublicKey;
  readonly observations: PublicKey;
};

const text = new TextEncoder();

export function find(program: PublicKey, tag: string, ...seeds: Uint8Array[]): PublicKey {
  return PublicKey.findProgramAddressSync([text.encode(tag), ...seeds], program)[0];
}

/** Signs for the vaults of all pools on Raydium. */
export const RAYDIUM_AUTHORITY = find(RAYDIUM, "vault_and_lp_mint_auth_seed");

export class Addresses {
  readonly pad: PublicKey;
  readonly core: PublicKey;
  readonly config: PublicKey;
  readonly dex: PublicKey;
  readonly coreVault: PublicKey;
  readonly #places = new Map<string, Places>();
  readonly #coins = new Map<string, PublicKey>();
  readonly #tokens = new Map<string, PublicKey>();
  readonly #pools = new Map<string, PoolPlaces>();

  constructor(pad: PublicKey, core: PublicKey) {
    this.pad = pad;
    this.core = core;
    this.config = find(pad, "conf");
    this.dex = find(pad, "dexa");
    this.coreVault = find(core, "dvlt", this.dex.toBytes());
  }

  /** The accounts of a coin. They are computed once. */
  of(mint: PublicKey): Places {
    const known = this.#places.get(mint.toBase58());
    if (known) return known;
    const place = (tag: string) => find(this.pad, tag, mint.toBytes());
    const places = {
      mint,
      coin: this.coin(mint),
      coinVault: place("cvlt"),
      solVault: place("svlt"),
      hand: place("hand"),
      market: place("mrkt"),
      maker: place("make"),
      mover: place("move"),
      pool: place("pool"),
    };
    this.#places.set(mint.toBase58(), places);
    return places;
  }

  /** The coin account alone. Each address costs a search, and a list of many coins needs only this one. */
  coin(mint: PublicKey): PublicKey {
    const coin = this.#coins.get(mint.toBase58()) ?? find(this.pad, "coin", mint.toBytes());
    this.#coins.set(mint.toBase58(), coin);
    return coin;
  }

  /** The accounts of the coin's pool on Raydium, whether it exists or not. */
  poolPlaces(mint: PublicKey): PoolPlaces {
    const known = this.#pools.get(mint.toBase58());
    if (known) return known;
    const pool = this.of(mint).pool.toBytes();
    const places = {
      lpMint: find(RAYDIUM, "pool_lp_mint", pool),
      solVault: find(RAYDIUM, "pool_vault", pool, SOL_MINT.toBytes()),
      coinVault: find(RAYDIUM, "pool_vault", pool, mint.toBytes()),
      observations: find(RAYDIUM, "observation", pool),
    };
    this.#pools.set(mint.toBase58(), places);
    return places;
  }

  /** `salt`: 32 bytes that the creator chooses. */
  mint(creator: PublicKey, salt: Uint8Array): PublicKey {
    return find(this.pad, "mint", creator.toBytes(), salt);
  }

  portfolio(user: PublicKey): PublicKey {
    return find(this.pad, "pfol", user.toBytes());
  }

  /** The associated token account. It is computed once too. */
  tokens(owner: PublicKey, mint: PublicKey): PublicKey {
    const key = `${owner.toBase58()} ${mint.toBase58()}`;
    const seeds = [owner.toBytes(), TOKEN_PROGRAM.toBytes(), mint.toBytes()];
    const tokens = this.#tokens.get(key) ?? PublicKey.findProgramAddressSync(seeds, ATA_PROGRAM)[0];
    this.#tokens.set(key, tokens);
    return tokens;
  }

  /** The Metaplex account with the name of a coin. */
  metadata(mint: PublicKey): PublicKey {
    return find(METADATA_PROGRAM, "metadata", METADATA_PROGRAM.toBytes(), mint.toBytes());
  }
}
