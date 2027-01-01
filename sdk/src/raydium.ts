/**
 * A coin's pool on Raydium (SPEC 4.1): what a trade gives there, to the last unit, the trade itself, and the way of its fees to the coin's
 * vault. SOL is always the first token of a pool that the pad makes, and the creator's fee is taken in SOL in both directions.
 */
import type { PublicKey, TransactionInstruction } from "@solana/web3.js";
import {
  type Addresses,
  ATA_PROGRAM,
  RAYDIUM,
  RAYDIUM_AUTHORITY,
  SOL_MINT,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
  find,
} from "./addresses.ts";
import { need, up } from "./engine.ts";
import { row } from "./layout.ts";
import { type Refused, SCALE, attempt, impactOf, price } from "./math.ts";
import { call, pack, r, s, w, ws } from "./wire.ts";

export type RaydiumPool = {
  readonly address: PublicKey;
  readonly mint: PublicKey;
  /** Raydium's record with the fees of this pool. */
  readonly ammConfig: PublicKey;
  /** The reserves as a trade counts them: what the pool has, less all fees that wait in it. */
  readonly sol: bigint;
  readonly coins: bigint;
  /** In millionths: what the pool keeps of a trade, and what its creator gets. Here the creator is the coin's vault. */
  readonly tradeRate: bigint;
  readonly creatorRate: bigint;
  /** Lamports on the way to the vault: what Raydium will pay out of the fees in the pool, and what the coin's mover has already. */
  readonly creatorFees: bigint;
  readonly collected: bigint;
  /** false: Raydium has stopped all swaps in it. */
  readonly isOpen: boolean;
};

const MILLION = 1_000_000n;

/** What Raydium answers in a pool that is closed for swaps. */
const CLOSED = 6000;
const SMALL = 1020;

/** AmmConfig of Raydium, 236 bytes. */
const AMM_CONFIG = {
  closed: ["u8", 9],
  tradeRate: ["u64", 12],
  newPool: ["u64", 36],
  creatorRate: ["u64", 108],
  shareRate: ["u64", 116],
} as const;

/**
 * Rates are in millionths. `newPool`: what a new pool costs, in lamports. `shareRate`: what Raydium keeps of the creator's fee when it pays
 * him. `isClosed`: there are no new pools with these fees.
 */
export type AmmConfig = {
  readonly newPool: bigint;
  readonly tradeRate: bigint;
  readonly creatorRate: bigint;
  readonly shareRate: bigint;
  readonly isClosed: boolean;
};

export function decodeAmmConfig(data: Uint8Array): AmmConfig {
  if (data.length !== 236) throw new Error(`not a config of Raydium: ${data.length} bytes`);
  const { closed, ...rates } = row(AMM_CONFIG, data);
  return { ...rates, isClosed: closed !== 0 };
}

/** `fee` is in lamports. `impactBps` is how far the price of the trade is from the one of the pool before it, without the fee. */
export type PoolQuote = { readonly out: bigint; readonly fee: bigint; readonly impactBps: bigint };

/** A buy. `lamports` is all that goes in, with the fee. */
export function quoteIn(pool: RaydiumPool, lamports: bigint): PoolQuote | Refused {
  return attempt(() => {
    need(pool.isOpen, CLOSED);
    const fee = up(lamports * (pool.tradeRate + pool.creatorRate), MILLION);
    const net = lamports - fee;
    const out = net > 0n ? (net * pool.coins) / (pool.sol + net) : 0n;
    need(out > 0n, SMALL);
    return { out, fee, impactBps: impactOf(price(pool.sol, pool.coins), (net * SCALE) / out) };
  });
}

/** A sale. The pool keeps its part in coins. In `fee` they count at the price of this sale. */
export function quoteOut(pool: RaydiumPool, coins: bigint): PoolQuote | Refused {
  return attempt(() => {
    need(pool.isOpen, CLOSED);
    const net = coins - up(coins * pool.tradeRate, MILLION);
    const gross = net > 0n ? (net * pool.sol) / (pool.coins + net) : 0n;
    const out = gross - up(gross * pool.creatorRate, MILLION);
    need(out > 0n, SMALL);
    const fee = (coins * gross) / net - out;
    return { out, fee, impactBps: impactOf(price(pool.sol, pool.coins), (gross * SCALE) / net) };
  });
}

// instructions, each with Anchor's eight bytes in front

const SWAP = Uint8Array.of(0x8f, 0xbe, 0x5a, 0xda, 0xc4, 0x1e, 0x33, 0xde);
const COLLECT = Uint8Array.of(0xca, 0xca, 0x22, 0x53, 0xe2, 0x7a, 0x91, 0xe5);

/** `amount` lamports for coins if he `buys`, else `amount` coins for lamports. At least `least` of the other must come out. */
export type Swap = { pool: RaydiumPool; user: PublicKey; buys: boolean; amount: bigint; least: bigint };

/** swap_base_input, between the associated token accounts of the user. The SOL is wrapped. */
export function swap(at: Addresses, { pool, user, buys, amount, least }: Swap): TransactionInstruction {
  const p = at.poolPlaces(pool.mint);
  const [sol, coins] = [{ mint: SOL_MINT, vault: p.solVault }, { mint: pool.mint, vault: p.coinVault }];
  const [from, to] = buys ? [sol, coins] : [coins, sol];
  const keys = [s(user), r(RAYDIUM_AUTHORITY), r(pool.ammConfig), w(pool.address)];
  keys.push(w(at.tokens(user, from.mint)), w(at.tokens(user, to.mint)), w(from.vault), w(to.vault));
  keys.push(r(TOKEN_PROGRAM), r(TOKEN_PROGRAM), r(from.mint), r(to.mint), w(p.observations));
  return call(RAYDIUM, keys, pack(SWAP, amount, least));
}

/**
 * collect_creator_fee_permissionless: what waits for the creator goes into the token account of the coin's mover, and `pad.collect` has to
 * bring it from there into the vault. The payer also pays for the mover's token accounts if they do not exist.
 */
export function collectFees(at: Addresses, a: { payer: PublicKey; mint: PublicKey; ammConfig: PublicKey }): TransactionInstruction {
  const { mover, pool } = at.of(a.mint);
  const p = at.poolPlaces(a.mint);
  const keys = [ws(a.payer), r(mover), r(RAYDIUM_AUTHORITY), w(pool), w(p.solVault), w(p.coinVault), r(SOL_MINT), r(a.mint)];
  keys.push(w(at.tokens(mover, SOL_MINT)), w(at.tokens(mover, a.mint)), r(TOKEN_PROGRAM), r(TOKEN_PROGRAM), r(ATA_PROGRAM));
  keys.push(r(SYSTEM_PROGRAM), r(a.ammConfig), r(find(RAYDIUM, "creator_fee_share", mover.toBytes(), a.ammConfig.toBytes())));
  return call(RAYDIUM, keys, pack(COLLECT));
}
