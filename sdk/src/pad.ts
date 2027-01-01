/** One function for each instruction of the pad (SPEC 6). Op 2 is not here: only Core calls it. */
import type { AccountMeta, PublicKey, TransactionInstruction } from "@solana/web3.js";
import {
  type Addresses,
  ATA_PROGRAM,
  RAYDIUM,
  RAYDIUM_AUTHORITY,
  RAYDIUM_FEES,
  SOL_MINT,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
} from "./addresses.ts";
import type { Config, Tier } from "./layout.ts";
import { call, pack, r, s, w, ws } from "./wire.ts";

/** Whoever has a role, and the accounts that the pad calls with. */
type Kept = "dexBump" | "admin" | "pendingAdmin" | "dex" | "coreVault" | "quoteMint" | "treasury" | "newest" | "launches" | "ammConfig";
/** What the admin sets: 31 numbers. */
export type Terms = Omit<Config, Kept>;

function packTerms(t: Terms): Uint8Array {
  const tier = (row: Tier) => [row.im, row.mm, row.liq, row.step, row.maxLong, row.maxShort];
  return pack(
    ...[t.x0, t.y0, t.sale, t.lp, t.out, t.stock],
    ...[t.feeBps, t.feeVaultBps, t.feeCreatorBps, t.minFee, t.spreadBps, t.spreadCreatorBps, t.spreadProtocolBps],
    ...t.tiers.flatMap(tier),
  );
}

/** `treasury` is a wallet. `ammConfig` is Raydium's record with the fees of the pools that coins move to. */
export type Setting = { admin: PublicKey; treasury: PublicKey; ammConfig: PublicKey; terms: Terms };

/** 0. Once, by the admin key that is fixed in the build. */
export function initConfig(at: Addresses, a: Setting): TransactionInstruction {
  const keys = [ws(a.admin), w(at.config), w(at.dex), r(SOL_MINT), w(at.coreVault), r(a.treasury), r(at.core)];
  return call(at.pad, [...keys, r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM), r(a.ammConfig)], pack(0, packTerms(a.terms)));
}

/** 1. The terms are those of later launches. The treasury and the fees on Raydium are also for what older coins do from now on. */
export function setConfig(at: Addresses, a: Setting): TransactionInstruction {
  return call(at.pad, [s(a.admin), w(at.config), r(a.treasury), r(a.ammConfig)], pack(1, packTerms(a.terms)));
}

/** 3. Makes the mint at `at.mint(creator, salt)`. */
export function newMint(at: Addresses, a: { creator: PublicKey; salt: Uint8Array }): TransactionInstruction {
  if (a.salt.length !== 32) throw new RangeError("a salt has 32 bytes");
  return call(at.pad, [ws(a.creator), w(at.mint(a.creator, a.salt)), r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM)], pack(3, a.salt));
}

/** 4. */
export function launch(at: Addresses, a: { creator: PublicKey; mint: PublicKey; tier: number }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [ws(a.creator), w(at.config), w(a.mint), w(p.coin), w(p.coinVault), w(p.solVault)];
  return call(at.pad, [...keys, r(SOL_MINT), r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM)], pack(4, a.tier));
}

/** 5. Makes the market and the vault's portfolio, or the one of them that is missing. */
export function open(at: Addresses, a: { payer: PublicKey; mint: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [ws(a.payer), w(p.coin), r(at.config), w(at.dex), w(p.market), w(p.maker), r(p.hand)];
  return call(at.pad, [...keys, r(SOL_MINT), r(at.core), r(SYSTEM_PROGRAM)], pack(5));
}

/** `coins` is the user's token account for the coin. SOL goes straight from and to his wallet. */
export type Spot = { user: PublicKey; mint: PublicKey; coins: PublicKey; amount: bigint; least: bigint };

function spotKeys(at: Addresses, a: Spot): AccountMeta[] {
  const p = at.of(a.mint);
  return [ws(a.user), w(p.coin), w(a.coins), w(p.solVault), w(p.coinVault), r(a.mint), r(TOKEN_PROGRAM)];
}

/** 6. `amount` is the money for the curve. The fee comes on top. `least` coins must come out. */
export function buy(at: Addresses, a: Spot): TransactionInstruction {
  return call(at.pad, [...spotKeys(at, a), r(SYSTEM_PROGRAM)], pack(6, a.amount, a.least));
}

/** 7. `amount` coins. At least `least` must be paid out, after the fee and what the sale pays on top of it. */
export function sell(at: Addresses, a: Spot): TransactionInstruction {
  return call(at.pad, spotKeys(at, a), pack(7, a.amount, a.least));
}

/** 8. With `back` no money goes to Core, and what the vault lacks comes back from there. */
export function tend(at: Addresses, a: { mint: PublicKey; back?: boolean }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [w(p.coin), w(p.market), w(p.maker), r(p.hand), w(p.solVault), r(at.dex), r(SOL_MINT), w(at.coreVault)];
  return call(at.pad, [...keys, r(TOKEN_PROGRAM), r(at.core)], pack(8, a.back ? 1 : 0));
}

/** 9. */
export function openPortfolio(at: Addresses, a: { user: PublicKey }): TransactionInstruction {
  return call(at.pad, [ws(a.user), w(at.portfolio(a.user)), r(at.dex), r(at.core), r(SYSTEM_PROGRAM)], pack(9));
}

/** 10. Into the creator's wallet. */
export function claimCreator(at: Addresses, a: { creator: PublicKey; mint: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  return call(at.pad, [ws(a.creator), w(p.coin), w(p.solVault), r(TOKEN_PROGRAM)], pack(10));
}

/** 11. `treasury` is the one in the config. */
export function claimProtocol(at: Addresses, a: { mint: PublicKey; treasury: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  return call(at.pad, [w(a.treasury), w(p.coin), w(p.solVault), r(TOKEN_PROGRAM), r(at.config)], pack(11));
}

/** 12. `account` is a coin account or the config, `who` its creator or admin. */
export function offer(at: Addresses, a: { who: PublicKey; account: PublicKey; successor: PublicKey }): TransactionInstruction {
  return call(at.pad, [s(a.who), w(a.account)], pack(12, a.successor.toBytes()));
}

/** 13. By the successor who was named. */
export function accept(at: Addresses, a: { who: PublicKey; account: PublicKey }): TransactionInstruction {
  return call(at.pad, [s(a.who), w(a.account)], pack(13));
}

/**
 * 14. What waits after the sale becomes a pool on Raydium, once. The mover's token accounts for SOL and for the coin must exist, and the
 * one for the LP tokens must not. `payer` gets what is left of them. `ammConfig` is the one in the config.
 */
export function migrate(at: Addresses, a: { payer: PublicKey; mint: PublicKey; ammConfig: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  const pool = at.poolPlaces(a.mint);
  const keys = [w(a.payer), w(p.coin), w(p.solVault), w(p.coinVault), w(p.mover), w(p.pool)];
  keys.push(...[SOL_MINT, a.mint, pool.lpMint].map((mint) => w(at.tokens(p.mover, mint))));
  keys.push(r(at.config), r(a.ammConfig), r(RAYDIUM_AUTHORITY), r(SOL_MINT), r(a.mint), w(pool.lpMint));
  keys.push(w(pool.solVault), w(pool.coinVault), w(RAYDIUM_FEES), w(pool.observations));
  return call(at.pad, [...keys, r(TOKEN_PROGRAM), r(ATA_PROGRAM), r(SYSTEM_PROGRAM), r(RAYDIUM)], pack(14));
}

/** 15. Everything in the mover's token account for SOL goes into the vault: Raydium pays the creator's fee of the pool there. */
export function collect(at: Addresses, a: { mint: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [w(p.coin), w(p.solVault), r(p.mover), w(at.tokens(p.mover, SOL_MINT)), r(SOL_MINT), r(TOKEN_PROGRAM)];
  return call(at.pad, keys, pack(15));
}

/** 16. What has waited for Raydium for `PATIENCE` slots goes into the coin's own pool. */
export function keep(at: Addresses, a: { mint: PublicKey }): TransactionInstruction {
  return call(at.pad, [w(at.of(a.mint).coin)], pack(16));
}
