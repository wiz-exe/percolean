/** One function for each instruction of the pad (SPEC 6). Op 2 is not here: only Core calls it. */
import type { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { type Addresses, SYSTEM_PROGRAM, TOKEN_PROGRAM } from "./addresses.ts";
import type { Config, Tier } from "./layout.ts";
import { call, pack, r, s, w, ws } from "./wire.ts";

type Kept = "dexBump" | "admin" | "pendingAdmin" | "dex" | "coreVault" | "quoteMint" | "treasury" | "newest" | "launches";
/** What the admin sets: 30 numbers. */
export type Terms = Omit<Config, Kept>;

function packTerms(t: Terms): Uint8Array {
  const tier = (row: Tier) => [row.im, row.mm, row.liq, row.step, row.maxLong, row.maxShort];
  return pack(
    ...[t.x0, t.y0, t.sale, t.lp, t.stock],
    ...[t.feeBps, t.feeVaultBps, t.feeCreatorBps, t.minFee, t.spreadBps, t.spreadCreatorBps, t.spreadProtocolBps],
    ...t.tiers.flatMap(tier),
  );
}

/** 0. Once, by the admin key that is fixed in the build. */
export function initConfig(at: Addresses, a: { admin: PublicKey; treasury: PublicKey; terms: Terms }): TransactionInstruction {
  const keys = [ws(a.admin), w(at.config), w(at.dex), r(at.quoteMint), w(at.coreVault), r(a.treasury), r(at.core)];
  return call(at.pad, [...keys, r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM)], pack(0, packTerms(a.terms)));
}

/** 1. Only later launches notice it. */
export function setConfig(at: Addresses, a: { admin: PublicKey; treasury: PublicKey; terms: Terms }): TransactionInstruction {
  return call(at.pad, [s(a.admin), w(at.config), r(a.treasury)], pack(1, packTerms(a.terms)));
}

/** 3. Makes the mint at `at.mint(creator, salt)`. */
export function newMint(at: Addresses, a: { creator: PublicKey; salt: Uint8Array }): TransactionInstruction {
  if (a.salt.length !== 32) throw new RangeError("a salt has 32 bytes");
  return call(at.pad, [ws(a.creator), w(at.mint(a.creator, a.salt)), r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM)], pack(3, a.salt));
}

/** 4. */
export function launch(at: Addresses, a: { creator: PublicKey; mint: PublicKey; tier: number }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [ws(a.creator), w(at.config), w(a.mint), w(p.coin), w(p.coinVault), w(p.usdcVault)];
  return call(at.pad, [...keys, r(at.quoteMint), r(TOKEN_PROGRAM), r(SYSTEM_PROGRAM)], pack(4, a.tier));
}

/** 5. Makes the market and the vault's portfolio, or the one of them that is missing. */
export function open(at: Addresses, a: { payer: PublicKey; mint: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [ws(a.payer), w(p.coin), r(at.config), w(at.dex), w(p.market), w(p.maker), r(p.hand)];
  return call(at.pad, [...keys, r(at.quoteMint), r(at.core), r(SYSTEM_PROGRAM)], pack(5));
}

/** `usdc` and `coins` are the user's token accounts. */
export type Spot = { user: PublicKey; mint: PublicKey; usdc: PublicKey; coins: PublicKey; amount: bigint; least: bigint };

function spot(at: Addresses, op: number, a: Spot): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [s(a.user), w(p.coin), w(a.usdc), w(a.coins), w(p.usdcVault), w(p.coinVault), r(at.quoteMint), r(a.mint)];
  return call(at.pad, [...keys, r(TOKEN_PROGRAM)], pack(op, a.amount, a.least));
}

/** 6. `amount` is the money for the curve. The fee comes on top. `least` coins must come out. */
export const buy = (at: Addresses, a: Spot) => spot(at, 6, a);

/** 7. `amount` coins. At least `least` must be paid out, after the fee and what the sale pays on top of it. */
export const sell = (at: Addresses, a: Spot) => spot(at, 7, a);

/** 8. With `back` no money goes to Core, and what the vault lacks comes back from there. */
export function tend(at: Addresses, a: { mint: PublicKey; back?: boolean }): TransactionInstruction {
  const p = at.of(a.mint);
  const keys = [w(p.coin), w(p.market), w(p.maker), r(p.hand), w(p.usdcVault), r(at.dex), r(at.quoteMint), w(at.coreVault)];
  return call(at.pad, [...keys, r(TOKEN_PROGRAM), r(at.core)], pack(8, a.back ? 1 : 0));
}

/** 9. */
export function openPortfolio(at: Addresses, a: { user: PublicKey }): TransactionInstruction {
  return call(at.pad, [ws(a.user), w(at.portfolio(a.user)), r(at.dex), r(at.core), r(SYSTEM_PROGRAM)], pack(9));
}

/** 10. `to` is any USDC account. */
export function claimCreator(at: Addresses, a: { creator: PublicKey; mint: PublicKey; to: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  return call(at.pad, [s(a.creator), w(p.coin), w(p.usdcVault), w(a.to), r(at.quoteMint), r(TOKEN_PROGRAM)], pack(10));
}

/** 11. `treasury` is the one in the config. */
export function claimProtocol(at: Addresses, a: { mint: PublicKey; treasury: PublicKey }): TransactionInstruction {
  const p = at.of(a.mint);
  return call(at.pad, [r(at.config), w(p.coin), w(p.usdcVault), w(a.treasury), r(at.quoteMint), r(TOKEN_PROGRAM)], pack(11));
}

/** 12. `account` is a coin account or the config, `who` its creator or admin. */
export function offer(at: Addresses, a: { who: PublicKey; account: PublicKey; successor: PublicKey }): TransactionInstruction {
  return call(at.pad, [s(a.who), w(a.account)], pack(12, a.successor.toBytes()));
}

/** 13. By the successor who was named. */
export function accept(at: Addresses, a: { who: PublicKey; account: PublicKey }): TransactionInstruction {
  return call(at.pad, [s(a.who), w(a.account)], pack(13));
}
