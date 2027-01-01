/** The instructions of other programs that a client needs: token accounts, SOL as a token, and the name of a new coin. */
import type { PublicKey, TransactionInstruction } from "@solana/web3.js";
import { type Addresses, ATA_PROGRAM, METADATA_PROGRAM, SOL_MINT, SYSTEM_PROGRAM, TOKEN_PROGRAM } from "./addresses.ts";
import { call, pack, r, s, w, ws } from "./wire.ts";

/** The associated token account of `owner`, paid by himself or by `payer`. It does nothing if the account exists. */
export function createTokens(at: Addresses, a: { owner: PublicKey; mint: PublicKey; payer?: PublicKey }): TransactionInstruction {
  const keys = [ws(a.payer ?? a.owner), w(at.tokens(a.owner, a.mint)), r(a.owner), r(a.mint), r(SYSTEM_PROGRAM), r(TOKEN_PROGRAM)];
  return call(ATA_PROGRAM, keys, pack(1));
}

/** The lamports of the token account go to its owner. It has to be empty, unless it is the one for SOL. */
export function closeTokens(at: Addresses, { owner, mint }: { owner: PublicKey; mint: PublicKey }): TransactionInstruction {
  return call(TOKEN_PROGRAM, [w(at.tokens(owner, mint)), w(owner), s(owner)], pack(9));
}

/**
 * Core and Raydium take and pay SOL only as a token. So within a transaction it goes through the user's token account for it: `wrap` stands
 * in front of their instruction, `unwrap` behind it. `wrapped`: what he has in that account, as `Trader` has it. null: there is none.
 */
export type Wrapped = { readonly user: PublicKey; readonly wrapped: bigint | null; readonly amount: bigint };

/** `amount` out of the wallet into the token account, which is made if there is none. 0: only the account. */
export function wrap(at: Addresses, { user, wrapped, amount }: Wrapped): TransactionInstruction[] {
  const tokens = at.tokens(user, SOL_MINT);
  const made = wrapped === null ? [createTokens(at, { owner: user, mint: SOL_MINT })] : [];
  if (amount === 0n) return made;
  // System's Transfer, and Token's SyncNative, which counts what has come in
  return [...made, call(SYSTEM_PROGRAM, [ws(user), w(tokens)], pack(2, 0, 0, 0, amount)), call(TOKEN_PROGRAM, [w(tokens)], pack(17))];
}

/**
 * Closes an account that is there only since `wrap`, and everything in it goes into the wallet. Out of an older one goes `amount`. null:
 * everything, and then what was there before goes back in. That is for an amount that nobody knows yet.
 */
export function unwrap(at: Addresses, a: Omit<Wrapped, "amount"> & { readonly amount: bigint | null }): TransactionInstruction[] {
  const { user, wrapped, amount } = a;
  if (wrapped === null) return [closeTokens(at, { owner: user, mint: SOL_MINT })];
  // Token's UnwrapLamports
  const keys = [w(at.tokens(user, SOL_MINT)), w(user), s(user)];
  if (amount === null) return [call(TOKEN_PROGRAM, keys, pack(45, 0)), ...wrap(at, { user, wrapped, amount: wrapped })];
  return amount === 0n ? [] : [call(TOKEN_PROGRAM, keys, pack(45, 1, amount))];
}

/** What Metaplex takes, in bytes of UTF-8. */
export const MOST_LETTERS = { name: 32, symbol: 10, uri: 200 } as const;

export type Names = { readonly name: string; readonly symbol: string; readonly uri: string };

/** Metaplex CreateMetadataAccountV3, signed by the creator while he is still the mint authority. Nobody can change it later. */
export function createMetadata(at: Addresses, a: { creator: PublicKey; mint: PublicKey } & Names): TransactionInstruction {
  const text = (field: keyof Names) => {
    const bytes = new TextEncoder().encode(a[field]);
    const most = MOST_LETTERS[field];
    if (bytes.length === 0 || bytes.length > most) throw new RangeError(`${field}: 1 to ${most} bytes`);
    return pack(...[0, 8, 16, 24].map((shift) => (bytes.length >> shift) & 255), bytes);
  };
  const [royalty, creators, collection, uses, isMutable, details] = [[0, 0], 0, 0, 0, 0, 0] as const;
  const data = pack(33, text("name"), text("symbol"), text("uri"), ...royalty, creators, collection, uses, isMutable, details);
  const keys = [w(at.metadata(a.mint)), r(a.mint), s(a.creator), ws(a.creator), s(a.creator), r(SYSTEM_PROGRAM)];
  return call(METADATA_PROGRAM, keys, data);
}
