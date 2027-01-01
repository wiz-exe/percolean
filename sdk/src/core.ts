/**
 * The operations of Percolator Core that a client or a keeper sends (docs/CORE.md).
 *
 * `markets` are the accounts of `marketsOf`: every market in which one of the portfolios has a place, by ascending number.
 * The shape of the builders comes from percolator-cli's src/next/core.ts (Apache-2.0), rewritten for revision 180dce3e.
 */
import type { AccountMeta, PublicKey, TransactionInstruction } from "@solana/web3.js";
import { type Addresses, INSTRUCTIONS_SYSVAR, SOL_MINT, TOKEN_PROGRAM } from "./addresses.ts";
import type { Portfolio } from "./layout.ts";
import { call, pack, r, s, w, ws } from "./wire.ts";

/** The market of a place, or one that is only traded. */
export type MarketRef = { readonly marketId: bigint; readonly market: PublicKey };

/** Every market of these portfolios, each once, in the order that Core wants. `also`: a market that is traded and not held yet. */
export function marketsOf(portfolios: readonly Portfolio[], ...also: MarketRef[]): PublicKey[] {
  const byNumber = new Map([...portfolios.flatMap((p) => p.positions), ...also].map((p) => [p.marketId, p.market]));
  return [...byNumber].sort(([a], [b]) => (a < b ? -1 : 1)).map(([, market]) => market);
}

/** 2^64 - 1: a takeover of all that is needed. */
export const EVERYTHING = 2n ** 64n - 1n;

function pay(at: Addresses, place: PublicKey, signer: PublicKey, tokens: PublicKey): AccountMeta[] {
  return [r(at.dex), w(place), s(signer), w(tokens), r(SOL_MINT), w(at.coreVault), r(TOKEN_PROGRAM)];
}

/** 6. Anybody may pay into any portfolio. */
export function deposit(
  at: Addresses,
  a: { portfolio: PublicKey; signer: PublicKey; from: PublicKey; amount: bigint },
): TransactionInstruction {
  return call(at.core, pay(at, a.portfolio, a.signer, a.from), pack(6, a.amount));
}

/** 7. The portfolio must be refreshed. */
export function withdraw(
  at: Addresses,
  a: { portfolio: PublicKey; owner: PublicKey; to: PublicKey; amount: bigint; markets: readonly PublicKey[] },
): TransactionInstruction {
  return call(at.core, [...pay(at, a.portfolio, a.owner, a.to), ...a.markets.map(r)], pack(7, a.amount));
}

type Settle = { portfolio: PublicKey; markets: readonly PublicKey[] };

/** 10. Books every result and fills the locks. Refused with 107 if a position is broke. */
export function refresh(at: Addresses, a: Settle): TransactionInstruction {
  return call(at.core, [r(at.dex), w(a.portfolio), ...a.markets.map(w)], pack(10));
}

/** 12. A refresh that also closes every broke position. */
export function liquidate(at: Addresses, a: Settle): TransactionInstruction {
  return call(at.core, [r(at.dex), w(a.portfolio), ...a.markets.map(w)], pack(12));
}

type Leg = { market: PublicKey; portfolio: PublicKey };

/** 13. Closes a settled position without the other side, in wind-down or if it is worth no contract. */
export function clearDeadLeg(at: Addresses, a: Leg): TransactionInstruction {
  return call(at.core, [w(a.market), w(a.portfolio)], pack(13));
}

/** 14. For a market whose price is older than maxStaleness. For ever. */
export function startWindDown(at: Addresses, a: { market: PublicKey }): TransactionInstruction {
  return call(at.core, [w(a.market)], pack(14));
}

/** 15. Takes over a position with a short lock, up to `quantity`. Both portfolios must be refreshed. */
export function takeover(
  at: Addresses,
  a: { loser: PublicKey; taker: PublicKey; owner: PublicKey; market: PublicKey; quantity: bigint; markets: readonly PublicKey[] },
): TransactionInstruction {
  const lines = a.markets.map((market) => (market.equals(a.market) ? a.quantity : 0n));
  return call(at.core, [r(at.dex), w(a.loser), w(a.taker), s(a.owner), ...a.markets.map(w)], pack(15, ...lines));
}

/** 16. For a market in wind-down without positions, from the slot after the wind-down began. */
export function resolveMarket(at: Addresses, a: { market: PublicKey }): TransactionInstruction {
  return call(at.core, [w(a.market)], pack(16));
}

/**
 * 17. Pays the gain that waits in `place` of a portfolio in a resolved market. After the last one all that is left can be taken: only
 * `tend` has the key for the bankruptcy buffer and the rewards.
 */
export function claimResolved(at: Addresses, a: Leg & { place: number }): TransactionInstruction {
  return call(at.core, [w(a.market), w(a.portfolio)], pack(17, a.place));
}

/** 19. The owner closes an empty portfolio and gets its rent. */
export function closePortfolio(at: Addresses, a: { portfolio: PublicKey; owner: PublicKey }): TransactionInstruction {
  return call(at.core, [w(a.portfolio), ws(a.owner)], pack(19));
}

/** 21. Amount 0 takes everything. The key of our markets is the coin account, so there only `tend` can do it. */
export function claimReward(
  at: Addresses,
  a: { market: PublicKey; recipient: PublicKey; to: PublicKey; amount: bigint },
): TransactionInstruction {
  return call(at.core, pay(at, a.market, a.recipient, a.to), pack(21, a.amount));
}

/** What a taker signs. `limit` is the worst price, never 0. With `reduce` Core refuses more than the position. */
export type Order = { readonly buys: boolean; readonly quantity: bigint; readonly limit: bigint; readonly reduce: boolean };

/** 23. A trade with the vault of a coin. The vault's portfolio must be refreshed, the taker's in all other markets. */
export function trade(
  at: Addresses,
  a: { user: PublicKey; mint: PublicKey; order: Order; markets: readonly PublicKey[] },
): TransactionInstruction {
  const p = at.of(a.mint);
  const { reduce, buys, quantity, limit } = a.order;
  const line = pack(reduce ? 1 : 0, buys ? 1 : 0, quantity, limit);
  const lines = a.markets.map((market) => (market.equals(p.market) ? line : new Uint8Array(line.length)));
  const keys = [r(at.dex), w(at.portfolio(a.user)), s(a.user), w(p.maker), r(at.pad), w(p.coin), r(INSTRUCTIONS_SYSVAR)];
  return call(at.core, [...keys, ...a.markets.map(w)], pack(23, ...lines));
}

/** 26. A resolved market without money. The rent goes to the coin account. */
export function closeMarket(at: Addresses, a: { market: PublicKey; rentTo: PublicKey }): TransactionInstruction {
  return call(at.core, [w(a.market), w(a.rentTo)], pack(26));
}

/** 27. A portfolio that op 12 emptied. Whoever closes it gets the rent. */
export function closeEmptied(at: Addresses, a: { portfolio: PublicKey; to: PublicKey }): TransactionInstruction {
  return call(at.core, [w(a.portfolio), w(a.to)], pack(27));
}
