/** What every network needs before its first coin: the first configuration (SPEC 3), Core's reserve and a lookup table. */
import {
  type Addresses,
  type Config,
  PublicKey,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
  type TransactionInstruction,
  call,
  pack,
  type pad,
  r,
  s,
  sharedAddresses,
  w,
  ws,
} from "../sdk/src/index.ts";

const COIN = 1_000_000n;
const tier = (im: bigint, mm: bigint, liq: bigint, step: bigint, maxLong: bigint, maxShort: bigint) => {
  return { im, mm, liq, step, maxLong, maxShort };
};

/** SPEC 3. */
export const TERMS: pad.Terms = {
  x0: 28_245_288_028n,
  y0: 1_019_400_000n * COIN,
  sale: 753_400_000n * COIN,
  lp: 49_150_000n * COIN,
  out: 147_450_000n * COIN,
  stock: 50_000_000n * COIN,
  feeBps: 100n,
  feeVaultBps: 0n,
  feeCreatorBps: 5_000n,
  minFee: 10_000n,
  spreadBps: 50n,
  spreadCreatorBps: 0n,
  spreadProtocolBps: 0n,
  tiers: [
    tier(5_000n, 2_500n, 400n, 200n, 300n, 300n),
    tier(3_334n, 1_800n, 400n, 150n, 300n, 300n),
    tier(2_000n, 1_200n, 400n, 100n, 300n, 300n),
  ],
};

/** Raydium's record with the fees of our pools, index 13: 0.03% for the pool and 0.97% for its creator. It is the same on every network. */
export const AMM_CONFIG = new PublicKey("9UQpPzgjju8DhHGcdnGDuXck4VGnHzGhRxT2NmEr6aS8");

/** Lamports in Core's vault that belong to nobody. They cover what a higher rent would take from it (programs/core/PercoleanCore.lean). */
export const RESERVE = 10_000_000n;

/** Pays the reserve, and has Core's vault counted again. */
export const fillReserve = (at: Addresses, payer: PublicKey): TransactionInstruction[] => [
  call(SYSTEM_PROGRAM, [ws(payer), w(at.coreVault)], pack(2, 0, 0, 0, RESERVE)),
  call(TOKEN_PROGRAM, [w(at.coreVault)], pack(17)),
];

/** The program that owns every lookup table. */
export const TABLES = new PublicKey("AddressLookupTab1e1111111111111111111111111");

/** A lookup table with the addresses that every coin shares. With `forever` nobody can change or close it again. The address of a table
 * has the slot in it in which it was made. */
export function makeTable(
  at: Addresses,
  config: Config,
  a: { owner: PublicKey; slot: bigint; forever: boolean },
): { table: PublicKey; instructions: TransactionInstruction[] } {
  const { owner, slot, forever } = a;
  const [table, bump] = PublicKey.findProgramAddressSync([owner.toBytes(), pack(slot)], TABLES);
  const keys = [w(table), s(owner), ws(owner), r(SYSTEM_PROGRAM)];
  const addresses = sharedAddresses(at, config).map((key) => key.toBytes());
  const instructions = [
    call(TABLES, keys, pack(0, 0, 0, 0, slot, bump)),
    call(TABLES, keys, pack(2, 0, 0, 0, BigInt(addresses.length), ...addresses)),
  ];
  if (forever) instructions.push(call(TABLES, [w(table), s(owner)], pack(1, 0, 0, 0)));
  return { table, instructions };
}
