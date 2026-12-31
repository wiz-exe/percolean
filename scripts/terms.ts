/** What every network needs before its first coin: the first configuration (SPEC 3) and a lookup table. */
import { type Addresses, PublicKey, SYSTEM_PROGRAM, type TransactionInstruction, call, pack, type pad, r, s, sharedAddresses, w, ws } from "../sdk/src/index.ts";

const COIN = 1_000_000n;
const tier = (im: bigint, mm: bigint, liq: bigint, step: bigint, maxLong: bigint, maxShort: bigint) => {
  return { im, mm, liq, step, maxLong, maxShort };
};

/** SPEC 3. */
export const TERMS: pad.Terms = {
  x0: 3_036_368_463n,
  y0: 1_019_400_000n * COIN,
  sale: 753_400_000n * COIN,
  lp: 196_600_000n * COIN,
  stock: 50_000_000n * COIN,
  feeBps: 100n,
  feeVaultBps: 4_000n,
  feeCreatorBps: 3_000n,
  minFee: 10_000n,
  spreadBps: 50n,
  spreadCreatorBps: 2_000n,
  spreadProtocolBps: 2_000n,
  tiers: [
    tier(5_000n, 2_500n, 200n, 400n, 300n, 300n),
    tier(3_334n, 1_800n, 150n, 300n, 300n, 300n),
    tier(2_000n, 1_200n, 100n, 200n, 300n, 300n),
  ],
};

const TABLES = new PublicKey("AddressLookupTab1e1111111111111111111111111");

/** A lookup table with the addresses that every coin shares. With `forever` nobody can change or close it again. The address of a table
 * has the slot in it in which it was made. */
export function makeTable(at: Addresses, owner: PublicKey, slot: bigint, forever: boolean): { table: PublicKey; instructions: TransactionInstruction[] } {
  const [table, bump] = PublicKey.findProgramAddressSync([owner.toBytes(), pack(slot)], TABLES);
  const keys = [w(table), s(owner), ws(owner), r(SYSTEM_PROGRAM)];
  const addresses = sharedAddresses(at).map((key) => key.toBytes());
  const instructions = [
    call(TABLES, keys, pack(0, 0, 0, 0, slot, bump)),
    call(TABLES, keys, pack(2, 0, 0, 0, BigInt(addresses.length), ...addresses)),
  ];
  if (forever) instructions.push(call(TABLES, [w(table), s(owner)], pack(1, 0, 0, 0)));
  return { table, instructions };
}
