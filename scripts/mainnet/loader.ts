/**
 * Puts a program on the chain with the upgradeable loader. It can be stopped at any time: the next run reads back what is there and sends only
 * what is missing.
 */
import { createHash } from "node:crypto";
import {
  type Connection,
  Keypair,
  MOST_BYTES,
  PublicKey,
  SYSTEM_PROGRAM,
  type TransactionInstruction,
  buildTransaction,
  bytesOf,
  call,
  pack,
  r,
  s,
  w,
  ws,
} from "../../sdk/src/index.ts";
import { PRIORITY, sendAs, sleep } from "./common.ts";

const LOADER = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const RENT = new PublicKey("SysvarRent111111111111111111111111111111111");
const CLOCK = new PublicKey("SysvarC1ock11111111111111111111111111111111");

/** The bytes in front of a program: in a buffer, and in the account that holds it later. */
const BUFFER_HEAD = 37;
const DATA_HEAD = 45;
const PROGRAM_SIZE = 36;
/** The loader makes an account longer by this much at least. */
const LEAST_MORE = 10_240;

/** Every so many ms a piece is sent, and after so many pieces there is a new blockhash. The public nodes allow this much. */
const PAUSE = 250;
const PIECES_FOR_A_HASH = 40;
/** What writing a piece may take. */
const UNITS = 6_000;

const u32 = (n: number) => Uint8Array.of(n & 255, (n >>> 8) & 255, (n >>> 16) & 255, n >>> 24);
const dataOf = (program: PublicKey) => PublicKey.findProgramAddressSync([program.toBytes()], LOADER)[0];

const create = (payer: PublicKey, account: PublicKey, rent: number, size: number) =>
  call(SYSTEM_PROGRAM, [ws(payer), ws(account)], pack(u32(0), BigInt(rent), BigInt(size), LOADER.toBytes()));

const write = (buffer: PublicKey, authority: PublicKey, offset: number, bytes: Uint8Array) =>
  call(LOADER, [w(buffer), s(authority)], pack(u32(1), u32(offset), BigInt(bytes.length), bytes));

/** The program on the chain, without what stands in front of it. null: there is none. */
export type Deployed = { readonly bytes: Uint8Array; readonly authority: PublicKey | null };

export async function readProgram(rpc: Connection, program: PublicKey): Promise<Deployed | null> {
  const data = (await rpc.getAccountInfo(dataOf(program)))?.data;
  if (!data) return null;
  return { bytes: data.subarray(DATA_HEAD), authority: data[12] ? new PublicKey(data.subarray(13, DATA_HEAD)) : null };
}

/** The account of a program can be longer than the program. */
export const holds = (there: Uint8Array, bytes: Uint8Array) =>
  Buffer.compare(there.subarray(0, bytes.length), bytes) === 0 && there.subarray(bytes.length).every((byte) => byte === 0);

/** The buffer of these bytes is always the same account, so a run finds the one of the run before. */
const bufferOf = (authority: Keypair, bytes: Uint8Array) =>
  Keypair.fromSeed(createHash("sha256").update(authority.secretKey).update(createHash("sha256").update(bytes).digest()).digest());

/**
 * What a run needs for this program. The rent of the buffer comes back at the end: it pays for the account of a new program, and after an
 * upgrade it is left over.
 */
export async function costOf(rpc: Connection, authority: Keypair, program: PublicKey, bytes: Uint8Array): Promise<number> {
  const there = await readProgram(rpc, program);
  if (there && holds(there.bytes, bytes)) return 0;
  const rent = (size: number) => rpc.getMinimumBalanceForRentExemption(size);
  const buffer = (await rent(BUFFER_HEAD + bytes.length)) - (await rpc.getBalance(bufferOf(authority, bytes).publicKey));
  const fees = 3_000_000;
  if (!there) return fees + buffer + (await rent(PROGRAM_SIZE)) + (await rent(DATA_HEAD - BUFFER_HEAD)) - (await rent(0));
  const more = moreFor(there, bytes);
  return fees + buffer + (await rent(more)) - (await rent(0));
}

/** By how much the account of a program has to grow. */
const moreFor = (there: Deployed, bytes: Uint8Array) => (bytes.length > there.bytes.length ? Math.max(bytes.length - there.bytes.length, LEAST_MORE) : 0);

async function fill(rpc: Connection, authority: Keypair, buffer: PublicKey, bytes: Uint8Array, log: (line: string) => void): Promise<void> {
  const me = authority.publicKey;
  // the length of a piece takes one byte more than that of an empty one
  const most = MOST_BYTES - bytesOf([write(buffer, me, 0, new Uint8Array())], me) - 1;
  const pieces = Array.from({ length: Math.ceil(bytes.length / most) }, (_, i) => ({ at: i * most, bytes: bytes.subarray(i * most, (i + 1) * most) }));
  for (;;) {
    const there = (await rpc.getAccountInfo(buffer))?.data.subarray(BUFFER_HEAD) ?? new Uint8Array();
    const missing = pieces.filter((one) => Buffer.compare(there.subarray(one.at, one.at + one.bytes.length), one.bytes) !== 0);
    if (missing.length === 0) return;
    log(`${pieces.length - missing.length} of ${pieces.length} pieces are written`);
    let blockhash = "";
    const sent: Promise<unknown>[] = [];
    for (const [i, one] of missing.entries()) {
      if (i % PIECES_FOR_A_HASH === 0) ({ blockhash } = await rpc.getLatestBlockhash("confirmed"));
      const transaction = buildTransaction([write(buffer, me, one.at, one.bytes)], { payer: me, blockhash, units: UNITS, priorityFee: PRIORITY });
      transaction.sign([authority]);
      // what gets lost is sent again in the next round
      sent.push(rpc.sendRawTransaction(transaction.serialize(), { skipPreflight: true, maxRetries: 5 }).catch(() => {}));
      await sleep(PAUSE);
    }
    await Promise.all(sent);
    await sleep(4_000);
  }
}

/** Afterwards the program on the chain has these bytes, and `authority` can change it. */
export async function deploy(rpc: Connection, authority: Keypair, program: Keypair, bytes: Uint8Array, log: (line: string) => void): Promise<void> {
  const [me, id, data] = [authority.publicKey, program.publicKey, dataOf(program.publicKey)];
  const there = await readProgram(rpc, id);
  if (there && holds(there.bytes, bytes)) return log("is there already");
  if (there && !there.authority?.equals(me)) throw new Error(`${id} is there with other bytes, and ${me} cannot change it.`);

  const buffer = bufferOf(authority, bytes);
  if (!(await rpc.getAccountInfo(buffer.publicKey))) {
    const size = BUFFER_HEAD + bytes.length;
    const init = call(LOADER, [w(buffer.publicKey), r(me)], u32(0));
    await sendAs(rpc, [authority, buffer], [create(me, buffer.publicKey, await rpc.getMinimumBalanceForRentExemption(size), size), init]);
  }
  await fill(rpc, authority, buffer.publicKey, bytes, log);

  const last: TransactionInstruction[] = [];
  if (!there) {
    last.push(create(me, id, await rpc.getMinimumBalanceForRentExemption(PROGRAM_SIZE), PROGRAM_SIZE));
    const keys = [ws(me), w(data), w(id), w(buffer.publicKey), r(RENT), r(CLOCK), r(SYSTEM_PROGRAM), s(me)];
    last.push(call(LOADER, keys, pack(u32(2), BigInt(bytes.length))));
    await sendAs(rpc, [authority, program], last);
  } else {
    const more = moreFor(there, bytes);
    if (more > 0) {
      const keys = [w(data), w(id), s(me), r(SYSTEM_PROGRAM), ws(me)];
      await sendAs(rpc, [authority], [call(LOADER, keys, pack(u32(9), u32(more)))]);
      await sleep(2_000);
    }
    const keys = [w(data), w(id), w(buffer.publicKey), w(me), r(RENT), r(CLOCK), s(me)];
    await sendAs(rpc, [authority], [call(LOADER, keys, u32(3))]);
  }
  const now = await readProgram(rpc, id);
  if (!now || !holds(now.bytes, bytes)) throw new Error(`${id} has other bytes than the build. Run this again.`);
  log("is on the chain, its bytes are those of the build");
}

/** From now on only `next` can change the program, and without `next` nobody can. */
export const setAuthority = (program: PublicKey, now: PublicKey, next: PublicKey | null) =>
  call(LOADER, [w(dataOf(program)), s(now), ...(next ? [r(next)] : [])], u32(4));
