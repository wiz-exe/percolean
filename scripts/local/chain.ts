/** What the scripts for the local chain share: where it is, its test keys, how they send, and how they get money. */
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import {
  type AddressLookupTableAccount,
  Connection,
  Keypair,
  type PublicKey,
  SYSTEM_PROGRAM,
  type Sent,
  type TransactionInstruction,
  call,
  pack,
  send,
  w,
  ws,
} from "../../sdk/src/index.ts";

// Node on Windows crashes if it ends at once while connections are open. After this it ends by itself.
process.on("uncaughtException", (problem) => {
  console.error(problem);
  process.exitCode = 1;
});

export const NETWORK_FILE = new URL("../../networks/local.json", import.meta.url);
/** `table` is empty until `setup.ts` has made one. */
type Network = { rpc: string; pad: string; core: string; admin: string; table: string; note: string };
export const network = JSON.parse(readFileSync(NETWORK_FILE, "utf8")) as Network;

/** If the computer has much to do, some new connections from Windows into WSL hang. All that is asked here can be asked twice. */
async function askAgain(url: string, init: RequestInit): Promise<Response> {
  for (let tries = 1; ; tries++) {
    try {
      return await fetch(url, { ...init, signal: AbortSignal.timeout(6_000) });
    } catch (problem) {
      if (tries === 4) throw problem;
    }
  }
}

export const rpc = new Connection(network.rpc, {
  commitment: "confirmed",
  fetch: (url, init) => askAgain(url as string, init as RequestInit),
});

/** A test key. Everybody can compute it from its name, so it must never hold anything of value. */
export const keyOf = (name: string): Keypair =>
  Keypair.fromSeed(createHash("sha256").update(`percolean local ${name}`).digest());

/** Owns all SOL of a new chain. */
export const admin = keyOf("admin");

/** Sends as the first key. The others sign as well. */
export async function sendAs(
  keys: readonly [Keypair, ...Keypair[]],
  instructions: readonly TransactionInstruction[],
  tables: readonly AddressLookupTableAccount[] = [],
): Promise<Sent> {
  const result = await send(rpc, instructions, {
    payer: keys[0].publicKey,
    priorityFee: 1n,
    tables,
    pause: 200,
    sign: async (transaction) => {
      transaction.sign([...keys]);
      return transaction;
    },
  });
  if ("sent" in result) return result.sent;
  const { sentence, code, logs } = result.failure;
  throw new Error([`${sentence} (${code})`, ...logs].join("\n"));
}

const pay = (from: PublicKey, to: PublicKey, lamports: bigint) => call(SYSTEM_PROGRAM, [ws(from), w(to)], pack(2, 0, 0, 0, lamports));

/** Fills wallets up to this much SOL. */
export async function fund(sol: bigint, ...wallets: readonly Keypair[]): Promise<void> {
  const keys = wallets.map((one) => one.publicKey);
  const has = await rpc.getMultipleAccountsInfo(keys);
  const missing = has.map((account) => sol * 10n ** 9n - BigInt(account?.lamports ?? 0));
  const payments = keys.flatMap((key, n) => (missing[n]! > 0n ? [pay(admin.publicKey, key, missing[n]!)] : []));
  if (payments.length > 0) await sendAs([admin], payments);
}
