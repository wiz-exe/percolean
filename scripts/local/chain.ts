/** What the scripts for the local chain share: where it is, its test keys, how they send, and how they get money. */
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import {
  type AddressLookupTableAccount,
  type Addresses,
  Connection,
  Keypair,
  type PublicKey,
  SYSTEM_PROGRAM,
  type Sent,
  TOKEN_PROGRAM,
  type TransactionInstruction,
  call,
  createTokens,
  pack,
  readTrader,
  s,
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
/** `usdc` and `table` are there after `setup.ts`. */
type Network = { rpc: string; pad: string; core: string; admin: string; usdc?: string; table?: string; note: string };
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
/** Makes the dollars, and could freeze them, as Circle can. */
export const issuer = keyOf("usdc");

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

const payLamports = (from: PublicKey, to: PublicKey, lamports: bigint) =>
  call(SYSTEM_PROGRAM, [ws(from), w(to)], pack(2, 0, 0, 0, lamports));

const mintTo = (mint: PublicKey, to: PublicKey, amount: bigint) =>
  call(TOKEN_PROGRAM, [w(mint), w(to), s(issuer.publicKey)], pack(7, amount));

/** Fills a wallet up to this much SOL and USDC. */
export async function fund(at: Addresses, wallet: Keypair, sol: bigint, dollars: bigint): Promise<void> {
  const user = wallet.publicKey;
  const { lamports, usdc } = await readTrader(rpc, at, user);
  const missing = (wanted: bigint, has: bigint) => (wanted > has ? wanted - has : 0n);
  const [lamportsMissing, usdcMissing] = [missing(sol * 10n ** 9n, lamports), missing(dollars * 10n ** 6n, usdc ?? 0n)];
  if (lamportsMissing === 0n && usdcMissing === 0n) return;
  await sendAs(
    [admin, issuer, wallet],
    [
      payLamports(admin.publicKey, user, lamportsMissing),
      createTokens(at, { owner: user, mint: at.quoteMint }),
      mintTo(at.quoteMint, at.tokens(user, at.quoteMint), usdcMissing),
    ],
  );
}
