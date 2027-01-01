/** What the scripts for mainnet share: where the keys are, the network, and how they send. */
import { readFileSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { Connection, Keypair, PublicKey, SYSTEM_PROGRAM, type TransactionInstruction, caughtUp, send } from "../../sdk/src/index.ts";

// Node on Windows crashes if it ends at once while connections are open. After this it ends by itself.
process.on("uncaughtException", (problem) => {
  console.error(hide(problem instanceof Error ? problem.message : String(problem)));
  process.exitCode = 1;
});

const { MAINNET_RPC, PERCOLEAN_KEYS } = process.env;
/** The address of a node often has a key in it. */
export const hide = (text: string) => (MAINNET_RPC ? text.replaceAll(MAINNET_RPC, "MAINNET_RPC") : text);

/** Not in the repository, so that no key can be committed. */
export const KEYS = PERCOLEAN_KEYS ?? join(homedir(), "percolean-keys");
export const KEY_NAMES = ["pad", "core", "deployer", "keeper"] as const;
export type KeyName = (typeof KEY_NAMES)[number];
export const keyFile = (name: KeyName) => join(KEYS, `${name}.json`);

export function readKey(name: KeyName): Keypair {
  try {
    return Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(keyFile(name), "utf8"))));
  } catch {
    // the message of JSON.parse shows a part of the file
    const why = `${keyFile(name)} cannot be read, or is no key file. If the keys are in another folder, PERCOLEAN_KEYS has to name it.`;
    throw new Error(`${why} If there are none yet, this makes them: node scripts/mainnet/keys.ts <wallet>`);
  }
}

const NETWORK_FILE = new URL("../../networks/mainnet.json", import.meta.url);
/** `treasury` gets the fees of the protocol. `sha256` belongs to the programs in `build`. `table` is there after the last step. */
export type Network = {
  name: string;
  rpc: string;
  pad: string;
  core: string;
  admin: string;
  treasury: string;
  table: string;
  sha256: { pad: string; core: string };
};
export function readNetwork(): Network {
  try {
    return JSON.parse(readFileSync(NETWORK_FILE, "utf8"));
  } catch (problem) {
    throw new Error(`networks/mainnet.json cannot be read: ${(problem as Error).message}`);
  }
}
export const writeNetwork = (network: Network) => writeFileSync(NETWORK_FILE, `${JSON.stringify(network, null, 2)}\n`);

export const sleep = (ms: number) => new Promise((done) => setTimeout(done, ms));

/** For a minute. All that is asked here can be asked twice, and the same transaction is executed only once. */
async function askAgain(url: string, init: RequestInit): Promise<Response> {
  const end = Date.now() + 60_000;
  for (;;) {
    const answer = await fetch(url, { ...init, signal: AbortSignal.timeout(20_000) }).catch(() => null);
    // small plans allow one transaction in a second
    const isOften = answer?.status === 429;
    if (answer && answer.status < 500 && !isOften) return answer;
    if (Date.now() > end) {
      const why = isOften ? "The plan of the node is used up." : "The node does not answer.";
      throw new Error(`${why} Run this again later.`);
    }
    // a busy node says for how many seconds it wants no more questions, and it also counts those that it refuses
    const rest = Math.min(Number(answer?.headers.get("retry-after")) || 0, 15);
    await sleep(1_000 * rest + 500 + 1_000 * Math.random());
  }
}

export const connect = () =>
  new Connection(MAINNET_RPC ?? readNetwork().rpc, {
    commitment: "confirmed",
    fetch: (url, init) => askAgain(url as string, init as RequestInit),
  });

/** Behind the address of a node stand many, and some of them are late. What was seen in this slot is there for everything that follows. */
let since = 0;

/** All of them from the same slot. */
export async function readAccounts(rpc: Connection, ...keys: PublicKey[]) {
  const ask = () => rpc.getMultipleAccountsInfoAndContext(keys, { commitment: "confirmed", minContextSlot: since });
  const { context, value } = await caughtUp(ask);
  since = context.slot;
  return value;
}

export const sol = (lamports: number | bigint) => `${(Number(lamports) / 1e9).toFixed(4)} SOL`;

export function addressOf(text: string): PublicKey {
  try {
    return new PublicKey(text);
  } catch {
    throw new Error(`${text} is no address. Copy it from the wallet.`);
  }
}

/** Throws if this is no wallet. `why` is the rest of the sentence. */
export async function checkWallet(rpc: Connection, address: PublicKey, why: string): Promise<void> {
  const [account] = await readAccounts(rpc, address);
  if (!account) {
    throw new Error(`${address} has never been used on this chain. Look whether it is right. If it is, send something to it first.`);
  }
  if (!account.owner.equals(SYSTEM_PROGRAM) || account.data.length > 0) throw new Error(`${address} ${why}`);
}

/** Micro lamports for one compute unit. */
export const PRIORITY = 100_000n;

/** Sends as the first key. The others sign as well. */
export async function sendAs(
  rpc: Connection,
  keys: readonly [Keypair, ...Keypair[]],
  instructions: readonly TransactionInstruction[],
): Promise<void> {
  const result = await send(rpc, instructions, {
    payer: keys[0].publicKey,
    priorityFee: PRIORITY,
    since,
    sign: async (transaction) => {
      transaction.sign([...keys]);
      return transaction;
    },
  });
  if ("failure" in result) {
    const { sentence, code, logs } = result.failure;
    throw new Error([`${sentence} (${code})`, ...logs].join("\n"));
  }
  since = result.sent.slot;
}
