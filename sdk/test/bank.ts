/** Starts bank.py, a node over LiteSVM with both programs, for one test file. */
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import {
  type AccountRpc,
  type actions,
  AddressLookupTableAccount,
  Connection,
  Keypair,
  LAMPORTS,
  METADATA_PROGRAM,
  PublicKey,
  type Refused,
  type Sent,
  openLaunchpad,
  type send,
  sendAction,
} from "../src/index.ts";

export type Bank = Awaited<ReturnType<typeof startBank>>;

export async function startBank() {
  const python = process.platform === "win32" ? "Scripts/python.exe" : "bin/python";
  const files = [`../../.venv/${python}`, "./bank.py"].map((path) => fileURLToPath(new URL(path, import.meta.url)));
  const child = spawn(files[0]!, [files[1]!], { stdio: ["pipe", "pipe", "inherit"] });
  const ended = once(child, "close").then(() => assert.fail("bank.py has ended without an answer"));
  const [line] = (await Promise.race([once(createInterface(child.stdout), "line"), ended])) as [string];
  const { port, pad, core, raydium } = JSON.parse(line) as { port: number; pad: string; core: string; raydium: boolean };
  const url = `http://127.0.0.1:${port}`;

  const ask = async <T>(method: string, ...params: unknown[]): Promise<T> => {
    const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method, params });
    const answer = await fetch(url, { method: "POST", headers: { "content-type": "application/json" }, body });
    const { result, error } = (await answer.json()) as { result: T; error?: { message: string } };
    if (error) throw new Error(error.message);
    return result;
  };
  const connection = new Connection(url, "confirmed");
  return {
    url,
    connection,
    ...(await openLaunchpad(connection satisfies AccountRpc, new PublicKey(pad), new PublicKey(core))),
    /** Whether the bank has Raydium's program. */
    hasRaydium: raydium,
    /** A wallet with so many SOL. */
    user: async (sol: number) => Keypair.fromSecretKey(Uint8Array.from(await ask<number[]>("bankUser", sol * Number(LAMPORTS)))),
    next: (slots = 1) => ask<number>("bankNext", slots),
    /** Time passes by itself, a slot in so many milliseconds. */
    clock: (ms: number) => ask<null>("bankClock", ms),
    count: () => ask<number>("bankCount"),
    /** Other bytes in an account, from the byte `at` on. */
    write: (key: PublicKey, at: number, bytes: readonly number[]) => ask<null>("bankWrite", key.toBase58(), at, bytes),
    table: async (addresses: readonly PublicKey[]) => {
      const key = new PublicKey(await ask<string>("bankTable", addresses.map((a) => a.toBase58())));
      const { value } = await connection.getAddressLookupTable(key);
      return value as AddressLookupTableAccount;
    },
    stop: () => child.stdin.end(),
  };
}

/**
 * Sends an action two slots later, in the slot for which `read.ts` lets the math compute. There is no Metaplex in this bank, so the
 * instruction for it is left out.
 */
export async function act(
  bank: Bank,
  key: Keypair,
  action: actions.Action | Refused,
  tables: AddressLookupTableAccount[] = [],
): Promise<Sent> {
  if ("error" in action) throw new Error(`refused before it was sent: ${action.error}`);
  await bank.next(2);
  const instructions = action.instructions.filter((one) => !one.programId.equals(METADATA_PROGRAM));
  const result = await sendAction(bank.connection, { ...action, instructions }, { payer: key.publicKey, tables, sign: signer(key) });
  if ("sent" in result) return result.sent;
  const { sentence, code, logs } = result.failure;
  throw new Error(`${sentence} (${code})\n${logs.join("\n")}`);
}

export const signer = (...keys: Keypair[]) => {
  type Signed = Parameters<Parameters<typeof send>[2]["sign"]>[0];
  return async (transaction: Signed) => {
    transaction.sign(keys);
    return transaction;
  };
};
