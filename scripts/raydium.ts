/**
 * Reads what the tests and the local chain need of Raydium from mainnet into build/raydium: its program for pools, the record with the
 * fees of our pools, and the account that gets its price for a pool. A file that is there already stays. Nothing of it belongs into the
 * repository.
 *
 *   node scripts/raydium.ts
 */
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { Connection, PublicKey, RAYDIUM, RAYDIUM_FEES } from "../sdk/src/index.ts";
import { AMM_CONFIG } from "./terms.ts";

const FOLDER = new URL("../build/raydium/", import.meta.url);
const { rpc } = JSON.parse(readFileSync(new URL("../networks/mainnet.json", import.meta.url), "utf8")) as { rpc: string };
const connection = new Connection(rpc, "confirmed");

async function read(address: PublicKey) {
  const account = await connection.getAccountInfo(address);
  if (!account) throw new Error(`there is no account ${address} at ${rpc}`);
  return account;
}

/** The program account names the account with its bytes, and there 45 bytes of the loader stand in front of them. */
async function program(): Promise<Uint8Array> {
  const { data } = await read(RAYDIUM);
  return (await read(new PublicKey(data.subarray(4, 36)))).data.subarray(45);
}

/** As `solana account --output json` writes it, so that solana-test-validator takes it with --account. */
async function account(address: PublicKey): Promise<string> {
  const { lamports, data, owner, executable } = await read(address);
  const shown = { lamports, data: [data.toString("base64"), "base64"], owner, executable, rentEpoch: 0, space: data.length };
  return `${JSON.stringify({ pubkey: address, account: shown }, null, 2)}\n`;
}

const files = {
  "program.so": program,
  "config.json": () => account(AMM_CONFIG),
  "fees.json": () => account(RAYDIUM_FEES),
};
mkdirSync(FOLDER, { recursive: true });
for (const [name, make] of Object.entries(files)) {
  const file = new URL(name, FOLDER);
  if (!existsSync(file)) writeFileSync(file, await make());
}
// Raydium can upgrade its program, so there is no sum that it must have
const bytes = readFileSync(new URL("program.so", FOLDER));
console.log(`build/raydium/program.so: ${bytes.length} bytes, sha256 ${createHash("sha256").update(bytes).digest("hex")}`);
