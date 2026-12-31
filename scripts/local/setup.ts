/**
 * Makes what the local chain needs before its first coin: USDC, the config of the launchpad, a lookup table, and wallets with
 * money. What is there already stays as it is, so it can run again at any time. The addresses go into networks/local.json.
 *
 *   node scripts/local/setup.ts
 */
import { mkdirSync, writeFileSync } from "node:fs";
import {
  Addresses,
  PublicKey,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
  call,
  createTokens,
  pack,
  pad,
  w,
  ws,
} from "../../sdk/src/index.ts";
import { TERMS, makeTable } from "../terms.ts";
import { NETWORK_FILE, admin, fund, issuer, keyOf, network, rpc, sendAs } from "./chain.ts";

const WALLETS = ["ann", "ben", "cat", "keeper"];
const MINT_SIZE = 82;

const mint = keyOf("usdc mint");
const at = new Addresses(new PublicKey(network.pad), new PublicKey(network.core), mint.publicKey);
const exists = async (key: PublicKey) => (await rpc.getAccountInfo(key)) !== null;

/** USDC of our own: 6 decimals, and a freeze authority like the real one. */
async function makeUsdc(): Promise<void> {
  if (await exists(mint.publicKey)) return;
  const rent = BigInt(await rpc.getMinimumBalanceForRentExemption(MINT_SIZE));
  const [size, authority] = [BigInt(MINT_SIZE), issuer.publicKey.toBytes()];
  await sendAs(
    [admin, mint],
    [
      call(SYSTEM_PROGRAM, [ws(admin.publicKey), ws(mint.publicKey)], pack(0, 0, 0, 0, rent, size, TOKEN_PROGRAM.toBytes())),
      call(TOKEN_PROGRAM, [w(mint.publicKey)], pack(20, 6, authority, 1, authority)),
    ],
  );
}

/** The treasury is the USDC account of the admin. */
async function makeConfig(): Promise<void> {
  if (await exists(at.config)) return;
  const owner = admin.publicKey;
  const treasury = at.tokens(owner, at.quoteMint);
  await sendAs(
    [admin],
    [createTokens(at, { owner, mint: at.quoteMint }), pad.initConfig(at, { admin: owner, treasury, terms: TERMS })],
  );
}

async function tableOf(): Promise<string> {
  if (network.table && (await exists(new PublicKey(network.table)))) return network.table;
  const { table, instructions } = makeTable(at, admin.publicKey, BigInt((await rpc.getSlot()) - 1), false);
  await sendAs([admin], instructions);
  return table.toBase58();
}

if (!(await exists(at.pad).catch(() => false))) {
  throw new Error(`There is no chain with our programs at ${network.rpc}. Start it: wsl -d Ubuntu -u root bash scripts/local/up`);
}
await makeUsdc();
await makeConfig();
const table = await tableOf();
const { note, ...known } = network;
writeFileSync(NETWORK_FILE, `${JSON.stringify({ ...known, usdc: mint.publicKey.toBase58(), table, note }, null, 2)}\n`);
console.log(`USDC          ${mint.publicKey}`);
console.log(`treasury      ${at.tokens(admin.publicKey, at.quoteMint)}`);
console.log(`lookup table  ${table}`);

for (const name of WALLETS) {
  await fund(at, keyOf(name), 100n, 10_000n);
  console.log(`${name.padEnd(13)} ${keyOf(name).publicKey}, 100 SOL and 10,000 USDC`);
}
/** The keeper reads its key from a file. */
const keys = new URL("../../local/", import.meta.url);
mkdirSync(keys, { recursive: true });
writeFileSync(new URL("keeper.json", keys), JSON.stringify([...keyOf("keeper").secretKey]));
