/**
 * Makes what the local chain needs before its first coin: the config of the launchpad, a lookup table, and wallets with SOL. What is
 * there already stays as it is, so it can run again at any time. The address of the table goes into networks/local.json.
 *
 *   node scripts/local/setup.ts
 */
import { mkdirSync, writeFileSync } from "node:fs";
import { Addresses, type Config, PublicKey, pad, readConfig } from "../../sdk/src/index.ts";
import { AMM_CONFIG, TERMS, fillReserve, makeTable } from "../terms.ts";
import { NETWORK_FILE, admin, fund, keyOf, network, rpc, sendAs } from "./chain.ts";

const WALLETS = ["ann", "ben", "cat", "keeper"];

const at = new Addresses(new PublicKey(network.pad), new PublicKey(network.core));
const exists = async (key: PublicKey) => (await rpc.getAccountInfo(key)) !== null;

async function makeConfig(): Promise<void> {
  if (await exists(at.config)) return;
  const [owner, treasury] = [admin.publicKey, keyOf("treasury").publicKey];
  const config = pad.initConfig(at, { admin: owner, treasury, ammConfig: AMM_CONFIG, terms: TERMS });
  await sendAs([admin], [config, ...fillReserve(at, owner)]);
}

async function tableOf(config: Config): Promise<string> {
  if (network.table && (await exists(new PublicKey(network.table)))) return network.table;
  const slot = BigInt((await rpc.getSlot()) - 1);
  const { table, instructions } = makeTable(at, config, { owner: admin.publicKey, slot, forever: false });
  await sendAs([admin], instructions);
  return table.toBase58();
}

if (!(await exists(at.pad).catch(() => false))) {
  throw new Error(`There is no chain with our programs at ${network.rpc}. Start it: wsl -d Ubuntu -u root bash scripts/local/up`);
}
// a wallet without any SOL cannot be paid an amount below the rent of an empty account
await fund(1n, keyOf("treasury"));
await makeConfig();
const config = await readConfig(rpc, at);
const table = await tableOf(config);
const { note, ...known } = network;
writeFileSync(NETWORK_FILE, `${JSON.stringify({ ...known, table, note }, null, 2)}\n`);
console.log(`treasury      ${config.treasury}`);
console.log(`lookup table  ${table}`);

await fund(1_000n, ...WALLETS.map(keyOf));
for (const name of WALLETS) console.log(`${name.padEnd(13)} ${keyOf(name).publicKey}, 1,000 SOL`);
/** The keeper reads its key from a file. */
const keys = new URL("../../local/", import.meta.url);
mkdirSync(keys, { recursive: true });
writeFileSync(new URL("keeper.json", keys), JSON.stringify([...keyOf("keeper").secretKey]));
