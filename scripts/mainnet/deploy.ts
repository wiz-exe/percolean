/**
 * Puts both programs on mainnet and makes what they need before the first coin: the config of the launchpad and a lookup table. It says how
 * much SOL the deployer needs and waits for it. What is done already is not done again, so after an error it can run again.
 *
 *   node scripts/mainnet/deploy.ts
 *
 *   MAINNET_RPC   a node to use instead of the public one
 */
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import {
  Addresses,
  PublicKey,
  RAYDIUM,
  SOL_MINT,
  decodeTokenAccount,
  pad,
  raydium,
  readConfig,
  sharedAddresses,
} from "../../sdk/src/index.ts";
import { AMM_CONFIG, RESERVE, TABLES, TERMS, fillReserve, makeTable } from "../terms.ts";
import { checkWallet, connect, readKey, readNetwork, sendAs, sleep, sol, writeNetwork } from "./common.ts";
import { costOf, deploy, readProgram } from "./loader.ts";

/** Lamports for the accounts of the setup and for Core's reserve, with something to spare. */
const FOR = { config: 20_000_000, table: 6_000_000 };
/** In millionths: what the pool keeps of a trade on Raydium, what its creator gets, and what Raydium keeps of that. */
const RATES = { tradeRate: 300n, creatorRate: 9_700n, shareRate: 50_000n };
/** Raydium's price for a new pool comes out of the coin's vault. */
const MOST_FOR_POOL = 200_000_000n;

const network = readNetwork();
const [deployer, keys] = [readKey("deployer"), { core: readKey("core"), pad: readKey("pad") }];
const me = deployer.publicKey;
if (me.toBase58() !== network.admin) throw new Error(`The admin of the build is ${network.admin}, but the key of the deployer is ${me}.`);

/** Only the launch program has keys of the network in it. */
const files = { core: "build/percolean_core.so", pad: "build/mainnet/percolean_pad.so" };
const programs = (["core", "pad"] as const).map((name) => {
  const bytes = readFileSync(new URL(`../../${files[name]}`, import.meta.url));
  const sum = createHash("sha256").update(bytes).digest("hex");
  if (sum !== network.sha256[name]) throw new Error(`${files[name]} is not the program that networks/mainnet.json names.`);
  if (keys[name].publicKey.toBase58() !== network[name]) throw new Error(`The key of ${name} does not belong to ${network[name]}.`);
  return { name, key: keys[name], bytes };
});

const rpc = connect();
const at = new Addresses(new PublicKey(network.pad), new PublicKey(network.core));
const treasury = new PublicKey(network.treasury);

/** Raydium's record says what a trade in our pools costs, who gets it, and what a new pool costs. Raydium can change it at any time. */
async function checkRaydium(): Promise<void> {
  const account = await rpc.getAccountInfo(AMM_CONFIG);
  if (!account?.owner.equals(RAYDIUM)) throw new Error(`${AMM_CONFIG} is not a record of Raydium.`);
  const { newPool, isClosed, ...rates } = raydium.decodeAmmConfig(account.data);
  for (const [key, wanted] of Object.entries(RATES)) {
    const there = rates[key as keyof typeof RATES];
    if (there !== wanted) throw new Error(`Raydium has changed its fees: in ${AMM_CONFIG} ${key} is ${there}, and ${wanted} was expected.`);
  }
  if (isClosed) throw new Error(`Raydium makes no new pools with ${AMM_CONFIG}.`);
  if (newPool > MOST_FOR_POOL) throw new Error(`Raydium asks ${sol(newPool)} for a new pool, more than ${sol(MOST_FOR_POOL)}.`);
}

/** Lamports that somebody has sent to an address make an account too, but it belongs to no program. */
const belongs = async (key: PublicKey, owner: PublicKey) => (await rpc.getAccountInfo(key))?.owner.equals(owner) ?? false;
const isSet = async (what: "config" | "table") =>
  what === "config" ? belongs(at.config, at.pad) : network.table !== "" && belongs(new PublicKey(network.table), TABLES);

await checkRaydium();
if (treasury.equals(me)) throw new Error(`${me} is the deployer. The fees of the protocol need another wallet.`);
await checkWallet(rpc, treasury, "gets the fees of the protocol and must be a wallet.");
for (let told = false; ; await sleep(5_000)) {
  let needed = 0;
  for (const what of ["config", "table"] as const) if (!(await isSet(what))) needed += FOR[what];
  for (const { key, bytes } of programs) needed += await costOf(rpc, deployer, key.publicKey, bytes);
  const missing = needed - (await rpc.getBalance(me));
  if (missing <= 0) break;
  if (!told) console.log(`Send ${sol(Math.ceil(missing / 1e6) * 1e6)} to ${me}. This waits for it.`);
  told = true;
}

for (const { name, key, bytes } of programs) {
  console.log(`${name}: ${key.publicKey}, ${bytes.length} bytes`);
  await deploy(rpc, deployer, key, bytes, (line) => console.log(`${name}: ${line}`));
}
// a program can be called in the slot after its deployment
await sleep(2_000);

if (!(await isSet("config"))) {
  const init = pad.initConfig(at, { admin: me, treasury, ammConfig: AMM_CONFIG, terms: TERMS });
  await sendAs(rpc, [deployer], [init, ...fillReserve(at, me)]);
}
const config = await readConfig(rpc, at);
if (!(await isSet("table"))) {
  const slot = BigInt((await rpc.getSlot("finalized")) - 1);
  const { table, instructions } = makeTable(at, config, { owner: me, slot, forever: true });
  await sendAs(rpc, [deployer], instructions);
  network.table = table.toBase58();
}

/** Everything is read back before the site is told. */
const wanted = { ...TERMS, quoteMint: SOL_MINT, treasury, ammConfig: AMM_CONFIG, admin: me, dex: at.dex, coreVault: at.coreVault };
const plain = (value: unknown): string => JSON.stringify(value, (_, one) => (typeof one === "bigint" ? `${one}` : one));
for (const [key, value] of Object.entries(wanted)) {
  const there = config[key as keyof typeof wanted];
  if (plain(there) !== plain(value)) throw new Error(`The config has another ${key}: ${plain(there)}`);
}
const vault = decodeTokenAccount((await rpc.getAccountInfo(at.coreVault))!.data);
if (vault.amount < RESERVE) throw new Error(`Core's vault has ${sol(vault.amount)}. Its reserve is missing.`);
for (const { name, key } of programs) {
  if (!(await readProgram(rpc, key.publicKey))?.authority?.equals(me)) throw new Error(`Somebody else can change ${name}.`);
}
const table = (await rpc.getAddressLookupTable(new PublicKey(network.table))).value;
const isWhole = plain(table?.state.addresses) === plain(sharedAddresses(at, config));
if (!isWhole) throw new Error("The lookup table is not complete. Run this again.");
writeNetwork(network);

console.log(`
Everything is on mainnet and was read back. ${sol(await rpc.getBalance(me))} are left at ${me}.
The site opens when networks/mainnet.json is committed and pushed. Before that, see docs/MAINNET.md: try it with your own money, start the
keeper, and give the right to change the programs away with authority.ts. Until then whoever has the key of the deployer can take
everything that is in them.`);
