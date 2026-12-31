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
import { Addresses, PublicKey, createTokens, pad, readConfig, sharedAddresses } from "../../sdk/src/index.ts";
import { TERMS, makeTable } from "../terms.ts";
import { connect, readKey, readNetwork, sendAs, sleep, sol, writeNetwork } from "./common.ts";
import { costOf, deploy, readProgram } from "./loader.ts";

/** Lamports for the accounts of the setup, with something to spare. */
const FOR = { config: 10_000_000, table: 5_000_000 };

const network = readNetwork();
const [deployer, keys] = [readKey("deployer"), { core: readKey("core"), pad: readKey("pad") }];
const me = deployer.publicKey;
if (me.toBase58() !== network.admin) throw new Error(`The build knows ${network.admin} as its admin, but the key of the deployer is ${me}.`);

/** Only the launch program has keys of the network in it. */
const files = { core: "build/percolean_core.so", pad: "build/mainnet/percolean_pad.so" };
const programs = (["core", "pad"] as const).map((name) => {
  const bytes = readFileSync(new URL(`../../${files[name]}`, import.meta.url));
  if (createHash("sha256").update(bytes).digest("hex") !== network.sha256[name]) throw new Error(`${files[name]} is not the program that networks/mainnet.json names.`);
  if (keys[name].publicKey.toBase58() !== network[name]) throw new Error(`The key of ${name} does not belong to ${network[name]}.`);
  return { name, key: keys[name], bytes };
});

const rpc = connect();
const at = new Addresses(new PublicKey(network.pad), new PublicKey(network.core), new PublicKey(network.usdc));
const treasury = at.tokens(new PublicKey(network.treasury), at.quoteMint);
const exists = async (key: PublicKey) => (await rpc.getAccountInfo(key)) !== null;
const isSet = async (what: "config" | "table") => (what === "config" ? exists(at.config) : network.table !== "" && exists(new PublicKey(network.table)));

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
  const account = createTokens(at, { owner: new PublicKey(network.treasury), mint: at.quoteMint, payer: me });
  await sendAs(rpc, [deployer], [account, pad.initConfig(at, { admin: me, treasury, terms: TERMS })]);
}
if (!(await isSet("table"))) {
  const { table, instructions } = makeTable(at, me, BigInt((await rpc.getSlot("finalized")) - 1), true);
  await sendAs(rpc, [deployer], instructions);
  network.table = table.toBase58();
}

/** Everything is read back before the site is told. */
const config = await readConfig(rpc, at);
const wanted = { ...TERMS, quoteMint: at.quoteMint, treasury, admin: me, dex: at.dex, coreVault: at.coreVault };
const plain = (value: unknown): string => JSON.stringify(value, (_, one) => (typeof one === "bigint" ? `${one}` : one));
for (const [key, value] of Object.entries(wanted)) {
  const there = config[key as keyof typeof wanted];
  if (plain(there) !== plain(value)) throw new Error(`The config has another ${key}: ${plain(there)}`);
}
for (const { name, key } of programs) {
  if (!(await readProgram(rpc, key.publicKey))?.authority?.equals(me)) throw new Error(`Somebody else can change ${name}.`);
}
const table = (await rpc.getAddressLookupTable(new PublicKey(network.table))).value;
if (plain(table?.state.addresses) !== plain(sharedAddresses(at))) throw new Error("The lookup table is not complete. Run this again.");
writeNetwork(network);

console.log(`
Everything is on mainnet and was read back. ${sol(await rpc.getBalance(me))} are left at ${me}.
networks/mainnet.json has the last address now. Commit it and push, then the site opens.`);
