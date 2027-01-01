/**
 * Makes the keys for mainnet in a folder outside of the repository. Only their addresses go into networks/mainnet.json. A key that is there
 * already stays as it is, so this can run again at any time.
 *
 *   node scripts/mainnet/keys.ts <the wallet that gets the fees of the protocol>
 */
import { existsSync, mkdirSync, writeFileSync } from "node:fs";
import { Keypair, PublicKey } from "../../sdk/src/index.ts";
import { KEYS, KEY_NAMES, addressOf, keyFile, readKey, readNetwork, writeNetwork } from "./common.ts";

const wallet = process.argv[2];
if (!wallet) throw new Error("usage: node scripts/mainnet/keys.ts <the wallet that gets the fees of the protocol>");
const treasury = addressOf(wallet);
if (!PublicKey.isOnCurve(treasury.toBytes())) throw new Error(`${wallet} is not the address of a wallet.`);

mkdirSync(KEYS, { recursive: true, mode: 0o700 });
for (const name of KEY_NAMES) {
  if (existsSync(keyFile(name))) continue;
  // wx: never over a key that is there
  writeFileSync(keyFile(name), JSON.stringify([...Keypair.generate().secretKey]), { flag: "wx", mode: 0o600 });
}
const [pad, core, deployer, keeper] = KEY_NAMES.map((name) => readKey(name).publicKey.toBase58()) as [string, string, string, string];
const network = readNetwork();
if (network.table) throw new Error("The programs are deployed already. Their addresses stay as they are.");
writeNetwork({ ...network, pad, core, admin: deployer, treasury: treasury.toBase58() });

console.log(`The keys are in ${KEYS}. Make a copy of this folder in a safe place, and give it to nobody.

launch program  ${pad}
risk engine     ${core}
deployer        ${deployer}
keeper          ${keeper}
treasury        ${treasury}`);
