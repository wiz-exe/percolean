/**
 * Gives the right to change both programs to another wallet, best to one that needs several people, or to nobody. This cannot be taken back
 * from here. The key of the deployer is still the admin afterwards: he sets the terms of later launches and the wallet for the protocol's
 * fees.
 *
 *   node scripts/mainnet/authority.ts <wallet>
 *   node scripts/mainnet/authority.ts nobody
 */
import { PublicKey } from "../../sdk/src/index.ts";
import { addressOf, checkWallet, connect, readKey, readNetwork, sendAs } from "./common.ts";
import { readProgram, setAuthority } from "./loader.ts";

const word = process.argv[2];
if (!word) throw new Error("usage: node scripts/mainnet/authority.ts <wallet>, or nobody in its place");
const next = word === "nobody" ? null : addressOf(word);
const [rpc, network, deployer] = [connect(), readNetwork(), readKey("deployer")];
if (next) {
  await checkWallet(rpc, next, "belongs to a program and can never sign. Of a multisig, take the address of the vault that holds its SOL.");
}

for (const name of ["core", "pad"] as const) {
  const program = new PublicKey(network[name]);
  const now = await readProgram(rpc, program);
  if (!now) throw new Error(`${name} is not on this chain.`);
  if (now.authority?.equals(deployer.publicKey)) await sendAs(rpc, [deployer], [setAuthority(program, deployer.publicKey, next)]);
  console.log(`${name}: can be changed by ${(await readProgram(rpc, program))?.authority ?? "nobody"}`);
}
