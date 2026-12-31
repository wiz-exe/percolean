/**
 * Gives the right to change both programs to another wallet, best to one that needs several people, or to nobody. This cannot be taken back
 * from here.
 *
 *   node scripts/mainnet/authority.ts <wallet>
 *   node scripts/mainnet/authority.ts nobody
 */
import { PublicKey } from "../../sdk/src/index.ts";
import { connect, readKey, readNetwork, sendAs } from "./common.ts";
import { readProgram, setAuthority } from "./loader.ts";

const word = process.argv[2];
if (!word) throw new Error("usage: node scripts/mainnet/authority.ts <wallet>, or nobody in its place");
const next = word === "nobody" ? null : new PublicKey(word);
const [rpc, network, deployer] = [connect(), readNetwork(), readKey("deployer")];
if (next && !(await rpc.getAccountInfo(next))) throw new Error(`${next} has never been used on this chain. Send something to it first, so that a typing error cannot happen.`);

for (const name of ["core", "pad"] as const) {
  const program = new PublicKey(network[name]);
  if ((await readProgram(rpc, program))?.authority?.equals(deployer.publicKey)) {
    await sendAs(rpc, [deployer], [setAuthority(program, deployer.publicKey, next)]);
  }
  console.log(`${name}: can be changed by ${(await readProgram(rpc, program))?.authority ?? "nobody"}`);
}
