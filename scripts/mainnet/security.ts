/**
 * Writes the security.txt of both programs on the chain: whose they are and where to report a hole in them. Explorers show it beside a
 * program. Only whoever may change a program can sign for it, so this comes before authority.ts. What is there already is not written
 * again.
 *
 *   node scripts/mainnet/security.ts
 *
 *   MAINNET_RPC   a node to use instead of the public one
 */
import { PublicKey, SYSTEM_PROGRAM, type TransactionInstruction, call, pack, r, s, w, ws } from "../../sdk/src/index.ts";
import { connect, readAccounts, readKey, readNetwork, sendAs, sol } from "./common.ts";
import { dataOf, readProgram, u32 } from "./loader.ts";

const PROGRAMS = {
  core: {
    name: "percolean core",
    description: "Holds the collateral of all longs and shorts on percolean. Our build of Percolator, with four operations changed.",
  },
  pad: {
    name: "percolean",
    description:
      "Every coin has its own market for longs and shorts. At 80 SOL most of the money moves to Raydium, and longs and shorts go on in " +
      "the coin's own pool.",
  },
};
const BOTH = {
  logo: "https://percolean.dev/icon.svg",
  project_url: "https://percolean.dev",
  contacts: ["twitter:wizexe"],
  policy:
    "If you find a vulnerability, tell @wizexe on X in a private message before you tell anybody else. Do not try it out with other " +
    "people's money.",
  preferred_languages: ["en"],
  source_code: "https://github.com/wiz-exe/percolean",
  auditors: ["None"],
};

/** https://github.com/solana-program/program-metadata. An account has 96 bytes in front of the text. */
const METADATA = new PublicKey("ProgM6JCCvbYkfKqJYHePx4xxSUSqJp7rh8Lyv7nk7S");
const HEAD = 96;
const SEED = pack(new TextEncoder().encode("security"), new Uint8Array(8));
/** UTF-8, not compressed, JSON, and all of it in the account. */
const FORMAT = Uint8Array.of(1, 0, 1, 0);

const [rpc, network, deployer] = [connect(), readNetwork(), readKey("deployer")];
const me = deployer.publicKey;

/** Empty: the text is there already. */
async function write(program: PublicKey, text: Uint8Array): Promise<TransactionInstruction[]> {
  const [account] = PublicKey.findProgramAddressSync([program.toBytes(), SEED], METADATA);
  const [found] = await readAccounts(rpc, account);
  // lamports that somebody has sent there make an account too, but it belongs to no program
  const there = found?.owner.equals(METADATA) && found.data;
  if (there && Buffer.compare(there.subarray(HEAD), text) === 0) return [];
  const rent = await rpc.getMinimumBalanceForRentExemption(HEAD + text.length);
  const pay = call(SYSTEM_PROGRAM, [ws(me), w(account)], pack(u32(2), BigInt(Math.max(0, rent - (found?.lamports ?? 0)))));
  const rights = [r(program), r(dataOf(program))];
  return [
    pay,
    there
      ? call(METADATA, [w(account), s(me), r(METADATA), ...rights], pack(3, FORMAT, text))
      : call(METADATA, [w(account), s(me), ...rights, r(SYSTEM_PROGRAM)], pack(1, SEED, FORMAT, text)),
  ];
}

for (const name of ["core", "pad"] as const) {
  const program = new PublicKey(network[name]);
  if (!(await readProgram(rpc, program))?.authority?.equals(me)) throw new Error(`${me} cannot change ${name}, so it cannot sign for it.`);
  const text = new TextEncoder().encode(JSON.stringify({ ...PROGRAMS[name], ...BOTH }));
  const instructions = await write(program, text);
  if (instructions.length > 0) {
    await sendAs(rpc, [deployer], instructions);
    if ((await write(program, text)).length > 0) throw new Error(`${name}: the node does not show the text yet. Run this again.`);
  }
  console.log(`${name}: https://explorer.solana.com/address/${program}/security`);
}
console.log(`The Explorer can take 30 minutes to show it. ${sol(await rpc.getBalance(me))} are left at ${me}.`);
