/**
 * Says on the chain from which commit both programs are built, and asks verify.osec.io to build them again. If it gets the same bytes,
 * explorers call a program verified. That counts only if whoever may change the program has signed, so this comes before authority.ts.
 * What is there already is not written again, so later the same command just tells what came out.
 *
 *   node scripts/mainnet/verify.ts <commit>
 *
 *   MAINNET_RPC   a node to use instead of the public one
 */
import { PublicKey, SYSTEM_PROGRAM, type TransactionInstruction, call, find, pack, r, w, ws } from "../../sdk/src/index.ts";
import { type Network, connect, readAccounts, readKey, readNetwork, sendAs, sleep } from "./common.ts";
import { dataOf, readProgram, u32 } from "./loader.ts";

const NAMES = ["core", "pad"] as const;
const REPOSITORY = "wiz-exe/percolean";
const SERVICE = "https://verify.osec.io";

/** https://github.com/otter-sec/otter-verify. An account has 72 bytes in front of the record and one behind it. */
const VERIFY = new PublicKey("verifycLy8mB96wd9wqq3WDXQwM4oU6r42Th37Db9fC");
const HEAD = 72;
const INITIALIZE = [175, 175, 109, 31, 13, 152, 155, 237];
const UPDATE = [219, 200, 88, 176, 158, 63, 253, 127];

const commit = process.argv[2] ?? "";
if (!/^[0-9a-f]{40}$/.test(commit)) throw new Error("usage: node scripts/mainnet/verify.ts <commit>, all 40 digits of it");
const [rpc, network, deployer] = [connect(), readNetwork(), readKey("deployer")];
const me = deployer.publicKey;

async function ask<Answer>(url: string, init: RequestInit = {}): Promise<Answer> {
  const answer = await fetch(url, { ...init, signal: AbortSignal.timeout(60_000) }).catch(() => null);
  if (!answer) throw new Error(`${url} does not answer. Run this again later.`);
  if (!answer.ok) throw new Error(`${url} answers ${answer.status}: ${(await answer.text()).slice(0, 200)}`);
  return answer.json();
}

const string = (text: string) => pack(u32(text.length), new TextEncoder().encode(text));

/** Empty: the record is there already. */
async function write(name: (typeof NAMES)[number], program: PublicKey): Promise<TransactionInstruction[]> {
  const account = find(VERIFY, "otter_verify", me.toBytes(), program.toBytes());
  const [found, data] = await readAccounts(rpc, account, dataOf(program));
  // as version 0.6.2 of solana-verify writes it, with the slot of the last deployment at the end
  const source = ["0.6.2", `https://github.com/${REPOSITORY}`, commit];
  const args = ["--library-name", `percolean_${name}`];
  const record = pack(...source.map(string), u32(args.length), ...args.map(string), data!.data.readBigUInt64LE(4));
  // lamports that somebody has sent there make an account too, but it belongs to no program
  const there = found?.owner.equals(VERIFY) && found.data;
  if (there && Buffer.compare(there.subarray(HEAD, -1), record) === 0) return [];
  return [call(VERIFY, [w(account), ws(me), r(program), r(SYSTEM_PROGRAM)], pack(...(there ? UPDATE : INITIALIZE), record))];
}

/** The two keys that go into the build of the pad, and what has to come out. */
const wanted = ({ pad, core, admin, sha256 }: Network) => JSON.stringify([pad, core, admin, sha256]);
const published = await ask<Network>(`https://raw.githubusercontent.com/${REPOSITORY}/${commit}/networks/mainnet.json`);
// a build that ends with other bytes is never repeated for the same record
if (wanted(published) !== wanted(network)) throw new Error("networks/mainnet.json has other addresses or sums at this commit than here.");

for (const name of NAMES) {
  const program = new PublicKey(network[name]);
  if (!(await readProgram(rpc, program))?.authority?.equals(me)) throw new Error(`${me} cannot change ${name}, so it cannot sign for it.`);
  const instructions = await write(name, program);
  if (instructions.length > 0) {
    await sendAs(rpc, [deployer], instructions);
    if ((await write(name, program)).length > 0) throw new Error(`${name}: the node does not show the record yet. Run this again.`);
  }
  console.log(`${name}: the record on the chain names this commit`);
}

for (const name of NAMES) {
  const program = network[name];
  const { is_verified } = await ask<{ is_verified: boolean }>(`${SERVICE}/status/${program}`);
  if (is_verified) {
    console.log(`${name}: verified, https://explorer.solana.com/address/${program}/verified-build`);
    continue;
  }
  // the service takes one of these in 30 seconds, and it sees only what is final
  await sleep(31_000);
  const job = await ask<{ status: string; request_id: string; message: string }>(`${SERVICE}/verify-with-signer`, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ program_id: program, signer: me }),
  });
  const news = job.status === "completed" ? ", although its build has ended" : " yet, a build takes about an hour";
  console.log(`${name}: not verified${news}. ${SERVICE}/job/${job.request_id} (${job.message})`);
}
