/** The command line of the keeper. */
import { readFileSync } from "node:fs";
import { parseArgs } from "node:util";
import { type Keypair, PublicKey, openLaunchpad } from "../sdk/src/index.ts";
import { PRIORITY_FEE, connect, hider, keyFrom } from "./node.ts";
import { Keeper } from "./run.ts";

const USAGE = `node keeper/main.ts --network <name> [--once] [--dry-run] [--priority-fee <micro lamports for a compute unit>]

  --network       a file in networks/, without .json
  --once          one look at all coins, and what it shows is done
  --dry-run       everything is simulated and nothing is sent
  --priority-fee  ${PRIORITY_FEE} if it is not given
  KEEPER_KEY      where the key file of the keeper is: 64 numbers as JSON, as solana-keygen writes it
  KEEPER_RPC      a node to use instead of the one of the network`;

/** After a signal to stop, in ms. Nobody knows any more after this time what becomes of a transaction. */
const LAST = 90_000;

const { KEEPER_KEY, KEEPER_RPC } = process.env;
let hide = (text: string) => text;
const log = (line: string) => console.log(`${new Date().toISOString()} ${hide(line)}`);

function readKey(path: string): Keypair {
  try {
    return keyFrom(readFileSync(path, "utf8"));
  } catch {
    throw new Error("the file that KEEPER_KEY names cannot be read, or is no key file");
  }
}

async function main(): Promise<void> {
  const { values } = parseArgs({
    options: {
      network: { type: "string" },
      once: { type: "boolean", default: false },
      "dry-run": { type: "boolean", default: false },
      "priority-fee": { type: "string", default: String(PRIORITY_FEE) },
    },
  });
  if (!values.network || !KEEPER_KEY) throw new Error(`usage: ${USAGE}`);
  const network = JSON.parse(readFileSync(new URL(`../networks/${values.network}.json`, import.meta.url), "utf8"));
  const key = readKey(KEEPER_KEY);
  const url = KEEPER_RPC || network.rpc;
  hide = hider(url);
  const rpc = connect(url);
  const { at } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));
  const stop = new AbortController();
  for (const signal of ["SIGINT", "SIGTERM"]) process.once(signal, () => stop.abort());
  log(`keeper ${key.publicKey} on ${values.network}${values["dry-run"] ? ", nothing is sent" : ""}`);
  const keeper = new Keeper({ rpc, at, key, dryRun: values["dry-run"], priorityFee: BigInt(values["priority-fee"]), log });
  if (values.once) return keeper.once();
  await keeper.run(stop.signal);
  await keeper.end(LAST);
}

main().catch((problem: Error) => {
  console.error(hide(problem.message));
  process.exitCode = 1;
});
