/** The command line of the keeper. */
import { readFileSync } from "node:fs";
import { parseArgs } from "node:util";
import { Connection, Keypair, PublicKey, openLaunchpad } from "../sdk/src/index.ts";
import { run } from "./run.ts";

const USAGE = `node keeper/main.ts --network <name> [--once] [--dry-run] [--priority-fee <micro lamports for a compute unit>]

  --network    a file in networks/, without .json
  KEEPER_KEY   where the key file of the keeper is: 64 numbers as JSON, as solana-keygen writes it
  KEEPER_RPC   a node to use instead of the one of the network`;

/** A request that hangs must not stop the keeper. */
const TIMEOUT = 20_000;

const { KEEPER_KEY, KEEPER_RPC } = process.env;
/** The address of a node often has a key in it. */
const hide = (text: string) => (KEEPER_RPC ? text.replaceAll(KEEPER_RPC, "KEEPER_RPC") : text);
const log = (line: string) => console.log(`${new Date().toISOString()} ${hide(line)}`);

function readKey(path: string): Keypair {
  try {
    return Keypair.fromSecretKey(Uint8Array.from(JSON.parse(readFileSync(path, "utf8"))));
  } catch {
    // the message of JSON.parse shows a part of the file
    throw new Error("the file that KEEPER_KEY names cannot be read, or is no key file");
  }
}

async function main(): Promise<void> {
  const { values } = parseArgs({
    options: {
      network: { type: "string" },
      once: { type: "boolean", default: false },
      "dry-run": { type: "boolean", default: false },
      "priority-fee": { type: "string", default: "0" },
    },
  });
  if (!values.network || !KEEPER_KEY) throw new Error(`usage: ${USAGE}`);
  const network = JSON.parse(readFileSync(new URL(`../networks/${values.network}.json`, import.meta.url), "utf8"));
  const key = readKey(KEEPER_KEY);
  const rpc = new Connection(KEEPER_RPC ?? network.rpc, {
    commitment: "confirmed",
    fetch: (input, init) => fetch(input as string, { ...(init as RequestInit), signal: AbortSignal.timeout(TIMEOUT) }),
  });
  const { at } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));
  const stop = new AbortController();
  for (const signal of ["SIGINT", "SIGTERM"]) process.once(signal, () => stop.abort());
  log(`keeper ${key.publicKey} on ${values.network}${values["dry-run"] ? ", nothing is sent" : ""}`);
  const [once, dryRun, priorityFee] = [values.once, values["dry-run"], BigInt(values["priority-fee"])];
  await run({ rpc, at, key, once, dryRun, priorityFee, log, stop: stop.signal });
}

main().catch((problem: Error) => {
  console.error(hide(problem.message));
  process.exitCode = 1;
});
