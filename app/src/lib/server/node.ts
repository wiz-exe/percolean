/// The node behind this site, and what the pages may ask it. Everything else is refused, so that nobody runs his own business on it.
import { VersionedTransaction } from "@solana/web3.js";
import { ADDRESSES } from "../network.ts";
import { isRead, READS } from "../rpc.ts";

/// The address often has a key in it, so it never leaves the server.
export const NODE = process.env.RPC_URL || ADDRESSES.rpc;

const CALLS = ["getLatestBlockhash", "getBlockHeight", "getSignatureStatuses", "simulateTransaction", "sendTransaction"];
const OURS = [ADDRESSES.pad, ADDRESSES.core];

/// Does this transaction call one of our programs?
function isOurs(encoded: unknown): boolean {
  try {
    const { message } = VersionedTransaction.deserialize(Buffer.from(encoded as string, "base64"));
    return message.compiledInstructions.some((one) => OURS.includes(message.staticAccountKeys[one.programIdIndex].toBase58()));
  } catch {
    return false;
  }
}

export function mayAsk(method: string, params: unknown): params is unknown[] {
  if (!Array.isArray(params)) return false;
  if (method === "getProgramAccounts") return params[0] === ADDRESSES.pad;
  if (method === "getAccountInfo") return params[0] === ADDRESSES.table;
  if (method === "simulateTransaction" || method === "sendTransaction") return isOurs(params[0]);
  return isRead(method) || CALLS.includes(method);
}

/// `lasts`: for how many seconds others may get this answer as well.
export type Answer = { readonly status: number; readonly body: string; readonly lasts: number };

/// Everything that is asked here can be asked twice, also a transaction. So a question that hangs is asked again.
async function post(body: string, tries = 3): Promise<Response> {
  try {
    return await fetch(NODE, { method: "POST", headers: { "content-type": "application/json" }, body, signal: AbortSignal.timeout(5_000) });
  } catch (problem) {
    if (tries === 1) throw problem;
    return post(body, tries - 1);
  }
}

async function askNode(method: string, params: unknown[]): Promise<Answer> {
  try {
    const answer = await post(JSON.stringify({ jsonrpc: "2.0", id: "1", method, params }));
    const body = await answer.text();
    if (!answer.ok) return { status: answer.status === 429 ? 429 : 502, body: "", lasts: 0 };
    // what a node does not know yet, it can know a moment later
    const isThere = ((JSON.parse(body) as { result?: unknown }).result ?? null) !== null;
    return { status: 200, body, lasts: isThere && isRead(method) ? READS[method] : 0 };
  } catch {
    return { status: 502, body: "", lasts: 0 };
  }
}

const kept = new Map<string, { until: number; answer: Promise<Answer> }>();
/// More than this is not kept here. The CDN has it as well.
const MOST = 500;

/// Asks the node, or takes the answer that somebody else is waiting for or has just got.
export function read(method: string, params: unknown[], now = Date.now()): Promise<Answer> {
  const key = method + JSON.stringify(params);
  const known = kept.get(key);
  if (known && now < known.until) return known.answer;
  if (kept.size >= MOST) kept.clear();
  const one = { until: Infinity, answer: askNode(method, params) };
  kept.set(key, one);
  return one.answer.then((answer) => {
    one.until = Date.now() + 1_000 * Math.min(answer.lasts, 10);
    return answer;
  });
}

export const call = askNode;
