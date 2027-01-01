/// The node behind this site, and what the pages may ask it. Everything else is refused, so that nobody runs his own business on it.
import { VersionedTransaction } from "@solana/web3.js";
import { COIN_FILTERS, RAYDIUM } from "percolean-sdk";
import { ADDRESSES } from "../network.ts";
import { isRead, READS } from "../rpc.ts";
import { bytesOf } from "./bytes.ts";

/// The address often has a key in it, so it never leaves the server.
export const NODE = process.env.RPC_URL || ADDRESSES.rpc;

type Rule = (value: unknown) => boolean;

const is = (wanted: unknown): Rule => (value) => value === wanted;
const upTo = (most: number): Rule => (value) => Number.isInteger(value) && (value as number) >= 0 && (value as number) <= most;
const slot = upTo(Number.MAX_SAFE_INTEGER);
/// An address or a signature.
const name: Rule = (value) => typeof value === "string" && /^[1-9A-HJ-NP-Za-km-z]{32,88}$/.test(value);
const names: Rule = (value) => Array.isArray(value) && value.length <= 100 && value.every(name);
const perhaps = (rule: Rule): Rule => (value) => value === undefined || rule(value);
/// An object with these fields and no other.
const object = (fields: Readonly<Record<string, Rule>>): Rule => (value) => {
  if (typeof value !== "object" || value === null) return false;
  const given = value as Record<string, unknown>;
  return Object.keys({ ...fields, ...given }).every((field) => Object.hasOwn(fields, field) && fields[field](given[field]));
};

/// Our programs, and the one of the pools to which our coins move.
const OURS = [ADDRESSES.pad, ADDRESSES.core, RAYDIUM.toBase58()];

/// Does this transaction call one of them?
function isOurs(encoded: unknown): boolean {
  try {
    const { message } = VersionedTransaction.deserialize(Buffer.from(encoded as string, "base64"));
    return message.compiledInstructions.some((one) => OURS.includes(message.staticAccountKeys[one.programIdIndex].toBase58()));
  } catch {
    return false;
  }
}

/// The filters of the SDK. web3.js adds the encoding.
const COINS = JSON.stringify(COIN_FILTERS.map((one) => ("memcmp" in one ? { memcmp: { ...one.memcmp, encoding: "base58" } } : one)));

const confirmed = { commitment: is("confirmed") };
const account = { ...confirmed, encoding: is("base64"), minContextSlot: perhaps(slot) };

/// Every question of the SDK and of the pages, as web3.js writes it. Nothing can be added: with another option the caches would not know
/// the question, and a short one can have a very long answer.
const QUESTIONS: Readonly<Record<string, readonly Rule[]>> = {
  getSlot: [object(confirmed)],
  getLatestBlockhash: [object(confirmed)],
  getBlockTime: [slot],
  getMinimumBalanceForRentExemption: [is(0), object(confirmed)],
  getAccountInfo: [is(ADDRESSES.table), object(account)],
  getMultipleAccounts: [names, object(account)],
  getProgramAccounts: [is(ADDRESSES.pad), object({ ...account, filters: (value) => JSON.stringify(value) === COINS })],
  getSignaturesForAddress: [name, object({ ...confirmed, limit: upTo(100), before: perhaps(name), until: perhaps(name) })],
  getTransaction: [name, object({ ...confirmed, maxSupportedTransactionVersion: is(1) })],
  getSignatureStatuses: [names],
  simulateTransaction: [isOurs, object({ ...account, sigVerify: is(false), replaceRecentBlockhash: is(true) })],
  sendTransaction: [
    isOurs,
    object({ encoding: is("base64"), maxRetries: is(0), skipPreflight: is(true), preflightCommitment: is("processed") }),
  ],
};

export function mayAsk(method: string, params: unknown): params is unknown[] {
  const rules = Object.hasOwn(QUESTIONS, method) ? QUESTIONS[method] : undefined;
  return Array.isArray(params) && params.length === rules?.length && rules.every((rule, n) => rule(params[n]));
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

/// Any account can be asked for, and a stranger's can have megabytes. A hundred of ours have less than this. A longer answer counts as
/// none.
const MOST_BYTES = 500_000;

async function askNode(method: string, params: unknown[]): Promise<Answer> {
  try {
    const answer = await post(JSON.stringify({ jsonrpc: "2.0", id: "1", method, params }));
    const body = method === "getMultipleAccounts" ? new TextDecoder().decode(await bytesOf(answer, MOST_BYTES)) : await answer.text();
    if (!answer.ok) return { status: answer.status === 429 ? 429 : 502, body: "", lasts: 0 };
    const { result } = JSON.parse(body) as { result?: { blockTime?: unknown; value?: unknown } | null };
    // What a node does not know yet, it can know a moment later. A new transaction can lack only its time, and the lookup table has to be
    // there: without it nobody can send anything.
    const isWhole = result !== undefined && result !== null && result.blockTime !== null && result.value !== null;
    return { status: 200, body, lasts: isWhole && isRead(method) ? READS[method] : 0 };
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
  for (const [old, { until }] of kept) if (now >= until || kept.size >= MOST) kept.delete(old);
  const one = { until: Infinity, answer: askNode(method, params) };
  kept.set(key, one);
  return one.answer.then((answer) => {
    // A node in trouble gets the same question twice a second, and not once for everybody who tries again.
    one.until = Date.now() + (answer.status === 200 ? 1_000 * Math.min(answer.lasts, 10) : 500);
    return answer;
  });
}

export const call = askNode;
