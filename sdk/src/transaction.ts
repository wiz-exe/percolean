/** From a list of instructions to a confirmed transaction. The shape is that of percolator-cli's src/next/chain.ts (Apache-2.0). */
import {
  type AddressLookupTableAccount,
  ComputeBudgetProgram,
  type PublicKey,
  type TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
} from "@solana/web3.js";
import type { Action } from "./actions.ts";
import {
  type Addresses,
  ATA_PROGRAM,
  INSTRUCTIONS_SYSVAR,
  NOBODY,
  RAYDIUM,
  RAYDIUM_AUTHORITY,
  RAYDIUM_FEES,
  SOL_MINT,
  SYSTEM_PROGRAM,
  TOKEN_PROGRAM,
} from "./addresses.ts";
import { type Failure, failureOf } from "./errors.ts";
import type { Config } from "./layout.ts";
import { LATER, caughtUp } from "./read.ts";
import { base58 } from "./wire.ts";

/** What a network lets through at most. */
export const MOST_BYTES = 1_232;
export const MOST_UNITS = 1_400_000;

export type Frame = {
  readonly payer: PublicKey;
  readonly blockhash: string;
  /** The compute limit. */
  readonly units?: number;
  /** Micro lamports for one compute unit. */
  readonly priorityFee?: bigint;
  readonly tables?: readonly AddressLookupTableAccount[];
};

/** A v0 transaction without signatures. */
export function buildTransaction(instructions: readonly TransactionInstruction[], f: Frame): VersionedTransaction {
  const { units = MOST_UNITS, priorityFee = 0n } = f;
  const budget = [ComputeBudgetProgram.setComputeUnitLimit({ units })];
  if (priorityFee > 0n) budget.push(ComputeBudgetProgram.setComputeUnitPrice({ microLamports: priorityFee }));
  const message = new TransactionMessage({
    payerKey: f.payer,
    recentBlockhash: f.blockhash,
    instructions: [...budget, ...instructions],
  });
  return new VersionedTransaction(message.compileToV0Message([...(f.tables ?? [])]));
}

/** The length of a list with its count in front. */
const listed = (bytes: number, count = bytes) => bytes + (count < 128 ? 1 : 2);

/**
 * How many bytes the signed transaction has, with its compute limit and a priority fee. It is too large above `MOST_BYTES`, and
 * then web3.js cannot write it down either.
 */
export function bytesOf(
  instructions: readonly TransactionInstruction[],
  payer: PublicKey,
  tables: readonly AddressLookupTableAccount[] = [],
): number {
  const { message, signatures } = buildTransaction(instructions, { payer, blockhash: NOBODY.toBase58(), priorityFee: 1n, tables });
  const { staticAccountKeys: keys, compiledInstructions: calls, addressTableLookups: lookups } = message;
  const inCalls = calls.map((one) => 1 + listed(one.accountKeyIndexes.length) + listed(one.data.length));
  const inLookups = lookups.map((one) => 32 + listed(one.writableIndexes.length) + listed(one.readonlyIndexes.length));
  const sum = (sizes: number[]) => sizes.reduce((a, b) => a + b, 0);
  const version = 1;
  const head = 3;
  const blockhash = 32;
  return (
    listed(64 * signatures.length, signatures.length) +
    (version + head + listed(32 * keys.length, keys.length) + blockhash) +
    listed(sum(inCalls), calls.length) +
    listed(sum(inLookups), lookups.length)
  );
}

/**
 * A compute limit for a transaction that took `used` units in a simulation. A `tend` in it can take 15,000 more by the time it
 * runs, if there is a new price then or if money has to move.
 */
export const unitsFor = (used: number) => Math.min(MOST_UNITS, used + Math.ceil(used / 10) + 20_000);

/**
 * The addresses for a lookup table: all that the transactions of different coins and users share. The programs that a transaction
 * calls itself always stand in the transaction.
 */
export const sharedAddresses = (at: Addresses, config: Config): PublicKey[] => {
  const raydium = [RAYDIUM, RAYDIUM_AUTHORITY, RAYDIUM_FEES, config.ammConfig];
  return [at.config, at.dex, at.coreVault, at.core, SOL_MINT, TOKEN_PROGRAM, ATA_PROGRAM, SYSTEM_PROGRAM, INSTRUCTIONS_SYSVAR, ...raydium];
};

/** The part of a web3.js Connection that is used to send. */
export type SendRpc = {
  getLatestBlockhashAndContext(commitment: "confirmed"): Promise<{
    readonly context: { readonly slot: number };
    readonly value: { readonly blockhash: string; readonly lastValidBlockHeight: number };
  }>;
  simulateTransaction(
    transaction: VersionedTransaction,
    config: { commitment: "confirmed"; minContextSlot: number; sigVerify: false; replaceRecentBlockhash: true },
  ): Promise<{
    readonly context: { readonly slot: number };
    readonly value: { readonly err: unknown; readonly logs: string[] | null; readonly unitsConsumed?: number };
  }>;
  sendRawTransaction(bytes: Uint8Array, options: { skipPreflight: true; maxRetries: 0 }): Promise<string>;
  getSignatureStatuses(signatures: string[]): Promise<{
    readonly context: { readonly slot: number };
    readonly value: readonly ({ readonly slot: number; readonly err: unknown; readonly confirmationStatus?: string } | null)[];
  }>;
};

/** `slot`: where it would have been executed. */
export type Simulated = {
  readonly slot: number;
  readonly units: number;
  readonly logs: readonly string[];
  readonly failure: Failure | null;
};

/** Runs the transaction without a signature, in slot `since` or later. A refusal is an answer, not an exception. */
export async function simulate(
  rpc: SendRpc,
  instructions: readonly TransactionInstruction[],
  frame: Omit<Frame, "blockhash">,
  since = 0,
): Promise<Simulated> {
  const transaction = buildTransaction(instructions, { ...frame, blockhash: NOBODY.toBase58() });
  const config = { commitment: "confirmed", minContextSlot: since, sigVerify: false, replaceRecentBlockhash: true } as const;
  const { context, value } = await caughtUp(() => rpc.simulateTransaction(transaction, config));
  const { err, logs, unitsConsumed = 0 } = value;
  return { slot: context.slot, units: unitsConsumed, logs: logs ?? [], failure: err === null ? null : failureOf(err, logs ?? []) };
}

export type Step = "simulating" | "signing" | "sending" | "confirming";

export type SendOptions = Omit<Frame, "blockhash" | "units"> & {
  /** The wallet: gets the transaction and gives it back signed. */
  readonly sign: (transaction: VersionedTransaction) => Promise<VersionedTransaction>;
  readonly onStep?: (step: Step, signature?: string) => void;
  /** How long to wait between two questions whether the transaction is confirmed, in ms. Each time it is sent again. */
  readonly pause?: number;
  /** The slot of an earlier transaction that this one builds on. */
  readonly since?: number;
};

/** `slot`: where it was executed. Give it to the next read as `since`. */
export type Sent = { readonly signature: string; readonly slot: number; readonly units: number };
/** `signature` is there if the transaction was sent. `logs`: of the refused simulation, or the last error of sending. */
export type NotSent = Failure & { readonly signature?: string; readonly logs: readonly string[] };

/** The place of a signature that is missing: 64 bytes of 0. */
const NOBODY_SIGNED = base58(new Uint8Array(64));
/** For how many blocks a blockhash is good. */
const BLOCKS = 150;
/** How long to go on if the network says nothing new, in ms. */
const PATIENCE = 90_000;
/** A node forgets a signature after 300 slots. If nothing was heard for this long, in ms, it proves nothing that it knows of none. */
const MEMORY = 45_000;

/**
 * Simulates, signs, sends, and waits until the transaction is confirmed or cannot be any more. What the programs refuse comes back
 * as `failure`, mostly before the wallet is asked. An error of the network or of the wallet is thrown only as long as nothing has been
 * sent. After that the failure `NoAnswer` says that the network was silent for too long, and that the end is not known.
 */
export async function send(
  rpc: SendRpc,
  instructions: readonly TransactionInstruction[],
  { sign, onStep = () => {}, pause = 1_000, since, ...frame }: SendOptions,
): Promise<{ readonly sent: Sent } | { readonly failure: NotSent }> {
  onStep("simulating");
  let tried = await simulate(rpc, instructions, frame, since);
  // The node looks at a slot that has passed. The price for Core can take a step after it, and an order is made for the price then.
  if (tried.failure) tried = await simulate(rpc, instructions, frame, tried.slot + LATER);
  if (tried.failure) return { failure: { ...tried.failure, logs: tried.logs } };

  const { context, value } = await rpc.getLatestBlockhashAndContext("confirmed");
  const { blockhash } = value;
  onStep("signing");
  const signed = await sign(buildTransaction(instructions, { ...frame, blockhash, units: unitsFor(tried.units) }));
  const signature = base58(signed.signatures[0]!);
  // as when the user has changed the account in his wallet
  if (signature === NOBODY_SIGNED) throw new Error("it signed for another account");
  // A wallet can put in a newer blockhash, and then the transaction lives longer. No blockhash is newer than the one that the node has now.
  const isOurs = signed.message.recentBlockhash === blockhash;
  const { lastValidBlockHeight } = isOurs ? value : (await rpc.getLatestBlockhashAndContext("confirmed")).value;
  const bytes = signed.serialize();

  // The same bytes again until they are confirmed: they can be executed only once, and a node may drop them. After an error it can have
  // them all the same, also at the first time.
  let logs: string[] = [];
  const again = async () => {
    logs = await rpc.sendRawTransaction(bytes, { skipPreflight: true, maxRetries: 0 }).then(() => [], (problem) => [String(problem)]);
  };
  const failed = (code: string) => ({ failure: { ...failureOf(code), signature, logs } });
  let [newest, heard] = [context.slot, Date.now()];
  onStep("sending");
  await again();
  onStep("confirming", signature);
  /** A slot in which the blockhash was too old. */
  let over = Infinity;
  for (;;) {
    const asked = Date.now();
    const answer = await rpc.getSignatureStatuses([signature]).catch(() => null);
    const status = answer?.value[0];
    if (status && status.confirmationStatus !== "processed") {
      if (status.err === null) return { sent: { signature, slot: status.slot, units: tried.units } };
      return { failure: { ...failureOf(status.err), signature, logs: [] } };
    }
    const isUnknown = answer !== null && !status;
    if (Date.now() - heard > (isUnknown ? MEMORY : PATIENCE)) return failed("NoAnswer");
    // a node that is behind does not know yet what has come in at the last moment
    if (isUnknown && answer.context.slot >= over) return failed("BlockhashNotFound");
    await new Promise((done) => setTimeout(done, pause));
    if (over < Infinity) continue;
    const latest = await rpc.getLatestBlockhashAndContext("confirmed").catch(() => null);
    if (latest && latest.value.lastValidBlockHeight > lastValidBlockHeight + BLOCKS) over = latest.context.slot;
    else if (!status) await again();
    if (answer && latest && latest.context.slot > newest) [newest, heard] = [latest.context.slot, asked];
  }
}

/** Sends an action: each part of what has to come first, and then the action itself. The wallet signs each of these transactions. */
export async function sendAction(rpc: SendRpc, { first = [], instructions }: Action, options: SendOptions): ReturnType<typeof send> {
  let since = options.since;
  for (const part of first) {
    const result = await send(rpc, part, { ...options, since });
    if ("failure" in result) return result;
    since = result.sent.slot;
  }
  return send(rpc, instructions, { ...options, since });
}
