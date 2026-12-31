/** From a list of instructions to a confirmed transaction. The shape is that of percolator-cli's src/next/chain.ts (Apache-2.0). */
import {
  type AddressLookupTableAccount,
  ComputeBudgetProgram,
  type PublicKey,
  type TransactionInstruction,
  TransactionMessage,
  VersionedTransaction,
} from "@solana/web3.js";
import { type Addresses, INSTRUCTIONS_SYSVAR, NOBODY, SYSTEM_PROGRAM, TOKEN_PROGRAM } from "./addresses.ts";
import { type Failure, failureOf } from "./errors.ts";
import { LATER, caughtUp } from "./read.ts";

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
 * A compute limit for a transaction that took `used` units in a simulation. A `tend` in it can take 16,000 more by the time it
 * runs, if there is a new price then or if money has to move.
 */
export const unitsFor = (used: number) => Math.min(MOST_UNITS, used + Math.ceil(used / 10) + 20_000);

/**
 * The addresses for a lookup table: all that the transactions of different coins and users share. The programs that a transaction
 * calls itself always stand in the transaction.
 */
export const sharedAddresses = (at: Addresses): PublicKey[] => {
  return [at.config, at.dex, at.coreVault, at.quoteMint, at.core, TOKEN_PROGRAM, SYSTEM_PROGRAM, INSTRUCTIONS_SYSVAR];
};

/** The part of a web3.js Connection that is used to send. */
export type SendRpc = {
  getLatestBlockhash(commitment: "confirmed"): Promise<{ readonly blockhash: string; readonly lastValidBlockHeight: number }>;
  simulateTransaction(
    transaction: VersionedTransaction,
    config: { commitment: "confirmed"; minContextSlot: number; sigVerify: false; replaceRecentBlockhash: true },
  ): Promise<{
    readonly context: { readonly slot: number };
    readonly value: { readonly err: unknown; readonly logs: string[] | null; readonly unitsConsumed?: number };
  }>;
  sendRawTransaction(bytes: Uint8Array, options: { skipPreflight: true; maxRetries: 0 }): Promise<string>;
  getSignatureStatuses(signatures: string[]): Promise<{
    readonly value: readonly ({ readonly slot: number; readonly err: unknown; readonly confirmationStatus?: string } | null)[];
  }>;
  getBlockHeight(commitment: "confirmed"): Promise<number>;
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
};

/** `slot`: where it was executed. Give it to the next read as `since`. */
export type Sent = { readonly signature: string; readonly slot: number; readonly units: number };
/** `signature` is there if the transaction was sent. */
export type NotSent = Failure & { readonly signature?: string; readonly logs: readonly string[] };

/**
 * Simulates, signs, sends, and waits until the transaction is confirmed or cannot be any more. What the programs refuse comes back
 * as `failure`, mostly before the wallet is asked. An error of the network or of the wallet is thrown.
 */
export async function send(
  rpc: SendRpc,
  instructions: readonly TransactionInstruction[],
  { sign, onStep = () => {}, pause = 1_000, ...frame }: SendOptions,
): Promise<{ readonly sent: Sent } | { readonly failure: NotSent }> {
  onStep("simulating");
  let tried = await simulate(rpc, instructions, frame);
  // The node looks at a slot that has passed. The price for Core can take a step after it, and an order is made for the price then.
  if (tried.failure) tried = await simulate(rpc, instructions, frame, tried.slot + LATER);
  if (tried.failure) return { failure: { ...tried.failure, logs: tried.logs } };

  const { blockhash, lastValidBlockHeight } = await rpc.getLatestBlockhash("confirmed");
  onStep("signing");
  const signed = await sign(buildTransaction(instructions, { ...frame, blockhash, units: unitsFor(tried.units) }));
  const bytes = signed.serialize();

  // The same bytes again until they are confirmed: they can be executed only once, and a node may drop them.
  const again = () => rpc.sendRawTransaction(bytes, { skipPreflight: true, maxRetries: 0 });
  onStep("sending");
  const signature = await again();
  onStep("confirming", signature);
  for (let tooLate = false; ; ) {
    const [status] = (await rpc.getSignatureStatuses([signature])).value;
    if (status && status.confirmationStatus !== "processed") {
      if (status.err === null) return { sent: { signature, slot: status.slot, units: tried.units } };
      return { failure: { ...failureOf(status.err), signature, logs: [] } };
    }
    if (tooLate) return { failure: { ...failureOf("BlockhashNotFound"), signature, logs: [] } };
    await new Promise((done) => setTimeout(done, pause));
    // it can have come in at the last moment, so the state is asked for once more after this
    tooLate = (await rpc.getBlockHeight("confirmed")) > lastValidBlockHeight;
    if (!tooLate) await again().catch(() => {});
  }
}
