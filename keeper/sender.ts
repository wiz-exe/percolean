/**
 * Many transactions at the same time with few requests. What all of them have to know is asked for once: what has become of them, and
 * which block there is.
 */
import { setTimeout } from "node:timers/promises";
import {
  type Keypair,
  type SendRpc,
  type Simulated,
  type TransactionInstruction,
  type VersionedTransaction,
  send,
  simulate,
} from "../sdk/src/index.ts";

/** About one slot, in ms. */
export const SLOT = 220;
/** A leader makes four blocks. So the same transaction reaches every one of them, if need be, and not more often. */
const LEADER = 4 * SLOT;

type Latest = Awaited<ReturnType<SendRpc["getLatestBlockhashAndContext"]>>;
type Statuses = Awaited<ReturnType<SendRpc["getSignatureStatuses"]>>;
type Simulating = Parameters<SendRpc["simulateTransaction"]>[1];

/** The part of a web3.js Connection that is used here. */
export type SenderRpc = Omit<SendRpc, "simulateTransaction"> & {
  simulateTransaction(
    transaction: VersionedTransaction,
    config: Omit<Simulating, "commitment"> & { commitment: "processed" },
  ): ReturnType<SendRpc["simulateTransaction"]>;
};

export class Sender {
  readonly #rpc: SenderRpc;
  readonly #key: Keypair;
  /** The next question what has become of these. */
  #question: { readonly signatures: string[]; readonly answer: Promise<Statuses> } | null = null;
  #asked = 0;
  #latest: Promise<Latest> | null = null;
  #heard = 0;

  constructor(rpc: SenderRpc, key: Keypair) {
    [this.#rpc, this.#key] = [rpc, key];
  }

  /** `priorityFee`: micro lamports for one compute unit. */
  send(instructions: readonly TransactionInstruction[], priorityFee: bigint): ReturnType<typeof send> {
    const sign = async (transaction: VersionedTransaction) => {
      transaction.sign([this.#key]);
      return transaction;
    };
    return send(this.#nodeForOne(), instructions, { payer: this.#key.publicKey, priorityFee, sign, pause: SLOT });
  }

  simulate(instructions: readonly TransactionInstruction[]): Promise<Simulated> {
    return simulate(this.#nodeForOne(), instructions, { payer: this.#key.publicKey });
  }

  /** The node as one transaction sees it. */
  #nodeForOne(): SendRpc {
    let blockhash: Promise<Latest> | null = null;
    let sent = 0;
    return {
      simulateTransaction: (transaction, config) => {
        // it signs with this one, and two with the same blockhash could be the same transaction
        blockhash ??= this.#rpc.getLatestBlockhashAndContext("confirmed");
        blockhash.catch(() => {});
        // the newest state, because most of what is due needs a price that has just become possible
        return this.#rpc.simulateTransaction(transaction, { ...config, commitment: "processed" });
      },
      getLatestBlockhashAndContext: () => {
        const own = blockhash;
        blockhash = null;
        return own ?? this.#block();
      },
      sendRawTransaction: async (bytes, options) => {
        if (Date.now() < sent + LEADER) return "";
        sent = Date.now();
        return this.#rpc.sendRawTransaction(bytes, options);
      },
      getSignatureStatuses: ([signature]) => this.#statusOf(signature!),
    };
  }

  /** Whoever is on his way needs to know only roughly which block there is. */
  #block(): Promise<Latest> {
    if (!this.#latest || Date.now() > this.#heard + LEADER) {
      [this.#latest, this.#heard] = [this.#rpc.getLatestBlockhashAndContext("confirmed"), Date.now()];
    }
    return this.#latest;
  }

  async #statusOf(signature: string): Promise<Statuses> {
    const { signatures, answer } = (this.#question ??= this.#ask());
    const place = signatures.push(signature) - 1;
    const { context, value } = await answer;
    return { context, value: [value[place] ?? null] };
  }

  /** One question for all that want to know it, and two slots after the last one. */
  #ask(): { signatures: string[]; answer: Promise<Statuses> } {
    const signatures: string[] = [];
    const answer = setTimeout(Math.max(0, this.#asked + 2 * SLOT - Date.now())).then(() => {
      [this.#question, this.#asked] = [null, Date.now()];
      return this.#rpc.getSignatureStatuses(signatures);
    });
    return { signatures, answer };
  }
}
