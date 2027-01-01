"use client";

import { useConnection, useWallet } from "@solana/wallet-adapter-react";
import { useQueryClient } from "@tanstack/react-query";
import { type actions, type AddressLookupTableAccount, explain, PublicKey, type Refused, sendAction, type Step } from "percolean-sdk";
import { useCallback, useRef } from "react";
import type { Sending } from "@/components/types";
import { ADDRESSES, NETWORK } from "@/lib/network";
import { latestSlot, sawSlot } from "./latest";
import { AFTER_ALL, sentenceFor, sentenceOf } from "./sentence";

/// Micro lamports for a compute unit. The local chain has no queue.
const PRIORITY = NETWORK === "local" ? 0n : 50_000n;

const STEPS = {
  simulating: "checking",
  signing: "wallet",
  sending: "sending",
  confirming: "confirming",
} as const satisfies Record<Step, Sending["step"]>;

/// The lookup table of the launchpad makes transactions smaller. Everything but the largest launch also fits without it.
let tables: Promise<AddressLookupTableAccount[]> | undefined;

type Made = actions.Action | Refused;

/// Sends what an action needs, mostly one transaction, and tells `show` where it is. The answer is true when all of it is confirmed.
/// `make` is asked at the moment of the click, `done` is the sentence for the end. `instead` is sent if the network refuses the first one
/// before the wallet has signed it.
export function useSend() {
  const { connection } = useConnection();
  const { publicKey, signTransaction } = useWallet();
  const client = useQueryClient();
  /// The last transaction, if this page has given up before there was an answer.
  const lost = useRef<string>(undefined);
  return useCallback(
    async (show: (sending: Sending) => void, make: () => Made | Promise<Made>, done: string, instead?: () => Made): Promise<boolean> => {
      let signature: string | undefined;
      let step: Step | undefined;
      show({ step: "checking" });
      try {
        if (!publicKey || !signTransaction) {
          show({ step: "failed", message: publicKey ? "This wallet cannot sign transactions." : "Connect a wallet first." });
          return false;
        }
        if (lost.current) {
          const last = { signature: lost.current, message: AFTER_ALL };
          const found = await connection.getTransaction(last.signature, { commitment: "confirmed", maxSupportedTransactionVersion: 1 });
          lost.current = undefined;
          if (found && !found.meta?.err) {
            show({ step: "failed", ...last });
            return false;
          }
        }
        const action = await make();
        if ("error" in action) {
          show({ step: "failed", message: explain(action.error) });
          return false;
        }
        tables ??= connection.getAddressLookupTable(new PublicKey(ADDRESSES.table)).then(({ value }) => (value ? [value] : []));
        const options = {
          payer: publicKey,
          sign: signTransaction,
          tables: await tables.catch(() => ((tables = undefined), [])),
          priorityFee: PRIORITY,
          since: latestSlot(),
          onStep: (now: Step, sent?: string) => {
            step = now;
            signature = sent;
            show({ step: STEPS[now] });
          },
        };
        let result = await sendAction(connection, action, options);
        const other = "failure" in result && !result.failure.signature ? instead?.() : undefined;
        if (other && !("error" in other)) result = await sendAction(connection, other, options);
        if ("failure" in result) {
          const { code, signature, logs } = result.failure;
          if (code === "NoAnswer") lost.current = signature;
          show({ step: "failed", message: sentenceFor(result.failure), signature, details: logs.join("\n") || undefined });
          return false;
        }
        sawSlot(result.sent.slot);
        show({ step: "done", label: done, signature: result.sent.signature });
        return true;
      } catch (problem) {
        lost.current ??= signature;
        show({ step: "failed", message: sentenceOf(problem, step), signature });
        return false;
      } finally {
        // What failed can also have changed something: another trade was faster.
        void client.invalidateQueries({ predicate: ({ queryKey }) => LIVE.has(String(queryKey[0])) });
      }
    },
    [connection, publicKey, signTransaction, client],
  );
}
const LIVE = new Set(["coins", "seat", "tape", "trader", "holdings", "pools"]);
