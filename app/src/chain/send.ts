"use client";

import { useConnection, useWallet } from "@solana/wallet-adapter-react";
import { useQueryClient } from "@tanstack/react-query";
import { type actions, type AddressLookupTableAccount, explain, PublicKey, type Refused, send, type Step } from "percolean-sdk";
import { useCallback } from "react";
import type { Sending } from "@/components/types";
import { ADDRESSES, NETWORK } from "@/lib/network";
import { sawSlot } from "./reads";

/// Micro lamports for a compute unit. The local chain has no queue.
const PRIORITY = NETWORK === "local" ? 0n : 50_000n;

const STEPS = { simulating: "checking", signing: "wallet", sending: "sending", confirming: "confirming" } as const satisfies Record<Step, Sending["step"]>;

/// The lookup table of the launchpad makes transactions smaller. Everything but the largest launch also fits without it.
let tables: Promise<AddressLookupTableAccount[]> | undefined;

/// Sends one transaction and tells `show` where it is. The answer is true when it is confirmed. `make` is asked at the moment of
/// the click, `done` is the sentence for the end.
export function useSend() {
  const { connection } = useConnection();
  const { publicKey, signTransaction } = useWallet();
  const client = useQueryClient();
  return useCallback(
    async (show: (sending: Sending) => void, make: () => actions.Action | Refused | Promise<actions.Action | Refused>, done: string): Promise<boolean> => {
      let signature: string | undefined;
      let step: Step | undefined;
      show({ step: "checking" });
      try {
        if (!publicKey) throw new Error("Connect a wallet first.");
        if (!signTransaction) throw new Error("This wallet cannot sign transactions.");
        const action = await make();
        if ("error" in action) {
          show({ step: "failed", message: explain(action.error) });
          return false;
        }
        const table = (ADDRESSES as { table?: string }).table;
        tables ??= table ? connection.getAddressLookupTable(new PublicKey(table)).then(({ value }) => (value ? [value] : [])) : Promise.resolve([]);
        const result = await send(connection, action.instructions, {
          payer: publicKey,
          sign: signTransaction,
          tables: await tables.catch(() => ((tables = undefined), [])),
          priorityFee: PRIORITY,
          onStep: (now, sent) => {
            step = now;
            signature = sent ?? signature;
            show({ step: STEPS[now] });
          },
        });
        if ("failure" in result) {
          const { sentence, logs } = result.failure;
          show({ step: "failed", message: sentence, signature: result.failure.signature, details: logs.join("\n") || undefined });
          return false;
        }
        sawSlot(result.sent.slot);
        show({ step: "done", label: done, signature: result.sent.signature });
        return true;
      } catch (problem) {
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
const LIVE = new Set(["coins", "seat", "tape", "trader", "holdings"]);

function sentenceOf(problem: unknown, step: Step | undefined): string {
  const text = problem instanceof Error ? problem.message : String(problem);
  if (step === "confirming") return "The network stopped answering. The transaction can still go through, so look at it before you try again.";
  if (step === "signing") return /reject|denied|declin|cancel|closed/i.test(text) ? "You declined in the wallet." : `The wallet could not sign: ${text.slice(0, 160)}`;
  if (/fetch|network|timeout|timed out|abort/i.test(text)) return "Could not reach the network. Try again.";
  return text.slice(0, 200);
}
