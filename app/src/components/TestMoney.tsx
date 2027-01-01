"use client";

import { useQueryClient } from "@tanstack/react-query";
import { useState } from "react";
import { NETWORK, NETWORK_NOTE } from "@/lib/network";
import { LINK } from "./ui";
import { useAccount } from "./Wallet";

const TEXTS = {
  idle: "Get 100 test SOL",
  busy: "Sending",
  done: "Get 100 more",
  failed: "The local chain did not answer. Try again",
};

/// The strip under the header on a chain without real money. On the local chain it also gives test money.
export function TestMoney() {
  const { address } = useAccount();
  const client = useQueryClient();
  const [state, setState] = useState<keyof typeof TEXTS>("idle");
  if (!NETWORK_NOTE) return null;

  async function get() {
    setState("busy");
    try {
      const headers = { "content-type": "application/json" };
      const answer = await fetch("/api/faucet", { method: "POST", headers, body: JSON.stringify({ address }) });
      setState(answer.ok ? "done" : "failed");
      await client.invalidateQueries();
    } catch {
      setState("failed");
    }
  }
  return (
    <p className="px-5 py-1.5 text-center text-[0.9375rem] text-warn">
      {NETWORK_NOTE}{" "}
      {NETWORK === "local" && address && (
        <button type="button" onClick={() => void get()} disabled={state === "busy"} className={LINK}>
          {TEXTS[state]}
        </button>
      )}
    </p>
  );
}
