"use client";

import { useConnection, useWallet } from "@solana/wallet-adapter-react";
import { useQuery } from "@tanstack/react-query";
import { useRouter } from "next/navigation";
import { actions, amountFor, COIN_SIZE, MARKET_SIZE, newCoin, PORTFOLIO_SIZE, quoteBuy, TOKEN_ACCOUNT_SIZE } from "percolean-sdk";
import { useCallback, useRef, useState } from "react";
import { useLaunchpad, useTrader } from "@/chain/reads";
import { useSend } from "@/chain/send";
import { LaunchForm, type LaunchOrder } from "@/components/LaunchForm";
import { Terms } from "@/components/Terms";
import { IDLE, type ReceiptLine, type Sending } from "@/components/types";
import { Notice } from "@/components/ui";
import { useAccount } from "@/components/Wallet";
import { compactCoins, compactDollars, dollars, percent } from "@/lib/format";
import { IS_OPEN, NOT_OPEN } from "@/lib/network";
import { sidesOf } from "@/lib/orders";
import { termsOf } from "@/lib/rows";

const randomSalt = () => crypto.getRandomValues(new Uint8Array(32));

/// The accounts that a launch creates, in bytes: mint, name, coin, its two vaults, market, the vault's portfolio, and the
/// creator's own coins with a first buy.
const ACCOUNTS = [82, 607, COIN_SIZE, TOKEN_ACCOUNT_SIZE, TOKEN_ACCOUNT_SIZE, MARKET_SIZE, PORTFOLIO_SIZE];
const METAPLEX = 10_000_000;
const SIGNATURE = 5_000;

export function Launch() {
  const pad = useLaunchpad();
  const trader = useTrader();
  const send = useSend();
  const router = useRouter();
  const { connection } = useConnection();
  const { publicKey } = useWallet();
  const { busy, connect } = useAccount();
  const [salt, setSalt] = useState(randomSalt);
  const [sending, setSending] = useState<Sending>(IDLE);
  // An empty account pays for 128 bytes.
  const rent = useQuery({ queryKey: ["rent"], queryFn: async () => (await connection.getMinimumBalanceForRentExemption(0)) / 128, staleTime: Infinity });
  const kept = useRef<{ picture: Blob; text: string; uri: string }>(undefined);

  const receipt = useCallback(
    (tier: number, firstBuy: bigint): ReceiptLine[] => {
      if (!pad.data) return [];
      const { at, config } = pad.data;
      const lines: ReceiptLine[] = [];
      let state = newCoin(at, config, tier);
      if (firstBuy > 0n) {
        const q = quoteBuy(state, amountFor(state.coin, firstBuy));
        if (!("error" in q)) {
          state = q.state;
          lines.push({ name: "You get", value: `${compactCoins(q.out)} (${percent(Number(q.out / 1_000_000n) / 1e9, false)})` });
          const { longs, shorts } = sidesOf(state);
          const most = longs.room < shorts.room ? longs.room : shorts.room;
          lines.push({ name: "Longs and shorts that fit at the start", value: `${compactDollars(most)} each` });
          lines.push({ name: "Fee", value: dollars(q.fee) });
        }
      }
      if (rent.data) {
        const accounts = firstBuy > 0n ? [...ACCOUNTS, TOKEN_ACCOUNT_SIZE] : ACCOUNTS;
        const lamports = accounts.reduce((sum, bytes) => sum + (bytes + 128) * rent.data, METAPLEX + SIGNATURE);
        lines.push({ name: "Network cost", value: `${(lamports / 1e9).toFixed(3)} SOL` });
      }
      return lines;
    },
    [pad.data, rent.data],
  );

  /// Stores the picture and the text once, also if the wallet declines and the creator tries again.
  async function store({ picture, text }: LaunchOrder): Promise<string> {
    const written = JSON.stringify(text);
    if (kept.current?.picture === picture && kept.current.text === written) return kept.current.uri;
    const form = new FormData();
    form.set("picture", picture);
    for (const [key, value] of Object.entries(text)) form.set(key, value);
    const answer = await fetch("/api/coin", { method: "POST", body: form });
    const { uri, message } = (await answer.json().catch(() => ({}))) as { uri?: string; message?: string };
    if (!answer.ok || !uri) throw new Error(message ?? "Could not store the picture. Try again.");
    kept.current = { picture, text: written, uri };
    return uri;
  }

  async function onLaunch(order: LaunchOrder) {
    if (!pad.data || !publicKey) return;
    const { at, config } = pad.data;
    const { tier, firstBuy, text } = order;
    setSending({ step: "storing" });
    let uri: string;
    try {
      uri = await store(order);
    } catch (problem) {
      setSending({ step: "failed", message: problem instanceof Error ? problem.message : "Could not store the picture. Try again." });
      return;
    }
    const first = firstBuy > 0n ? amountFor(newCoin(at, config, tier).coin, firstBuy) : undefined;
    const names = { name: text.name, symbol: text.symbol, uri };
    const launched = await send(setSending, () => actions.launch(at, config, { creator: publicKey, salt, tier, ...names, firstBuy: first }), `${text.name} is launched.`);
    if (launched) router.push(`/coin/${at.mint(publicKey, salt).toBase58()}`);
  }

  const known = publicKey && pad.data;
  return (
    <>
      <h1 className="mb-10 font-display text-[clamp(2.5rem,2rem+2vw,3.5rem)] leading-none">Launch a coin</h1>
      {pad.isError && (
        <div className="mb-10">
          <Notice tone="error" onRetry={() => void pad.refetch()} retrying={pad.isFetching}>
            Could not read the chain.
          </Notice>
        </div>
      )}
      <LaunchForm
        closed={IS_OPEN ? undefined : NOT_OPEN}
        tiers={pad.data?.config.tiers.map((t) => Math.round(10_000 / Number(t.im))) ?? [2, 3, 5]}
        plate={known ? pad.data.at.mint(publicKey, salt).toBase58() : "percolean"}
        onOther={known ? () => setSalt(randomSalt()) : undefined}
        connected={!!publicKey}
        connecting={busy}
        onConnect={connect}
        wallet={trader.data ? (trader.data.usdc ?? 0n) : undefined}
        receipt={receipt}
        sending={sending}
        onLaunch={onLaunch}
      >
        {pad.data && <Terms lines={termsOf(pad.data.config)} />}
      </LaunchForm>
    </>
  );
}
