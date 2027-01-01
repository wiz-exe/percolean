"use client";

import { useConnection, useWallet } from "@solana/wallet-adapter-react";
import { useQuery } from "@tanstack/react-query";
import { useRouter } from "next/navigation";
import {
  actions,
  type Addresses,
  amountFor,
  COIN_SIZE,
  MARKET_SIZE,
  newCoin,
  PORTFOLIO_SIZE,
  type PublicKey,
  quoteBuy,
  readCoins,
  TOKEN_ACCOUNT_SIZE,
} from "percolean-sdk";
import { useCallback, useRef, useState } from "react";
import { useLaunchpad, useTrader } from "@/chain/reads";
import { useSend } from "@/chain/send";
import { type Costs, LaunchForm, type LaunchOrder } from "@/components/LaunchForm";
import { Terms } from "@/components/Terms";
import { IDLE, type Sending } from "@/components/types";
import { Notice } from "@/components/ui";
import { useAccount } from "@/components/Wallet";
import { compactCoins, percent, sol } from "@/lib/format";
import { IS_OPEN, NOT_OPEN } from "@/lib/network";
import { sidesOf } from "@/lib/orders";
import { termsOf } from "@/lib/rows";

/// The accounts that a launch creates, in bytes: mint, name, coin, its two vaults, market, the vault's portfolio, and the
/// creator's own coins with a first buy.
const ACCOUNTS = [82, 607, COIN_SIZE, TOKEN_ACCOUNT_SIZE, TOKEN_ACCOUNT_SIZE, MARKET_SIZE, PORTFOLIO_SIZE];
const METAPLEX = 10_000_000;
const SIGNATURE = 5_000;

/// What the address of the coin is made from, for this creator, and the way to another one.
function useSalt(at: Addresses | undefined, creator: PublicKey | null): { salt?: Uint8Array; draw?: () => void } {
  const [drawn, setDrawn] = useState<{ creator: PublicKey; salt: Uint8Array }>();
  if (!at || !creator) return {};
  const draw = () => setDrawn({ creator, salt: actions.freshSalt(at, creator) });
  if (!drawn?.creator.equals(creator)) draw();
  return { salt: drawn?.salt, draw };
}

export function Launch() {
  const pad = useLaunchpad();
  const trader = useTrader();
  const send = useSend();
  const router = useRouter();
  const { connection } = useConnection();
  const { publicKey } = useWallet();
  const { busy, connect } = useAccount();
  const { salt, draw } = useSalt(pad.data?.at, publicKey);
  const [sending, setSending] = useState<Sending>(IDLE);
  // An empty account pays for 128 bytes.
  const rent = useQuery({
    queryKey: ["rent"],
    queryFn: async () => (await connection.getMinimumBalanceForRentExemption(0)) / 128,
    staleTime: Infinity,
  });
  const kept = useRef<{ picture: Blob; text: string; uri: string }>(undefined);

  const costsOf = useCallback(
    (tier: number, firstBuy: bigint): Costs => {
      const costs: Costs = { lines: [], pays: 0n };
      if (!pad.data) return costs;
      const { lines } = costs;
      const { at, config } = pad.data;
      let state = newCoin(at, config, tier);
      if (firstBuy > 0n) {
        const q = quoteBuy(state, amountFor(state.coin, firstBuy));
        if ("error" in q) {
          costs.problem = `Enter a ${q.error === 1020 ? "larger" : "smaller"} first buy`;
        } else {
          state = q.state;
          lines.push({ name: "You get", value: `${compactCoins(q.out)} (${percent(Number(q.out / 1_000_000n) / 1e9, false)})` });
          const { longs, shorts } = sidesOf(state);
          const most = longs.room < shorts.room ? longs.room : shorts.room;
          lines.push({ name: "Longs and shorts that fit at the start", value: `${sol(most)} each` });
          lines.push({ name: "Fee", value: sol(q.fee) });
          costs.pays += q.pays;
        }
      }
      if (rent.data) {
        const accounts = firstBuy > 0n ? [...ACCOUNTS, TOKEN_ACCOUNT_SIZE] : ACCOUNTS;
        const network = BigInt(Math.ceil(accounts.reduce((sum, bytes) => sum + (bytes + 128) * rent.data, METAPLEX + SIGNATURE)));
        lines.push({ name: "Network cost", value: sol(network) });
        costs.pays += network;
      }
      return costs;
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
    const answer = await fetch("/api/coin", { method: "POST", body: form }).catch(() => undefined);
    const { uri, message } = ((await answer?.json().catch(() => undefined)) ?? {}) as { uri?: string; message?: string };
    if (!answer?.ok || !uri) throw new Error(message ?? "Could not store the picture. Try again.");
    kept.current = { picture, text: written, uri };
    return uri;
  }

  async function onLaunch(order: LaunchOrder) {
    if (!pad.data || !publicKey || !salt) return;
    const { at, config } = pad.data;
    const { tier, firstBuy, text } = order;
    const mint = at.mint(publicKey, salt);
    const page = `/coin/${mint.toBase58()}`;
    setSending({ step: "storing" });
    // The last try can have gone through after this page has stopped to wait for it.
    if (sending.step === "failed" && sending.signature) {
      const [coin] = await readCoins(connection, at, [mint]).catch(() => []);
      if (coin) return router.push(page);
    }
    let uri: string;
    try {
      uri = await store(order);
    } catch (problem) {
      setSending({ step: "failed", message: problem instanceof Error ? problem.message : "Could not store the picture. Try again." });
      return;
    }
    const first = firstBuy > 0n ? amountFor(newCoin(at, config, tier).coin, firstBuy) : undefined;
    const coin = { creator: publicKey, salt, tier, name: text.name, symbol: text.symbol, uri, firstBuy: first };
    const launched = await send(setSending, () => actions.launch(at, config, coin), `${text.name} is launched.`);
    if (launched) router.push(page);
  }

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
        plate={pad.data && publicKey && salt ? pad.data.at.mint(publicKey, salt).toBase58() : "percolean"}
        onOther={draw}
        connected={!!publicKey}
        connecting={busy}
        onConnect={connect}
        wallet={trader.data?.lamports}
        costsOf={costsOf}
        sending={sending}
        onLaunch={onLaunch}
      >
        {pad.data && <Terms lines={termsOf(pad.data.config)} />}
      </LaunchForm>
    </>
  );
}
