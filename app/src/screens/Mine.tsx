"use client";

import { actions, type CoinState, equityOf, marginsOf, PublicKey, readDesk, sizeIn, sold, venues } from "percolean-sdk";
import { useMemo, useState } from "react";
import { useConnection } from "@solana/wallet-adapter-react";
import { hasMoved, useAbout, useCoins, useEntries, useHoldings, useLaunchpad, usePools, useTrader } from "@/chain/reads";
import { latestSlot } from "@/chain/latest";
import { useSend } from "@/chain/send";
import { useStored } from "@/components/hooks";
import { Portfolio } from "@/components/Portfolio";
import type { Sending } from "@/components/types";
import { BUTTON } from "@/components/ui";
import { useAccount } from "@/components/Wallet";
import { sol } from "@/lib/format";
import { IS_OPEN } from "@/lib/network";
import { feesOf, freeOf, positionRow } from "@/lib/orders";

/// The portfolio of the connected wallet.
export function Mine() {
  const { address, busy, connect } = useAccount();
  if (address && IS_OPEN) return <Open key={address} />;
  return (
    <>
      <h1 className="font-display text-[clamp(2.5rem,2rem+2vw,3.5rem)] leading-none">Portfolio</h1>
      {IS_OPEN ? (
        <button type="button" onClick={connect} disabled={busy} className={`${BUTTON.primary} mt-8 h-12 px-8 text-[1.0625rem]`}>
          {busy ? "Connecting" : "Connect wallet"}
        </button>
      ) : (
        <p className="mt-8 text-ink-2">There is nothing to show before the first coin is on mainnet.</p>
      )}
    </>
  );
}

function Open() {
  const { connection } = useConnection();
  const pad = useLaunchpad();
  const coins = useCoins();
  const trader = useTrader();
  const entries = useEntries(trader.data);
  const mints = useMemo(() => coins.data?.map(({ coin }) => coin.mint.toBase58()), [coins.data]);
  const held = useHoldings(mints);
  const about = useAbout(mints);
  const send = useSend();
  const [slippage] = useStored("percolean:slippage", 200);
  const [sending, setSending] = useState<Record<string, Sending>>({});
  const show = (what: string) => (now: Sending) => setSending((all) => ({ ...all, [what]: now }));

  const states = useMemo(() => new Map(coins.data?.map((state) => [state.coin.mint.toBase58(), state])), [coins.data]);
  const { account, user } = trader.data ?? {};
  const isMine = ({ coin }: CoinState, mint: string) =>
    (held.data?.[mint] ?? 0n) > 0n || (!!user && coin.creator.equals(user)) || (!!account && sizeIn(account, coin.marketId) !== 0n);
  const pools = usePools([...states].flatMap(([mint, state]) => (hasMoved(state) && isMine(state, mint) ? [mint] : [])));
  const painted = (mint: string) => Number(sold(states.get(mint)!.coin)) / 10_000;

  const balance = trader.data &&
    account && { equity: equityOf(account), used: marginsOf(account).initial, free: freeOf(account), wallet: trader.data.lamports };
  const positions =
    trader.data && about
      ? [...trader.data.mints].flatMap(([id, key]) => {
          const mint = key.toBase58();
          const state = states.get(mint);
          const row = state && positionRow(about(mint), trader.data.account, state, entries[String(id)], pools[mint] ?? null);
          return row ? [{ ...row, sold: painted(mint) }] : [];
        })
      : undefined;
  const holdings =
    held.data && about && mints
      ? mints
          .filter((mint) => (held.data[mint] ?? 0n) > 0n)
          .map((mint) => {
            const amount = held.data[mint];
            // what backs longs and shorts now comes back, and it is not about a sale in this moment
            const sale = venues.sellAt({ ...states.get(mint)!, cash: 1n << 60n }, pools[mint] ?? null, amount);
            return { ...about(mint), sold: painted(mint), coins: amount, worth: "error" in sale ? 0n : sale.paid };
          })
          .sort((a, b) => (b.worth > a.worth ? 1 : b.worth < a.worth ? -1 : 0))
      : undefined;
  const launched =
    about && coins.data && trader.data && pad.data
      ? coins.data
          .filter(({ coin }) => coin.creator.equals(trader.data.user))
          .map((state) => {
            const mint = state.coin.mint.toBase58();
            const fees = feesOf(pad.data.at, { state, trader: trader.data, raydium: pools[mint] ?? null });
            return { ...about(mint), sold: painted(mint), fees };
          })
      : undefined;

  const failed = coins.isError || trader.isError || held.isError;
  return (
    <Portfolio
      balance={balance}
      positions={positions}
      holdings={holdings}
      launched={launched}
      foreign={!!trader.data && trader.data.foreign.length > 0}
      failed={failed}
      onRetry={() => void Promise.all([coins.refetch(), trader.refetch(), held.refetch()])}
      sending={sending}
      onDeposit={async (amount) => {
        if (!pad.data || !trader.data) return false;
        return send(show("money"), () => actions.deposit(pad.data.at, trader.data, amount), `Deposited ${sol(amount)}.`);
      }}
      onWithdraw={async (amount) => {
        if (!pad.data || !trader.data) return false;
        return send(show("money"), () => actions.withdraw(pad.data.at, trader.data, amount), `Withdrew ${sol(amount)}.`);
      }}
      onClose={async (position) => {
        if (!pad.data || !user) return false;
        const { at } = pad.data;
        const close = async () => {
          const desk = await readDesk(connection, at, new PublicKey(position.mint), user, latestSlot());
          return actions.close(at, desk, { slippageBps: BigInt(slippage) });
        };
        return send(show(`close ${position.mint}`), close, `Closed ${position.name} ${position.side} ${sol(position.size)}.`);
      }}
      onClaim={async ({ mint, fees }) => {
        const state = states.get(mint);
        if (!pad.data || !trader.data || !state) return false;
        const claim = () => actions.claimCreator(pad.data.at, state, trader.data, pools[mint] ?? null);
        return send(show(`claim ${mint}`), claim, `Claimed ${sol(fees)}.`);
      }}
    />
  );
}
