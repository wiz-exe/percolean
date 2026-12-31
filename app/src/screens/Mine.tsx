"use client";

import { actions, equityOf, marginsOf, PublicKey, quoteSell, readDesk, sold } from "percolean-sdk";
import { useMemo, useState } from "react";
import { useConnection } from "@solana/wallet-adapter-react";
import { useAbout, useCoins, useEntries, useHoldings, useLaunchpad, useTrader } from "@/chain/reads";
import { useSend } from "@/chain/send";
import { useStored } from "@/components/hooks";
import { Portfolio } from "@/components/Portfolio";
import type { Sending } from "@/components/types";
import { BUTTON } from "@/components/ui";
import { useAccount } from "@/components/Wallet";
import { dollars } from "@/lib/format";
import { IS_OPEN } from "@/lib/network";
import { freeOf, positionRow } from "@/lib/orders";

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
  const painted = (mint: string) => Number(sold(states.get(mint)!.coin)) / 10_000;

  const balance = account && { equity: equityOf(account), used: marginsOf(account).initial, free: freeOf(account), wallet: trader.data?.usdc ?? 0n };
  const positions =
    trader.data && about
      ? [...trader.data.mints].flatMap(([id, key]) => {
          const mint = key.toBase58();
          const row = states.has(mint) && positionRow(about(mint), trader.data.account, id, entries[String(id)]);
          return row ? [{ ...row, sold: painted(mint) }] : [];
        })
      : undefined;
  const holdings =
    held.data && about && mints
      ? mints
          .filter((mint) => (held.data[mint] ?? 0n) > 0n)
          .map((mint) => {
            const amount = held.data[mint];
            const sale = quoteSell({ ...states.get(mint)!, cash: 1n << 60n }, amount);
            return { ...about(mint), sold: painted(mint), coins: amount, worth: "error" in sale ? 0n : sale.paid };
          })
          .sort((a, b) => (b.worth > a.worth ? 1 : b.worth < a.worth ? -1 : 0))
      : undefined;
  const launched =
    about && coins.data && user
      ? coins.data
          .filter(({ coin }) => coin.creator.equals(user))
          .map(({ coin }) => ({ ...about(coin.mint.toBase58()), sold: Number(sold(coin)) / 10_000, owed: coin.creatorOwed }))
      : undefined;

  const failed = coins.isError || trader.isError || held.isError;
  return (
    <Portfolio
      balance={balance}
      positions={positions}
      holdings={holdings}
      launched={launched}
      failed={failed}
      onRetry={() => void Promise.all([coins.refetch(), trader.refetch(), held.refetch()])}
      sending={sending}
      onDeposit={async (amount) => !!pad.data && !!trader.data && send(show("money"), () => actions.deposit(pad.data.at, trader.data, amount), `Deposited ${dollars(amount)}.`)}
      onWithdraw={async (amount) => !!pad.data && !!trader.data && send(show("money"), () => actions.withdraw(pad.data.at, trader.data, amount), `Withdrew ${dollars(amount)}.`)}
      onClose={async (position) => {
        if (!pad.data || !user) return false;
        const { at } = pad.data;
        const close = async () => actions.close(at, await readDesk(connection, at, new PublicKey(position.mint), user), { slippageBps: BigInt(slippage) });
        return send(show(`close ${position.mint}`), close, `Closed ${position.name} ${position.side} ${dollars(position.size)}.`);
      }}
      onClaim={async ({ mint, owed }) => {
        const state = states.get(mint);
        if (!pad.data || !trader.data || !state) return false;
        return send(show(`claim ${mint}`), () => actions.claimCreator(pad.data.at, state, trader.data), `Claimed ${dollars(owed)}.`);
      }}
    />
  );
}
