"use client";

import { actions, sizeIn } from "percolean-sdk";
import { useCallback, useMemo, useState } from "react";
import { type Seat, useAbout, useEntries, useLaunchpad, useSeat, useTape, useTimes } from "@/chain/reads";
import { useSend } from "@/chain/send";
import { CoinHead } from "@/components/CoinHead";
import { useNow, useStored } from "@/components/hooks";
import { Position } from "@/components/Position";
import { type Level, PriceChart } from "@/components/PriceChart";
import { ButtonText, Sent } from "@/components/Sent";
import { type Order, TradePanel } from "@/components/TradePanel";
import { Trades } from "@/components/Trades";
import { type CoinName, IDLE, type Interval, isBusy, type Sending } from "@/components/types";
import { Bone, BUTTON, Notice } from "@/components/ui";
import { Plate } from "@/components/Plate";
import { useAccount } from "@/components/Wallet";
import { candlesOf } from "@/lib/candles";
import { compactCoins, dollars } from "@/lib/format";
import { actionOf, answer, freeOf, mostFor, partOf, positionRow, tableOf } from "@/lib/orders";
import { pointsOf, rowOf, tradesOf } from "@/lib/rows";

/// The page of one coin: what it is, its price, its trades, and the panel to trade it.
export function Coin({ mint }: { mint: string }) {
  const pad = useLaunchpad();
  const seat = useSeat(mint);
  const mints = useMemo(() => [mint], [mint]);
  const about = useAbout(mints)?.(mint);
  const { address } = useAccount();
  const created = seat.data?.state.coin.createdSlot;
  const slots = useMemo(() => (created === undefined ? undefined : [created]), [created]);
  const timeOf = useTimes(slots);
  const launched = created === undefined ? undefined : timeOf(created);

  const row = seat.data && about && pad.data ? rowOf(seat.data.state, about, pad.data.config, launched) : undefined;
  const trader = seat.data?.desk?.trader;
  const market = seat.data?.state.market?.marketId;
  const entry = useEntries(trader)[String(market)];
  const position = about && trader && market !== undefined ? positionRow(about, trader.account, market, entry) : undefined;

  if (seat.data === null) return <Notice>There is no coin of this launchpad at this address.</Notice>;
  return (
    <>
      {seat.isError && (
        <div className="mb-8">
          <Notice tone="error" onRetry={() => void seat.refetch()} retrying={seat.isFetching}>
            Could not read the chain.{seat.data ? " These numbers may be old." : ""}
          </Notice>
        </div>
      )}
      <div className="grid grid-cols-1 items-start gap-x-12 gap-y-10 lg:grid-cols-[minmax(0,1fr)_21.5rem]">
        {row && about ? <CoinHead coin={row} description={about.description} links={about.links} trades={Number(seat.data!.state.coin.seq)} /> : <Waiting />}
        <div className="space-y-5 lg:col-start-2 lg:row-span-3 lg:row-start-1">
          {position && seat.data?.desk && <Held seat={seat.data} position={position} />}
          {seat.data && about && row && <Panel seat={seat.data} name={about} leverage={row.leverage} />}
          {seat.data?.desk && address === seat.data.state.coin.creator.toBase58() && <Fees seat={seat.data} />}
        </div>
        <History mint={mint} launched={launched} you={address} position={position} start={row && Number(row.value) / 1e6 / (1 + row.change)} />
      </div>
    </>
  );
}

function Waiting() {
  return (
    <div className="grid grid-cols-[8.5rem_minmax(0,1fr)] items-center gap-x-5 sm:grid-cols-[14rem_minmax(0,1fr)] sm:gap-x-10 xl:grid-cols-[17rem_minmax(0,1fr)]">
      <Plate sold={0} />
      <div>
        <Bone className="h-10 w-48" />
        <Bone className="mt-5 h-7 w-28" />
      </div>
    </div>
  );
}

/// Buy, sell, long and short.
function Panel({ seat: { state, desk }, name, leverage }: { seat: Seat; name: CoinName; leverage: number }) {
  const { address, busy, connect } = useAccount();
  const pad = useLaunchpad();
  const send = useSend();
  const [sending, setSending] = useState<Sending>(IDLE);
  const table = useMemo(() => tableOf(name.symbol, state, desk), [name.symbol, state, desk]);
  const quote = useCallback((order: Order) => answer(table, order), [table]);
  const { symbol } = name;

  async function onSend(order: Order) {
    const { plan, lines } = answer(table, order);
    if (!plan || !desk || !pad.data) return false;
    const first = lines[0]?.value;
    const done = {
      buy: `Bought ${first}.`,
      sell: `Sold ${compactCoins(order.amount)} ${symbol} for ${first}.`,
      long: `Long ${first} is open.`,
      short: `Short ${first} is open.`,
    }[order.action];
    return send(setSending, () => actionOf(pad.data.at, desk, plan), done);
  }

  return (
    <TradePanel
      symbol={symbol}
      leverage={leverage}
      connected={!!address}
      connecting={busy || (!!address && !desk)}
      onConnect={connect}
      funds={(action) => {
        if (!desk) return undefined;
        if (action === "sell") return `You hold ${compactCoins(table.coins)} ${symbol}`;
        const free = action === "buy" ? 0n : freeOf(table.account);
        return free > 0n ? `Balance ${dollars(free)}, wallet ${dollars(table.usdc)}` : `Wallet ${dollars(table.usdc)}`;
      }}
      max={(action, x) => (desk ? mostFor(table, action, x) : undefined)}
      quote={quote}
      sending={sending}
      onClear={() => setSending(IDLE)}
      onSend={onSend}
    />
  );
}

/// The open position in this coin.
function Held({ seat: { state, desk }, position }: { seat: Seat; position: NonNullable<ReturnType<typeof positionRow>> }) {
  const pad = useLaunchpad();
  const send = useSend();
  const [sending, setSending] = useState<Sending>(IDLE);
  const [slippage] = useStored("percolean:slippage", 200);
  return (
    <Position
      position={position}
      sending={sending}
      onClose={async (share) => {
        if (!pad.data || !desk) return false;
        const quantity = partOf(sizeIn(desk.trader.account, state.coin.marketId), share);
        const side = position.side === "long" ? "Long" : "Short";
        return send(setSending, () => actions.close(pad.data.at, desk, { quantity, slippageBps: BigInt(slippage) }), share >= 100 ? `${side} closed.` : `${side} is ${share}% smaller.`);
      }}
    />
  );
}

/// What the creator can take out. Only he sees it.
function Fees({ seat: { state, desk } }: { seat: Seat }) {
  const pad = useLaunchpad();
  const send = useSend();
  const [sending, setSending] = useState<Sending>(IDLE);
  const owed = state.coin.creatorOwed;
  const claim = () => {
    if (pad.data && desk) void send(setSending, () => actions.claimCreator(pad.data.at, state, desk.trader), "Fees claimed.");
  };
  return (
    <section aria-label="Your fees" className="tile">
      <div className="flex items-center justify-between gap-4">
        <p>
          <span className="block text-[0.9375rem] text-ink-3">Your fees</span>
          <span className="num text-[1.375rem] font-semibold leading-tight">{dollars(owed)}</span>
        </p>
        <button type="button" onClick={claim} disabled={owed === 0n || isBusy(sending)} className={`${BUTTON.plain} !h-10`}>
          <ButtonText sending={sending}>Claim</ButtonText>
        </button>
      </div>
      <Sent sending={sending} className="mt-3" />
    </section>
  );
}

const HOUR = 3_600;
/// Candles that fill the picture for a coin of this age.
const fitting = (age: number): Interval => (age < 4 * HOUR ? "1m" : age < 24 * HOUR ? "5m" : age < 14 * 24 * HOUR ? "1h" : "1d");

function History({ mint, launched, you, position, start }: {
  mint: string;
  launched?: number;
  you?: string;
  position?: { entry?: bigint; liquidation?: bigint };
  /// The value of all coins at the launch, in dollars.
  start?: number;
}) {
  const tape = useTape(mint);
  const now = useNow();
  const [chosen, setChosen] = useState<Interval>();
  const events = tape.data?.events;
  const trades = useMemo(() => events && tradesOf(events), [events]);
  const points = useMemo(() => (events ? pointsOf(events) : []), [events]);
  const interval = chosen ?? fitting(launched && now ? now - launched : 0);
  const candles = useMemo(() => {
    const first = points[0];
    if (!first) return [];
    // Without its whole history the picture begins with the oldest trade that is known.
    return candlesOf(points, interval, { time: first.time, value: tape.data?.older ? first.value : (start ?? first.value), volume: 0 }, now);
  }, [points, interval, now, start, tape.data?.older]);
  const { entry, liquidation } = position ?? {};
  const levels = useMemo(() => {
    const at = (name: string, value: bigint | undefined, tone?: "warn"): Level[] => (value === undefined ? [] : [{ name, value: Number(value) / 1e6, tone }]);
    return [...at("Entry", entry), ...at("Liquidation", liquidation, "warn")];
  }, [entry, liquidation]);
  return (
    <>
      <PriceChart candles={candles} interval={interval} onInterval={setChosen} levels={levels} waiting={!events} />
      <div>
        {tape.isError && (
          <div className="mb-4">
            <Notice tone="error" onRetry={() => void tape.refetch()} retrying={tape.isFetching}>
              Could not read the trades.
            </Notice>
          </div>
        )}
        <Trades trades={trades} you={you} onMore={tape.more} loading={tape.loading} />
      </div>
    </>
  );
}
