"use client";

import { catchError } from "next/error";
import { actions, type Desk, PublicKey, sizeIn } from "percolean-sdk";
import { useCallback, useMemo, useState } from "react";
import { type Seat, useAbout, useEntries, useLaunchpad, useSeat, useTape, useTimes, useUsd } from "@/chain/reads";
import { useSend } from "@/chain/send";
import { isIncomplete } from "@/chain/tape";
import { CoinHead, HEAD } from "@/components/CoinHead";
import { useNow, useStored } from "@/components/hooks";
import { Position } from "@/components/Position";
import { type Level, PriceChart } from "@/components/PriceChart";
import { ButtonText, Sent } from "@/components/Sent";
import { type Order, TradePanel } from "@/components/TradePanel";
import { Trades } from "@/components/Trades";
import { type CoinName, IDLE, type Interval, isBusy, type Sending } from "@/components/types";
import { Bone, BUTTON, Notice, NotYours } from "@/components/ui";
import { Plate } from "@/components/Plate";
import { useAccount } from "@/components/Wallet";
import { candlesOf } from "@/lib/candles";
import { compactCoins, sol } from "@/lib/format";
import { explorerAddress } from "@/lib/network";
import { actionOf, answer, apartOf, feesOf, freeOf, mostFor, partOf, positionRow, tableOf } from "@/lib/orders";
import { inSol, pointsOf, rowOf, tradesOf } from "@/lib/rows";

/// The page of one coin: what it is, its price, its trades, and the panel to trade it.
export function Coin({ mint }: { mint: string }) {
  const pad = useLaunchpad();
  const seat = useSeat(mint);
  const mints = useMemo(() => [mint], [mint]);
  const about = useAbout(mints)?.(mint);
  const usd = useUsd();
  const { address } = useAccount();
  const created = seat.data?.state.coin.createdSlot;
  const slots = useMemo(() => (created === undefined ? undefined : [created]), [created]);
  const timeOf = useTimes(slots);
  const launched = created === undefined ? undefined : timeOf(created);

  const row = seat.data && about && pad.data ? rowOf(seat.data.state, about, pad.data.config, launched) : undefined;
  const trader = seat.data?.desk?.trader;
  const entry = useEntries(trader)[String(seat.data?.state.coin.marketId)];
  const position =
    about && trader && seat.data ? positionRow(about, trader.account, seat.data.state, entry, seat.data.raydium) : undefined;
  // here and not in the position, because what came of closing it has to stay when it is gone
  const [closing, setClosing] = useState<Sending>(IDLE);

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
      {about &&
        seat.data?.desk?.foreign.map((lost) => (
          <div key={lost.toBase58()} className="mb-8">
            <NotYours symbol={lost.toBase58() === mint ? about.symbol : "SOL"} />
          </div>
        ))}
      <div className="grid grid-cols-1 items-start gap-x-12 gap-y-10 lg:grid-cols-[minmax(0,1fr)_21.5rem]">
        {row && about && seat.data ? (
          <CoinHead
            coin={row}
            usd={usd}
            pool={seat.data.state.coin.pool.toBase58()}
            description={about.description}
            links={about.links}
            mutable={about.mutable}
            trades={Number(seat.data.state.coin.seq)}
          />
        ) : (
          <Waiting />
        )}
        <div className="space-y-5 lg:col-start-2 lg:row-span-3 lg:row-start-1">
          {seat.data && <Move seat={seat.data} waits={row?.stage === "waiting"} />}
          {position && seat.data?.desk ? (
            <Held seat={seat.data} position={position} sending={closing} onSending={setClosing} />
          ) : (
            closing.step === "done" && (
              <div className="tile">
                <Sent sending={closing} />
              </div>
            )
          )}
          {seat.data && about && row && (
            <Panel
              seat={seat.data}
              name={about}
              leverage={row.leverage}
              apart={position ? undefined : apartOf(seat.data.state, seat.data.raydium)}
              onBegin={() => !isBusy(closing) && setClosing(IDLE)}
            />
          )}
          {seat.data?.desk && address === seat.data.state.coin.creator.toBase58() && <Fees desk={seat.data.desk} />}
        </div>
        <Apart>
          <History
            mint={mint}
            count={seat.data?.state.coin.seq}
            launched={launched}
            you={address}
            position={position}
            start={row && inSol(row.value) / (1 + row.change)}
            elsewhere={row?.stage === "raydium"}
          />
        </Apart>
      </div>
    </>
  );
}

function Waiting() {
  return (
    <div className={`grid items-center gap-x-5 sm:gap-x-10 ${HEAD}`}>
      <Plate sold={0} />
      <div>
        <Bone className="h-10 w-48" />
        <Bone className="mt-5 h-7 w-28" />
      </div>
    </div>
  );
}

/// The curve is sold out. The keeper makes the pool on Raydium within seconds, and if he does not, anybody can.
function Move({ seat: { state, desk }, waits }: { seat: Seat; waits: boolean }) {
  const { address, busy, connect } = useAccount();
  const pad = useLaunchpad();
  const send = useSend();
  const [sending, setSending] = useState<Sending>(IDLE);
  const move = () => {
    if (!address) return connect();
    if (!pad.data || !desk) return;
    const { at, config } = pad.data;
    void send(setSending, () => actions.migrate(at, config, state, desk.trader.user), "The coin is on Raydium.");
  };
  // what came of it stays when the coin has moved
  if (!waits && sending.step !== "done") return null;
  return (
    <section aria-label="Move to Raydium" className="tile">
      {waits && (
        <>
          <p className="leading-snug">The curve is sold out. Next the coin moves to Raydium. Who sends it there gets 0.01 SOL.</p>
          <button
            type="button"
            onClick={move}
            disabled={busy || isBusy(sending) || (!!address && !desk)}
            className={`${BUTTON.plain} mt-4 w-full`}
          >
            <ButtonText sending={sending}>Move to Raydium</ButtonText>
          </button>
        </>
      )}
      <Sent sending={sending} className={waits ? "mt-3" : ""} />
    </section>
  );
}

/// Buy, sell, long and short.
function Panel({ seat: { state, raydium, desk }, name, leverage, apart, onBegin }: {
  seat: Seat;
  name: CoinName;
  leverage: number;
  /// Not if the position above it says so already.
  apart?: string;
  /// The user begins something new, so older results can go.
  onBegin: () => void;
}) {
  const { address, busy, connect } = useAccount();
  const pad = useLaunchpad();
  const send = useSend();
  const [sending, setSending] = useState<Sending>(IDLE);
  // The last buy with the move behind it has nearly as many steps as a transaction may have, and a wallet can add some of its own. If it
  // was sent and has failed, the next one goes without the move.
  const [alone, setAlone] = useState(false);
  const table = useMemo(() => tableOf(name.symbol, state, raydium, desk), [name.symbol, state, raydium, desk]);
  const quote = useCallback((order: Order) => answer(table, order), [table]);
  const { symbol } = name;

  async function onSend(order: Order) {
    const { plan, lines } = answer(table, order);
    if (!plan || !desk || !pad.data) return false;
    onBegin();
    const first = lines[0]?.value;
    const done = {
      buy: `Bought about ${first}.`,
      sell: `Sold ${compactCoins(order.amount)} ${symbol} for about ${first}.`,
      long: `Long ${first} is open.`,
      short: `Short ${first} is open.`,
    }[order.action];
    const { at, config } = pad.data;
    const only = () => actionOf(at, desk, plan);
    if (plan.kind !== "buy" || !plan.last || alone) return send(setSending, only, done);
    const show = (now: Sending) => {
      setSending(now);
      if (now.step === "failed" && now.signature) setAlone(true);
    };
    return send(show, () => actionOf(at, desk, plan, config), done, only);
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
        return free > 0n ? `Balance ${sol(free)}, wallet ${sol(table.lamports)}` : `Wallet ${sol(table.lamports)}`;
      }}
      max={(action, x) => (desk ? mostFor(table, action, x) : undefined)}
      apart={apart}
      quote={quote}
      sending={sending}
      onClear={() => setSending(IDLE)}
      onSend={onSend}
    />
  );
}

/// The open position in this coin.
function Held({ seat: { state, desk }, position, sending, onSending }: {
  seat: Seat;
  position: NonNullable<ReturnType<typeof positionRow>>;
  sending: Sending;
  onSending: (sending: Sending) => void;
}) {
  const pad = useLaunchpad();
  const send = useSend();
  const [slippage] = useStored("percolean:slippage", 200);
  return (
    <Position
      position={position}
      sending={sending}
      onClose={async (share) => {
        if (!pad.data || !desk) return false;
        const quantity = partOf(sizeIn(desk.trader.account, state.coin.marketId), share);
        const side = position.side === "long" ? "Long" : "Short";
        const done = share >= 100 ? `${side} closed. The money is in your portfolio.` : `${side} is ${share}% smaller.`;
        return send(onSending, () => actions.close(pad.data.at, desk, { quantity, slippageBps: BigInt(slippage) }), done);
      }}
    />
  );
}

/// What the creator can take out now. Only he sees it.
function Fees({ desk }: { desk: Desk }) {
  const pad = useLaunchpad();
  const send = useSend();
  const [sending, setSending] = useState<Sending>(IDLE);
  const fees = pad.data ? feesOf(pad.data.at, desk) : 0n;
  const claim = () => {
    if (!pad.data) return;
    const { at } = pad.data;
    void send(setSending, () => actions.claimCreator(at, desk.state, desk.trader, desk.raydium), `Claimed ${sol(fees)}.`);
  };
  return (
    <section aria-label="Your fees" className="tile">
      <div className="flex items-center justify-between gap-4">
        <p>
          <span className="block text-[0.9375rem] text-ink-3">Your fees</span>
          <span className="num text-[1.375rem] font-semibold leading-tight">{sol(fees)}</span>
        </p>
        <button type="button" onClick={claim} disabled={fees === 0n || isBusy(sending)} className={`${BUTTON.plain} !h-10`}>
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

/// Whatever is wrong with the history, the panel to sell stays.
const Apart = catchError(function Broken(_: object, { reset }) {
  return (
    <Notice tone="error" onRetry={reset}>
      The price and the trades cannot be shown.
    </Notice>
  );
});

function History({ mint, count, launched, you, position, start, elsewhere }: {
  mint: string;
  /// The trades that the coin has counted itself.
  count?: bigint;
  launched?: number;
  you?: string;
  position?: { entry?: bigint; liquidation?: bigint };
  /// The value of all coins at the launch, in SOL.
  start?: number;
  /// The coin is traded on Raydium as well.
  elsewhere: boolean;
}) {
  const tape = useTape(mint, count);
  const pad = useLaunchpad();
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
    const value = tape.data?.older ? first.value : (start ?? first.value);
    return candlesOf(points, interval, { time: first.time, value, volume: 0 }, now);
  }, [points, interval, now, start, tape.data?.older]);
  const { entry, liquidation } = position ?? {};
  const levels = useMemo(() => {
    const at = (name: string, value: bigint | undefined, tone?: "warn"): Level[] => {
      return value === undefined ? [] : [{ name, value: inSol(value), tone }];
    };
    return [...at("Entry", entry), ...at("Liquidation", liquidation, "warn")];
  }, [entry, liquidation]);
  const isCut = tape.data && isIncomplete(tape.data);
  const missing = pad.data && isCut ? explorerAddress(pad.data.at.coin(new PublicKey(mint)).toBase58()) : undefined;
  // An empty list is the truth only if the coin has counted none.
  const isWaiting = trades?.length === 0 && count !== 0n && !tape.more && !missing;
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
        <Trades
          trades={isWaiting ? undefined : trades}
          you={you}
          onMore={tape.more}
          loading={tape.loading}
          missing={missing}
          elsewhere={elsewhere}
        />
      </div>
    </>
  );
}
