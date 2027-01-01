"use client";

import Link from "next/link";
import { useState, type ReactNode } from "react";
import { change, compactCoins, exact, parseSol, percent, plainSol, signedSol, sol } from "@/lib/format";
import { Plate } from "./Plate";
import { ButtonText, Sent } from "./Sent";
import { EARLY, IDLE, isBusy, type CoinName, type PositionRow, type Sending } from "./types";
import { Bone, BUTTON, DOT, INPUT, Notice, NotYours, toneOf } from "./ui";

export interface Balance {
  equity: bigint;
  /// What the open positions need.
  used: bigint;
  /// What can be withdrawn or used for another position.
  free: bigint;
  wallet: bigint;
}

/// A coin with as much of its plate as is painted.
export interface Held extends CoinName {
  sold: number;
}

export interface Holding extends Held {
  coins: bigint;
  /// What they would bring now, after the fee.
  worth: bigint;
}

export interface Launched extends Held {
  /// What the creator can claim now.
  fees: bigint;
}

export type Placed = PositionRow & Held;

/// Everything of one user: one balance for all perp positions, the coins he holds, the coins he launched.
export function Portfolio({
  balance,
  positions,
  holdings,
  launched,
  foreign,
  failed,
  onRetry,
  sending = {},
  onDeposit,
  onWithdraw,
  onClose,
  onClaim,
}: {
  /// Undefined until the first answer.
  balance?: Balance;
  positions?: Placed[];
  holdings?: Holding[];
  launched?: Launched[];
  /// The user's token account for SOL belongs to somebody else.
  foreign?: boolean;
  failed?: boolean;
  onRetry?: () => void;
  /// By what is being sent: "money", "close <mint>" or "claim <mint>".
  sending?: Record<string, Sending | undefined>;
  onDeposit: (amount: bigint) => Promise<boolean>;
  onWithdraw: (amount: bigint) => Promise<boolean>;
  onClose: (position: Placed) => Promise<boolean>;
  onClaim: (coin: Launched) => Promise<boolean>;
}) {
  // a position that is closed has no row that could say so
  const closed = positions
    ? Object.entries(sending).filter(([what]) => what.startsWith("close ") && !positions.some(({ mint }) => what === `close ${mint}`))
    : [];
  return (
    <>
      <h1 className="font-display text-[clamp(2.5rem,2rem+2vw,3.5rem)] leading-none">Portfolio</h1>
      {failed && (
        <div className="mt-6">
          <Notice tone="error" onRetry={onRetry}>
            Could not read the chain.{balance ? " These numbers may be old." : ""}
          </Notice>
        </div>
      )}
      {foreign && (
        <div className="mt-6">
          <NotYours symbol="SOL" />
        </div>
      )}
      <div className="mt-8 grid grid-cols-1 items-start gap-10 md:grid-cols-[minmax(0,1fr)_21rem]">
        <div>
          <dl className="grid grid-cols-3 gap-4">
            <Figure name="Equity" value={balance?.equity} />
            <Figure name="In use" value={balance?.used} />
            <Figure name="Free" value={balance?.free} />
          </dl>
          <Part
            title="Positions"
            note={positions && positions.length > 1 ? "All positions share this balance." : undefined}
            empty="No open positions."
            rows={positions}
          >
            {(rows) => (
              <ul>
                {rows.map((p) => (
                  <Row key={p.mint} coin={p} sending={sending[`close ${p.mint}`]} button="Close" onClick={() => void onClose(p)}>
                    <p className="num flex flex-wrap gap-x-3 font-semibold">
                      <span>
                        <span aria-hidden className={`${DOT} ${p.side === "long" ? "bg-up" : "bg-down"}`} />
                        {p.side === "long" ? "Long" : "Short"} {sol(p.size)}
                      </span>
                      {p.gain !== undefined && <span className={toneOf(p.gain)}>{signedSol(p.gain)}</span>}
                    </p>
                    <p className="num text-[0.9375rem] text-ink-3" title={EARLY}>
                      {p.liquidation === undefined
                        ? "No liquidation"
                        : `Liquidation ${sol(p.liquidation)} (${percent(change(p.now, p.liquidation))})`}
                    </p>
                    {p.apart && <p className="mt-1 text-[0.9375rem] text-ink-2">{p.apart}</p>}
                  </Row>
                ))}
              </ul>
            )}
          </Part>
          {closed.map(([what, now]) => (
            <Sent key={what} sending={now ?? IDLE} className="mt-3" />
          ))}
        </div>
        <Money balance={balance} sending={sending.money} onDeposit={onDeposit} onWithdraw={onWithdraw} />
      </div>

      <Part title="Coins" empty="No coins." rows={holdings}>
        {(rows) => (
          <ul className="grid grid-cols-3 gap-x-5 gap-y-8 pt-6 sm:grid-cols-5 sm:gap-x-8 lg:grid-cols-7">
            {rows.map((h) => (
              <li key={h.mint}>
                <Link href={`/coin/${h.mint}`} className="group block text-center">
                  <Plate address={h.mint} symbol={h.symbol} picture={h.picture} sold={h.sold} />
                  <span className="mt-2.5 block text-balance break-words font-display text-[1.25rem] leading-[1.1]">{h.name}</span>
                  <span className="num block font-semibold">{sol(h.worth)}</span>
                  <span className="num block text-[0.9375rem] text-ink-3" title={exact(h.coins)}>
                    {compactCoins(h.coins)}
                  </span>
                </Link>
              </li>
            ))}
          </ul>
        )}
      </Part>

      {launched && launched.length > 0 && (
        <Part title="Launched" empty="" rows={launched}>
          {(rows) => (
            <ul>
              {rows.map((c) => (
                <Row
                  key={c.mint}
                  coin={c}
                  sending={sending[`claim ${c.mint}`]}
                  button="Claim"
                  disabled={c.fees === 0n}
                  onClick={() => void onClaim(c)}
                >
                  <p className="num font-semibold">{sol(c.fees)}</p>
                  <p className="text-[0.9375rem] text-ink-3">Fees</p>
                </Row>
              ))}
            </ul>
          )}
        </Part>
      )}
    </>
  );
}

function Figure({ name, value }: { name: string; value?: bigint }) {
  return (
    <div>
      <dt className="text-ink-3">{name}</dt>
      <dd className="num text-[clamp(1.25rem,0.8rem+1.7vw,1.875rem)] font-semibold leading-tight">
        {value === undefined ? <Bone className="mt-2 h-6 w-20" /> : sol(value)}
      </dd>
    </div>
  );
}

function Money({ balance, sending = IDLE, onDeposit, onWithdraw }: {
  balance?: Balance;
  sending?: Sending;
  onDeposit: (amount: bigint) => Promise<boolean>;
  onWithdraw: (amount: bigint) => Promise<boolean>;
}) {
  const [text, setText] = useState("");
  const [way, setWay] = useState<"in" | "out">("in");
  const amount = parseSol(text);
  const busy = isBusy(sending);
  const send = async (to: "in" | "out") => {
    if (amount === undefined) return;
    setWay(to);
    if (await (to === "in" ? onDeposit : onWithdraw)(amount)) setText("");
  };
  return (
    <form className="tile" onSubmit={(e) => e.preventDefault()}>
      <div className="flex items-baseline justify-between gap-3 text-[0.9375rem]">
        <label htmlFor="money" className="font-semibold">
          Amount
        </label>
        {balance && <span className="num text-right text-ink-3">Wallet {sol(balance.wallet)}</span>}
      </div>
      <div className="relative">
        <input
          id="money"
          inputMode="decimal"
          autoComplete="off"
          placeholder="0"
          value={text}
          disabled={busy}
          aria-invalid={amount === undefined && /[1-9]/.test(text)}
          onChange={(e) => setText(e.target.value.replace(/[^\d.,]/g, ""))}
          className={`${INPUT} num h-14 pr-16 text-[2.125rem] font-semibold`}
        />
        <span className="pointer-events-none absolute bottom-3 right-0 text-ink-3">SOL</span>
      </div>
      {/* the page shows three digits, and with those alone nobody could take out all of it at once */}
      <button
        type="button"
        onClick={() => balance && setText(plainSol(balance.free))}
        disabled={busy || !balance?.free}
        className={`${BUTTON.small} mt-3`}
      >
        All that is free
      </button>
      <div className="mt-4 grid grid-cols-2 gap-2.5">
        <button
          type="button"
          onClick={() => void send("in")}
          disabled={busy || !balance || amount === undefined || amount > balance.wallet}
          className={BUTTON.primary}
        >
          <ButtonText sending={way === "in" ? sending : IDLE}>Deposit</ButtonText>
        </button>
        <button
          type="button"
          onClick={() => void send("out")}
          disabled={busy || !balance || amount === undefined || amount > balance.free}
          className={BUTTON.plain}
        >
          <ButtonText sending={way === "out" ? sending : IDLE}>Withdraw</ButtonText>
        </button>
      </div>
      {balance && amount !== undefined && amount > balance.wallet && amount > balance.free && (
        <p className="mt-3 text-[0.9375rem] leading-snug text-ink-3">More than the wallet and the free balance hold.</p>
      )}
      <Sent sending={sending} className="mt-3" />
    </form>
  );
}

function Part<T>({ title, note, empty, rows, children }: {
  title: string;
  note?: string;
  empty: string;
  rows?: T[];
  children: (rows: T[]) => ReactNode;
}) {
  return (
    <section className="mt-12">
      <div className="flex flex-wrap items-baseline gap-x-4">
        <h2 className="font-display text-[1.75rem] leading-tight">{title}</h2>
        {note && <p className="text-[0.9375rem] text-ink-3">{note}</p>}
      </div>
      {!rows ? <Bone className="mt-5 h-6 w-48" /> : rows.length === 0 ? <p className="pt-3 text-ink-3">{empty}</p> : children(rows)}
    </section>
  );
}

function Row({ coin, children, button, disabled, onClick, sending = IDLE }: {
  coin: Held;
  children: ReactNode;
  button: string;
  disabled?: boolean;
  onClick: () => void;
  sending?: Sending;
}) {
  return (
    <li className="border-b border-line py-4">
      <div className="flex items-center gap-3 sm:gap-4">
        <Link href={`/coin/${coin.mint}`} aria-label={coin.name} className="group w-14 flex-none sm:w-16">
          <Plate address={coin.mint} symbol={coin.symbol} picture={coin.picture} sold={coin.sold} />
        </Link>
        <div className="min-w-0 flex-1 sm:flex sm:items-center sm:gap-6">
          <Link
            href={`/coin/${coin.mint}`}
            className="block break-words font-display text-[1.375rem] leading-[1.1] hover:text-cobalt-bright sm:w-40 sm:flex-none"
          >
            {coin.name}
          </Link>
          <div className="min-w-0 leading-snug">{children}</div>
        </div>
        <button type="button" onClick={onClick} disabled={disabled || isBusy(sending)} className={`${BUTTON.small} flex-none px-4`}>
          <ButtonText sending={sending}>{button}</ButtonText>
        </button>
      </div>
      <Sent sending={sending} className="mt-2" />
    </li>
  );
}
