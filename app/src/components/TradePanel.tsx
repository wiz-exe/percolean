"use client";

import { useMemo, useState } from "react";
import { parseCoins, parseSol, plainCoins, plainSol } from "@/lib/format";
import { useStored } from "./hooks";
import { ButtonText, Sent } from "./Sent";
import { IDLE, isBusy, type Receipt, type Sending } from "./types";
import { BUTTON, Choice, INPUT, Line, LINK } from "./ui";

export type Action = "buy" | "sell" | "long" | "short";

export interface Order {
  action: Action;
  /// Coins to sell. Otherwise lamports: what a buy costs with its fee, or the margin of a long or a short.
  amount: bigint;
  /// Only for a long and a short.
  leverage: number;
  /// How much worse than now the result may be, in bps.
  slippage: number;
}

/// The answer to an order that is typed in. `order` is what would be sent: the vault may have less room than asked for.
export interface Quote extends Receipt {
  order: Order;
}

const ACTIONS = [
  { value: "buy", label: "Buy", tone: "up" },
  { value: "sell", label: "Sell", tone: "down" },
  { value: "long", label: "Long", tone: "up" },
  { value: "short", label: "Short", tone: "down" },
] as const;
/// SOL for a buy, and for the margin of a long or a short.
const SUMS = { spot: ["0.1", "0.5", "1"], perp: ["0.01", "0.05", "0.1"] };
const SHARES = [25, 50, 100];
const SLIPPAGES = [50, 100, 200, 500];

/// Spot and perp trades of one coin: one amount, one button. `quote` answers at once from numbers that the page has already read.
export function TradePanel({
  symbol,
  leverage: most,
  connected,
  connecting,
  onConnect,
  funds,
  max,
  apart,
  quote,
  sending = IDLE,
  onClear,
  onSend,
  start = "buy",
}: {
  symbol: string;
  /// The coin's highest leverage.
  leverage: number;
  connected: boolean;
  connecting?: boolean;
  onConnect: () => void;
  /// One line about what the user has for this action.
  funds: (action: Action) => string | undefined;
  /// The largest amount for this action. Undefined while unknown.
  max: (action: Action, leverage: number) => bigint | undefined;
  /// That the price for longs and shorts is not the coin's, and why it stands still if it does.
  apart?: string;
  quote: (order: Order) => Quote;
  sending?: Sending;
  /// The user begins something new, so the result of the last order can go.
  onClear?: () => void;
  /// True when it is confirmed.
  onSend: (order: Order) => Promise<boolean>;
  start?: Action;
}) {
  const [action, setAction] = useState<Action>(start);
  const [text, setText] = useState("");
  const [last, setLast] = useState<{ text: string; pays: bigint }>();
  const [chosen, setLeverage] = useState(most);
  const [slippage, setSlippage] = useStored("percolean:slippage", 200);
  const [showSlippage, setShowSlippage] = useState(false);

  const perp = action === "long" || action === "short";
  const leverage = Math.min(chosen, most);
  const amount = (action === "sell" ? parseCoins : parseSol)(text);
  const answer = useMemo(
    () => (amount === undefined ? undefined : quote({ action, amount, leverage, slippage })),
    [quote, action, amount, leverage, slippage],
  );
  const offer = answer?.offer;
  // Who wants the last coins of the curve can type in far more than they cost. If somebody else is faster, all of it would buy something
  // else, and a second click is quick.
  const pays = answer?.pays;
  if (pays === undefined && last) {
    setLast(undefined);
    if (last.text === text && action === "buy") setText(plainSol(last.pays));
  } else if (pays !== undefined && (last?.text !== text || last.pays !== pays)) {
    setLast({ text, pays });
  }
  const limit = connected ? max(action, leverage) : undefined;
  const busy = isBusy(sending);
  const up = action === "buy" || action === "long";
  const name = ACTIONS.find((a) => a.value === action)!.label;
  const have = connected ? funds(action) : undefined;

  function pick(next: Action) {
    // SOL and coins are different units, so the number does not move between them.
    if ((next === "sell") !== (action === "sell")) setText("");
    setAction(next);
    onClear?.();
  }

  async function submit() {
    if (!connected) return onConnect();
    if (!answer || answer.blocked || busy) return;
    if (await onSend(answer.order)) setText("");
  }

  return (
    <form
      className="tile"
      onSubmit={(e) => {
        e.preventDefault();
        void submit();
      }}
    >
      <Choice label="What to do" options={ACTIONS} value={action} onChange={pick} disabled={busy} />

      <div className="mt-5 flex items-baseline justify-between gap-3 text-[0.9375rem]">
        <label htmlFor="amount" className="font-semibold">
          {perp ? "Margin" : "Amount"}
        </label>
        {have && <span className="num text-right text-ink-3">{have}</span>}
      </div>
      <div className="relative">
        <input
          id="amount"
          inputMode="decimal"
          autoComplete="off"
          value={text}
          placeholder="0"
          disabled={busy}
          aria-invalid={amount === undefined && /[1-9]/.test(text)}
          onChange={(e) => setText(e.target.value.replace(/[^\d.,]/g, ""))}
          className={`${INPUT} num h-14 pr-20 font-semibold ${sizeOf(text)}`}
        />
        <span className="pointer-events-none absolute bottom-3 right-0 max-w-[4.5rem] truncate text-ink-3">
          {action === "sell" ? symbol : "SOL"}
        </span>
      </div>
      <div className="mt-3 grid grid-cols-4 gap-2">
        {action === "sell"
          ? SHARES.map((share) => (
              <button
                key={share}
                type="button"
                disabled={busy || !limit}
                onClick={() => limit && setText(plainCoins((limit * BigInt(share)) / 100n))}
                className={`${BUTTON.small} num px-1 ${share === 100 ? "col-span-2" : ""}`}
              >
                {share}%
              </button>
            ))
          : (
            <>
              {SUMS[perp ? "perp" : "spot"].map((sum) => (
                <button key={sum} type="button" disabled={busy} onClick={() => setText(sum)} className={`${BUTTON.small} num px-1`}>
                  {sum}
                </button>
              ))}
              <button
                type="button"
                disabled={busy || !limit}
                onClick={() => limit && setText(plainSol(limit))}
                className={`${BUTTON.small} px-1`}
              >
                Max
              </button>
            </>
          )}
      </div>

      {perp && (
        <Choice
          label="Leverage"
          className="mt-4"
          options={Array.from({ length: most }, (_, i) => ({ value: i + 1, label: `${i + 1}x` }))}
          value={leverage}
          onChange={setLeverage}
          disabled={busy}
        />
      )}
      {perp && apart && <p className="mt-4 text-[0.9375rem] leading-snug text-ink-2">{apart}</p>}

      {answer && answer.lines.length > 0 && (
        <div className="mt-4">
          {answer.lines.map((l) => (
            <Line key={l.name} {...l} />
          ))}
        </div>
      )}
      {answer?.route && <p className="mt-2 text-[0.9375rem] leading-snug text-ink-3">{answer.route}</p>}
      {answer?.note && <p className="mt-2 text-[0.9375rem] leading-snug text-warn">{answer.note}</p>}
      {offer && (
        <button
          type="button"
          disabled={busy}
          onClick={() => setText((action === "sell" ? plainCoins : plainSol)(offer.amount))}
          className={`${BUTTON.small} num mt-2`}
        >
          {offer.label}
        </button>
      )}

      <button
        type="submit"
        disabled={busy || connecting || (connected && (!answer || !!answer.blocked))}
        className={`${!connected ? BUTTON.primary : up ? BUTTON.up : BUTTON.down} mt-4 h-12 w-full text-[1.0625rem]`}
      >
        <ButtonText sending={sending}>
          {!connected ? (connecting ? "Connecting" : "Connect wallet") : (answer?.blocked ?? (perp ? `${name} ${leverage}x` : name))}
        </ButtonText>
      </button>
      <Sent sending={sending} className="mt-3" />

      <div className="mt-3 text-[0.9375rem] text-ink-3">
        <button type="button" aria-expanded={showSlippage} onClick={() => setShowSlippage(!showSlippage)} className={LINK}>
          Slippage {slippage / 100}%
        </button>
        {showSlippage && (
          <Choice
            label="Slippage"
            className="mt-2"
            options={SLIPPAGES.map((bps) => ({ value: bps, label: `${bps / 100}%` }))}
            value={slippage}
            onChange={setSlippage}
          />
        )}
      </div>
    </form>
  );
}

/// A long number still has to fit into the field.
const sizeOf = (text: string) => (text.length > 13 ? "text-[1.375rem]" : text.length > 9 ? "text-[1.75rem]" : "text-[2.125rem]");
