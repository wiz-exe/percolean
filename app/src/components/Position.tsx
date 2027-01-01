"use client";

import { useState } from "react";
import { change, compactCoins, exact, percent, signedSol, sol } from "@/lib/format";
import { ButtonText, Sent } from "./Sent";
import { EARLY, IDLE, isBusy, type PositionRow, type Sending } from "./types";
import { BUTTON, Choice, DOT, Line, toneOf } from "./ui";

const SHARES = [25, 50, 100].map((share) => ({ value: share, label: `${share}%` }));

/// The user's position in the coin of this page.
export function Position({ position: p, sending = IDLE, onClose }: {
  position: PositionRow;
  sending?: Sending;
  /// `share` in percent.
  onClose: (share: number) => Promise<boolean>;
}) {
  const [share, setShare] = useState(100);
  const busy = isBusy(sending);
  return (
    <section aria-label="Your position" className="tile">
      <div className="flex items-start justify-between gap-4">
        <div>
          <p className="num text-[1.125rem] font-semibold">
            <span aria-hidden className={`${DOT} ${p.side === "long" ? "bg-up" : "bg-down"}`} />
            {p.side === "long" ? "Long" : "Short"} {sol(p.size)}
          </p>
          <p className="num text-[0.9375rem] text-ink-3" title={exact(p.coins)}>
            {compactCoins(p.coins)} {p.symbol}
          </p>
        </div>
        {p.gain !== undefined && (
          <p className={`num text-right text-[1.375rem] font-semibold leading-tight ${toneOf(p.gain)}`}>{signedSol(p.gain)}</p>
        )}
      </div>
      <div className="mt-3">
        <Line name="Entry" value={p.entry === undefined ? "Unknown" : sol(p.entry)} />
        <Line
          name="Liquidation"
          tone={p.liquidation === undefined ? undefined : "warn"}
          value={p.liquidation === undefined ? "None" : `${sol(p.liquidation)} (${percent(change(p.now, p.liquidation))})`}
        />
        <p className="mt-1 text-[0.9375rem] leading-snug text-ink-3">{EARLY}</p>
        {p.apart && <p className="mt-2 text-[0.9375rem] leading-snug text-ink-2">{p.apart}</p>}
      </div>
      <div className="mt-3 flex gap-2">
        <Choice label="Share to close" className="flex-1" options={SHARES} value={share} onChange={setShare} disabled={busy} />
        <button type="button" disabled={busy} onClick={() => void onClose(share)} className={`${BUTTON.plain} !h-10 min-w-24`}>
          <ButtonText sending={sending}>Close</ButtonText>
        </button>
      </div>
      <Sent sending={sending} className="mt-3" />
    </section>
  );
}
