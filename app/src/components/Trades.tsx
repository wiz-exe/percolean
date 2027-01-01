"use client";

import { age, compactCoins, exact, shortAddress, sol } from "@/lib/format";
import { explorerTransaction } from "@/lib/network";
import { useNow } from "./hooks";
import type { TradeRow } from "./types";
import { Away, Bone, DOT, LINK } from "./ui";

const NAMES: Record<TradeRow["kind"], { name: string; up: boolean }> = {
  buy: { name: "Buy", up: true },
  sell: { name: "Sell", up: false },
  long: { name: "Long", up: true },
  short: { name: "Short", up: false },
  "close long": { name: "Close long", up: false },
  "close short": { name: "Close short", up: true },
};

/// Newest first. The mark tells which way the trade moved the price.
export function Trades({ trades, you, onMore, loading, missing, elsewhere }: {
  /// Undefined while the first ones are on their way.
  trades?: TradeRow[];
  you?: string;
  onMore?: () => void;
  loading?: boolean;
  /// Where all of them are, if some can be missing here.
  missing?: string;
  /// The coin is traded on Raydium as well.
  elsewhere?: boolean;
}) {
  const now = useNow();
  const end = (
    <>
      {onMore && (
        <button type="button" onClick={onMore} disabled={loading} className={`mt-4 text-ink-2 ${LINK}`}>
          {loading ? "Reading" : "Older trades"}
        </button>
      )}
      {missing && (
        <p className="mt-4 text-ink-3">
          Some trades can be missing here. The <Away href={missing}>explorer</Away> has all of them.
        </p>
      )}
      {elsewhere && <p className="mt-4 text-ink-3">Trades on Raydium are not in this list.</p>}
    </>
  );
  if (trades?.length === 0) return onMore || missing || elsewhere ? end : <p className="py-6 text-ink-3">No trades yet.</p>;
  return (
    <>
      <table className="num w-full table-fixed text-[0.9375rem]">
        <thead className="text-left text-ink-3">
          <tr>
            <th className="w-[32%] pb-2 font-medium sm:w-[20%]">Trade</th>
            <th className="pb-2 text-right font-medium">Amount</th>
            <th className="hidden pb-2 text-right font-medium sm:table-cell">Coins</th>
            <th className="pb-2 text-right font-medium">Value</th>
            <th className="hidden pb-2 text-right font-medium sm:table-cell">Who</th>
            <th className="w-12 pb-2 text-right font-medium">Age</th>
          </tr>
        </thead>
        <tbody>
          {trades?.map((t) => (
            <tr key={t.id} className="border-t border-line text-ink-2">
              <td className="py-1.5 text-ink">
                <span aria-hidden className={`${DOT} ${NAMES[t.kind].up ? "bg-up" : "bg-down"}`} />
                {NAMES[t.kind].name}
              </td>
              <td className="py-1.5 text-right font-semibold text-ink">{sol(t.money)}</td>
              <td className="hidden py-1.5 text-right sm:table-cell" title={exact(t.coins)}>
                {compactCoins(t.coins)}
              </td>
              <td className="py-1.5 text-right">{sol(t.value)}</td>
              <td className="hidden py-1.5 text-right sm:table-cell">{t.who === you ? "You" : shortAddress(t.who)}</td>
              <td className="py-1.5 text-right">
                <a
                  href={explorerTransaction(t.signature)}
                  target="_blank"
                  rel="noreferrer noopener"
                  title="Open in the explorer"
                  className={LINK}
                >
                  {now && t.time !== undefined ? age(now - t.time) : "tx"}
                </a>
              </td>
            </tr>
          ))}
        </tbody>
      </table>
      {!trades && Array.from({ length: 5 }, (_, i) => <Bone key={i} className="my-3 h-5" />)}
      {end}
    </>
  );
}
