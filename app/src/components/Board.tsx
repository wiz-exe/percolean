"use client";

import Link from "next/link";
import { useMemo, useState, type ReactNode } from "react";
import { age, dollars, figure, percent, sol } from "@/lib/format";
import { IS_OPEN } from "@/lib/network";
import { SITE_TAGLINE } from "@/lib/site";
import { useNow } from "./hooks";
import { Plate } from "./Plate";
import { filled, type CoinRow } from "./types";
import { Bone, BUTTON, INPUT, Notice, Tabs, toneOf } from "./ui";

const openOf = (c: CoinRow) => c.longs.open + c.shorts.open;
const ORDERS = [
  { value: "new", label: "New", by: (a: CoinRow, b: CoinRow) => (b.launched ?? 0) - (a.launched ?? 0) },
  { value: "value", label: "Value", by: (a: CoinRow, b: CoinRow) => Number(b.value - a.value) },
  { value: "open", label: "Open positions", by: (a: CoinRow, b: CoinRow) => Number(openOf(b) - openOf(a)) },
] as const;

const WALL = "grid grid-cols-2 gap-x-5 gap-y-9 sm:grid-cols-3 sm:gap-x-8 md:grid-cols-4 lg:grid-cols-5";

/// All coins as plates on a wall.
export function Board({ coins, usd, failed, onRetry, retrying }: {
  /// Newest first. Undefined until the first answer.
  coins?: CoinRow[];
  /// What one SOL costs in dollars, if known.
  usd?: number;
  failed?: boolean;
  onRetry?: () => void;
  retrying?: boolean;
}) {
  const now = useNow();
  const [order, setOrder] = useState<(typeof ORDERS)[number]["value"]>("new");
  const [search, setSearch] = useState("");

  const shown = useMemo(() => {
    const text = search.trim().toLowerCase();
    const found = (coins ?? []).filter(
      (c) => !text || c.name.toLowerCase().includes(text) || c.symbol.toLowerCase().includes(text) || c.mint.toLowerCase() === text,
    );
    // The list comes in the order of the launches, so equal coins keep it.
    return found.sort(ORDERS.find((o) => o.value === order)!.by);
  }, [coins, search, order]);

  return (
    <>
      <div className="grid grid-cols-1 items-center gap-10 pb-12 pt-6 lg:grid-cols-[minmax(0,1fr)_31rem] lg:pb-14 lg:pt-2">
        <div>
          <h1 className="font-display text-[clamp(2.75rem,1.6rem+4.4vw,4.5rem)] leading-[1.02]">{SITE_TAGLINE}</h1>
          <Link href="/launch" className={`${BUTTON.primary} mt-8 h-12 px-8 text-[1.0625rem]`}>
            Launch a coin
          </Link>
        </div>
        <Large coin={useMemo(() => largest(coins), [coins])} usd={usd} empty={coins?.length === 0} />
      </div>

      {failed && (
        <div className="pb-8">
          <Notice tone="error" onRetry={onRetry} retrying={retrying}>
            Could not read the chain.{coins ? " These numbers may be old." : ""}
          </Notice>
        </div>
      )}

      {coins?.length !== 0 && (
        <div className="flex flex-wrap items-end gap-x-8 gap-y-4 pb-8">
          <Tabs label="Order" options={ORDERS} value={order} onChange={setOrder} />
          <input
            type="search"
            value={search}
            onChange={(e) => setSearch(e.target.value)}
            placeholder="Name, symbol or address"
            aria-label="Search coins"
            className={`${INPUT} h-9 sm:ml-auto sm:w-60`}
          />
        </div>
      )}

      <ul className={WALL}>
        {!coins && !failed && Array.from({ length: 10 }, (_, i) => (
          <li key={i}>
            <Plate sold={0} />
            <Bone className="mx-auto mt-5 h-5 w-24" />
          </li>
        ))}
        {shown.map((c) => (
          // The padding leaves room for the shadow: what is skipped while it is out of sight is also cut at its edge.
          <li key={c.mint} className="-mx-4 px-4 [contain-intrinsic-size:auto_17rem] [content-visibility:auto]">
            <Hung coin={c} usd={usd} now={now} />
          </li>
        ))}
      </ul>
      {coins && coins.length > 0 && shown.length === 0 && <p className="py-10 text-ink-2">No coin has this name, symbol or address.</p>}
    </>
  );
}

const plateOf = ({ mint: address, symbol, picture, sold, longs, shorts, closed }: CoinRow) => {
  return { address, symbol, picture, sold, longs: filled(longs), shorts: filled(shorts), closed };
};

/// One coin on the wall. The corners that a round plate leaves free hold what stands on its rim.
function Hung({ coin: c, usd, now }: { coin: CoinRow; usd?: number; now: number }) {
  return (
    <Link href={`/coin/${c.mint}`} className="group block text-center">
      <span className="relative block">
        <Plate {...plateOf(c)} />
        <Corner at="left-0 top-0" name="Leverage">
          {c.leverage}x
        </Corner>
        {!!(c.launched && now) && (
          <Corner at="right-0 top-0" name="Age">
            {age(now - c.launched)}
          </Corner>
        )}
        {c.shorts.open > 0n && (
          <Corner at="-bottom-1 left-0" name="Shorts in SOL" tone="text-down">
            {figure(c.shorts.open)}
          </Corner>
        )}
        {c.longs.open > 0n && (
          <Corner at="-bottom-1 right-0" name="Longs in SOL" tone="text-up">
            {figure(c.longs.open)}
          </Corner>
        )}
      </span>
      <span className="mt-3 block text-balance break-words font-display text-[1.5rem] leading-[1.1]">{c.name}</span>
      <span className="num mt-0.5 flex justify-center gap-x-2.5 font-semibold">
        {sol(c.value)}
        <span className={toneOf(c.change)}>{percent(c.change)}</span>
      </span>
      {usd !== undefined && <span className="num block text-[0.9375rem] leading-snug text-ink-3">{dollars(c.value, usd)}</span>}
    </Link>
  );
}

function Corner({ at, name, tone = "text-ink-3", children }: { at: string; name: string; tone?: string; children: ReactNode }) {
  return (
    <span className={`num absolute text-[0.875rem] leading-none ${tone} ${at}`} title={name}>
      <span className="sr-only">{name} </span>
      {children}
    </span>
  );
}

/// The coin with the most open longs and shorts, else the one that is worth the most.
function largest(coins?: CoinRow[]): CoinRow | undefined {
  return coins?.reduce((a, b) => (openOf(b) > openOf(a) || (openOf(b) === openOf(a) && b.value > a.value) ? b : a), coins[0]);
}

/// One plate at full size beside the headline. With its words it also shows how the small ones are read.
function Large({ coin: c, usd, empty }: { coin?: CoinRow; usd?: number; empty?: boolean }) {
  if (!IS_OPEN) return <Plate address="percolean" sold={1} fresh className="mx-auto w-72 lg:w-full lg:max-w-[25rem]" />;
  if (empty) {
    return (
      <Link href="/launch" className="group mx-auto block w-72 text-center lg:w-[22rem]">
        <Plate address="percolean" sold={0}>
          <span aria-hidden>+</span>
        </Plate>
        <span className="mt-6 block text-ink-2">No coins yet. Launch the first one.</span>
      </Link>
    );
  }
  if (!c) return <Plate sold={0} className="mx-auto hidden max-w-[22rem] lg:block" />;
  return (
    <Link href={`/coin/${c.mint}`} className="group relative hidden lg:block">
      <Plate {...plateOf(c)} fresh className="mx-auto max-w-[23rem]" />
      <span className="absolute left-0 top-0 max-w-36 break-words font-display text-[1.75rem] leading-[1.05]">{c.name}</span>
      <span className="num absolute right-0 top-0 text-right font-semibold leading-snug">
        <span className="block text-[1.25rem]">{sol(c.value)}</span>
        <span className={toneOf(c.change)}>{percent(c.change)}</span>
        {usd !== undefined && <span className="block text-[0.9375rem] font-medium text-ink-3">{dollars(c.value, usd)}</span>}
      </span>
      <Side className="bottom-0 left-0 text-down" name="Shorts" side={c.shorts} />
      <Side className="bottom-0 right-0 text-right text-up" name="Longs" side={c.longs} />
    </Link>
  );
}

function Side({ className, name, side }: { className: string; name: string; side: CoinRow["longs"] }) {
  return (
    <span className={`num absolute leading-snug ${className}`}>
      <span className="block font-semibold">{name}</span>
      <span className="block text-[1.25rem] font-semibold">{figure(side.open)}</span>
      <span className="block text-[0.9375rem] text-ink-3">of {sol(side.open + side.room)}</span>
    </span>
  );
}
