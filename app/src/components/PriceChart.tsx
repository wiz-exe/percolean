"use client";

import { useMemo, useState } from "react";
import { ticks } from "@/lib/candles";
import { figure } from "@/lib/format";
import { useWidth } from "./hooks";
import { INTERVALS, type Candle, type Interval } from "./types";
import { Tabs } from "./ui";

/// A price that somebody has to know, such as the entry.
export interface Level {
  name: string;
  value: number;
  tone?: "warn";
}

const HEIGHT = 340;
const AXIS = 62; // for the values, at the right
const TOP = 12;
const BOTTOM = 28; // for the times
const VOLUME = 44;
const NARROWEST = 9; // pixels for a candle, so that hollow and filled ones differ
const LENGTHS = (Object.keys(INTERVALS) as Interval[]).map((i) => ({ value: i, label: i }));

/// Writes values in SOL with the same decimals, as many as these marks need: 27.5, 28.0, 28.5. `more` is for values between the marks.
function writerFor(marks: readonly number[], more = 0): (value: number) => string {
  const digits = Math.max(0, ...marks.map((mark) => String(mark).split(".")[1]?.length ?? 0)) + more;
  return (value) => value.toLocaleString("en-US", { minimumFractionDigits: digits, maximumFractionDigits: digits });
}
const traded = (sol: number) => figure(BigInt(Math.round(sol * 1e9)));

function clock(time: number, interval: Interval, long = false): string {
  const day = { month: "short", day: "numeric" } as const;
  const hour = { hour: "2-digit", minute: "2-digit", hourCycle: "h23" } as const;
  return new Date(time * 1000).toLocaleString("en-US", long ? { ...day, ...hour } : interval === "1d" ? day : hour);
}

/// Candles of what all coins are worth, painted in cobalt as everything on a plate: a rising one is hollow, a falling one is
/// filled. Pointer or arrow keys read one candle.
export function PriceChart({ candles, interval, onInterval, levels = [], waiting }: {
  /// In SOL, oldest first.
  candles: Candle[];
  interval: Interval;
  onInterval: (interval: Interval) => void;
  levels?: Level[];
  /// The first answer is not there yet.
  waiting?: boolean;
}) {
  const [frame, width] = useWidth<HTMLDivElement>();
  const [at, setAt] = useState<number>();

  const plot = Math.max(width - AXIS, 10);
  const shown = useMemo(() => candles.slice(-Math.max(10, Math.floor(plot / NARROWEST))), [candles, plot]);
  const slot = plot / Math.max(shown.length, 24);
  const body = Math.max(5, Math.min(13, Math.round(slot * 0.62)));

  const range = useMemo(() => {
    if (shown.length === 0) return undefined;
    let low = Math.min(...shown.map((c) => c.low));
    let high = Math.max(...shown.map((c) => c.high));
    const seen = high - low || high * 0.02;
    // A level near the candles belongs into the picture. One far away would flatten them.
    for (const { value } of levels) {
      if (value > low - seen && value < high + seen) {
        low = Math.min(low, value);
        high = Math.max(high, value);
      }
    }
    const air = (high - low || high * 0.02) * 0.08;
    return { low: Math.max(0, low - air), high: high + air, volume: Math.max(...shown.map((c) => c.volume)) };
  }, [shown, levels]);

  const floor = HEIGHT - BOTTOM;
  const base = floor - VOLUME - 8;
  const y = (value: number) => (range ? base - ((value - range.low) / (range.high - range.low)) * (base - TOP) : 0);
  const x = (i: number) => (i + 0.5) * slot;
  const read = at !== undefined && at < shown.length ? shown[at] : undefined;
  const near = levels.filter((l) => range && l.value >= range.low && l.value <= range.high);
  const marks = range ? ticks(range.low, range.high) : [];
  const [write, fine] = [writerFor(marks), writerFor(marks, 1)];
  const label = range && `Value of all coins in SOL, ${shown.length} candles of ${interval}, now ${fine(shown.at(-1)!.close)}.`;

  return (
    <div>
      <div className="flex items-center justify-between gap-4 pb-2">
        <p className="num truncate text-[0.9375rem] text-ink-3" aria-live="off">
          {read && (
            <>
              <span className="mr-3">{clock(read.time, interval, true)}</span>
              <Read name="Open" value={fine(read.open)} />
              <Read name="High" value={fine(read.high)} />
              <Read name="Low" value={fine(read.low)} />
              <Read name="Close" value={fine(read.close)} />
              <Read name="Traded" value={traded(read.volume)} />
            </>
          )}
        </p>
        <Tabs
          label="Length of a candle"
          className="flex-none"
          options={LENGTHS}
          value={interval}
          onChange={(i) => {
            setAt(undefined);
            onInterval(i);
          }}
        />
      </div>

      <div ref={frame} className="relative" style={{ height: HEIGHT }}>
        {waiting && <p className="absolute inset-0 flex items-center justify-center text-ink-3">Reading the trades</p>}
        {!waiting && range && width > 0 && (
          <svg
            width={width}
            height={HEIGHT}
            role="img"
            tabIndex={0}
            aria-label={`${label} The arrow keys read single candles.`}
            className="block touch-pan-y select-none"
            onPointerMove={(e) => {
              const i = Math.floor((e.clientX - e.currentTarget.getBoundingClientRect().left) / slot);
              setAt(i >= 0 && i < shown.length ? i : undefined);
            }}
            onPointerLeave={() => setAt(undefined)}
            onBlur={() => setAt(undefined)}
            onKeyDown={(e) => {
              const last = shown.length - 1;
              if (e.key === "ArrowLeft") setAt(Math.max(0, (at ?? last + 1) - 1));
              else if (e.key === "ArrowRight") setAt(Math.min(last, (at ?? last - 1) + 1));
              else if (e.key === "Escape") setAt(undefined);
              else return;
              e.preventDefault();
            }}
          >
            {marks.map((value) => (
              <g key={value}>
                <line x1={0} x2={plot} y1={y(value)} y2={y(value)} stroke="var(--color-line)" />
                {near.every((l) => Math.abs(y(l.value) - y(value)) > 15) && (
                  <text x={plot + 8} y={y(value) + 4} className="num fill-ink-3 text-[13px]">
                    {write(value)}
                  </text>
                )}
              </g>
            ))}
            <text x={width} y={HEIGHT - 6} textAnchor="end" className="fill-ink-3 text-[13px]">
              SOL
            </text>
            {read && <line x1={x(at!)} x2={x(at!)} y1={TOP} y2={floor} stroke="var(--color-line-strong)" />}
            {shown.map((c, i) => {
              const up = c.close >= c.open;
              const top = y(Math.max(c.open, c.close));
              const height = Math.max(y(Math.min(c.open, c.close)) - top, 0);
              const middle = Math.round(x(i));
              const left = middle - body / 2;
              const volume = c.volume > 0 ? Math.max((c.volume / range.volume) * VOLUME, 1) : 0;
              return (
                <g key={c.time}>
                  {volume > 0 && <rect x={left} y={floor - volume} width={body} height={volume} fill="var(--color-pale)" />}
                  <line x1={middle} x2={middle} y1={y(c.high)} y2={y(c.low)} stroke="var(--color-cobalt)" strokeWidth={1.25} />
                  {height < 1.5 ? (
                    <path d={`M${left} ${top + height / 2}h${body}`} stroke="var(--color-cobalt)" strokeWidth={1.5} />
                  ) : (
                    <rect
                      x={left + 0.6}
                      y={top}
                      width={body - 1.2}
                      height={height}
                      rx={1}
                      fill={up ? "var(--color-glaze)" : "var(--color-cobalt)"}
                      stroke="var(--color-cobalt)"
                      strokeWidth={1.25}
                    />
                  )}
                </g>
              );
            })}
            {near.map((l) => {
              const color = l.tone === "warn" ? "var(--color-warn)" : "var(--color-ink-2)";
              return (
                <g key={l.name}>
                  <line x1={0} x2={plot} y1={y(l.value)} y2={y(l.value)} stroke={color} strokeWidth={1.5} strokeDasharray="6 4" />
                  <text
                    x={4}
                    y={y(l.value) - 6}
                    fill={color}
                    stroke="var(--color-wall)"
                    strokeWidth={4}
                    paintOrder="stroke"
                    className="text-[13px] font-semibold"
                  >
                    {l.name}
                  </text>
                  <text x={plot + 8} y={y(l.value) + 4} fill={color} className="num text-[13px] font-semibold">
                    {fine(l.value)}
                  </text>
                </g>
              );
            })}
            {[0, Math.floor(shown.length / 2), shown.length - 1]
              .filter((i, n, all) => all.indexOf(i) === n && (n === 0 || (i - all[n - 1]) * slot > 60))
              .map((i, n) => (
                <text
                  key={i}
                  x={n === 0 ? 0 : x(i)}
                  y={HEIGHT - 6}
                  textAnchor={n === 0 ? "start" : "middle"}
                  className="num fill-ink-3 text-[13px]"
                >
                  {clock(shown[i].time, interval)}
                </text>
              ))}
          </svg>
        )}
      </div>
    </div>
  );
}

function Read({ name, value }: { name: string; value: string }) {
  return (
    <span className="mr-3 hidden sm:inline">
      {name} <span className="font-semibold text-ink">{value}</span>
    </span>
  );
}
