"use client";

import { memo, useEffect, useId, useMemo, useState, type CSSProperties, type ReactNode } from "react";
import { type Cell, crackOf, type Plate as Painting, plateOf } from "@/lib/plate";

/// What a plate says besides its painting. All shares are from 0 to 1.
export interface PlateState {
  /// How much of the curve is sold. So much of the plate is painted, clockwise from the top, and the rest is a pale sketch.
  sold: number;
  /// The rim: longs down the right side, shorts down the left one. Both meet at the foot, which is the limit.
  longs?: number;
  shorts?: number;
  /// The market for longs and shorts is closed. The plate is broken and mended with gold.
  closed?: boolean;
  /// The gold edge of a coin that is sold out. Only a preview says it for itself.
  gilt?: boolean;
}

// The same painting stands on the wall and on top of the page, and the wall is drawn again with every new price.
const kept = new Map<string, Painting>();
function painting(address: string): Painting {
  const known = kept.get(address);
  if (known) return known;
  if (kept.size > 400) kept.clear();
  const made = plateOf(address);
  kept.set(address, made);
  return made;
}

const RIM = 95.6;
const at = (radius: number, angle: number) => {
  return `${(radius * Math.sin(angle)).toFixed(2)} ${(-radius * Math.cos(angle)).toFixed(2)}`;
};
const arc = (radius: number, from: number, to: number) =>
  `M${at(radius, from)}A${radius} ${radius} 0 ${Math.abs(to - from) > Math.PI ? 1 : 0} ${to > from ? 1 : 0} ${at(radius, to)}`;
/// Something that is open stays visible, however small.
const reach = (share: number) => 0.045 + (Math.PI - 0.09) * Math.min(1, Math.max(share, 0.02));

const AGAIN = 60_000; // ms
const TRIES = 5;

/// Whether the picture can be shown, and what to do when it cannot be loaded. It is tried again after a minute, because a gateway or a
/// network can be away for a while. What went wrong belongs to one picture, so that a new one gets its own chance.
function useTries(picture?: string): [isShown: boolean, onError: () => void] {
  const [failure, setFailure] = useState<{ picture?: string; times: number; waits: boolean }>();
  const last = failure?.picture === picture ? failure : undefined;
  useEffect(() => {
    if (!last?.waits || last.times >= TRIES) return;
    const timer = setTimeout(() => setFailure({ ...last, waits: false }), AGAIN);
    return () => clearTimeout(timer);
  }, [last]);
  return [picture !== undefined && !last?.waits, () => setFailure({ picture, times: (last?.times ?? 0) + 1, waits: true })];
}

/// The plate of a coin, as wide as its place. Without an address it is still plain white.
export const Plate = memo(function Plate({
  address,
  symbol = "",
  picture,
  sold,
  longs = 0,
  shorts = 0,
  closed,
  gilt = sold >= 1,
  fresh,
  label,
  children,
  className = "",
}: PlateState & {
  address?: string;
  symbol?: string;
  picture?: string;
  /// The painting appears stroke by stroke. For one large plate on a page.
  fresh?: boolean;
  /// What a screen reader says. Without it the plate is decoration beside a text.
  label?: string;
  /// Lies over the middle, such as a button for the picture.
  children?: ReactNode;
  className?: string;
}) {
  const [isShown, onError] = useTries(picture);
  const [there, setThere] = useState<string>();
  const id = useId();
  const seams = useMemo(() => (closed && address ? crackOf(address) : undefined), [closed, address]);
  return (
    <span className={`plate ${fresh ? "plate-fresh" : ""} ${className}`} role={label ? "img" : undefined} aria-label={label}>
      <svg viewBox="-100 -100 200 200" aria-hidden>
        <defs>
          <radialGradient id={`${id}glaze`} cx=".42" cy=".36" r=".72">
            <stop offset="0" stopColor="#fff" />
            <stop offset=".62" stopColor="#fbfdfe" />
            <stop offset="1" stopColor="#e8eff5" />
          </radialGradient>
          <linearGradient id={`${id}slope`} x1=".15" y1=".1" x2=".85" y2=".9">
            <stop offset="0" stopColor="#5d76a8" stopOpacity=".34" />
            <stop offset=".5" stopColor="#8fa4c8" stopOpacity=".07" />
            <stop offset="1" stopColor="#fff" stopOpacity=".95" />
          </linearGradient>
          <linearGradient id={`${id}edge`} x1=".15" y1=".1" x2=".85" y2=".9">
            <stop offset="0" stopColor="#fff" />
            <stop offset="1" stopColor="#8ba0c4" stopOpacity=".75" />
          </linearGradient>
          <linearGradient id={`${id}light`} x1="0" y1="0" x2="1" y2="1">
            <stop offset="0" stopColor="#fff" stopOpacity="0" />
            <stop offset=".45" stopColor="#fff" stopOpacity=".85" />
            <stop offset="1" stopColor="#fff" stopOpacity="0" />
          </linearGradient>
        </defs>
        <circle r="100" fill={`url(#${id}glaze)`} />
        {address && <Painted plate={painting(address)} id={id} sold={Math.min(1, Math.max(0, sold))} />}
        <circle r="52" fill="none" stroke={`url(#${id}slope)`} strokeWidth="9" />
        <circle r="99" fill="none" stroke={`url(#${id}edge)`} strokeWidth="2" />
        <circle r={RIM} fill="none" stroke="#d6e0eb" strokeWidth="3.6" />
        {longs > 0 && <path className="stroke-up" d={arc(RIM, 0.045, reach(longs))} fill="none" strokeWidth="4" />}
        {shorts > 0 && <path className="stroke-down" d={arc(RIM, -0.045, -reach(shorts))} fill="none" strokeWidth="4" />}
        {gilt && <circle r="99" fill="none" stroke="#b5872c" strokeWidth="2" />}
        <path d={arc(76, -1.25, -0.42)} fill="none" stroke={`url(#${id}light)`} strokeWidth="17" opacity=".45" />
      </svg>
      <span className="plate-well">
        <span className="plate-print">
          <span aria-hidden>{symbol.slice(0, 2)}</span>
          {isShown && (
            // Pictures come from this site's own routes, checked and small, so Next does not process them.
            // eslint-disable-next-line @next/next/no-img-element
            <img
              src={picture}
              alt=""
              loading="lazy"
              decoding="async"
              referrerPolicy="no-referrer"
              data-there={there === picture || undefined}
              onLoad={() => setThere(picture)}
              onError={onError}
            />
          )}
        </span>
        {children}
      </span>
      {seams && (
        <svg viewBox="-100 -100 200 200" aria-hidden fill="none" strokeLinejoin="round">
          <path d={seams} stroke="#8f6618" strokeWidth="2.8" />
          <path d={seams} stroke="#e6c06a" strokeWidth="1.2" />
        </svg>
      )}
    </span>
  );
});

/// Whole sectors only, so that no flower is cut. The thin rings run to the exact share.
function Painted({ plate, id, sold }: { plate: Painting; id: string; sold: number }) {
  const { sectors, cells, hand, band, rings } = plate;
  const done = Math.floor(sold * sectors + 1e-9);
  const two = cells[1] !== cells[0];
  const sector = (i: number) => (
    <use
      key={i}
      href={`#${id}${two ? i % 2 : 0}`}
      transform={`rotate(${(((i + 0.5) * 360) / sectors + hand[i].turn).toFixed(2)}) scale(${hand[i].scale.toFixed(4)})`}
      style={{ "--i": i } as CSSProperties}
    />
  );
  const all = Array.from({ length: sectors }, (_, i) => i);
  const part = (radius: number, share: number) => {
    return { strokeDasharray: `${(2 * Math.PI * radius * share).toFixed(2)} 700`, transform: "rotate(-90)" };
  };
  return (
    <>
      <defs>
        <Motif id={`${id}0`} cell={cells[0]} />
        {two && <Motif id={`${id}1`} cell={cells[1]} />}
      </defs>
      {sold < 1 && (
        <g className="plate-sketch">
          {band && <circle r={band[0]} fill="none" stroke="var(--band)" strokeWidth={band[1]} />}
          {rings.map(([r, width]) => <circle key={r} r={r} fill="none" stroke="var(--line)" strokeWidth={width} />)}
          {all.slice(done).map(sector)}
        </g>
      )}
      <g className="plate-paint">
        <g fill="none" stroke="var(--line)">
          {band && done > 0 && <circle r={band[0]} strokeWidth={band[1]} {...part(band[0], done / sectors)} />}
          {sold > 0 && rings.map(([r, width]) => <circle key={r} r={r} strokeWidth={width} {...part(r, sold)} />)}
        </g>
        {all.slice(0, done).map(sector)}
      </g>
    </>
  );
}

function Motif({ id, cell }: { id: string; cell: Cell }) {
  return (
    <g id={id}>
      <path fill="var(--pale)" d={cell.pale} />
      <path fill="var(--wash)" d={cell.wash} />
      <path fill="var(--line)" d={cell.line} />
      {cell.white && <path fill="#fbfdfe" d={cell.white} />}
    </g>
  );
}
