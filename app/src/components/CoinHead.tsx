import type { ReactNode } from "react";
import { dollars, figure, percent, shortAddress, sol } from "@/lib/format";
import type { Links } from "@/lib/launch";
import { explorerAddress } from "@/lib/network";
import { raydiumSwap } from "@/lib/site";
import { Plate } from "./Plate";
import { filled, type CoinRow } from "./types";
import { Away, Copy, toneOf } from "./ui";

/// Who the coin is, what it is worth, and the market for longs and shorts, which the plate shows as well.
export function CoinHead({ coin: c, usd, pool, description, links, mutable, trades }: {
  coin: CoinRow;
  /// What one SOL costs in dollars, if known.
  usd?: number;
  /// The address of the coin's pool on Raydium.
  pool: string;
  description?: string;
  links?: Partial<Links>;
  /// The creator can still change the name and the picture.
  mutable?: boolean;
  trades: number;
}) {
  const part = (some: bigint, all: bigint) => (
    <>
      {figure(some)} <span className="text-[0.9375rem] font-medium text-ink-3">of {sol(all)}</span>
    </>
  );
  const side = (s: CoinRow["longs"]) => part(s.open, s.open + s.room);
  return (
    <section aria-label={c.name} className={`grid items-center gap-x-5 gap-y-5 sm:gap-x-10 sm:gap-y-4 ${HEAD}`}>
      <div className="group sm:row-span-2">
        <Plate
          address={c.mint}
          symbol={c.symbol}
          picture={c.picture}
          sold={c.sold}
          longs={filled(c.longs)}
          shorts={filled(c.shorts)}
          closed={c.closed}
          fresh
          label={`The plate of ${c.name}: ${percent(c.sold, false)} painted`}
        />
      </div>
      <div className="min-w-0 sm:self-end">
        <h1 className="break-words font-display text-[clamp(2.25rem,1.6rem+3vw,3.5rem)] leading-none">{c.name}</h1>
        <p className="num mt-3 flex flex-wrap items-baseline gap-x-3 gap-y-1 text-[1.875rem] font-semibold leading-none sm:mt-4">
          {sol(c.value)}
          {usd !== undefined && <span className="text-[1.125rem] font-medium text-ink-3">{dollars(c.value, usd)}</span>}
          <span className={`text-[1.125rem] ${toneOf(c.change)}`}>{percent(c.change)}</span>
        </p>
      </div>
      <div className="col-span-2 min-w-0 sm:col-span-1 sm:col-start-2 sm:self-start">
        <p className="num flex flex-wrap gap-x-4 gap-y-1 text-ink-3">
          <span className="font-semibold text-ink-2">{c.symbol}</span>
          <Copy value={c.mint}>{shortAddress(c.mint)}</Copy>
          {links?.website && <Away href={links.website}>Website</Away>}
          {links?.x && <Away href={links.x}>X</Away>}
          {links?.telegram && <Away href={links.telegram}>Telegram</Away>}
        </p>
        {mutable && <p className="mt-1 leading-snug text-warn">The creator can still change the name and the picture.</p>}
        {description && <p className="mt-3 max-w-[60ch] break-words leading-snug text-ink-2">{description}</p>}
        <dl className="mt-4 grid max-w-sm grid-cols-2 gap-x-6 gap-y-3">
          {c.closed ? (
            <Fact name="Longs and shorts">Closed</Fact>
          ) : (
            <>
              <Fact name="Shorts" tone="text-down">
                {side(c.shorts)}
              </Fact>
              <Fact name="Longs" tone="text-up">
                {side(c.longs)}
              </Fact>
            </>
          )}
          {c.stage === "curve" && <Fact name="On the curve">{part(c.raised, c.goal)}</Fact>}
          {c.stage === "raydium" && (
            <Fact name="On Raydium">
              <Away href={raydiumSwap(c.mint)}>Swap</Away> <Away href={explorerAddress(pool)}>{shortAddress(pool)}</Away>
            </Fact>
          )}
          {(c.stage === "waiting" || c.stage === "pool") && <Fact name="Curve">Sold out</Fact>}
          <Fact name="Trades">{trades.toLocaleString("en-US")}</Fact>
        </dl>
      </div>
    </section>
  );
}

/// The plate, and what stands beside it. The page has the same columns while it waits for the coin.
export const HEAD = "grid-cols-[8.5rem_minmax(0,1fr)] sm:grid-cols-[14rem_minmax(0,1fr)] xl:grid-cols-[17rem_minmax(0,1fr)]";

function Fact({ name, tone = "", children }: { name: string; tone?: string; children: ReactNode }) {
  return (
    <div>
      <dt className="text-[0.9375rem] text-ink-3">{name}</dt>
      <dd className={`num text-[1.125rem] font-semibold leading-snug ${tone}`}>{children}</dd>
    </div>
  );
}
