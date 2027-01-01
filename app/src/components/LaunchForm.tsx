"use client";

import { useState, type ReactNode } from "react";
import { parseSol } from "@/lib/format";
import { checkText, DESCRIPTION_LETTERS, EMPTY, type CoinText } from "@/lib/launch";
import { PictureField } from "./PictureField";
import { ButtonText, Sent } from "./Sent";
import { IDLE, isBusy, type ReceiptLine, type Sending } from "./types";
import { BUTTON, Choice, Field, INPUT, Line, LINK } from "./ui";

export interface LaunchOrder {
  text: CoinText;
  picture: Blob;
  /// 0, 1 or 2.
  tier: number;
  /// Lamports with the fee, 0 for none.
  firstBuy: bigint;
}

/// What a launch costs and gives.
export interface Costs {
  lines: ReceiptLine[];
  /// All that leaves the wallet, as far as it is known.
  pays: bigint;
  /// Why there can be no first buy of this size.
  problem?: string;
}

const HELP =
  "You buy before anybody else, in the same transaction. The money on the curve also backs the first longs and shorts: " +
  "the more there is, the more of them fit.";

/// The form on the left, the plate that comes out of it on the right.
export function LaunchForm({
  closed,
  tiers,
  plate,
  onOther,
  connected,
  connecting,
  onConnect,
  wallet,
  costsOf,
  sending = IDLE,
  onLaunch,
  children,
}: {
  /// Why nobody can launch now.
  closed?: string;
  /// The leverage of each tier, for example 2, 3, 5.
  tiers: readonly number[];
  /// The address that the coin will have, which decides what is painted on its plate.
  plate: string;
  /// Takes another address. Missing while the wallet, which is part of the address, is unknown.
  onOther?: () => void;
  connected: boolean;
  connecting?: boolean;
  onConnect: () => void;
  /// Lamports in the wallet, if known.
  wallet?: bigint;
  costsOf: (tier: number, firstBuy: bigint) => Costs;
  sending?: Sending;
  onLaunch: (order: LaunchOrder) => Promise<void>;
  /// Stands under the plate.
  children?: ReactNode;
}) {
  const [text, setText] = useState<CoinText>(EMPTY);
  const [picture, setPicture] = useState<{ blob: Blob; url: string }>();
  const [tier, setTier] = useState(Math.min(1, tiers.length - 1));
  const [first, setFirst] = useState("");
  const [links, setLinks] = useState(false);
  const [tried, setTried] = useState(false);
  const busy = isBusy(sending);

  const checked = checkText(text);
  const firstBuy = first.trim() ? parseSol(first) : 0n;
  const costs = costsOf(tier, firstBuy ?? 0n);
  const problem = !picture
    ? "Add a picture"
    : "problem" in checked
      ? checked.problem
      : firstBuy === undefined
        ? "Enter the first buy in SOL"
        : (costs.problem ?? (wallet !== undefined && costs.pays > wallet ? "Not enough SOL" : undefined));

  const name = text.name.trim();
  const note = text.description ? `${text.description.length} of ${DESCRIPTION_LETTERS}` : undefined;
  const button = closed ?? (!connected ? (connecting ? "Connecting" : "Connect wallet") : tried && problem ? problem : "Launch");

  const input = (key: keyof CoinText, rest: React.InputHTMLAttributes<HTMLInputElement> = {}) => (
    <input
      id={key}
      value={text[key]}
      disabled={busy}
      autoComplete="off"
      onChange={(e) => setText({ ...text, [key]: e.target.value })}
      aria-invalid={tried && "field" in checked && checked.field === key}
      className={`${INPUT} h-11 text-[1.25rem]`}
      {...rest}
    />
  );

  return (
    <form
      noValidate
      className="grid grid-cols-1 items-start gap-x-16 gap-y-10 lg:grid-cols-[minmax(0,1fr)_23rem]"
      onSubmit={(e) => {
        e.preventDefault();
        if (closed) return;
        if (!connected) return onConnect();
        setTried(true);
        if (problem || busy || !("text" in checked) || !picture || firstBuy === undefined) return;
        void onLaunch({ text: checked.text, picture: picture.blob, tier, firstBuy });
      }}
    >
      <div className="lg:sticky lg:top-24 lg:order-last">
        <div className="mx-auto w-64 text-center lg:w-auto lg:px-6">
          <PictureField
            plate={plate}
            url={picture?.url}
            disabled={busy}
            missing={tried && !picture}
            onPicture={(blob, url) => setPicture({ blob, url })}
          />
          <p className={`mt-5 text-balance break-words font-display text-[2rem] leading-[1.1] ${name ? "" : "text-line-strong"}`}>
            {name || "Name"}
          </p>
          {onOther && (
            <button type="button" onClick={onOther} disabled={busy} className={`${BUTTON.small} mt-3`}>
              Another pattern
            </button>
          )}
        </div>
        {children && <div className="mt-10 hidden lg:block">{children}</div>}
      </div>
      <div className="space-y-7">
        <div className="grid grid-cols-1 gap-7 sm:grid-cols-[minmax(0,1fr)_10rem]">
          <Field label="Name" htmlFor="name">
            {input("name", { maxLength: 32 })}
          </Field>
          <Field label="Symbol" htmlFor="symbol">
            {input("symbol", { maxLength: 10, className: `${INPUT} h-11 text-[1.25rem] uppercase` })}
          </Field>
        </div>
        <Field label="Description" htmlFor="description" optional note={note}>
          <textarea
            id="description"
            rows={2}
            maxLength={DESCRIPTION_LETTERS}
            value={text.description}
            disabled={busy}
            onChange={(e) => setText({ ...text, description: e.target.value })}
            className={`${INPUT} resize-none py-2 text-[1.0625rem] leading-snug`}
          />
        </Field>
        {links ? (
          <div className="grid grid-cols-1 gap-7 sm:grid-cols-3">
            <Field label="Website" htmlFor="website">
              {input("website", { inputMode: "url" })}
            </Field>
            <Field label="X" htmlFor="x">
              {input("x", { placeholder: "@name" })}
            </Field>
            <Field label="Telegram" htmlFor="telegram">
              {input("telegram", { placeholder: "t.me/name" })}
            </Field>
          </div>
        ) : (
          <button type="button" onClick={() => setLinks(true)} className={`text-ink-2 ${LINK}`}>
            Add links
          </button>
        )}

        <Field label="Leverage" help="The most that somebody can long or short with. It cannot be changed later.">
          <Choice
            label="Leverage"
            className="mt-2 max-w-xs"
            options={tiers.map((x, i) => ({ value: i, label: `${x}x` }))}
            value={tier}
            onChange={setTier}
            disabled={busy}
          />
        </Field>

        <Field
          label="First buy"
          htmlFor="first"
          optional
          help={HELP}
        >
          <div className="relative">
            <input
              id="first"
              inputMode="decimal"
              autoComplete="off"
              placeholder="0"
              value={first}
              disabled={busy}
              onChange={(e) => setFirst(e.target.value.replace(/[^\d.,]/g, ""))}
              className={`${INPUT} num h-12 pr-16 text-[1.625rem] font-semibold`}
            />
            <span className="pointer-events-none absolute bottom-2.5 right-0 text-ink-3">SOL</span>
          </div>
        </Field>

        <div>
          {costs.lines.map((l) => (
            <Line key={l.name} {...l} />
          ))}
        </div>

        <div>
          <button
            type="submit"
            disabled={!!closed || busy || connecting || (connected && tried && !!problem)}
            className={`${BUTTON.primary} h-12 w-full text-[1.0625rem]`}
          >
            <ButtonText sending={sending}>{button}</ButtonText>
          </button>
          <Sent sending={sending} className="mt-3" />
        </div>
      </div>
      {children && <div className="lg:hidden">{children}</div>}
    </form>
  );
}
