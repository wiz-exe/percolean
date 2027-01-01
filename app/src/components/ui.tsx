"use client";

/// The small pieces that all pages share. The class strings live here, so that a button looks the same everywhere.
import { useEffect, useState, type ReactNode } from "react";

const button =
  "relative inline-flex items-center justify-center overflow-hidden rounded-full font-semibold transition-colors " +
  "disabled:cursor-not-allowed";
const filled = `${button} h-11 px-6 text-white disabled:bg-wall-2 disabled:text-ink-3`;
const lined = `${button} text-cobalt hover:border-cobalt hover:bg-pale/45 disabled:border-line disabled:bg-transparent disabled:text-ink-3`;

export const BUTTON = {
  primary: `${filled} bg-cobalt hover:bg-cobalt-bright`,
  /// Buy and long.
  up: `${filled} bg-up hover:bg-up-deep`,
  /// Sell and short.
  down: `${filled} bg-down hover:bg-down-deep`,
  plain: `${lined} h-11 border-[1.5px] border-cobalt px-6`,
  small: `${lined} h-8 border border-line-strong px-3 text-[0.875rem]`,
} as const;

/// A line to write on. The height comes with the place.
export const INPUT =
  "w-full border-b-[1.5px] border-line-strong bg-transparent text-ink outline-none transition-colors placeholder:text-ink-3/75 " +
  "focus:border-cobalt disabled:cursor-not-allowed disabled:text-ink-3 aria-invalid:border-down";
export const LINK =
  "underline decoration-line-strong underline-offset-4 transition-colors hover:text-cobalt-bright hover:decoration-current";
/// The mark of a side beside its name.
export const DOT = "mr-2 inline-block h-[0.55em] w-[0.55em] rounded-full align-[0.06em]";

export const toneOf = (n: number | bigint): string => (n > 0 ? "text-up" : n < 0 ? "text-down" : "text-ink-3");

/// The stroke that a brush draws under a busy button, again and again.
export function BusyLine() {
  const animation = "busy 1300ms ease-in-out infinite";
  return <span aria-hidden className="stroke-under absolute inset-x-6 bottom-1 h-2 opacity-70" style={{ animation }} />;
}

interface Option<T> {
  value: T;
  label: ReactNode;
  tone?: "up" | "down";
}

/// One choice out of a few, for something that is being typed in.
export function Choice<T extends string | number>({ label, options, value, onChange, disabled, className = "" }: {
  /// For screen readers.
  label: string;
  options: readonly Option<T>[];
  value: T;
  onChange: (value: T) => void;
  disabled?: boolean;
  className?: string;
}) {
  return (
    <div role="group" aria-label={label} className={`flex rounded-full border border-line-strong p-[3px] ${className}`}>
      {options.map((o) => {
        const on = o.value === value;
        const fill = o.tone === "up" ? "bg-up" : o.tone === "down" ? "bg-down" : "bg-cobalt";
        const look = `transition-colors disabled:cursor-not-allowed ${on ? `${fill} text-white` : "text-ink-2 hover:text-ink"}`;
        return (
          <button
            key={o.value}
            type="button"
            aria-pressed={on}
            disabled={disabled}
            onClick={() => onChange(o.value)}
            className={`num h-8 flex-1 rounded-full px-2 text-[0.9375rem] font-semibold ${look}`}
          >
            {o.label}
          </button>
        );
      })}
    </div>
  );
}

/// One view out of a few, with a stroke of the brush under the chosen one.
export function Tabs<T extends string>({ label, options, value, onChange, className = "" }: {
  label: string;
  options: readonly Option<T>[];
  value: T;
  onChange: (value: T) => void;
  className?: string;
}) {
  const look = (on: boolean) => (on ? "stroke-under text-cobalt" : "text-ink-3 hover:text-ink");
  return (
    <div role="group" aria-label={label} className={`flex gap-x-5 ${className}`}>
      {options.map((o) => (
        <button
          key={o.value}
          type="button"
          aria-pressed={o.value === value}
          onClick={() => onChange(o.value)}
          className={`num h-9 whitespace-nowrap pb-1 font-semibold transition-colors ${look(o.value === value)}`}
        >
          {o.label}
        </button>
      ))}
    </div>
  );
}

/// A name and its value on one line.
export function Line({ name, value, title, tone }: {
  name: ReactNode;
  value: ReactNode;
  title?: string;
  tone?: "up" | "down" | "warn";
}) {
  const color = tone === "up" ? "text-up" : tone === "down" ? "text-down" : tone === "warn" ? "text-warn" : "text-ink";
  return (
    <div className="flex items-baseline justify-between gap-4 py-[0.1875rem] text-[0.9375rem]">
      <span className="text-ink-3">{name}</span>
      <span className={`num text-right font-semibold ${color}`} title={title}>
        {value}
      </span>
    </div>
  );
}

/// Label, control, one line of help.
export function Field({ label, htmlFor, optional, note, help, children }: {
  label: string;
  htmlFor?: string;
  optional?: boolean;
  /// At the right end of the label's line, such as a counter.
  note?: ReactNode;
  help?: ReactNode;
  children: ReactNode;
}) {
  return (
    <div>
      <div className="flex items-baseline gap-2 text-[0.9375rem]">
        <label htmlFor={htmlFor} className="font-semibold">
          {label}
        </label>
        {optional && <span className="text-ink-3">optional</span>}
        {note && <span className="num ml-auto text-ink-3">{note}</span>}
      </div>
      {children}
      {help && <p className="mt-2 text-[0.9375rem] leading-snug text-ink-3">{help}</p>}
    </div>
  );
}

export function Notice({ tone = "plain", children, onRetry, retrying }: {
  tone?: "plain" | "warn" | "error";
  children: ReactNode;
  onRetry?: () => void;
  retrying?: boolean;
}) {
  const color = tone === "error" ? "text-down" : tone === "warn" ? "text-warn" : "text-ink-2";
  return (
    <div role={tone === "error" ? "alert" : "status"} className={`tile flex flex-wrap items-center gap-x-4 gap-y-2 leading-snug ${color}`}>
      <p className="min-w-0 flex-1 basis-60 break-words">{children}</p>
      {onRetry && (
        <button type="button" onClick={() => onRetry()} disabled={retrying} className={BUTTON.small}>
          {retrying ? "Trying" : "Try again"}
        </button>
      )}
    </div>
  );
}

/// A token account can be made over to somebody else. Then its address is still the one that wallets compute for the user.
export function NotYours({ symbol }: { symbol: string }) {
  return <Notice tone="error">Your token account for {symbol} belongs to another wallet. Do not send anything to it.</Notice>;
}

export function Copy({ value, children }: { value: string; children: ReactNode }) {
  const [copied, setCopied] = useState(false);
  useEffect(() => {
    if (!copied) return;
    const timer = setTimeout(() => setCopied(false), 1_500);
    return () => clearTimeout(timer);
  }, [copied]);
  return (
    <button
      type="button"
      title={value}
      aria-label={`Copy ${value}`}
      onClick={() => void navigator.clipboard?.writeText(value).then(() => setCopied(true), () => undefined)}
      className={LINK}
    >
      {copied ? "Copied" : children}
    </button>
  );
}

export function Away({ href, children, className = "" }: { href: string; children: ReactNode; className?: string }) {
  return (
    <a href={href} target="_blank" rel="noreferrer noopener" className={`${LINK} ${className}`}>
      {children}
    </a>
  );
}

/// A pale place for something that is still loading.
export function Bone({ className = "" }: { className?: string }) {
  return <span aria-hidden className={`block max-w-full rounded-full bg-wall-2 ${className}`} />;
}
