import { explorerTransaction } from "@/lib/network";
import { isBusy, type Sending } from "./types";
import { Away, BusyLine } from "./ui";

const STEPS: Partial<Record<Sending["step"], string>> = {
  storing: "Storing the picture",
  checking: "Checking",
  wallet: "Waiting for the wallet",
  sending: "Sending",
  confirming: "Confirming",
};

/// What a button says while its transaction is on the way.
export function ButtonText({ sending, children }: { sending: Sending; children: React.ReactNode }) {
  if (isBusy(sending)) {
    return (
      <>
        {STEPS[sending.step]}
        <BusyLine />
      </>
    );
  }
  return children;
}

/// One line with the result of a transaction.
export function Sent({ sending, className = "" }: { sending: Sending; className?: string }) {
  if (sending.step === "done") {
    return (
      <p role="status" className={`text-[0.9375rem] text-ink-2 ${className}`}>
        {sending.label} <Away href={explorerTransaction(sending.signature)}>Open in the explorer</Away>
      </p>
    );
  }
  if (sending.step === "failed") {
    return (
      <div role="alert" className={`text-[0.9375rem] leading-snug text-down ${className}`}>
        {sending.message}{" "}
        {sending.signature && (
          <Away href={explorerTransaction(sending.signature)} className="text-ink-2">
            Open in the explorer
          </Away>
        )}
        {sending.details && (
          <details className="mt-1 text-ink-3">
            <summary className="cursor-pointer">Details</summary>
            <pre className="mt-1 max-h-40 overflow-auto whitespace-pre-wrap break-all font-sans text-[0.8125rem]">{sending.details}</pre>
          </details>
        )}
      </div>
    );
  }
  return null;
}
