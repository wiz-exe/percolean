import type { ReceiptLine } from "./types";
import { Line } from "./ui";

/// What every coin has in common, as a list of facts for its creator.
export function Terms({ lines }: { lines?: ReceiptLine[] }) {
  return (
    <aside aria-label="Terms" className="tile">
      <h2 className="pb-2 font-semibold">The same for every coin</h2>
      {lines?.map((l) => <Line key={l.name} {...l} />)}
    </aside>
  );
}
