import { ADDRESSES, explorerAddress } from "@/lib/network";
import { SITE_NAME } from "@/lib/site";
import { Away } from "./ui";

export function Footer() {
  return (
    <footer className="mt-auto">
      <div className="mx-auto flex max-w-[1200px] flex-wrap items-baseline gap-x-6 gap-y-2 px-5 py-8 text-[0.9375rem] text-ink-3 md:px-8">
        <p className="mr-auto">{SITE_NAME}. Not audited. Trade what you can afford to lose.</p>
        <Away href={explorerAddress(ADDRESSES.pad)}>Launch program</Away>
        <Away href={explorerAddress(ADDRESSES.core)}>Risk engine</Away>
      </div>
    </footer>
  );
}
