"use client";

import Link from "next/link";
import { usePathname } from "next/navigation";
import { IS_OPEN } from "@/lib/network";
import { SITE_NAME } from "@/lib/site";
import { TestMoney } from "./TestMoney";
import { WalletButton } from "./Wallet";

const PAGES = [
  { href: "/", name: "Coins" },
  { href: "/launch", name: "Launch" },
  { href: "/portfolio", name: "Portfolio" },
];

/// The name with a plate for its o.
export function Wordmark() {
  const [before, after] = SITE_NAME.split("o");
  return (
    <span className="font-display text-[1.875rem] leading-none text-cobalt" aria-label={SITE_NAME} role="img">
      {before}
      <svg viewBox="0 0 20 20" className="mx-[0.03em] inline-block h-[0.52em] w-[0.52em] align-[-0.02em]" fill="none" stroke="currentColor">
        <circle cx="10" cy="10" r="9" strokeWidth="1.8" fill="#fbfdfe" />
        <circle cx="10" cy="10" r="5.9" strokeWidth="2" strokeDasharray="1.5 1.59" />
        <circle cx="10" cy="10" r="2.7" fill="currentColor" stroke="none" />
      </svg>
      {after}
    </span>
  );
}

/// One row on a wide screen. On a phone the pages stand in a second row, so nothing hides behind a menu.
export function Header() {
  const path = usePathname();
  const links = PAGES.map(({ href, name }) => {
    const on = href === "/" ? path === "/" || path.startsWith("/coin") : path.startsWith(href);
    const look = on ? "stroke-under text-cobalt" : "text-ink-3 hover:text-ink";
    return (
      <Link
        key={href}
        href={href}
        aria-current={on ? "page" : undefined}
        className={`flex h-9 items-center pb-1 font-semibold transition-colors ${look}`}
      >
        {name}
      </Link>
    );
  });
  return (
    <>
      <header className="sticky top-0 z-40 bg-wall/95 backdrop-blur-sm">
        <div className="relative mx-auto flex h-16 max-w-[1200px] items-center px-5 md:px-8">
          <Link href="/" className="mr-10 flex-none">
            <Wordmark />
          </Link>
          <nav aria-label="Pages" className="hidden gap-7 md:flex">
            {links}
          </nav>
          <div className="ml-auto">{IS_OPEN && <WalletButton />}</div>
        </div>
      </header>
      <nav aria-label="Pages" className="flex gap-7 px-5 pb-2 md:hidden">
        {links}
      </nav>
      <TestMoney />
    </>
  );
}
