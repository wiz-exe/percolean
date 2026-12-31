import Link from "next/link";
import { LINK } from "@/components/ui";

export default function NotFound() {
  return (
    <div className="py-16">
      <h1 className="font-display text-[clamp(2.5rem,2rem+2vw,3.5rem)] leading-none">There is nothing here.</h1>
      <p className="mt-5 text-ink-2">
        <Link href="/" className={LINK}>
          Back to the coins
        </Link>
      </p>
    </div>
  );
}
