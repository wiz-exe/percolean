import type { Metadata, Viewport } from "next";
import { Viaoda_Libre, Ysabeau_Office } from "next/font/google";
import type { ReactNode } from "react";
import { Footer } from "@/components/Footer";
import { Header } from "@/components/Header";
import { IS_MAINNET } from "@/lib/network";
import { SITE_NAME, SITE_TAGLINE, SITE_URL } from "@/lib/site";
import "./globals.css";
import { Providers } from "./providers";

const display = Viaoda_Libre({ subsets: ["latin", "latin-ext"], weight: "400", variable: "--font-viaoda", display: "swap" });
const sans = Ysabeau_Office({ subsets: ["latin", "latin-ext"], variable: "--font-ysabeau", display: "swap" });

export const metadata: Metadata = {
  metadataBase: new URL(SITE_URL),
  title: { default: SITE_NAME, template: `%s, ${SITE_NAME}` },
  description: SITE_TAGLINE,
  applicationName: SITE_NAME,
  // Without a title and an address here, so that the preview of a link gets those of its own page.
  openGraph: { type: "website", siteName: SITE_NAME },
  twitter: { card: "summary_large_image" },
  // Search engines should not list a site whose money is not real.
  robots: IS_MAINNET ? undefined : { index: false, follow: false },
};

export const viewport: Viewport = { themeColor: "#e9eff4", colorScheme: "light" };

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="en" className={`${display.variable} ${sans.variable} h-full antialiased`}>
      <body className="flex min-h-full flex-col">
        <Providers>
          <Header />
          <main className="mx-auto w-full max-w-[1200px] flex-1 px-5 pb-16 pt-8 md:px-8">{children}</main>
          <Footer />
        </Providers>
      </body>
    </html>
  );
}
