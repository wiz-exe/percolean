import type { Metadata } from "next";
import { Launch } from "@/screens/Launch";

export const metadata: Metadata = { title: "Launch a coin" };

export default function Page() {
  return <Launch />;
}
