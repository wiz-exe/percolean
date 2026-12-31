import type { Metadata } from "next";
import { Mine } from "@/screens/Mine";

export const metadata: Metadata = { title: "Portfolio" };

export default function Page() {
  return <Mine />;
}
