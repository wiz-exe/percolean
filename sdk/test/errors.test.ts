import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { METADATA_PROGRAM, RAYDIUM, SYSTEM_PROGRAM, explain, failureOf } from "../src/index.ts";
import { network, stories } from "./vectors.ts";

const root = new URL("../../", import.meta.url);
const read = (path: string) => readFileSync(new URL(path, root), "utf8");
const isKnown = (code: number | string) => !explain(code).includes("was refused with");

test("every error of SPEC 10, of Core and of this SDK has a sentence", () => {
  const pad = [...read("SPEC.md").matchAll(/^\| (1\d{3}) \|/gm)].map((row) => Number(row[1]));
  const list = /## Errors\n([\s\S]*?)\n## /.exec(read("docs/CORE.md").replaceAll("\r", ""))![1]!;
  const core = [...list.matchAll(/\b(1\d\d) [a-z]/g)].map((one) => Number(one[1]));
  assert.ok(pad.length >= 20 && core.length >= 20, `${pad.length}, ${core.length}`);
  for (const code of [...pad, ...core, 6000, 6005, 6006, 6014, "MaxInstructionTraceLengthExceeded", "ForeignAccount", "NoAnswer"]) {
    assert.ok(isKnown(code), `${code}`);
    assert.match(explain(code), /^[A-Z][^.!?]*\.$/, "one plain sentence");
  }
});

test("everything that the programs answered in the stories is known", () => {
  const seen = new Set(stories.flatMap((s) => s.steps.flatMap((step) => (step.error ? [step.error[1]] : []))));
  assert.ok(seen.size > 8);
  for (const code of seen) assert.ok(isKnown(code), `${code}`);
});

test("the logs tell whose number it is", () => {
  const failed = (program: string, code: string) => [
    `Program ${network.pad.toBase58()} invoke [1]`,
    `Program ${program} invoke [2]`,
    `Program ${program} failed: custom program error: ${code}`,
    `Program ${network.pad.toBase58()} failed: custom program error: ${code}`,
  ];
  const one = { InstructionError: [3, { Custom: 1 }] };
  assert.match(failureOf(one).sentence, /tokens/);
  assert.match(failureOf(one, failed(SYSTEM_PROGRAM.toBase58(), "0x1")).sentence, /SOL/);
  const metaplex = failureOf({ InstructionError: [1, { Custom: 107 }] }, failed(METADATA_PROGRAM.toBase58(), "0x6b"));
  assert.match(metaplex.sentence, /Metaplex/);
  const raydium = (code: number) => failureOf({ InstructionError: [1, { Custom: code }] }, failed(RAYDIUM.toBase58(), code.toString(16)));
  assert.deepEqual(raydium(6005), { code: 6005, sentence: explain(6005) });
  assert.match(raydium(2505).sentence, /Raydium .* 2505/);
  assert.deepEqual(failureOf({ InstructionError: [0, { Custom: 1021 }] }), { code: 1021, sentence: explain(1021) });
});

test("every form in which web3.js reports a failure", () => {
  assert.equal(failureOf({ InstructionError: [0, "InvalidArgument"] }).code, "InvalidArgument");
  assert.equal(failureOf("BlockhashNotFound").sentence, explain("BlockhashNotFound"));
  assert.equal(failureOf({ InsufficientFundsForRent: { account_index: 0 } }).sentence, explain("InsufficientFundsForRent"));
  assert.equal(failureOf(new Error("Simulation failed. Message: custom program error: 0x40b.")).code, 1035);
  assert.equal(failureOf(new Error("fetch failed")).code, "fetch failed");
});
