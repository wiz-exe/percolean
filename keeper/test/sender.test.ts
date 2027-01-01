/** What the transactions of the keeper ask a node for. It is a node that only counts, in real time. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { setTimeout } from "node:timers/promises";
import { Keypair, base58 } from "../../sdk/src/index.ts";
import { Sender, type SenderRpc } from "../sender.ts";

/** A transaction is confirmed after `takes`, in ms. */
class Counter implements SenderRpc {
  takes = 1_000;
  /** Each of these is thrown once by the question with this name. */
  readonly failures: string[] = [];
  /** The names of the questions. */
  readonly asked: string[] = [];
  readonly commitments: string[] = [];
  /** How many signatures were in one question, and how often each one was sent. */
  readonly together: number[] = [];
  readonly sent = new Map<string, number>();
  readonly #began = new Map<string, number>();
  #block = 0;

  #ask(name: string): void {
    this.asked.push(name);
    const place = this.failures.indexOf(name);
    if (place < 0) return;
    this.failures.splice(place, 1);
    throw new Error("503 Service Unavailable");
  }
  async getLatestBlockhashAndContext() {
    this.#ask("block");
    const blockhash = base58(new Uint8Array(32).fill(++this.#block));
    return { context: { slot: this.#block }, value: { blockhash, lastValidBlockHeight: 1_000 } };
  }
  async simulateTransaction(...[, { commitment }]: Parameters<SenderRpc["simulateTransaction"]>) {
    this.#ask("simulate");
    this.commitments.push(commitment);
    await setTimeout(20);
    return { context: { slot: 1 }, value: { err: null, logs: [], unitsConsumed: 50_000 } };
  }
  async sendRawTransaction(bytes: Uint8Array) {
    this.#ask("send");
    const signature = base58(bytes.slice(1, 65));
    this.sent.set(signature, (this.sent.get(signature) ?? 0) + 1);
    if (!this.#began.has(signature)) this.#began.set(signature, Date.now());
    return signature;
  }
  async getSignatureStatuses(signatures: string[]) {
    this.#ask("status");
    this.together.push(signatures.length);
    const value = signatures.map((one) => {
      const isThere = Date.now() > (this.#began.get(one) ?? Infinity) + this.takes;
      return isThere ? { slot: 7, err: null, confirmationStatus: "confirmed" } : null;
    });
    return { context: { slot: 1 }, value };
  }
  count(name: string): number {
    return this.asked.filter((one) => one === name).length;
  }
}

const start = () => {
  const node = new Counter();
  return { node, sender: new Sender(node, Keypair.generate()) };
};

test("transactions that are on their way ask together what has become of them", async () => {
  const { node, sender } = start();
  const all = await Promise.all(Array.from({ length: 12 }, () => sender.send([], 1n)));
  const signatures = all.map((one) => ("sent" in one ? one.sent.signature : assert.fail(JSON.stringify(one))));
  // also those that do the same are twelve transactions
  assert.equal(new Set(signatures).size, 12);
  assert.ok(node.count("status") <= 4 && node.together.includes(12), node.together.join());
  // one blockhash for each to sign with, and one or two that they share
  assert.ok(node.count("block") <= 12 + 2, `${node.count("block")}`);
});

test("the same transaction goes to every leader once, until it is there", async () => {
  const { node, sender } = start();
  node.takes = 2_000;
  const began = Date.now();
  await sender.send([], 1n);
  const time = Date.now() - began;
  assert.ok(time > 2_000 && time < 3_500, `${time} ms`);
  // at once, and then in every 0.9 seconds
  const [times, ...others] = node.sent.values();
  assert.ok(times! >= 2 && times! <= 4 && others.length === 0, `${times} times`);
});

test("the state of the last slot is simulated", async () => {
  const { node, sender } = start();
  node.takes = 0;
  await sender.simulate([]);
  await sender.send([], 1n);
  assert.deepEqual(node.commitments, ["processed", "processed"]);
});

test("a question that fails is asked again, and stops only what has not been sent", async () => {
  const { node, sender } = start();
  node.takes = 500;
  node.failures.push("send", "status", "block");
  // the first blockhash is missing, so this one cannot even be signed
  await assert.rejects(sender.send([], 1n), /503/);
  assert.equal(node.sent.size, 0);
  const all = await Promise.all([sender.send([], 1n), sender.send([], 1n)]);
  assert.ok(all.every((one) => "sent" in one), JSON.stringify(all));
});
