/** What the SDK computes for a pool on Raydium against Raydium's own program. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { after, before, describe, test } from "node:test";
import {
  type Keypair,
  LAMPORTS,
  type PublicKey,
  type TransactionInstruction,
  pad,
  raydium,
  readCoins,
  readDesk,
  readRaydium,
  simulate,
  wrap,
} from "../src/index.ts";
import { type Bank, act, startBank } from "./bank.ts";
import { move, ok, randoms, skip } from "./moved.ts";

describe("a pool on Raydium", { skip }, () => {
  let bank: Bank;
  let ann: Keypair;
  let mint: PublicKey;
  const pool = async (since?: number) => (await readRaydium(bank.connection, bank.at, [mint], since))[0]!;
  const send = (...instructions: TransactionInstruction[]) => act(bank, ann, { instructions });
  const refusal = async (one: TransactionInstruction) => (await simulate(bank.connection, [one], { payer: ann.publicKey })).failure?.code;

  before(async () => {
    bank = await startBank();
    ann = await bank.user(1_000);
    mint = await move(bank, ann);
    await send(...wrap(bank.at, { user: ann.publicKey, wrapped: null, amount: 500n * LAMPORTS }));
  });
  after(() => bank.stop());

  test("the record with its fees", () => {
    const { account } = JSON.parse(readFileSync(new URL("../../build/raydium/config.json", import.meta.url), "utf8"));
    const data = Uint8Array.from(Buffer.from(account.data[0], "base64"));
    const fees = raydium.decodeAmmConfig(data);
    assert.equal(fees.tradeRate + fees.creatorRate, 10_000n, "1% of a trade");
    assert.deepEqual([fees.shareRate, fees.isClosed], [50_000n, false]);
    assert.ok(fees.newPool > 0n && fees.newPool <= LAMPORTS, "the pad pays no more than 1 SOL for a pool");
    assert.throws(() => raydium.decodeAmmConfig(data.subarray(1)), /not a config/);
  });

  test("every trade gives what was quoted, to the last unit", async () => {
    const { random, any } = randoms(7);
    const count = { buys: 0, sales: 0, refused: 0 };
    let desk = await readDesk(bank.connection, bank.at, mint, ann.publicKey);
    for (let n = 0; n < 400; n++) {
      const buys = random(2) === 0;
      const amount = any(buys ? desk.trader.wrapped! / 3n : desk.coins!);
      const now = desk.raydium!;
      const quote = buys ? raydium.quoteIn(now, amount) : raydium.quoteOut(now, amount);
      const order = { pool: now, user: ann.publicKey, buys, amount };
      if ("error" in quote) {
        // Anchor's number for a result that is not above 0
        assert.equal(await refusal(raydium.swap(bank.at, { ...order, least: 0n })), 2505, `${n}: ${buys} ${amount}`);
        count.refused++;
        continue;
      }
      const { slot } = await send(raydium.swap(bank.at, { ...order, least: quote.out }));
      const next = await readDesk(bank.connection, bank.at, mint, ann.publicKey, slot);
      const [sol, coins] = [next.trader.wrapped! - desk.trader.wrapped!, next.coins! - desk.coins!];
      assert.deepEqual([sol, coins], buys ? [-amount, quote.out] : [quote.out, -amount], `${n}: ${buys} ${amount}`);
      // all fees together are 1%. In a sale the second one is taken from what the first one has left
      const all = buys ? amount : quote.out + quote.fee;
      const off = quote.fee * 100n - all;
      assert.ok(off >= -all / 1_000n - 100n && off <= 300n, `${n}: a fee of ${quote.fee} for ${all}`);
      count[buys ? "buys" : "sales"]++;
      desk = next;
    }
    assert.ok(count.buys > 150 && count.sales > 150 && count.refused > 5, JSON.stringify(count));
  });

  test("the impact is how far a trade is from the price before it", async () => {
    const now = await pool();
    const near = (found: bigint, wanted: bigint) => {
      assert.ok(found >= wanted - wanted / 50n - 1n && found <= wanted + 1n, `${found} instead of ${wanted}`);
    };
    for (const part of [1_000n, 100n, 10n, 1n]) {
      // who pays in as much as there is buys at twice the price, and who sells as much as there is gets half of it
      near(ok(raydium.quoteIn(now, now.sol / part)).impactBps, 10_000n / part);
      near(ok(raydium.quoteOut(now, now.coins / part)).impactBps, 10_000n / (part + 1n));
    }
  });

  test("the creator's fee comes into the vault, and somebody else may have done the first half", async () => {
    const { at, connection } = bank;
    const vault = async (since?: number) => (await readCoins(connection, at, [mint], since))[0]!;
    const collect = (now: raydium.RaydiumPool) => raydium.collectFees(at, { payer: ann.publicKey, mint, ammConfig: now.ammConfig });
    for (const inOne of [true, false]) {
      const [now, held] = [await pool(), await vault()];
      assert.ok(now.creatorFees > 0n && now.collected === 0n);
      let sent = await send(collect(now), ...(inOne ? [pad.collect(at, { mint })] : []));
      if (!inOne) {
        const { creatorFees, collected } = await pool(sent.slot);
        assert.deepEqual([creatorFees, collected], [0n, now.creatorFees]);
        sent = await send(pad.collect(at, { mint }));
      }
      const [then, paid] = [await pool(sent.slot), await vault(sent.slot)];
      assert.deepEqual({ ...then, creatorFees: now.creatorFees }, now, "the reserves are the same as before");
      assert.equal(paid.cash - held.cash, now.creatorFees);
      const half = now.creatorFees / 2n;
      assert.deepEqual(
        [paid.coin.creatorOwed - held.coin.creatorOwed, paid.coin.protocolOwed - held.coin.protocolOwed],
        [half, now.creatorFees - half],
      );
      assert.equal(await refusal(collect(then)), 6014, "nothing waits any more");
      await send(raydium.swap(at, { pool: then, user: ann.publicKey, buys: true, amount: 12_345_678_901n, least: 1n }));
    }
  });

  test("a pool that Raydium has closed for swaps", async () => {
    const now = await pool();
    const swap = raydium.swap(bank.at, { pool: now, user: ann.publicKey, buys: true, amount: LAMPORTS, least: 1n });
    await bank.write(now.address, 329, [4]);
    const closed = await pool();
    assert.deepEqual(closed, { ...now, isOpen: false });
    assert.deepEqual([raydium.quoteIn(closed, LAMPORTS), raydium.quoteOut(closed, 10n ** 12n)], [{ error: 6000 }, { error: 6000 }]);
    assert.equal(await refusal(swap), 6000);
    await bank.write(now.address, 329, [3]);
    assert.deepEqual(await pool(), now, "the other two bits are about LP tokens");
    await send(swap);
  });

  test("a coin without a pool there", async () => {
    const other = (await bank.user(1)).publicKey;
    assert.deepEqual(await readRaydium(bank.connection, bank.at, [other, mint, other]), [null, await pool(), null]);
  });
});
