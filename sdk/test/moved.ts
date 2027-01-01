/** A coin that has moved to Raydium, for the tests of its pool there. */
import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { type Desk, type Keypair, LAMPORTS, type PublicKey, type Refused, actions, readDesk, venues } from "../src/index.ts";
import { type Bank, act } from "./bank.ts";

const isHere = existsSync(new URL("../../build/raydium/program.so", import.meta.url));
/** Why these tests are left out, or false. */
export const skip = isHere ? false : "build/raydium is missing, scripts/raydium.ts reads it from mainnet";

export function ok<T>(result: T | Refused): T {
  if (typeof result === "object" && result !== null && "error" in result) assert.fail(`refused: ${result.error}`);
  return result as T;
}

/** The same numbers in every run. */
export function randoms(seed: number) {
  const random = (below: number) => (seed = (seed * 48_271) % 2_147_483_647) % below;
  return {
    random,
    /** 1 to `most`, and the small ones as often as the large ones. */
    any: (most: bigint) => {
      const top = most / 10n ** BigInt(random(String(most).length));
      return 1n + ((top - 1n) * BigInt(random(1_000_000))) / 999_999n;
    },
  };
}

/** A coin that `creator` has launched, as he sees it. */
export async function launched(bank: Bank, creator: Keypair): Promise<Desk> {
  const { at, config, connection } = bank;
  const who = creator.publicKey;
  const names = { name: "a", symbol: "b", uri: "c" };
  const order = ok(actions.launch(at, config, { creator: who, salt: actions.freshSalt(at, who), tier: 1, ...names }));
  const { slot } = await act(bank, creator, order);
  return readDesk(connection, at, order.mint, who, slot);
}

/** `creator` launches a coin and buys all that the curve sells, and with that it goes to Raydium. */
export async function move(bank: Bank, creator: Keypair): Promise<PublicKey> {
  const desk = await launched(bank, creator);
  const order = ok(venues.bestBuy(bank.at, desk, { budget: 81n * LAMPORTS, slippageBps: 0n, move: bank.config }));
  assert.ok(order.moves);
  await act(bank, creator, order);
  // Raydium opens a pool in the second after the one in which it is made
  await bank.next(5);
  return desk.state.coin.mint;
}
