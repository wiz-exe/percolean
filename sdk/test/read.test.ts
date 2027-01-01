/** What a node answers is not always what was asked for, and anybody can put accounts into its lists. */
import assert from "node:assert/strict";
import { test } from "node:test";
import {
  type AccountRpc,
  COIN_FILTERS,
  COIN_SIZE,
  FLAT,
  Keypair,
  METADATA_PROGRAM,
  PORTFOLIO_SIZE,
  PublicKey,
  SOL_MINT,
  TOKEN_PROGRAM,
  decodeCoin,
  listCoins,
  listPortfolios,
  pack,
  readCoins,
  readDesk,
  readNames,
  readTrader,
} from "../src/index.ts";
import { at, bank, blob, stories } from "./vectors.ts";

/** Three recorded coins and a trader with a position in the first, in a node that ignores every filter. */
function recorded() {
  const accounts = new Map<string, { owner: PublicKey; lamports: number; data: Uint8Array }>();
  const put = (address: PublicKey, owner: PublicKey, data: Uint8Array) => accounts.set(address.toBase58(), { owner, lamports: 1, data });
  const { users, states } = stories.find((s) => s.mints.length === 3)!;
  const isIn = (state: (typeof states)[number], folio: number | null) => {
    const { coins, folios } = bank({ ...state, folios: [folio] });
    return coins.length === 3 && folios[0]?.positions.some((p) => p.side !== FLAT && p.marketId === coins[0]!.market?.marketId);
  };
  const last = states.findLast((state) => state.folios.some((folio) => isIn(state, folio)))!;
  const { coins, folios } = last;
  const trader = folios.findIndex((folio) => isIn(last, folio));
  const mints = coins.map(([coin, market, maker, cash]) => {
    const { mint } = decodeCoin(blob(coin));
    const places = at.of(mint);
    put(places.coin, at.pad, blob(coin));
    put(places.market, at.core, blob(market!));
    put(places.maker, at.core, blob(maker!));
    const vault = pack(SOL_MINT.toBytes(), places.hand.toBytes(), BigInt(cash.slice(0, -1)), new Uint8Array(36), 1, new Uint8Array(56));
    put(places.solVault, TOKEN_PROGRAM, vault);
    return mint;
  });
  const user = new PublicKey(users[trader]!);
  put(at.portfolio(user), at.core, blob(folios[trader]!));
  const asked: unknown[] = [];
  const rpc: AccountRpc = {
    getMultipleAccountsInfoAndContext: async (keys) => {
      return { context: { slot: 9 }, value: keys.map((one) => accounts.get(one.toBase58()) ?? null) };
    },
    getProgramAccounts: async (program, { filters }) => {
      asked.push(filters);
      const own = [...accounts].filter(([, account]) => account.owner.equals(program));
      return own.map(([address, account]) => ({ pubkey: new PublicKey(address), account }));
    },
  };
  return { rpc, put, mints, user, asked };
}
const key = () => Keypair.generate().publicKey;
const sorted = (keys: readonly PublicKey[]) => keys.map((one) => one.toBase58()).sort();

test("a list leaves out what is no record", async () => {
  const { rpc, put, mints, user, asked } = recorded();
  const folios = [...mints.map((mint) => at.of(mint).maker), at.portfolio(user)];
  for (const size of [COIN_SIZE, PORTFOLIO_SIZE, 1]) for (const program of [at.pad, at.core]) put(key(), program, new Uint8Array(size));
  assert.deepEqual(sorted((await listCoins(rpc, at)).map((one) => one.coin.mint)), sorted(mints));
  assert.deepEqual(asked, [COIN_FILTERS]);
  assert.deepEqual(sorted((await listPortfolios(rpc, at)).map((one) => one.address)), sorted(folios));

  const text = (value: string) => pack(value.length, 0, 0, 0, new TextEncoder().encode(value));
  put(at.metadata(mints[0]!), METADATA_PROGRAM, new Uint8Array(70));
  put(at.metadata(mints[1]!), METADATA_PROGRAM, pack(4, new Uint8Array(32), mints[1]!.toBytes(), text("One"), text("ONE"), text("")));
  const names = await readNames(rpc, at, mints);
  assert.deepEqual(names.map((one) => one?.name), [undefined, "One", undefined]);
});

test("another coin at the address of a coin is an error, and a list leaves it out", async () => {
  const { rpc, put, mints, user } = recorded();
  const [first, second] = [at.of(mints[0]!).coin, at.of(mints[1]!).coin];
  const { mints: traded } = await readTrader(rpc, at, user);
  assert.ok([...traded.values()].some((mint) => mint.equals(mints[0]!)));
  const { data } = (await rpc.getMultipleAccountsInfoAndContext([second], { commitment: "confirmed" })).value[0]!;
  put(first, at.pad, data);
  const wrong = { message: `the node answered with another coin for ${first.toBase58()}` };
  await assert.rejects(readCoins(rpc, at, mints), wrong);
  await assert.rejects(readDesk(rpc, at, mints[0]!, key()), wrong);
  await assert.rejects(readTrader(rpc, at, user), wrong);
  assert.deepEqual(sorted((await listCoins(rpc, at)).map((one) => one.coin.mint)), sorted(mints.slice(1)));
});
