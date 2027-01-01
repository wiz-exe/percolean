import assert from "node:assert/strict";
import { test } from "node:test";
import * as sdk from "../src/index.ts";
import { addresses, at, hex, instructions, network, records } from "./vectors.ts";

const decoders: Record<string, (data: Uint8Array) => object> = {
  Config: sdk.decodeConfig,
  Coin: sdk.decodeCoin,
  Dex: sdk.decodeDex,
  Market: sdk.decodeMarket,
  Portfolio: sdk.decodePortfolio,
};

test("records are read as tests/lib reads them", () => {
  assert.deepEqual(new Set(records.map((r) => r.kind)), new Set(Object.keys(decoders)));
  for (const { kind, data, fields } of records) {
    const found = decoders[kind]!(data) as Record<string, unknown>;
    const same = Object.fromEntries(Object.keys(fields).map((name) => [name, found[name]]));
    assert.deepEqual(same, fields, kind);
  }
});

test("a record of another kind, length or magic is refused", () => {
  for (const { kind, data } of records) {
    for (const [name, decode] of Object.entries(decoders)) if (name !== kind) assert.throws(() => decode(data), /^Error: not a/);
    assert.throws(() => decoders[kind]!(data.subarray(1)), /^Error: not a/);
    assert.throws(() => decoders[kind]!(new Uint8Array(data.length)), /^Error: not a/);
  }
});

test("addresses", () => {
  const { config, dex, coreVault } = network;
  assert.deepEqual([at.config, at.dex, at.coreVault], [config, dex, coreVault]);
  assert.ok(addresses.length > 0);
  for (const { user, salt, minted, portfolio, tokens, metadata, mint, poolPlaces, ...places } of addresses) {
    assert.deepEqual(at.of(mint!), { mint, ...places });
    assert.deepEqual(at.poolPlaces(mint!), poolPlaces);
    assert.deepEqual(at.mint(user!, salt), minted);
    assert.deepEqual([at.portfolio(user!), at.tokens(user!, mint!), at.metadata(mint!)], [portfolio, tokens, metadata]);
  }
});

const programs = { pad: sdk.pad, core: sdk.core } as unknown as Record<string, Record<string, unknown>>;

for (const builder of new Set(instructions.map((x) => x.builder))) {
  const [program = "", name = ""] = builder.split(".");
  test(`${builder} builds what the program accepted`, () => {
    const build = programs[program]![name] as (addresses: typeof at, args: unknown) => ReturnType<typeof sdk.pad.tend>;
    for (const x of instructions.filter((one) => one.builder === builder)) {
      const made = build(at, x.args);
      const keys = made.keys.map((k) => [k.pubkey.toBase58(), (k.isWritable ? "w" : "") + (k.isSigner ? "s" : "") || "r"]);
      assert.deepEqual(made.programId, network[program as "pad" | "core"]);
      assert.deepEqual(keys, x.keys);
      assert.equal(hex(made.data), x.data);
    }
  });
}

test("every builder has an example", () => {
  const builders = Object.entries(programs).flatMap(([program, all]) =>
    Object.entries(all).flatMap(([name, f]) => (typeof f === "function" && name !== "marketsOf" ? [`${program}.${name}`] : [])),
  );
  assert.deepEqual(new Set(instructions.map((x) => x.builder)), new Set(builders));
});
