/**
 * The records of both programs: where each field starts (SPEC 5.2, 5.3 and docs/CORE.md), and their decoders.
 * Field names are those of SPEC and of Core's Records.lean. A u64 is a bigint, a key a PublicKey, anything smaller a number.
 */
import { PublicKey } from "@solana/web3.js";

type Kind = "u8" | "u16" | "u32" | "u64" | "key";
type Table = Readonly<Record<string, readonly [Kind, number]>>;
type Value<K extends Kind> = K extends "u64" ? bigint : K extends "key" ? PublicKey : number;
export type Row<T extends Table> = { readonly [Name in keyof T]: Value<T[Name][0]> };

const view = (data: Uint8Array) => new DataView(data.buffer, data.byteOffset, data.byteLength);

function read(kind: Kind, data: Uint8Array, at: number): number | bigint | PublicKey {
  switch (kind) {
    case "u8":
      return view(data).getUint8(at);
    case "u16":
      return view(data).getUint16(at, true);
    case "u32":
      return view(data).getUint32(at, true);
    case "u64":
      return view(data).getBigUint64(at, true);
    case "key":
      return new PublicKey(data.slice(at, at + 32));
  }
}

export function row<T extends Table>(table: T, data: Uint8Array, base = 0): Row<T> {
  return Object.fromEntries(Object.entries(table).map(([name, [kind, at]]) => [name, read(kind, data, base + at)])) as Row<T>;
}

/** Which record the bytes are. Both the length and the magic number must fit. */
export function check(what: string, data: Uint8Array, size: number, magic: string, at = 0): void {
  const found = new TextDecoder().decode(data.subarray(at, at + magic.length));
  if (data.length !== size || found !== magic) throw new Error(`not a ${what}: ${data.length} bytes`);
}

// the pad

export const CONFIG_SIZE = 544;
export const COIN_SIZE = 752;
export const COIN_MAGIC = { offset: 144, text: "plcoin01" };

export const CONFIG = {
  dexBump: ["u64", 8],
  admin: ["key", 16],
  pendingAdmin: ["key", 48],
  dex: ["key", 80],
  coreVault: ["key", 112],
  quoteMint: ["key", 144],
  treasury: ["key", 176],
  newest: ["key", 208],
  launches: ["u64", 240],
  x0: ["u64", 248],
  y0: ["u64", 256],
  sale: ["u64", 264],
  lp: ["u64", 272],
  out: ["u64", 280],
  stock: ["u64", 288],
  feeBps: ["u64", 296],
  feeVaultBps: ["u64", 304],
  feeCreatorBps: ["u64", 312],
  minFee: ["u64", 320],
  spreadBps: ["u64", 328],
  spreadCreatorBps: ["u64", 336],
  spreadProtocolBps: ["u64", 344],
  ammConfig: ["key", 496],
} as const;

const TIERS = { offset: 352, size: 48 };

export const TIER = {
  im: ["u64", 0],
  mm: ["u64", 8],
  liq: ["u64", 16],
  step: ["u64", 24],
  maxLong: ["u64", 32],
  maxShort: ["u64", 40],
} as const;

export type Tier = Row<typeof TIER>;
export type Tiers = readonly [Tier, Tier, Tier];
export type Config = Row<typeof CONFIG> & { readonly tiers: Tiers };

export function decodeConfig(data: Uint8Array): Config {
  check("config", data, CONFIG_SIZE, "plconf01");
  const tier = (n: number) => row(TIER, data, TIERS.offset + TIERS.size * n);
  return { ...row(CONFIG, data), tiers: [tier(0), tier(1), tier(2)] };
}

export const COIN = {
  header: ["u64", 0],
  request: ["u64", 8],
  answerPrice: ["u64", 16],
  answerQuantity: ["u64", 24],
  status: ["u64", 152],
  mint: ["key", 160],
  creator: ["key", 192],
  pendingCreator: ["key", 224],
  coinVault: ["key", 256],
  solVault: ["key", 288],
  market: ["key", 320],
  maker: ["key", 352],
  older: ["key", 384],
  x: ["u64", 416],
  y: ["u64", 424],
  x0: ["u64", 432],
  yEnd: ["u64", 440],
  lp: ["u64", 448],
  stock: ["u64", 456],
  netLong: ["u64", 464],
  netShort: ["u64", 472],
  longs: ["u64", 480],
  shorts: ["u64", 488],
  creatorOwed: ["u64", 496],
  protocolOwed: ["u64", 504],
  marketId: ["u64", 512],
  seq: ["u64", 520],
  tier: ["u64", 528],
  feeBps: ["u64", 536],
  feeVaultBps: ["u64", 544],
  feeCreatorBps: ["u64", 552],
  minFee: ["u64", 560],
  spreadBps: ["u64", 568],
  spreadCreatorBps: ["u64", 576],
  spreadProtocolBps: ["u64", 584],
  im: ["u64", 592],
  mm: ["u64", 600],
  liq: ["u64", 608],
  step: ["u64", 616],
  maxLong: ["u64", 624],
  maxShort: ["u64", 632],
  createdSlot: ["u64", 640],
  number: ["u64", 648],
  bump: ["u64", 656],
  handBump: ["u64", 664],
  mark: ["u64", 672],
  fund: ["u64", 680],
  relief: ["u64", 688],
  out: ["u64", 696],
  aside: ["u64", 704],
  ended: ["u64", 712],
  pool: ["key", 720],
} as const;

export type Coin = Row<typeof COIN>;

export const CURVE = 1n;
export const POOL = 2n;

export function decodeCoin(data: Uint8Array): Coin {
  check("coin", data, COIN_SIZE, COIN_MAGIC.text, COIN_MAGIC.offset);
  return row(COIN, data);
}

// Core

export const DEX_SIZE = 80;
export const MARKET_SIZE = 472;
export const PORTFOLIO_SIZE = 904;

export const DEX = {
  vaultBump: ["u8", 4],
  decimals: ["u8", 5],
  allowFreeze: ["u8", 6],
  quoteMint: ["key", 8],
  vaultPda: ["key", 40],
  nextMarketId: ["u64", 72],
} as const;

export type Dex = Row<typeof DEX>;

export function decodeDex(data: Uint8Array): Dex {
  check("dex", data, DEX_SIZE, "PDEX");
  return row(DEX, data);
}

export const MARKET = {
  status: ["u8", 4],
  maxFrontBps: ["u16", 6],
  marketId: ["u64", 8],
  dex: ["key", 16],
  oracleAuth: ["key", 48],
  rewardRecipient: ["key", 80],
  crossMarginBufferAuth: ["key", 112],
  bankruptcyBufferAuth: ["key", 144],
  rentTo: ["key", 176],
  imBps: ["u64", 208],
  mmBps: ["u64", 216],
  liqFeeBps: ["u64", 224],
  tradeFeeBps: ["u64", 232],
  maxMoveBps: ["u64", 240],
  maxOi: ["u64", 248],
  minMm: ["u64", 256],
  maxStaleness: ["u64", 264],
  fundingCfg: ["u64", 272],
  markPrice: ["u64", 280],
  lastOracleSlot: ["u64", 288],
  premiumEwma: ["u64", 296],
  kLong: ["u64", 304],
  kShort: ["u64", 312],
  oiLong: ["u64", 320],
  oiShort: ["u64", 328],
  rawBasisLong: ["u64", 336],
  rawBasisShort: ["u64", 344],
  activeLegs: ["u64", 352],
  realizedPool: ["u64", 360],
  crossMarginBuffer: ["u64", 368],
  totalPosPnl: ["u64", 376],
  crossMarginLent: ["u64", 384],
  bankruptcyBuffer: ["u64", 392],
  rewardAccrued: ["u64", 400],
  resolvedNum: ["u64", 408],
  resolvedDen: ["u64", 416],
  remLong: ["u64", 424],
  remShort: ["u64", 432],
  premiumSlot: ["u64", 440],
  fundingOwed: ["u64", 448],
  windDownSlot: ["u64", 456],
  minBankruptcyBufferBps: ["u64", 464],
} as const;

export type Market = Row<typeof MARKET>;

export const ACTIVE = 0;
export const WIND_DOWN = 1;
export const RESOLVED = 2;

export function decodeMarket(data: Uint8Array): Market {
  check("market", data, MARKET_SIZE, "MKTP");
  return row(MARKET, data);
}

export const PORTFOLIO = {
  bankrupt: ["u32", 4],
  dex: ["key", 8],
  owner: ["key", 40],
  matcherCtx: ["key", 72],
  capital: ["u64", 104],
  totalLockedMm: ["u64", 112],
  totalMm: ["u64", 120],
  totalIm: ["u64", 128],
} as const;

const PLACES = { offset: 136, size: 96, count: 8 };

export const POSITION = {
  side: ["u8", 1],
  marketId: ["u64", 8],
  market: ["key", 16],
  rawBasis: ["u64", 48],
  entryK: ["u64", 56],
  posPnl: ["u64", 64],
  cachedMm: ["u64", 72],
  cachedIm: ["u64", 80],
  lockedMm: ["u64", 88],
} as const;

export const FLAT = 0;
export const LONG = 1;
export const SHORT = 2;

/** A taken place of a portfolio, 0 to 7. With side FLAT it is closed, and only its unpaid gain waits. */
export type Position = Row<typeof POSITION> & { readonly place: number };
/** `positions` has only the taken places. */
export type Portfolio = Row<typeof PORTFOLIO> & { readonly positions: readonly Position[] };

export function decodePortfolio(data: Uint8Array): Portfolio {
  check("portfolio", data, PORTFOLIO_SIZE, "PFLO");
  const positions: Position[] = [];
  for (let place = 0; place < PLACES.count; place++) {
    const at = PLACES.offset + PLACES.size * place;
    if (data[at] !== 0) positions.push({ place, ...row(POSITION, data, at) });
  }
  return { ...row(PORTFOLIO, data), positions };
}

// Raydium

export const POOL_SIZE = 637;

/** A pool whose first token is SOL. Of what is in its vaults the fees for Raydium (`protocol`, `fund`) and the creator are not its own. */
export const POOL_RECORD = {
  ammConfig: ["key", 8],
  status: ["u8", 329],
  protocolSol: ["u64", 341],
  protocolCoins: ["u64", 349],
  fundSol: ["u64", 357],
  fundCoins: ["u64", 365],
  creatorSol: ["u64", 397],
  creatorCoins: ["u64", 405],
} as const;

export type PoolRecord = Row<typeof POOL_RECORD>;

export function decodePool(data: Uint8Array): PoolRecord {
  if (data.length !== POOL_SIZE) throw new Error(`not a pool of Raydium: ${data.length} bytes`);
  return row(POOL_RECORD, data);
}

// SPL Token and Metaplex

export const TOKEN_ACCOUNT_SIZE = 165;

export const TOKEN_ACCOUNT = {
  mint: ["key", 0],
  owner: ["key", 32],
  amount: ["u64", 64],
  state: ["u8", 108],
} as const;

/** state: 1 initialised, 2 frozen. */
export type TokenAccount = Row<typeof TOKEN_ACCOUNT>;

export function decodeTokenAccount(data: Uint8Array): TokenAccount {
  const account = data.length === TOKEN_ACCOUNT_SIZE ? row(TOKEN_ACCOUNT, data) : null;
  if (!account || account.state === 0) throw new Error(`not a token account: ${data.length} bytes`);
  return account;
}

export type Metadata = {
  readonly mint: PublicKey;
  readonly name: string;
  readonly symbol: string;
  readonly uri: string;
  /** false: nobody can change the name, the symbol and the picture any more. */
  readonly mutable: boolean;
};

/**
 * Behind the strings, which end at `at`: 2 bytes of royalty, 1 or 0 for a list of creators, this list with 34 bytes for each, a byte
 * for the first sale, and then the flag. An account can end earlier. What cannot be read counts as mutable.
 */
function isMutable(data: Uint8Array, at: number): boolean {
  const list = at + 3;
  if (data[at + 2] === 0) return data[list + 1] !== 0;
  if (data[at + 2] !== 1 || data.length < list + 4) return true;
  const creators = view(data).getUint32(list, true);
  return data[list + 4 + 34 * creators + 1] !== 0;
}

/** Metaplex pads the three strings with zero bytes. */
export function decodeMetadata(data: Uint8Array): Metadata {
  if (data[0] !== 4) throw new Error("not a metadata account");
  let at = 65;
  const text = () => {
    const length = view(data).getUint32(at, true);
    const bytes = data.subarray(at + 4, at + 4 + length);
    at += 4 + length;
    return new TextDecoder().decode(bytes).replace(/\0+$/, "");
  };
  return { mint: new PublicKey(data.slice(33, 65)), name: text(), symbol: text(), uri: text(), mutable: isMutable(data, at) };
}
