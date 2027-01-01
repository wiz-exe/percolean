/** Every refusal of the programs, and of Solana itself, as one plain sentence. */
import { METADATA_PROGRAM, RAYDIUM, SYSTEM_PROGRAM } from "./addresses.ts";
import type { ErrorCode } from "./engine.ts";

type Table = Readonly<Record<string, string>>;

/** SPEC 10. */
const PAD: Table = {
  1000: "The program does not know this instruction, its length or its accounts.",
  1001: "This is not the config of the launchpad.",
  1002: "This is not a coin of the launchpad.",
  1003: "An account does not belong to this coin.",
  1004: "Only the admin can do this.",
  1005: "Only the creator of the coin can do this.",
  1006: "Only the successor who was named can do this.",
  1007: "There is nothing to claim right now.",
  1008: "A number in the config is outside its range.",
  1009: "This mint cannot be launched, because only a new one with 6 decimals and no freeze authority fits.",
  1010: "An address is wrong, or its account exists already.",
  1011: "There is no such leverage.",
  1012: "An account is not the program that is needed here.",
  1013: "A signature is missing.",
  1014: "Nothing waits for Raydium, because the sale is not over or the coin has moved already.",
  1015: "The coin can still move to Raydium, so its money keeps waiting for that.",
  1020: "The amount is too small, or its costs would take all of it.",
  1021: "The price has moved further than your slippage allows, so try again.",
  1022: "The vault does not have enough money at hand for this sale, so sell less or try again later.",
  1030: "The vault does not understand the request of Percolator.",
  1031: "Only Percolator can ask the vault for a price.",
  1032: "The vault or the market does not belong to this coin.",
  1033: "The market has no fresh price yet, so try again in a moment.",
  1034: "The position of the vault has changed, so try again.",
  1035: "Nothing more fits on this side of the market right now.",
  1036: "The price for longs and shorts still has to follow the coin's, so try again in a minute.",
};

/** docs/CORE.md. */
const CORE: Table = {
  100: "An account is not a record of Percolator.",
  101: "The market is not open for this.",
  102: "The signer may not do this.",
  103: "Percolator does not take this amount or this account.",
  104: "The new price is further away than one step allows.",
  105: "The price of the market is not old enough to end it.",
  106: "The price of a market is too old, so it needs a new one first.",
  107: "There is not enough margin for this.",
  108: "There is not enough free money in the trading balance.",
  109: "The same account was passed twice.",
  110: "The markets do not fit the open positions, so read them again.",
  111: "This trading balance belongs to somebody else.",
  112: "This is not a token account for SOL.",
  113: "This is not the vault of Percolator.",
  114: "The market cannot hold more open positions.",
  116: "The position has enough margin and cannot be liquidated.",
  118: "The market still has open positions.",
  119: "The account still holds something.",
  120: "This is not the token program.",
  121: "There is no open position on this side.",
  122: "The position has to be settled first.",
  123: "Percolator does not know this instruction.",
  125: "There is no position in this market.",
  126: "The market has a price from this slot already.",
  127: "The account belongs to another exchange.",
  130: "The coin's price is too far from the one for longs and shorts, so try a smaller size or wait.",
};

/** What a trade or a claim can meet on Raydium. */
const POOL: Table = {
  6000: "Raydium does not take this right now, so try again later.",
  6005: "The price on Raydium has moved further than your slippage allows, so try again.",
  6006: "The amount is too small for Raydium.",
  6014: "No fees wait on Raydium for this coin right now.",
};

const TOKEN: Table = {
  0: "The token account does not hold enough SOL for its rent.",
  1: "There are not enough tokens in the account.",
  2: "This is not a mint.",
  3: "The token account belongs to another mint.",
  4: "The token account belongs to somebody else.",
  5: "The supply of this token is fixed.",
  6: "The token account exists already.",
  7: "The number of signers is wrong.",
  8: "The number of required signers is wrong.",
  9: "The token account does not exist yet.",
  10: "This does not work with wrapped SOL.",
  11: "The token account still holds tokens.",
  12: "The token program does not know this instruction.",
  13: "The token account is in the wrong state.",
  14: "The amount is too large.",
  15: "The token program does not know this authority.",
  16: "The tokens of this mint cannot be frozen.",
  17: "The token account is frozen.",
  18: "The number of decimals is wrong.",
  19: "This works only with wrapped SOL.",
};

const SYSTEM: Table = {
  0: "The account exists already.",
  1: "There is not enough SOL in the wallet.",
};

/** The names that Solana gives to refusals without a number. The first three come from Percolator in most cases. */
const NAMES: Table = {
  InvalidArgument:
    "The price is worse than your limit, more was to be closed than is open, or there are positions in eight coins already.",
  InvalidAccountData: "The trading balance has to be settled first, so try again.",
  ArithmeticOverflow: "The number is too large.",
  InsufficientFunds: "There is not enough SOL in the wallet.",
  MissingRequiredSignature: "A signature is missing.",
  NotEnoughAccountKeys: "An account is missing.",
  InvalidInstructionData: "The program does not know this instruction.",
  InvalidAccountOwner: "An account does not exist, or it belongs to another program.",
  IncorrectProgramId: "An account belongs to another program.",
  UninitializedAccount: "An account does not exist yet.",
  UnsupportedProgramId: "A program of this transaction does not exist on this network.",
  ComputationalBudgetExceeded: "The transaction needs more compute units than it asked for.",
  ProgramFailedToComplete: "The transaction needs more compute units than it asked for.",
  MaxInstructionTraceLengthExceeded: "The transaction has too many steps, so try again.",
  BlockhashNotFound: "The transaction came too late, so try again.",
  InsufficientFundsForFee: "There is not enough SOL in the wallet for the network fee.",
  InsufficientFundsForRent: "There is not enough SOL in the wallet for the new accounts.",
  AccountNotFound: "There is no SOL in the wallet.",
  AlreadyProcessed: "This transaction has gone through already.",
  AccountInUse: "The network is busy, so try again.",
  WouldExceedMaxAccountCostLimit: "The network is busy, so try again.",
  WouldExceedMaxBlockCostLimit: "The network is busy, so try again.",
  ProgramAccountNotFound: "A program of this transaction does not exist on this network.",
};

/** What this SDK refuses or reports itself. */
const OWN: Table = {
  ForeignAccount: "The token account of this wallet belongs to somebody else by now, so nothing is paid into it.",
  NoAnswer: "The network stopped answering, so look whether the transaction went through before you try again.",
};

/** One sentence for a number or a name, as `{ error }` of the math has it. */
export function explain(code: ErrorCode): string {
  return PAD[code] ?? CORE[code] ?? POOL[code] ?? TOKEN[code] ?? NAMES[code] ?? OWN[code] ?? `The transaction was refused with ${code}.`;
}

export type Failure = { readonly code: ErrorCode; readonly sentence: string };

const custom = (text: string) => /custom program error: 0x([0-9a-f]+)/i.exec(text)?.[1];

/**
 * What a transaction failed with. `err` is the one of a simulation, a confirmation or a read transaction, or an error that web3.js
 * throws. The logs tell whose number it is: the System program counts from 0 like Token.
 */
export function failureOf(err: unknown, logs: readonly string[] = []): Failure {
  const code = codeOf(err);
  const refused = logs.map((line) => /^Program (\w+) failed: /.exec(line)?.[1]).find((program) => program !== undefined);
  if (refused === SYSTEM_PROGRAM.toBase58() && SYSTEM[code]) return { code, sentence: SYSTEM[code] };
  if (refused === METADATA_PROGRAM.toBase58()) return { code, sentence: `Metaplex refused the name or the picture with ${code}.` };
  if (refused === RAYDIUM.toBase58() && !POOL[code]) return { code, sentence: `Raydium refused this with ${code}.` };
  return { code, sentence: explain(code) };
}

function codeOf(err: unknown): ErrorCode {
  if (err instanceof Error) {
    const number = custom(err.message);
    return number ? parseInt(number, 16) : err.message;
  }
  if (typeof err !== "object" || err === null) return String(err);
  if ("InstructionError" in err && Array.isArray(err.InstructionError)) return codeOf(err.InstructionError[1]);
  const [name = "Unknown", value] = Object.entries(err)[0] ?? [];
  return name === "Custom" ? Number(value) : name;
}
