# Percolator Core at `180dce3e`: what the pad and the clients need

2026-12-31. Source: `percolator-lean` at `180dce3ece8ade85313d5607bf4f3f2172688afe`, read and built from source.

Upstream says about itself: "Research software. No independent production audit is claimed."

## Build

- Lean 4.36.0, lean-svm `8393f43f591e5caf7a0b4e68725d0d231bc7bc44`.
- Upstream's pinned program: 260,296 bytes, sha256 `162f869f5a92e4390f02430f44f82d62a53ebd0dd1cb68b3efef909b45636591`. It is built with
  `--certify`. Without that flag the same source gives 255,352 bytes, sha256 `4fa60edbdcf734127eecff7df2cd282b7867e9c4fe1bed7099bbcb6a8d35ccf0`.

## Records

Dex, 80 bytes: magic "PDEX" u32 @0, vaultBump u8 @4, decimals u8 @5, allowFreeze u8 @6, quoteMint @8, vaultPda @40, nextMarketId u64 @72.

Market, 472 bytes: magic "MKTP" u32 @0, status u8 @4 (0 active, 1 wind-down, 2 resolved), maxFrontBps u16 @6, marketId @8, dex @16,
oracleAuth @48, rewardRecipient @80, crossMarginBufferAuth @112, bankruptcyBufferAuth @144, rentTo @176, then u64: imBps @208, mmBps @216,
liqFeeBps @224, tradeFeeBps @232, maxMoveBps @240, maxOi @248, minMm @256, maxStaleness @264, fundingCfg @272, markPrice @280,
lastOracleSlot @288, premiumEwma @296, kLong @304, kShort @312, oiLong @320, oiShort @328, rawBasisLong @336, rawBasisShort @344, activeLegs @352,
realizedPool @360, crossMarginBuffer @368, totalPosPnl @376, crossMarginLent @384, bankruptcyBuffer @392, rewardAccrued @400, resolvedNum @408,
resolvedDen @416, remLong @424, remShort @432, premiumSlot @440, fundingOwed @448, windDownSlot @456, minBankruptcyBufferBps @464.

Portfolio, 904 bytes: magic "PFLO" u32 @0, bankrupt u32 @4, dex @8, owner @40, matcherCtx @72, capital u64 @104, totalLockedMm @112, totalMm @120,
totalIm @128, then 8 places of 96 bytes from 136: active u8 @0, side u8 @1 (1 long, 2 short), marketId u64 @8, market key @16, rawBasis u64 @48,
entryK @56, posPnl @64, cachedMm @72, cachedIm @80, lockedMm @88.

## Errors

100 invalidMagic, 101 invalidStatus, 102 unauthorized, 103 invalidParams, 104 oracleClamp, 105 oracleNotStale, 106 oracleStale, 107 insufficientMargin,
108 insufficientFunds, 109 aliasedAccounts, 110 marketMismatch, 111 ownerMismatch, 112 mintMismatch, 113 vaultMismatch, 114 oiLimitExceeded,
116 positionHealthy, 118 nonzeroOi, 119 nonzeroState, 120 invalidTokenProg, 121 invalidSide, 122 stalePortfolioLeg, 123 invalidInstruction,
125 legNotFound, 126 oracleSameSlot, 127 dexMismatch, 130 execPriceClamp.

## Operations

0 initDex, 2 createMarket, 4 updateOracle, 5 initPortfolio, 6 deposit, 7 withdraw, 8 and 9 cross-margin buffer in and out, 10 refresh, 11 trade (not in our
build), 12 liquidate, 13 clearDeadLeg, 14 startWindDown, 15 takeover, 16 resolve, 17 claimResolved, 19 closeAccount, 21 claimReward,
22 setPortfolioMatcher, 23 tradeWithMatcher, 24 and 25 bankruptcy buffer in and out, 26 closeMarket, 27 closeEmptied.

- **0** `[0, allowFreeze]`; dex (w s, owned by Core, 80 zero bytes), payer (w s), mint, vault (w, `["dvlt", dex]` of Core), token, system. USDC needs allowFreeze 1.
- **2** 217 bytes: op, u64 imBps @1, mmBps @9, liqFeeBps @17, tradeFeeBps @25, maxMoveBps @33, maxOi @41, maxStaleness @49, minMm @57, fundingCfg @65,
  maxFrontBps @73, keys rewardRecipient @81, crossMarginBufferAuth @113, bankruptcyBufferAuth @145, rentTo @177, u64 minBankruptcyBufferBps @209.
  Accounts dex (w, and in our build s), market (w s, owned by Core, 472 zero bytes), mint, oracle. Rules: im <= 10,000; liq <= mm <= im;
  1 <= step <= 1,500; with five = 5 step + ceil(12 step^2 / 10^4): five + liq + ceil(liq five / 10^4) <= mm; mm + step <= im; maxStaleness 1 to 1,512,000;
  minMm > 0; 0 < maxOi <= 10^13; rewardRecipient not 0, or tradeFee 0 and crossMarginBufferAuth not 0; rentTo not 0.
- **4** `[4, price u64]`; market (w), oracle (s). Active; slot above the last one (126); 1 <= price <= 10^12. An empty market takes any price, else
  `|price - mark| <= floor(mark step / 10^4)`, with half the step if the last price is one slot old and step > 1 (104).
- **5** `[5]`; dex, portfolio (w s, owned by Core, 904 zero bytes), owner (s).
- **6, 7, 8, 9, 21, 24, 25** `[op, amount u64]`; dex, portfolio or market (w), signer, token account (w), mint, vault (w), token. Op 7 then takes the markets of all
  positions, read only; other markets are ignored. Op 21 with 0 takes everything.
- **10, 12** `[op]`; dex, portfolio (w), exactly the markets of all taken places (w), ascending ids. Op 10 answers 107 if a position is broke; then op 12
  works. It empties the capital and marks the portfolio bankrupt. A deposit clears the mark. If the bankruptcy buffer is empty after it, the market
  goes into wind-down.
- **22** `[22]`; portfolio (w), owner (s), context, and in our build the dex (s).
- **23** `[23]` and 18 bytes for each market that was passed: onlyReduce u8 @0, takerBuys u8 @1, maxQty u64 @2 (0: only looked at), limitPrice u64 @10. Accounts: dex,
  taker portfolio (w), taker (s), maker portfolio (w), matcher program, matcher account (w), instructions sysvar, then all markets that are traded or
  held by either (at most 16, ascending ids).
  The matcher gets (matcher account w, maker portfolio, instructions sysvar) and a head of 16 bytes `[2, count, 0 x 6, number u64]` with 48 bytes per
  row: takerBuys u8 @0, oldPrice u8 @1, makerSide u8 @2, marketId @8, quantity @16, mark @24, bandBps @32, makerContracts @40. The answer: u64
  1,413,829,197 @0, number @8, price @16 + 16 j, quantity @24 + 16 j. A price is 1 to 10^12 and not worse than the limit; 0 < quantity <= asked.
- A fill that is not a pure close for both sides needs `|price - mark| <= mark (im - mm)` (130).
- **15** the one who takes over may not hold the opposite side. **16** needs a later slot than windDownSlot.
- End of a market: 14, then 10 or 12 for all, 13, 16, 17 (each position with a gain), 21, 26. Pots without a key go to the rewards.
- **19** the owner closes an empty portfolio. **27** anybody closes an empty portfolio that is marked bankrupt.

## Settling

Gain or loss of a position: `units |k - entryK| / 10^10`, a loss rounded up. A loss first uses posPnl, then cash. A position with `units` on a side
has `units` contracts as long as the side has no more units than contracts, else `floor(units oi / rawBasis)`.
