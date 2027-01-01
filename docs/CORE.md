# Percolator Core: records, errors, operations

Core is the program of [Percolator](https://github.com/aeyakovenko/percolator-lean) that holds all collateral and positions. This is what a
client needs to know of it, at revision `180dce3ece8ade85313d5607bf4f3f2172688afe`. `programs/core` builds that one with operations 2, 11
and 22 narrowed and operation 0 widened, as noted below.

`bash scripts/build.sh core` takes Lean 4.36.0 and lean-svm `8393f43f591e5caf7a0b4e68725d0d231bc7bc44` and gives `build/percolean_core.so`,
212,536 bytes, sha256 `9ab2cb7217174169465a2185dca6642e683a1c365acaa811ad9d83f0125d6aff`.

## Records

A dex is the launchpad, a market one coin in it, a portfolio the money and the positions of one user. Numbers are little endian, `@8` is an
offset in bytes, a key has 32 bytes, and bps are hundredths of a percent.

Dex, 80 bytes: magic "PDEX" u32 @0, vaultBump u8 @4, decimals u8 @5, allowFreeze u8 @6, quoteMint key @8, vaultPda key @40, nextMarketId
u64 @72.

Market, 472 bytes: magic "MKTP" u32 @0, status u8 @4 (0 active, 1 wind-down, 2 resolved), maxFrontBps u16 @6, marketId u64 @8, then keys:
dex @16, oracleAuth @48, rewardRecipient @80, crossMarginBufferAuth @112, bankruptcyBufferAuth @144, rentTo @176, then u64: imBps @208,
mmBps @216, liqFeeBps @224, tradeFeeBps @232, maxMoveBps @240, maxOi @248, minMm @256, maxStaleness @264, fundingCfg @272, markPrice @280,
lastOracleSlot @288, premiumEwma @296, kLong @304, kShort @312, oiLong @320, oiShort @328, rawBasisLong @336, rawBasisShort @344, activeLegs
@352, realizedPool @360, crossMarginBuffer @368, totalPosPnl @376, crossMarginLent @384, bankruptcyBuffer @392, rewardAccrued @400,
resolvedNum @408, resolvedDen @416, remLong @424, remShort @432, premiumSlot @440, fundingOwed @448, windDownSlot @456,
minBankruptcyBufferBps @464.

Portfolio, 904 bytes: magic "PFLO" u32 @0, bankrupt u32 @4, then keys: dex @8, owner @40, matcherCtx @72, then u64: capital @104,
totalLockedMm @112, totalMm @120, totalIm @128, then 8 places of 96 bytes from 136: active u8 @0, side u8 @1 (1 long, 2 short, 0 closed with
a gain that is not paid yet), marketId u64 @8, market key @16, rawBasis u64 @48, entryK @56, posPnl @64, cachedMm @72, cachedIm @80,
lockedMm @88.

## Errors

100 invalidMagic, 101 invalidStatus, 102 unauthorized, 103 invalidParams, 104 oracleClamp, 105 oracleNotStale, 106 oracleStale,
107 insufficientMargin, 108 insufficientFunds, 109 aliasedAccounts, 110 marketMismatch, 111 ownerMismatch, 112 mintMismatch,
113 vaultMismatch, 114 oiLimitExceeded, 116 positionHealthy, 118 nonzeroOi, 119 nonzeroState, 120 invalidTokenProg, 121 invalidSide,
122 stalePortfolioLeg, 123 invalidInstruction, 125 legNotFound, 126 oracleSameSlot, 127 dexMismatch, 130 execPriceClamp.

## Operations

In the accounts w means writable and s signer. The mark is the last price of a market, and its oracle the key that sends it. A matcher is
the program that sets price and quantity for a portfolio. Here the launchpad is both. In the rules im, mm, liq and step are imBps, mmBps,
liqFeeBps and maxMoveBps.

0 initDex, 2 createMarket, 4 updateOracle, 5 initPortfolio, 6 deposit, 7 withdraw, 8 and 9 cross-margin buffer in and out, 10 refresh,
11 trade (not in our build), 12 liquidate, 13 clearDeadLeg, 14 startWindDown, 15 takeover, 16 resolve, 17 claimResolved, 19 closeAccount,
21 claimReward, 22 setPortfolioMatcher, 23 tradeWithMatcher, 24 and 25 bankruptcy buffer in and out, 26 closeMarket, 27 closeEmptied.

- **0** `[0, allowFreeze]`; dex (w s, owned by Core, 80 zero bytes), payer (w s), mint, vault (w, `["dvlt", dex]` of Core), token, system.
  The mint is the one of wrapped SOL. Upstream refuses it, our build takes it (see below). allowFreeze 0: a mint with a freeze authority is
  refused, and this one has none.
- **2** 217 bytes: op, u64 imBps @1, mmBps @9, liqFeeBps @17, tradeFeeBps @25, maxMoveBps @33, maxOi @41, maxStaleness @49, minMm @57,
  fundingCfg @65, maxFrontBps @73, keys rewardRecipient @81, crossMarginBufferAuth @113, bankruptcyBufferAuth @145, rentTo @177, u64
  minBankruptcyBufferBps @209. Accounts dex (w, and in our build s), market (w s, owned by Core, 472 zero bytes), mint, oracle. Rules: im <=
  10,000; liq <= mm <= im; 1 <= step <= 1,500; with five = 5 step + ceil(12 step^2 / 10^4): five + liq + ceil(liq five / 10^4) <= mm; mm +
  step <= im; maxStaleness 1 to 1,512,000; minMm > 0; 0 < maxOi <= 10^13; rewardRecipient not 0, or tradeFee 0 and crossMarginBufferAuth not
  0; rentTo not 0.
- **4** `[4, price u64]`; market (w), oracle (s). Active; slot above the last one (126); 1 <= price <= 10^12. An empty market takes any
  price, else `|price - mark| <= floor(mark step / 10^4)`, with half the step if the last price is one slot old and step > 1 (104).
- **5** `[5]`; dex, portfolio (w s, owned by Core, 904 zero bytes), owner (s).
- **6, 7, 8, 9, 21, 24, 25** `[op, amount u64]`; dex, portfolio or market (w), signer, token account (w), mint, vault (w), token. Op 7 then
  takes the markets of all positions, read only; other markets are ignored. Op 21 with 0 takes everything.
- **10, 12** `[op]`; dex, portfolio (w), exactly the markets of all taken places (w), ascending ids. Op 10 answers 107 if a position is
  broke; then op 12 works. It empties the capital and marks the portfolio bankrupt. A deposit clears the mark. If the bankruptcy buffer is
  empty after it, the market goes into wind-down.
- **22** `[22]`; portfolio (w), owner (s), context, and in our build the dex (s).
- **23** `[23]` and 18 bytes for each market that was passed: onlyReduce u8 @0, takerBuys u8 @1, maxQty u64 @2 (0: only looked at),
  limitPrice u64 @10. Accounts: dex, taker portfolio (w), taker (s), maker portfolio (w), matcher program, matcher account (w), instructions
  sysvar, then all markets that are traded or held by either (at most 16, ascending ids). The matcher answers with a price from 1 to 10^12
  that is not worse than the limit, and a quantity above 0 that is not larger than asked. Both formats are in [SPEC.md](../SPEC.md),
  sections 7 and 5.3.
- A fill that is not a pure close for both sides needs `|price - mark| <= mark (im - mm) / 10^4` (130).
- **14** `[14]`; market (w), nobody signs. Active; more than maxStaleness slots since the last price (105). Wind-down at the old price.
- **15** the one who takes over may not hold the opposite side. **16** needs a later slot than windDownSlot.
- End of a market: 14, then 10 or 12 for every portfolio in it, 13, 16, 17 (each position with a gain), 25 and 21 for its pots, 26. A pot
  without a key goes to the rewards.
- **19** the owner closes an empty portfolio. **27** anybody closes an empty portfolio that is marked bankrupt.

## Money

All amounts are lamports. decimals is 9, and Core only hands it on to Token. Its own limits are far away: a mark of at most 10^12 is 1,000
SOL for a contract of 10,000 coins, so 10^8 SOL for all coins of a launch, and the positions of one side are worth at most 10^17, which is
10^8 SOL. minMm is a term of the market, the launchpad passes 1,000,000, which is 0.001 SOL. There is no least deposit or withdrawal.

Money comes in with operations 6, 8 and 24 and goes out with 7, 9, 21 and 25, each with one TransferChecked. Core keeps its own books and
never reads what the vault has. If that is less, Token refuses the payment (1), and the whole operation fails.

The balance of a token account for SOL is its lamports less the rent for its 165 bytes, and anybody can have it counted again (SyncNative).
So it falls when the rent rises, by 293 lamports for each lamport on a byte. That is why upstream refuses this mint, and why 0.01 SOL more
go into the vault after operation 0 ([SPEC.md](../SPEC.md), section 5). Sent before it they would pay the rent first, and only 9,245,525
lamports of them would count.

## Settling

`units` is the rawBasis of a position, `k` the kLong or kShort of its market. Gain or loss: `units |k - entryK| / 10^10`, a loss rounded up.
A loss first uses posPnl, then the lockedMm of the position and capital together. A position has `units` contracts as long as its side has
no more units than contracts, else `floor(units oi / rawBasis)` with oi and rawBasis of the side.
