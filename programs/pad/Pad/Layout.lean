import LeanSVM.Runtime

/-!
# Where every number is (SPEC 5 and 10)

Offsets are into the account data. All numbers are little endian. Names of the tests and of the TypeScript SDK are the
same: `tests/lib/pad.py` and `sdk/src/layout.ts` are checked against this file.
-/

namespace Pad

/-! ## Errors -/
namespace E
abbrev call      : UInt64 := 1000
abbrev config    : UInt64 := 1001
abbrev coin      : UInt64 := 1002
abbrev key       : UInt64 := 1003
abbrev admin     : UInt64 := 1004
abbrev creator   : UInt64 := 1005
abbrev pending   : UInt64 := 1006
abbrev nothing   : UInt64 := 1007
abbrev params    : UInt64 := 1008
abbrev mint      : UInt64 := 1009
abbrev address   : UInt64 := 1010
abbrev tier      : UInt64 := 1011
abbrev program   : UInt64 := 1012
abbrev signer    : UInt64 := 1013
abbrev small     : UInt64 := 1020
abbrev slippage  : UInt64 := 1021
abbrev cash      : UInt64 := 1022
abbrev request   : UInt64 := 1030
abbrev caller    : UInt64 := 1031
abbrev market    : UInt64 := 1032
abbrev price     : UInt64 := 1033
abbrev stale     : UInt64 := 1034
abbrev limit     : UInt64 := 1035
end E

/- All coins of a launch, in base units. -/
abbrev supply : UInt64 := 1000000000000000

/-! ## The first seed of each address, four letters -/
abbrev tagConfig    : UInt32 := 0x666e6f63 /- "conf" -/
abbrev tagDex       : UInt32 := 0x61786564 /- "dexa" -/
abbrev tagMint      : UInt32 := 0x746e696d /- "mint" -/
abbrev tagCoin      : UInt32 := 0x6e696f63 /- "coin" -/
abbrev tagCoinVault : UInt32 := 0x746c7663 /- "cvlt" -/
abbrev tagUsdcVault : UInt32 := 0x746c7675 /- "uvlt" -/
abbrev tagHand      : UInt32 := 0x646e6168 /- "hand" -/
abbrev tagMarket    : UInt32 := 0x746b726d /- "mrkt" -/
abbrev tagMaker     : UInt32 := 0x656b616d /- "make" -/
abbrev tagPortfolio : UInt32 := 0x6c6f6670 /- "pfol" -/

/-! ## The config account -/
namespace Config
abbrev size         : UInt64 := 512
abbrev magicValue   : UInt64 := 0x3130666e6f636c70 /- "plconf01" -/
abbrev magic        : UInt64 := 0
abbrev dexBump      : UInt64 := 8
abbrev admin        : UInt64 := 16
abbrev pendingAdmin : UInt64 := 48
abbrev dex          : UInt64 := 80
abbrev coreVault    : UInt64 := 112
abbrev quoteMint    : UInt64 := 144
abbrev treasury     : UInt64 := 176
abbrev newest       : UInt64 := 208
abbrev launches     : UInt64 := 240
/- The 30 numbers that the admin sets: 5 of the curve, 7 of the fees, 6 of each tier. -/
abbrev terms        : UInt64 := 248
abbrev x0           : UInt64 := 248
abbrev y0           : UInt64 := 256
abbrev sale         : UInt64 := 264
abbrev lp           : UInt64 := 272
abbrev stock        : UInt64 := 280
abbrev fees         : UInt64 := 288
abbrev tiers        : UInt64 := 344
end Config

/-! ## The coin account -/
namespace Coin
abbrev size           : UInt64 := 704
abbrev magicValue     : UInt64 := 0x31306e696f636c70 /- "plcoin01" -/
/- Core's answer area -/
abbrev header         : UInt64 := 0
abbrev request        : UInt64 := 8
abbrev answerPrice    : UInt64 := 16
abbrev answerQuantity : UInt64 := 24
/- our state -/
abbrev magic          : UInt64 := 144
abbrev status         : UInt64 := 152
abbrev mint           : UInt64 := 160
abbrev creator        : UInt64 := 192
abbrev pendingCreator : UInt64 := 224
abbrev coinVault      : UInt64 := 256
abbrev usdcVault      : UInt64 := 288
abbrev market         : UInt64 := 320
abbrev maker          : UInt64 := 352
abbrev older          : UInt64 := 384
abbrev x              : UInt64 := 416
abbrev y              : UInt64 := 424
abbrev x0             : UInt64 := 432
abbrev yEnd           : UInt64 := 440
abbrev lp             : UInt64 := 448
abbrev stock          : UInt64 := 456
abbrev netLong        : UInt64 := 464
abbrev netShort       : UInt64 := 472
abbrev longs          : UInt64 := 480
abbrev shorts         : UInt64 := 488
abbrev creatorOwed    : UInt64 := 496
abbrev protocolOwed   : UInt64 := 504
abbrev marketId       : UInt64 := 512
abbrev seq            : UInt64 := 520
abbrev tier           : UInt64 := 528
abbrev feeBps         : UInt64 := 536
abbrev feeVault       : UInt64 := 544
abbrev feeCreator     : UInt64 := 552
abbrev minFee         : UInt64 := 560
abbrev spread         : UInt64 := 568
abbrev spreadCreator  : UInt64 := 576
abbrev spreadProtocol : UInt64 := 584
abbrev im             : UInt64 := 592
abbrev mm             : UInt64 := 600
abbrev liq            : UInt64 := 608
abbrev step           : UInt64 := 616
abbrev maxLong        : UInt64 := 624
abbrev maxShort       : UInt64 := 632
abbrev createdSlot    : UInt64 := 640
abbrev number         : UInt64 := 648
abbrev bump           : UInt64 := 656
abbrev handBump       : UInt64 := 664
/- The last price that Core got. -/
abbrev mark           : UInt64 := 672
end Coin

/-! ## Core's accounts, as far as we read them (`Percolator/Records.lean`) -/
namespace Dex
abbrev size         : UInt64 := 80
abbrev nextMarketId : UInt64 := 72
end Dex

namespace Market
abbrev size       : UInt64 := 472
abbrev magicValue : UInt32 := 0x50544b4d /- "MKTP" -/
abbrev status     : UInt64 := 4
abbrev maxMove    : UInt64 := 240
abbrev mark       : UInt64 := 280
abbrev lastSlot   : UInt64 := 288
abbrev kLong      : UInt64 := 304
abbrev kShort     : UInt64 := 312
abbrev oiLong     : UInt64 := 320
abbrev oiShort    : UInt64 := 328
abbrev rawLong    : UInt64 := 336
abbrev rawShort   : UInt64 := 344
abbrev pool       : UInt64 := 360 /- what losers have paid and nobody has got yet -/
abbrev owed       : UInt64 := 376 /- gains that Core has booked and not paid -/
abbrev buffer     : UInt64 := 392
abbrev reward     : UInt64 := 400
end Market

/-! A Core portfolio, and its first place for a position. The vault trades in one market only, so it never uses another
place. -/
namespace Portfolio
abbrev size       : UInt64 := 904
abbrev magicValue : UInt32 := 0x4f4c4650 /- "PFLO" -/
abbrev capital    : UInt64 := 104
abbrev locked     : UInt64 := 112
abbrev totalIm    : UInt64 := 128
abbrev active     : UInt64 := 136
abbrev side       : UInt64 := 137
abbrev raw        : UInt64 := 184
abbrev entryK     : UInt64 := 192
abbrev pnl        : UInt64 := 200
end Portfolio

/- Where a token account has its balance. -/
abbrev tokenAmount : UInt64 := 64

end Pad
