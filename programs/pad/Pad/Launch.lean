import Pad.Base

/-! # A new coin and its perp market (SPEC 6.3 to 6.5 and 6.10) -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/- Op 3. A new mint at `["mint", creator, salt]`. The creator is its authority until `launch`, so that the same
transaction can write the coin's name before. -/
@[noinline] def newMint (accs ix prog : Ptr) : SolanaM Unit := do
  let creator ← account accs 0
  let token ← account accs 2
  requireSigner creator E.signer
  requireToken token
  requireSystem (← account accs 3)
  let address ← stackAlloc 64
  putAddress address 0 tagMint (AccountView.keyPtr creator) (ix + 1) 0
  create accs (new 1 3) address prog (AccountView.keyPtr token) 82
  /- InitializeMint2: 6 decimals, the creator, no freeze authority -/
  let data ← room
  storeU8 data 0 20
  storeU8 data 1 6
  pubkeyCopy (data + 2) (AccountView.keyPtr creator)
  storeU8 data 34 0
  call accs (shape 2 1 35 0) (w 1) data 0

/- A mint that can be launched: no coin exists, only the creator can make some, and nobody can freeze. Its key is above the one of wrapped
SOL, which begins with 6: so SOL is the first token of the pool on Raydium. -/
@[noinline] def mintOk (mint token creator : AccountView) : SolanaM Unit := do
  SolanaM.require (6 < (← loadU8 (AccountView.keyPtr mint) 0)) E.mint
  requireOwner mint (AccountView.keyPtr token) E.mint
  SolanaM.require ((← AccountView.dataLen mint) == 82) E.mint
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 1) E.mint
  requireKey creator (m + 4) E.mint
  SolanaM.require ((← loadU64 m 36) == 0) E.mint
  SolanaM.require ((← loadU8 m 44) == 6 && (← loadU8 m 45) == 1) E.mint
  SolanaM.require ((← loadU32 m 46) == 0) E.mint

/- A vault of the coin at `accs[place]`: a token account that belongs to the coin account. -/
@[noinline] def makeVault (accs place mintPlace : UInt64) (tag : UInt32) (prog : Ptr) : SolanaM Unit := do
  let token ← account accs 7
  let address ← stackAlloc 64
  putAddress address 0 tag (AccountView.keyPtr (← account accs 2)) 0 0
  create accs (new place 8) address prog (AccountView.keyPtr token) 165
  tokenInitializeAccount3 token (← account accs place) (← account accs mintPlace)
    (AccountView.keyPtr (← account accs 3))

/- The coin account's first state, from the config. -/
@[noinline] def fillCoin (accs c d tier bump handBump : UInt64) : SolanaM Unit := do
  storeU64 d Coin.magic Coin.magicValue
  storeU64 d Coin.status 1
  pubkeyCopy (d + Coin.mint) (AccountView.keyPtr (← account accs 2))
  pubkeyCopy (d + Coin.creator) (AccountView.keyPtr (← account accs 0))
  pubkeyCopy (d + Coin.coinVault) (AccountView.keyPtr (← account accs 4))
  pubkeyCopy (d + Coin.solVault) (AccountView.keyPtr (← account accs 5))
  pubkeyCopy (d + Coin.older) (c + Config.newest)
  let x0 ← loadU64 c Config.x0
  let y0 ← loadU64 c Config.y0
  storeU64 d Coin.x x0
  storeU64 d Coin.y y0
  storeU64 d Coin.x0 x0
  storeU64 d Coin.yEnd (y0 - (← loadU64 c Config.sale))
  storeU64 d Coin.lp (← loadU64 c Config.lp)
  storeU64 d Coin.out (← loadU64 c Config.out)
  storeU64 d Coin.stock (← loadU64 c Config.stock)
  storeU64 d Coin.tier tier
  copyWords (d + Coin.feeBps) (c + Config.fees) 7
  copyWords (d + Coin.im) (c + Config.tiers + tier * 48) 6
  storeU64 d Coin.createdSlot (← getClockSlot)
  let number ← checkedAdd64 (← loadU64 c Config.launches) 1
  storeU64 d Coin.number number
  storeU64 d Coin.bump bump
  storeU64 d Coin.handBump handBump
  storeU64 d Coin.fund firstMoney /- the first money for the market's buffer -/
  storeU64 c Config.launches number
  pubkeyCopy (c + Config.newest) (AccountView.keyPtr (← account accs 2))
  sysLog64 101 number tier x0 y0

/- Op 4. The coin account, both vaults, all coins, and nobody can ever make more. -/
@[noinline] def launch (accs ix prog : Ptr) : SolanaM Unit := do
  let creator ← account accs 0
  let config ← account accs 1
  let mint ← account accs 2
  let token ← account accs 7
  requireSigner creator E.signer
  requireWritable config E.config
  let c ← configData config prog
  requireStored (c + Config.quoteMint) (← account accs 6)
  requireToken token
  requireSystem (← account accs 8)
  let tier ← loadU8 ix 1
  SolanaM.require (tier ≤ 2) E.tier
  mintOk mint token creator
  let address ← stackAlloc 64
  putAddress address 0 tagCoin (AccountView.keyPtr mint) 0 0
  create accs (new 3 8) address prog prog Coin.size
  let bump ← loadU64 address 24
  makeVault accs 4 2 tagCoinVault prog
  makeVault accs 5 6 tagSolVault prog
  let data ← room
  /- MintTo, all coins -/
  storeU8 data 0 7
  storeU64 data 1 supply
  call accs (shape 7 3 9 0) (list3 (w 2) (w 4) (s 0)) data 0
  /- SetAuthority, MintTokens: nobody -/
  storeU8 data 0 6
  storeU8 data 1 0
  storeU8 data 2 0
  call accs (shape 7 2 3 0) (list2 (w 2) (s 0)) data 0
  putAddress address 0 tagHand (AccountView.keyPtr mint) 0 0
  let hand ← stackAlloc 32
  findAddress address prog hand
  fillCoin accs c (AccountView.dataPtr (← account accs 3)) tier.toUInt64 bump (← loadU64 address 24)

/- The vault sells the coins that it holds for `held` contracts of longs that no longer exist. -/
@[noinline] def releaseCoins (d held : UInt64) : SolanaM Unit := do
  if held != 0 then
    let n ← checkedMul64 held 10000
    putCurve d (← sellCoins (← loadU64 d Coin.x) (← loadU64 d Coin.y) (← loadU64 d Coin.stock) n)

/- The vault buys back coins that it had sold for `gone` contracts of net shorts. Otherwise it would have fewer with every short that goes
broke, and who presses the price down, opens a short and lets it die could buy them there. -/
@[noinline] def takeBack (d gone : UInt64) : SolanaM Unit := do
  if gone != 0 then
    let x ← loadU64 d Coin.x
    let y ← loadU64 d Coin.y
    let n ← backFor gone (← loadU64 d Coin.mark) x y (← loadU64 d Coin.yEnd)
    putCurve d (← buyCoins x y (← loadU64 d Coin.stock) n)

/- The data of Core's op 2: the terms of SPEC 3. The coin account gets what the market pays out, and it has the key of the
bankruptcy buffer. -/
@[noinline] def marketTerms (data d coinKey : Ptr) : SolanaM Unit := do
  storeU8 data 0 2
  storeU64 data 1 (← loadU64 d Coin.im)
  storeU64 data 9 (← loadU64 d Coin.mm)
  storeU64 data 17 (← loadU64 d Coin.liq)
  storeU64 data 25 0                    /- no trading fee -/
  storeU64 data 33 (← loadU64 d Coin.step)
  storeU64 data 41 10000000000          /- the most open interest -/
  storeU64 data 49 1512000              /- the oldest price -/
  storeU64 data 57 leastMargin
  storeU64 data 65 0                    /- no funding -/
  storeU64 data 73 0                    /- nothing is lent for gains -/
  pubkeyCopy (data + 81) coinKey
  zeroKey (data + 113)                  /- nothing is lent, so nobody has the key of that pot -/
  pubkeyCopy (data + 145) coinKey
  pubkeyCopy (data + 177) coinKey
  storeU64 data 209 0

/- Core op 2: the coin's market at `["mrkt", mint]`. -/
@[noinline] def makeMarket (accs d dexBump prog : UInt64) : SolanaM Unit := do
  let coin ← account accs 1
  let dex ← account accs 3
  let market ← account accs 4
  let core ← account accs 8
  releaseCoins d (← loadU64 d Coin.netLong)
  takeBack d (← loadU64 d Coin.netShort)
  zeroWords d Coin.netLong 4
  storeU64 d Coin.mark 0
  storeU64 d Coin.marketId (← AccountView.readDataU64 dex Dex.nextMarketId)
  let signers ← stackAlloc 64
  putAddress signers 0 tagMarket (d + Coin.mint) 0 0
  putAddress signers 1 tagDex 0 0 dexBump
  create accs (new 4 9) signers prog (AccountView.keyPtr core) Market.size
  let data ← room
  marketTerms data d (AccountView.keyPtr coin)
  call accs (shape 8 4 217 2) (list4 (ws 3) (ws 4) (r 7) (r 1)) data signers
  pubkeyCopy (d + Coin.market) (AccountView.keyPtr market)

/- Core ops 5 and 22: the vault's portfolio at `["make", mint]`. Its owner is the hand, its matcher the coin account.
Core only asks that the owner signs, and any signer of the transaction could stand at that place. So the hand's address
is checked here. -/
@[noinline] def makeMaker (accs d dexBump prog : UInt64) : SolanaM Unit := do
  let maker ← account accs 5
  let core ← account accs 8
  let signers ← stackAlloc 64
  putAddress signers 1 tagHand (d + Coin.mint) 0 0
  requireAddress (← account accs 6) (signers + 32) prog
  putAddress signers 0 tagMaker (d + Coin.mint) 0 0
  create accs (new 5 9) signers prog (AccountView.keyPtr core) Portfolio.size
  let data ← room
  storeU8 data 0 5
  call accs (shape 8 3 1 2) (list3 (r 3) (ws 5) (s 6)) data signers
  putAddress signers 0 tagDex 0 0 dexBump
  storeU8 data 0 22
  call accs (shape 8 4 1 2) (list4 (w 5) (s 6) (r 1) (s 3)) data signers
  pubkeyCopy (d + Coin.maker) (AccountView.keyPtr maker)

/- Op 5. Makes what the coin does not have: the market, the vault's portfolio, or both. -/
@[noinline] def openMarket (accs prog : Ptr) : SolanaM Unit := do
  requireSigner (← account accs 0) E.signer
  let d ← coinData (← account accs 1) prog
  let c ← configData (← account accs 2) prog
  requireStored (c + Config.dex) (← account accs 3)
  requireCore (← account accs 8)
  requireSystem (← account accs 9)
  let dexBump ← loadU64 c Config.dexBump
  if (← AccountView.dataLen (← account accs 4)) == 0 then
    makeMarket accs d dexBump prog
  if (← AccountView.dataLen (← account accs 5)) == 0 then
    makeMaker accs d dexBump prog

/- Op 9. A user's own portfolio in Core at `["pfol", user]`. This program has no power over it. -/
@[noinline] def openPortfolio (accs prog : Ptr) : SolanaM Unit := do
  let user ← account accs 0
  let core ← account accs 3
  requireSigner user E.signer
  requireCore core
  requireSystem (← account accs 4)
  let address ← stackAlloc 64
  putAddress address 0 tagDex 0 0 0
  requireAddress (← account accs 2) address prog
  putAddress address 0 tagPortfolio (AccountView.keyPtr user) 0 0
  create accs (new 1 4) address prog (AccountView.keyPtr core) Portfolio.size
  let data ← room
  storeU8 data 0 5
  call accs (shape 3 3 1 1) (list3 (r 2) (ws 1) (s 0)) data address

end Pad
