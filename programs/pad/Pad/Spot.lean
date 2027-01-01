import Pad.Base

/-! # Spot trades and claims (SPEC 6.6 to 6.8 and 6.11) -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/- The fee on `sum`: the creator and the protocol are owed their parts, and of the vault's own part half goes into the fund and a quarter
into `relief`. Returns the fee. -/
@[noinline] def takeFee (d sum : UInt64) : SolanaM UInt64 := do
  let f ← feeOf sum (← loadU64 d Coin.feeBps) (← loadU64 d Coin.feeVault) (← loadU64 d Coin.feeCreator)
    (← loadU64 d Coin.minFee)
  storeU64 d Coin.creatorOwed (← checkedAdd64 (← loadU64 d Coin.creatorOwed) f.toCreator)
  storeU64 d Coin.protocolOwed (← checkedAdd64 (← loadU64 d Coin.protocolOwed) f.toProtocol)
  addFund d (f.fee - f.toCreator - f.toProtocol)
  return f.fee

@[inline] def countTrade (d : Ptr) : SolanaM Unit := do
  storeU64 d Coin.seq ((← loadU64 d Coin.seq) + 1)

/- The accounts of a spot trade, by place: 0 user, 1 coin, 2 the user's coins, 3 SOL vault, 4 coin vault, 5 mint, 6 Token, and for a buy
7 System. The user signs. Returns the coin's data. -/
@[noinline] def spotAccounts (accs prog : Ptr) : SolanaM Ptr := do
  let d ← coinData (← account accs 1) prog
  requireSigner (← account accs 0) E.signer
  requireStored (d + Coin.solVault) (← account accs 3)
  requireStored (d + Coin.coinVault) (← account accs 4)
  requireToken (← account accs 6)
  return d

/- The user's SOL goes into the vault, and Token's SyncNative counts it. -/
@[noinline] def takeSol (accs amount : UInt64) : SolanaM Unit := do
  let data ← room
  storeU32 data 0 2
  storeU64 data 4 amount
  call accs (shape 7 2 12 0) (list2 (ws 0) (w 3)) data 0
  storeU8 data 0 17
  call accs (shape 6 1 1 0) (w 3) data 0

/- The sale is over, with `x` and `y` on the curve. A part of the money and of the coins that were kept waits for the move to Raydium, and
with the others the coin's own pool opens at the same price. -/
@[noinline] def endSale (d x y : UInt64) : SolanaM Unit := do
  let x0 ← loadU64 d Coin.x0
  let lp ← loadU64 d Coin.lp
  let out ← loadU64 d Coin.out
  let money ← partFor x x0 lp out
  let coins ← movedWith x y money out
  let stock ← checkedAdd64 (← loadU64 d Coin.stock) (out - coins)
  let gone ← checkedAdd64 x0 money
  putCurve d (← openPool x y gone lp stock)
  zeroWords d Coin.x0 3 /- x0, yEnd and lp -/
  storeU64 d Coin.out coins
  storeU64 d Coin.aside money
  storeU64 d Coin.ended (← getClockSlot)
  storeU64 d Coin.status 2

/- Op 6. Coins that the buyer leaves with the vault become its own. They are rounded up, so they can be more than a tiny purchase brings,
and then it is refused. But not the last one: the sale must be able to end. -/
@[noinline] def buy (accs ix prog : Ptr) : SolanaM Unit := do
  let d ← spotAccounts accs prog
  requireSystem (← account accs 7)
  let amount ← loadU64 ix 1
  let least ← loadU64 ix 9
  SolanaM.require (amount > 0) E.small
  let x ← loadU64 d Coin.x
  let y ← loadU64 d Coin.y
  let b ← spotBuy x y (← loadU64 d Coin.yEnd) (← loadU64 d Coin.status) amount
  let x' ← checkedAdd64 x b.used
  let y' ← checkedSub64 y b.out
  let all ← keptOn x y x' y' (← loadU64 d Coin.netShort) (← loadU64 d Coin.mark)
  let kept := if b.last == 1 then lesser all (b.out - 1) else all
  SolanaM.require (kept < b.out) E.small
  let given := b.out - kept
  SolanaM.require (least ≤ given) E.slippage
  let fee ← takeFee d b.used
  storeU64 d Coin.stock (← checkedAdd64 (← loadU64 d Coin.stock) kept)
  if b.last == 1 then
    endSale d x' y'
  else
    storeU64 d Coin.x x'
    storeU64 d Coin.y y'
  countTrade d
  takeSol accs (← checkedAdd64 b.used fee)
  let coin ← stackAlloc 64
  putCoin coin d
  transfer accs 6 (list4 (w 4) (r 5) (w 2) (s 1)) given 6 coin
  sysLog64 (102 + 2 * b.last) b.used given (← loadU64 d Coin.x) (← loadU64 d Coin.y)
  if kept != 0 then sysLog64 112 0 kept 0 0

/- Op 7. -/
@[noinline] def sell (accs ix prog : Ptr) : SolanaM Unit := do
  let d ← spotAccounts accs prog
  let amount ← loadU64 ix 1
  let least ← loadU64 ix 9
  SolanaM.require (amount > 0) E.small
  let x ← loadU64 d Coin.x
  let y ← loadU64 d Coin.y
  let gross ← spotSell x y amount
  let x' ← checkedSub64 x gross
  let y' ← checkedAdd64 y amount
  let fee ← takeFee d gross
  let extra ← extraOf x y x' y' (← loadU64 d Coin.netLong) (← loadU64 d Coin.mark)
  let costs ← checkedAdd64 fee extra
  SolanaM.require (costs < gross) E.small
  let paid := gross - costs
  SolanaM.require (least ≤ paid) E.slippage
  let free := minus (← tokensIn (← account accs 3)) (← loadU64 d Coin.aside)
  SolanaM.require (paid ≤ free) E.cash
  storeU64 d Coin.x x'
  storeU64 d Coin.y y'
  countTrade d
  transfer accs 6 (list4 (w 2) (r 5) (w 4) (s 0)) amount 6 0
  paySol accs 6 (list3 (w 3) (w 0) (s 1)) paid d
  sysLog64 103 gross amount x' y'
  if extra != 0 then sysLog64 112 extra 0 0 0

/- What all holders of the coin could ask for. The coins that are kept for the two pools are nobody's. -/
@[noinline] def claimNow (d : Ptr) : SolanaM UInt64 := do
  let kept ← checkedAdd64 (← loadU64 d Coin.lp) (← loadU64 d Coin.out)
  claimOf (← loadU64 d Coin.x) (← loadU64 d Coin.y) (← loadU64 d Coin.yEnd) kept (← loadU64 d Coin.stock)

/- Pays what the coin owes at `place`, as far as the vault has more than what always stays and what waits for Raydium. The first accounts
are: receiver, coin, SOL vault, Token. -/
@[noinline] def payOwed (accs d place event : UInt64) : SolanaM Unit := do
  let vault ← account accs 2
  requireStored (d + Coin.solVault) vault
  requireToken (← account accs 3)
  let owed ← loadU64 d place
  let stays ← checkedAdd64 (← keptOf (← claimNow d)) (← loadU64 d Coin.aside)
  let a := lesser owed (minus (← tokensIn vault) stays)
  SolanaM.require (a > 0) E.nothing
  storeU64 d place (owed - a)
  paySol accs 3 (list3 (w 2) (w 0) (s 1)) a d
  sysLog64 event a 0 0 0

/- Op 10. -/
@[noinline] def claimCreator (accs prog : Ptr) : SolanaM Unit := do
  let creator ← account accs 0
  let d ← coinData (← account accs 1) prog
  requireSigner creator E.signer
  requireKey creator (d + Coin.creator) E.creator
  payOwed accs d Coin.creatorOwed 110

/- Op 11. Anybody may call it, the money goes to the treasury of the config. -/
@[noinline] def claimProtocol (accs prog : Ptr) : SolanaM Unit := do
  let c ← configData (← account accs 4) prog
  let d ← coinData (← account accs 1) prog
  requireStored (c + Config.treasury) (← account accs 0)
  payOwed accs d Coin.protocolOwed 111

end Pad
