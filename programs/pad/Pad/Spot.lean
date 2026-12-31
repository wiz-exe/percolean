import Pad.Base

/-! # Spot trades and claims (SPEC 6.6 to 6.8 and 6.11) -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/- The fee on `sum`: the creator and the protocol are owed their parts. Returns the fee. -/
@[noinline] def takeFee (d sum : UInt64) : SolanaM UInt64 := do
  let f ← feeOf sum (← loadU64 d Coin.feeBps) (← loadU64 d Coin.feeVault) (← loadU64 d Coin.feeCreator)
    (← loadU64 d Coin.minFee)
  storeU64 d Coin.creatorOwed (← checkedAdd64 (← loadU64 d Coin.creatorOwed) f.toCreator)
  storeU64 d Coin.protocolOwed (← checkedAdd64 (← loadU64 d Coin.protocolOwed) f.toProtocol)
  return f.fee

@[inline] def countTrade (d : Ptr) : SolanaM Unit := do
  storeU64 d Coin.seq ((← loadU64 d Coin.seq) + 1)

/- The accounts of a spot trade are the coin's vaults, and the user signs. Returns the coin's data. -/
@[noinline] def spotAccounts (accs prog : Ptr) : SolanaM Ptr := do
  let d ← coinData (← account accs 1) prog
  requireSigner (← account accs 0) E.signer
  requireStored (d + Coin.usdcVault) (← account accs 4)
  requireStored (d + Coin.coinVault) (← account accs 5)
  requireToken (← account accs 8)
  return d

/- Op 6. -/
@[noinline] def buy (accs ix prog : Ptr) : SolanaM Unit := do
  let d ← spotAccounts accs prog
  let amount ← loadU64 ix 1
  let least ← loadU64 ix 9
  SolanaM.require (amount > 0) E.small
  let x ← loadU64 d Coin.x
  let y ← loadU64 d Coin.y
  let b ← spotBuy x y (← loadU64 d Coin.yEnd) (← loadU64 d Coin.status) amount
  SolanaM.require (b.out > 0) E.small
  SolanaM.require (least ≤ b.out) E.slippage
  let fee ← takeFee d b.used
  let x' ← checkedAdd64 x b.used
  let y' ← checkedSub64 y b.out
  if b.last == 1 then
    putCurve d (← openPool x' y' (← loadU64 d Coin.x0) (← loadU64 d Coin.lp) (← loadU64 d Coin.stock))
    zeroWords d Coin.x0 3 /- x0, yEnd and lp -/
    storeU64 d Coin.status 2
  else
    storeU64 d Coin.x x'
    storeU64 d Coin.y y'
  countTrade d
  let pay ← checkedAdd64 b.used fee
  transfer accs 8 (list4 (w 2) (r 6) (w 4) (s 0)) pay 0
  transfer accs 8 (list4 (w 5) (r 7) (w 3) (s 1)) b.out d
  sysLog64 (102 + 2 * b.last) b.used b.out (← loadU64 d Coin.x) (← loadU64 d Coin.y)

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
  SolanaM.require (paid ≤ (← tokensIn (← account accs 4))) E.cash
  storeU64 d Coin.x x'
  storeU64 d Coin.y y'
  countTrade d
  transfer accs 8 (list4 (w 3) (r 7) (w 5) (s 0)) amount 0
  transfer accs 8 (list4 (w 4) (r 6) (w 2) (s 1)) paid d
  sysLog64 103 gross amount x' y'
  if extra != 0 then sysLog64 112 extra 0 0 0

/- What all holders of the coin could ask for. -/
@[noinline] def claimNow (d : Ptr) : SolanaM UInt64 := do
  claimOf (← loadU64 d Coin.x) (← loadU64 d Coin.y) (← loadU64 d Coin.yEnd) (← loadU64 d Coin.lp)
    (← loadU64 d Coin.stock)

/- Pays what the coin owes at `place`, as far as the vault has more than what always stays. The accounts from place 1
on are: coin, usdc vault, receiver, quote mint, Token. -/
@[noinline] def payOwed (accs d place event : UInt64) : SolanaM Unit := do
  let vault ← account accs 2
  requireStored (d + Coin.usdcVault) vault
  requireToken (← account accs 5)
  let owed ← loadU64 d place
  let kept ← keptOf (← claimNow d)
  let a := lesser owed (minus (← tokensIn vault) kept)
  SolanaM.require (a > 0) E.nothing
  storeU64 d place (owed - a)
  transfer accs 5 (list4 (w 2) (r 4) (w 3) (s 1)) a d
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
  let c ← configData (← account accs 0) prog
  let d ← coinData (← account accs 1) prog
  requireStored (c + Config.treasury) (← account accs 3)
  payOwed accs d Coin.protocolOwed 111

end Pad
