import Pad.Base

/-! # The matcher: Core asks for a price inside its op 23 (SPEC 7) -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/-! The request: a head of 16 bytes and one line. -/
namespace Request
abbrev count     : UInt64 := 1
abbrev number    : UInt64 := 8
abbrev buys      : UInt64 := 16
abbrev old       : UInt64 := 17
abbrev side      : UInt64 := 18
abbrev market    : UInt64 := 24
abbrev asked     : UInt64 := 32
abbrev mark      : UInt64 := 40
abbrev contracts : UInt64 := 56
end Request

/- The rows of Core's op 23 have 18 bytes, one for each market that was passed. Exactly one has a quantity: the one that
is asked for. Returns 1 if the order only reduces: Core takes every byte but 0 for that. `i` is the first row to look at. -/
def flagOf (rows n i : UInt64) : SolanaM UInt64 := do
  if h : i < n then
    let row := rows + i * 18
    if (← rawLoadU64 (row + 2)) != 0 then return if (← rawLoadU8 row) == 0 then 0 else 1
    flagOf rows n (i + 1)
  else SolanaM.fail E.caller
termination_by n.toNat - i.toNat
decreasing_by
  have hi : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hn := n.toNat_lt
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by change i.toNat + 1 < _; omega)
  omega

/- The instructions sysvar: `Sysvar1nstructions1111111111111111111111111`. -/
@[inline] def requireInstructions (acc : AccountView) : SolanaM Unit :=
  requireWords (AccountView.keyPtr acc) 0x66d17b1817d5a706 0xc0c2fd5504d4da35 0xa57556218fc624c1 0x000000085fcbbadb E.caller

/- A quote moves the curve. So the transaction's own instruction that runs now must be Core's op 23, with this coin as
the matcher account and the vault as the maker. Returns the reduce flag of the order. -/
@[noinline] def callerOk (coin maker sysvar : AccountView) : SolanaM UInt64 := do
  requireInstructions sysvar
  let data := AccountView.dataPtr sysvar
  let current ← loadU16 data ((← AccountView.dataLen sysvar) - 2)
  let start ← loadU16 data (2 + 2 * current.toUInt64)
  let ix := data + start.toUInt64
  let metas := (← loadU16 ix 0).toUInt64
  SolanaM.require (8 ≤ metas && metas ≤ 23) E.caller /- Core takes at most 16 markets -/
  requireKey maker (ix + 102) E.caller
  requireKey coin (ix + 168) E.caller
  let core := ix + 2 + 33 * metas
  requireWords core Params.core0 Params.core1 Params.core2 Params.core3 E.caller
  let len ← loadU16 core 32
  SolanaM.require (len.toUInt64 == 1 + 18 * (metas - 7)) E.caller
  SolanaM.require ((← loadU8 core 34) == 23) E.caller
  flagOf (core + 35) (metas - 7) 0

/- The request is about our market, at a young price, and Core has the same position of the vault as we. -/
@[noinline] def requestOk (d : Ptr) (maker : AccountView) (ix : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 ix Request.count) == 1) E.request
  requireKey maker (d + Coin.maker) E.market
  requireWords (AccountView.ownerPtr maker) Params.core0 Params.core1 Params.core2 Params.core3 E.market
  SolanaM.require ((← loadU64 ix Request.market) == (← loadU64 d Coin.marketId)) E.market
  SolanaM.require ((← loadU8 ix Request.old) == 0) E.price
  let long ← loadU64 d Coin.netLong
  let short ← loadU64 d Coin.netShort
  let side : UInt8 := if long != 0 then 2 else if short != 0 then 1 else 0
  SolanaM.require ((← loadU8 ix Request.side) == side && (← loadU64 ix Request.contracts) == long + short) E.stale

/- How many contracts the vault takes. -/
@[noinline] def sizeOf (d : Ptr) (maker : AccountView) (ix : Ptr) (buys reduce : UInt64) : SolanaM UInt64 := do
  let asked ← loadU64 ix Request.asked
  if reduce == 1 then return asked
  let p := AccountView.dataPtr maker
  let money ← checkedAdd64 (← loadU64 p Portfolio.capital) (← loadU64 p Portfolio.locked)
  let mark ← loadU64 ix Request.mark
  let carry ← means money (← loadU64 d Coin.im) mark
  let y ← loadU64 d Coin.y
  let cap ← limitOf (← loadU64 d Coin.x) y (← loadU64 d Coin.lp) mark
    (← loadU64 d (if buys == 1 then Coin.maxLong else Coin.maxShort))
  let longs ← loadU64 d Coin.longs
  let shorts ← loadU64 d Coin.shorts
  let can ← carries carry (if buys == 1 then shorts else longs) y ((← loadU64 d Coin.im) - (← loadU64 d Coin.mm))
  if buys == 1 then longSize asked y (← loadU64 d Coin.yEnd) cap can longs
  else shortSize asked cap can (← loadU64 d Coin.stock) longs shorts

/- The open positions of all users, and the vault's own, after a fill. -/
@[noinline] def book (d q buys reduce : UInt64) : SolanaM Unit := do
  let longs ← loadU64 d Coin.longs
  let shorts ← loadU64 d Coin.shorts
  let long ← loadU64 d Coin.netLong
  let short ← loadU64 d Coin.netShort
  if buys == 1 then
    let (l, s) := netAfter long short q
    storeU64 d Coin.netLong l
    storeU64 d Coin.netShort s
    if reduce == 1 then storeU64 d Coin.shorts (minus shorts q) else storeU64 d Coin.longs (longs + q)
  else
    let (s, l) := netAfter short long q
    storeU64 d Coin.netLong l
    storeU64 d Coin.netShort s
    if reduce == 1 then storeU64 d Coin.longs (minus longs q) else storeU64 d Coin.shorts (shorts + q)

/- A fill of `q` contracts happened that is `better` for the vault than the fair price. The creator and the protocol are owed their parts
of that. Of the rest half goes into the fund and a quarter into `relief`. -/
@[noinline] def filled (d q better : UInt64) : SolanaM Unit := do
  let earned ← fl q better 1000000
  let creator ← fl earned (← loadU64 d Coin.spreadCreator) 10000
  let protocol ← fl earned (← loadU64 d Coin.spreadProtocol) 10000
  storeU64 d Coin.creatorOwed (← checkedAdd64 (← loadU64 d Coin.creatorOwed) creator)
  storeU64 d Coin.protocolOwed (← checkedAdd64 (← loadU64 d Coin.protocolOwed) protocol)
  addFund d (earned - creator - protocol)

/- Core refuses a fill that is further from the mark than its band. That happens to somebody who closes a position of the smaller side while
the larger one has very many of the curve's coins. He gets `edge`, the last price that Core takes, and `relief` pays the vault what a
contract is `worse` for it than the fair price. If that is not enough, the price stays `p`, and Core refuses the order. -/
@[noinline] def atEdge (d q p edge worse better : UInt64) : SolanaM UInt64 := do
  let cost ← cl q worse 1000000
  let relief ← loadU64 d Coin.relief
  if relief < cost then return p
  storeU64 d Coin.relief (relief - cost)
  filled d q better
  return edge

/- The vault's exit price before a fill. A new position has to wait while the mark is far from it. Who only reduces a position need not
wait. -/
@[noinline] def exitNow (d mark buys reduce : UInt64) : SolanaM UInt64 := do
  let exit ← exitPrice (← loadU64 d Coin.x) (← loadU64 d Coin.y) (← loadU64 d Coin.netLong) (← loadU64 d Coin.netShort)
  let far ← tooFar mark exit (← loadU64 d Coin.step) buys
  SolanaM.require (reduce == 1 || far == 0) E.far
  return exit

/- 1 if `relief` may pay for this order: it only reduces, and the curve has not run away from the mark by more than four steps. If it has,
the mark comes closer with every slot, and the order can wait for it. A purchase of a cent does not make that difference. -/
@[noinline] def nearNow (d mark exit buys reduce : UInt64) : SolanaM UInt64 := do
  let step ← loadU64 d Coin.step
  let far ← tooFar exit mark step buys
  return if reduce == 1 && far == 0 then 1 else 0

/- What the vault has in Core above what it must have there with the open positions in the coin account (SPEC 4). -/
@[noinline] def spareAt (d : Ptr) (maker : AccountView) (mark : UInt64) : SolanaM UInt64 := do
  let p := AccountView.dataPtr maker
  let money ← checkedAdd64 (← loadU64 p Portfolio.capital) (← loadU64 p Portfolio.locked)
  let longs ← loadU64 d Coin.longs
  let shorts ← loadU64 d Coin.shorts
  let must ← marginOf (larger longs shorts) mark (rateOf longs shorts (← loadU64 d Coin.im) (← loadU64 d Coin.mm))
  return minus money must

/- The vault's trade on the curve for `q` contracts. Returns the price. Of `spare` the vault can pay what a price costs it that is better
for the trader than the mark. If `near` is 1, the order only reduces, and `relief` may pay for Core's band. -/
@[noinline] def trade (d q mark exit spare buys near : UInt64) : SolanaM UInt64 := do
  let x ← loadU64 d Coin.x
  let y ← loadU64 d Coin.y
  let band := (← loadU64 d Coin.im) - (← loadU64 d Coin.mm)
  let stock ← loadU64 d Coin.stock
  let spread ← loadU64 d Coin.spread
  let far ← fl mark band 10000
  if buys == 1 then
    let cover ← coverBuy x y (← loadU64 d Coin.yEnd) stock q
    putCurve d cover.after
    let most ← fairBuy cover.average mark exit band
    let fair ← payable q (minus mark most) most mark spare
    let p ← cl fair (10000 + spread) 10000
    let edge ← checkedAdd64 mark far
    if near == 1 && edge < p then return (← atEdge d q p edge (minus fair edge) (minus edge fair))
    filled d q (p - fair)
    return p
  else
    let cover ← coverSell x y stock q
    putCurve d cover.after
    let most ← fairSell cover.average mark exit band
    let fair ← payable q (minus most mark) most mark spare
    let p ← fl fair (10000 - spread) 10000
    SolanaM.require (p > 0) E.limit
    let edge := minus mark far
    if near == 1 && p < edge then return (← atEdge d q p edge (minus edge fair) (minus fair edge))
    filled d q (fair - p)
    return p

/- Op 2, called by Core. -/
@[noinline] def quote (accs ix prog : Ptr) : SolanaM Unit := do
  let coin ← account accs 0
  let maker ← account accs 1
  let d ← coinData coin prog
  let reduce ← callerOk coin maker (← account accs 2)
  requestOk d maker ix
  let buys := (← loadU8 ix Request.buys).toUInt64
  let q ← sizeOf d maker ix buys reduce
  SolanaM.require (q > 0) E.limit
  let mark ← loadU64 ix Request.mark
  let exit ← exitNow d mark buys reduce
  book d q buys reduce
  let spare ← spareAt d maker mark
  let p ← trade d q mark exit spare buys (← nearNow d mark exit buys reduce)
  storeU64 d Coin.seq ((← loadU64 d Coin.seq) + 1)
  storeU64 d Coin.header 1413829197 /- "MRET", status 0 -/
  storeU64 d Coin.request (← loadU64 ix Request.number)
  storeU64 d Coin.answerPrice p
  storeU64 d Coin.answerQuantity q
  sysLog64 ((if buys == 1 then 105 else 106) + 2 * reduce) q p (← loadU64 d Coin.x) (← loadU64 d Coin.y)

end Pad
