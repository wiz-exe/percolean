import LeanSVM.Math
import Pad.Layout

/-!
# The arithmetic (SPEC 4, 6 and 7)

Every amount that the program moves and every number that it stores comes from one of these functions. They know no
accounts and no pointers. `Proofs/` proves of these very definitions what SPEC promises: no overflow goes unnoticed,
the product of the reserves never falls, no coin appears or disappears, and no price is better for a trader than the
curve and the mark.

`x` is the curve's money, `y` its coins, `stock` the vault's own coins. A quantity `q` of a position is in size units
(su): 1 su is 10,000 coin base units.
-/
set_option autoImplicit false

namespace Pad
open LeanSVM

/-! ## Rounding -/

/- `a * b / d`, rounded down. Fails if `d` is 0 or the result does not fit. -/
@[inline] def fl (a b d : UInt64) : SolanaM UInt64 := LeanSVM.Math.mulDiv64 a b d
/- `a * b / d`, rounded up. -/
@[inline] def cl (a b d : UInt64) : SolanaM UInt64 := LeanSVM.Math.mulDiv64Ceil a b d
/- What `q` size units are worth at price `p`, rounded up. -/
@[inline] def value (q p : UInt64) : SolanaM UInt64 := cl q p 1000000

@[noinline] def lesser (a b : UInt64) : UInt64 := if a ≤ b then a else b
@[noinline] def larger (a b : UInt64) : UInt64 := if a ≤ b then b else a
/- `a - b`, or 0 if `b` is larger. -/
@[noinline] def minus (a b : UInt64) : UInt64 := if b ≤ a then a - b else 0

/-! ## The curve -/

/- The most that a price can be in Core. -/
abbrev topPrice : UInt64 := 1000000000000

/- The price of a contract (10^10 coin base units) on the curve. -/
@[noinline] def price (x y : UInt64) : SolanaM UInt64 := do
  if y ≤ x / 100 then return topPrice
  let p ← fl x 10000000000 y
  return larger 1 p

/- The curve and the vault's own coins after a step. -/
structure Curve where
  x : UInt64
  y : UInt64
  stock : UInt64

/- The vault sells `n` coins on the curve, or all it has. -/
@[noinline] def sellCoins (x y stock n : UInt64) : SolanaM Curve := do
  let m := lesser n stock
  let y' ← checkedAdd64 y m
  let out ← fl x m y'
  let x' ← checkedSub64 x out
  return ⟨x', y', stock - m⟩

/- The vault buys `n` coins on the curve, on credit. -/
@[noinline] def buyCoins (x y stock n : UInt64) : SolanaM Curve := do
  let y' ← checkedSub64 y n
  let cost ← cl x n y'
  let x' ← checkedAdd64 x cost
  let stock' ← checkedAdd64 stock n
  return ⟨x', y', stock'⟩

/-! ## Spot trades -/

/- What the curve takes in a buy, the coins it gives, and 1 if these are the last coins of the sale. -/
structure Bought where
  used : UInt64
  out : UInt64
  last : UInt64

/- A buy for `amount`. -/
@[noinline] def spotBuy (x y yEnd status amount : UInt64) : SolanaM Bought := do
  let sum ← checkedAdd64 x amount
  let out ← fl y amount sum
  let left ← checkedSub64 y yEnd
  if status == 1 && left ≤ out then
    let used ← cl x left yEnd
    return ⟨used, left, 1⟩
  return ⟨amount, out, 0⟩

/- From curve to pool: the virtual money goes, and of the coins kept for it the pool gets as many as fit the price.
The rest belongs to the vault. -/
@[noinline] def openPool (x y x0 lp stock : UInt64) : SolanaM Curve := do
  let real ← checkedSub64 x x0
  let fits ← fl real y x
  let kept := lesser lp fits
  SolanaM.require (kept > 0) E.params
  let stock' ← checkedAdd64 stock (lp - kept)
  return ⟨real, kept, stock'⟩

/- What a sale of `amount` coins takes out of the curve, before the fee. -/
@[noinline] def spotSell (x y amount : UInt64) : SolanaM UInt64 := do
  let y' ← checkedAdd64 y amount
  fl x amount y'

/- What a sale may add to the vault's risk without paying for it: 10 bps of the curve's money. -/
@[inline] def freeOf (x : UInt64) : SolanaM UInt64 := fl x 10 10000

/- What `n` contracts of longs cost the vault if they ended now. It holds their coins, which bring the curve's price `p`, while
Core pays them at `mark`. -/
@[noinline] def exposure (n mark p : UInt64) : SolanaM UInt64 := value n (minus mark p)

/- What a sale that moves the curve from `x`, `y` to `x'`, `y'` pays on top of the fee: the exposure that it adds, less the free
part. -/
@[noinline] def extraOf (x y x' y' n mark : UInt64) : SolanaM UInt64 := do
  if n == 0 then return 0
  let before ← exposure n mark (← price x y)
  let after ← exposure n mark (← price x' y')
  return minus after (larger before (← freeOf x))

/- A fee, and the parts of it that the creator and the protocol are owed. The rest is the vault's. -/
structure Fee where
  fee : UInt64
  toCreator : UInt64
  toProtocol : UInt64

/- The fee on `sum`. -/
@[noinline] def feeOf (sum feeBps vaultBps creatorBps minFee : UInt64) : SolanaM Fee := do
  let part ← fl sum feeBps 10000
  let fee := larger part minFee
  let toVault ← fl fee vaultBps 10000
  let toCreator ← fl fee creatorBps 10000
  let given ← checkedAdd64 toVault toCreator
  let toProtocol ← checkedSub64 fee given
  return ⟨fee, toCreator, toProtocol⟩

/-! ## The vault's money -/

/- What everybody who holds coins would get if all of them sold now. -/
@[noinline] def claimOf (x y yEnd lp stock : UInt64) : SolanaM UInt64 := do
  let sale ← checkedSub64 y yEnd
  let own ← checkedAdd64 sale lp
  let ours ← checkedAdd64 own stock
  let others ← checkedSub64 supply ours
  let all ← checkedAdd64 y others
  fl x others all

/- The part of the claim that always stays in the vault. -/
@[inline] def keptOf (claim : UInt64) : SolanaM UInt64 := fl claim 3 4

/- The most contracts that a side may have: `bps` of the coins that the curve still has for buyers, now and after the sale. -/
@[noinline] def limitOf (y yEnd lp bps : UInt64) : SolanaM UInt64 := do
  let sale ← checkedSub64 y yEnd
  let coins ← checkedAdd64 sale lp
  fl coins bps 100000000

/- The margin of `q` contracts at the price `p` for `rate` bps, with a little on top. Core asks for 100,000 at least. -/
@[noinline] def marginOf (q p rate : UInt64) : SolanaM UInt64 := do
  if q == 0 then return 0
  let worth ← value q p
  let part ← cl worth (rate + 20) 10000
  return larger 100000 part

/- The rate that the vault must have for the larger side of the users. A closing on the smaller side makes the vault's own position
larger, and Core asks for the initial margin then. If that side is empty the maintenance margin is enough. -/
@[noinline] def rateOf (longs shorts im mm : UInt64) : UInt64 := if longs == 0 || shorts == 0 then mm else im

/- The money that the vault's portfolio should have in Core for a side that is worth `size`: the initial margin with a quarter
on top, and one dollar. -/
@[noinline] def targetOf (size im : UInt64) : SolanaM UInt64 := do
  let sum ← checkedAdd64 size (size / 4)
  let margin ← cl sum im 10000
  checkedAdd64 margin 1000000

/- What the market's buffer should have if the larger side has `q` contracts: three steps of the price on all of them, but no
more than 30 bps of the curve's money, and at least one dollar. -/
@[noinline] def bufferFor (q top step x : UInt64) : SolanaM UInt64 := do
  let worth ← value q top
  let part ← cl worth (3 * step) 10000
  let most ← fl x 30 10000
  return larger 1000000 (lesser part most)

/-! ## Quotes -/

/- Contracts whose `marginOf` is not more than `money`. Never more than ten million dollars. -/
@[noinline] def means (money im mark : UInt64) : SolanaM UInt64 := do
  if money < 100000 then return 0
  let worth ← fl money 10000 (im + 20)
  fl (lesser worth 10000000000000) 1000000 mark

/- `carry`, or 0 if the vault's money is not enough for the side that the order does not open. -/
@[noinline] def carries (carry other : UInt64) : UInt64 := if carry < other then 0 else carry

/- How much of a new long of `asked` the vault takes, if the limit of a side is `cap`. -/
@[noinline] def longSize (asked y yEnd cap carry longs : UInt64) : SolanaM UInt64 := do
  let left ← checkedSub64 y yEnd
  return lesser (lesser asked (minus (lesser cap carry) longs)) (minus left 1 / 10000)

/- How much of a new short of `asked` the vault takes. After it, and after every long has closed, half of the vault's
own coins are still there. -/
@[noinline] def shortSize (asked cap carry stock longs shorts : UInt64) : SolanaM UInt64 := do
  let forLongs ← checkedMul64 longs 10000
  let coins ← checkedAdd64 (minus stock forLongs / 20000) (shorts / 2)
  return lesser asked (minus (lesser (lesser cap carry) coins) shorts)

/- The price of a fill, the price without the spread, and the curve after it. -/
structure Fill where
  price : UInt64
  fair : UInt64
  after : Curve

/- The vault sells `q` contracts to a trader and buys the coins for it on the curve, as far as the curve still has
coins. -/
@[noinline] def fillBuy (x y yEnd stock q mark spread : UInt64) : SolanaM Fill := do
  let want ← checkedMul64 q 10000
  let left ← checkedSub64 y yEnd
  let n := lesser want (minus left 1)
  let average ← cl x 10000000000 (y - n)
  let fair := larger mark average
  let p ← cl fair (10000 + spread) 10000
  let after ← buyCoins x y stock n
  return ⟨p, fair, after⟩

/- The vault buys `q` contracts from a trader and sells the coins for it on the curve, as far as it has coins. -/
@[noinline] def fillSell (x y stock q mark spread : UInt64) : SolanaM Fill := do
  let want ← checkedMul64 q 10000
  let after ← sellCoins x y stock want
  let average ← fl x 10000000000 after.y
  let fair := lesser mark average
  let p ← fl fair (10000 - spread) 10000
  SolanaM.require (p > 0) E.limit
  return ⟨p, fair, after⟩

/- The two sides of the vault after `own` grows by `q`: first the other side shrinks. -/
@[inline] def netAfter (own other q : UInt64) : UInt64 × UInt64 :=
  let c := lesser q other
  (own + (q - c), other - c)

/-! ## The price for Core -/

/- How far Core lets the price go, in bps, after `passed` slots. -/
@[noinline] def stepNow (step passed : UInt64) : UInt64 := if passed == 1 && step > 1 then step / 2 else step

/- The next price: the curve's, but while somebody holds a position no further from `mark` than Core allows. That is
`step`, and half of it if only one slot has passed. -/
@[noinline] def nextPrice (x y mark step passed held : UInt64) : SolanaM UInt64 := do
  let p ← price x y
  let reach ← fl mark (stepNow step passed) 10000
  let high ← checkedAdd64 mark reach
  return if held == 0 then p else lesser (larger p (minus mark reach)) high

/- The loss of a position that Core has not booked yet, beyond the gain that Core still owes it. -/
@[noinline] def lossOf (raw index entry pnl : UInt64) : SolanaM UInt64 := do
  let lost ← cl raw (minus entry index) 10000000000
  return minus lost pnl

/- What the vault must have in Core for a move from `mark` to `next`: what it loses on its `held` contracts, and then the margin
of the larger side of the users, which has `both`. 0 if that is not more than the margin now. -/
@[noinline] def needFor (held netLong mark next both rate : UInt64) : SolanaM UInt64 := do
  let loss ← value held (if netLong > 0 then minus next mark else minus mark next)
  let now ← marginOf both mark rate
  let then_ ← marginOf both next rate
  let need ← checkedAdd64 loss then_
  return if need ≤ now then 0 else need

/- 1 if the price would rise to `next` and the longs of the users would then be worth more than 12% of the curve's money. -/
@[noinline] def tooLarge (longs mark next x : UInt64) : SolanaM UInt64 := do
  if next ≤ mark then return 0
  let worth ← value longs next
  let most ← fl x 1200 10000
  return if most < worth then 1 else 0

/- The contracts on which the vault gains if the price goes from `mark` to `next`: a fall is good for it while users are net long, and
a rise while they are net short. -/
@[noinline] def gaining (netLong netShort mark next : UInt64) : UInt64 :=
  if next < mark then netLong else if mark < next then netShort else 0

/- 1 if the vault would gain from the move while losers owe it more than 15 bps of the curve's money: of its gain Core has not paid
`unpaid`, and nobody has collected `debt` from the losers yet. -/
@[noinline] def tooEarly (netLong netShort mark next x unpaid debt : UInt64) : SolanaM UInt64 := do
  if gaining netLong netShort mark next == 0 then return 0
  let most ← fl x 15 10000
  return if most < lesser unpaid debt then 1 else 0

/- Contracts of a position with `units` on a side that has `contracts` for `all` units together. -/
@[noinline] def contractsOf (units contracts all : UInt64) : SolanaM UInt64 := do
  if all ≤ contracts then return units
  fl units contracts all

/-! ## The terms of a config (SPEC 6.2) -/

/- One tier: Core's own rules for margins, a target that is enough for a step of the price even if a sixteenth of it is missing, and
our limits. -/
@[noinline] def tierOk (im mm liq step maxLong maxShort : UInt64) : SolanaM Unit := do
  SolanaM.require (1 ≤ step && step ≤ 1000 && im ≤ 10000 && mm ≤ im && liq ≤ mm) E.params
  let five := 5 * step + (12 * (step * step) + 9999) / 10000
  SolanaM.require (mm + step ≤ im && five + liq + (liq * five + 9999) / 10000 ≤ mm) E.params
  let after := ((10000 + step) * (im + 20) + 9999) / 10000
  SolanaM.require (64 * (after + step) ≤ 75 * im) E.params
  SolanaM.require (1 ≤ maxLong && maxLong ≤ 500 && 1 ≤ maxShort && maxShort ≤ 500) E.params

/- The curve: all coins are placed, the coins kept for the pool are enough for a step from curve to pool in which the price does
not jump, and the first price is large enough to move in small steps. -/
@[noinline] def curveOk (x0 y0 sale lp stock : UInt64) : SolanaM Unit := do
  SolanaM.require (1000000 ≤ x0 && x0 ≤ supply && sale < y0 && y0 ≤ 10000000000000000) E.params
  SolanaM.require (0 < sale && sale ≤ supply && 0 < lp && lp ≤ supply && 0 < stock && stock ≤ supply) E.params
  SolanaM.require (sale + lp + stock == supply) E.params
  let raise ← fl x0 sale (y0 - sale)
  let sum ← checkedAdd64 x0 raise
  let fits ← fl raise (y0 - sale) sum
  SolanaM.require (1000000 ≤ fits && fits ≤ lp) E.params
  let first ← price x0 y0
  SolanaM.require (10000 ≤ first) E.params

/- The fees and the spread. -/
@[noinline] def feesOk (feeBps vaultBps creatorBps minFee spread spreadCreator spreadProtocol : UInt64) : SolanaM Unit := do
  SolanaM.require (10 ≤ feeBps && feeBps ≤ 500 && 1 ≤ minFee && minFee ≤ 100000 && spread ≤ 200) E.params
  SolanaM.require (vaultBps ≤ 10000 && creatorBps ≤ 10000 && vaultBps + creatorBps ≤ 10000) E.params
  SolanaM.require (spreadCreator ≤ 10000 && spreadProtocol ≤ 10000 && spreadCreator + spreadProtocol ≤ 10000) E.params

end Pad
