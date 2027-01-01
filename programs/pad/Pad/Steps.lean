import LeanSVM.Math
import Pad.Layout

/-!
# The arithmetic (SPEC 4, 6 and 7)

Every amount that the program moves and every number that it stores comes from one of these functions. They know no
accounts and no pointers. `Proofs/` proves of these very definitions what SPEC promises: no overflow goes unnoticed,
the product of the reserves never falls, no coin appears or disappears, and no price is better for a trader than the
one of the vault's coins on the curve.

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

/- The price at which the vault could end all its contracts together: it sells the coins that it holds for the net longs of the
users, or buys back what it sold for their net shorts, and this is the average price of these coins on the curve. Core ends
positions at one price too, so if the vault's own position ends there, that costs it nothing. -/
@[noinline] def exitPrice (x y netLong netShort : UInt64) : SolanaM UInt64 := do
  let sells ← checkedMul64 netLong 10000
  let buys ← checkedMul64 netShort 10000
  let all ← checkedAdd64 y sells
  price x (minus all buys)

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

/- How many coins the vault buys back if `gone` contracts of net shorts ended in Core at `mark`: those that it had sold for them, but no
more than a buyer would get for the money that Core has brought for them. -/
@[noinline] def backFor (gone mark x y yEnd : UInt64) : SolanaM UInt64 := do
  let money ← fl gone mark 1000000
  let sum ← checkedAdd64 x money
  let most ← fl y money sum
  let sold ← checkedMul64 gone 10000
  let left ← checkedSub64 y yEnd
  return lesser (lesser sold most) (minus left 1)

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

/- From curve to pool: `x0` goes, which is the virtual money and the part for Raydium, and of the coins kept for it the pool gets as many
as fit the price. The rest belongs to the vault. -/
@[noinline] def openPool (x y x0 lp stock : UInt64) : SolanaM Curve := do
  let real ← checkedSub64 x x0
  let fits ← fl real y x
  let kept := lesser lp fits
  SolanaM.require (kept > 0) E.params
  let stock' ← checkedAdd64 stock (lp - kept)
  return ⟨real, kept, stock'⟩

/- The part of what the sale brought that goes to the pool on Raydium: as large as the part of the kept coins that is for it. -/
@[noinline] def partFor (x x0 lp out : UInt64) : SolanaM UInt64 := do
  let real ← checkedSub64 x x0
  let both ← checkedAdd64 lp out
  fl real out both

/- The coins that go there with `money`: as many as fit the price, but no more than were kept for it. -/
@[noinline] def movedWith (x y money out : UInt64) : SolanaM UInt64 := do
  let fits ← fl money y x
  return lesser out fits

/- If Raydium takes no pool, this much of the money `all` goes into the coin's own pool at once: no more than a 512th of the pool's money,
and with its part of the coins `out` no more than a 512th of the pool's coins. -/
@[noinline] def partOf (x y all out : UInt64) : SolanaM UInt64 := do
  let most ← fl (y / 512) all out
  return lesser all (lesser (x / 512) most)

/- What a sale of `amount` coins takes out of the curve, before the fee. -/
@[noinline] def spotSell (x y amount : UInt64) : SolanaM UInt64 := do
  let y' ← checkedAdd64 y amount
  fl x amount y'

/- What a trade may add to the vault's risk without paying for it: 3 bps of the curve's money. -/
@[inline] def freeOf (x : UInt64) : SolanaM UInt64 := fl x 3 10000

/- What `n` contracts of net longs cost the vault if they all ended now: Core pays them at `mark`, and the vault sells the coins
that it holds for them. -/
@[noinline] def exposure (n mark x y : UInt64) : SolanaM UInt64 := do
  let p ← exitPrice x y n 0
  value n (minus mark p)

/- What a sale that moves the curve from `x`, `y` to `x'`, `y'` pays on top of the fee: the exposure that it adds, less the free
part. -/
@[noinline] def extraOf (x y x' y' n mark : UInt64) : SolanaM UInt64 := do
  if n == 0 then return 0
  let before ← exposure n mark x y
  let after ← exposure n mark x' y'
  return minus after (larger before (← freeOf x))

/- What `n` contracts of net shorts cost the vault if they all ended now: it buys their coins back, and Core brings it only `mark`. -/
@[noinline] def exposureUp (n mark x y : UInt64) : SolanaM UInt64 := do
  let p ← exitPrice x y 0 n
  value n (minus p mark)

/- The coins that a buy which moves the curve from `x`, `y` to `x'`, `y'` leaves with the vault: what the exposure that it adds, less the
free part, is worth after it. -/
@[noinline] def keptOn (x y x' y' n mark : UInt64) : SolanaM UInt64 := do
  if n == 0 then return 0
  let before ← exposureUp n mark x y
  let after ← exposureUp n mark x' y'
  cl (minus after (larger before (← freeOf x))) y' x'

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

/- The most contracts that a side may have: `bps` of the coins of the pool. Before it opens these are the coins that are kept for it.
Later they are those in it, but no more than its money buys at `mark`: so a sale in front of an order does not raise a limit, unless
`mark` is below the pool's price. -/
@[noinline] def limitOf (x y lp mark bps : UInt64) : SolanaM UInt64 := do
  let worth ← fl y mark 10000000000
  let inPool ← fl y x (larger x worth)
  fl (if lp != 0 then lp else inPool) bps 100000000

/- The margin of `q` contracts at the price `p` for `rate` bps, with a little on top. Core asks for `leastMargin` at least. -/
@[noinline] def marginOf (q p rate : UInt64) : SolanaM UInt64 := do
  if q == 0 then return 0
  let worth ← value q p
  let part ← cl worth (rate + 20) 10000
  return larger leastMargin part

/- The rate that the vault must have for the larger side of the users. A closing on the smaller side makes the vault's own position
larger, and Core asks for the initial margin then. If that side is empty the maintenance margin is enough. -/
@[noinline] def rateOf (longs shorts im mm : UInt64) : UInt64 := if longs == 0 || shorts == 0 then mm else im

/- The money that the vault's portfolio should have in Core for a side that is worth `size`: the initial margin with a quarter
on top, and 0.01 SOL. -/
@[noinline] def targetOf (size im : UInt64) : SolanaM UInt64 := do
  let sum ← checkedAdd64 size (size / 4)
  let margin ← cl sum im 10000
  checkedAdd64 margin firstMoney

/- What the market's buffer may ask for at most, and what the fund behind it may fill up to: from 10 bps of the curve's money for an initial
margin of 20% to 50 bps for one of 100%. Who holds both sides and moves the price until one of them is broke can win what is in the two
if it is closed too late, and all of that was fees. -/
@[noinline] def insuredOf (x im : UInt64) : SolanaM UInt64 := fl x im 2000000

/- What the market's buffer should have if the larger side has `q` contracts: six steps of the price on all of them, but no more than
`insuredOf` allows, and at least 0.01 SOL. -/
@[noinline] def bufferFor (q top step x im : UInt64) : SolanaM UInt64 := do
  let worth ← value q top
  let part ← cl worth (6 * step) 10000
  return larger firstMoney (lesser part (← insuredOf x im))

/-! ## Quotes -/

/- Contracts whose `marginOf` is not more than `money`. Never more than for ten thousand SOL. -/
@[noinline] def means (money im mark : UInt64) : SolanaM UInt64 := do
  if money < leastMargin then return 0
  let worth ← fl money 10000 (im + 20)
  fl (lesser worth 10000000000000) 1000000 mark

/- `carry`, or 0 if the vault's money is not enough for the side that the order does not open, or if that side has so many of the curve's
coins that nobody could close behind it: then the curve's price is too far from the mark for Core, whose band is `im - mm`. Three
quarters of the band leave room for the spread and for what the price does until then. -/
@[noinline] def carries (carry other y band : UInt64) : SolanaM UInt64 := do
  let most ← fl y (3 * band) 400000000
  return if carry < other || most < other then 0 else carry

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

/- The vault's trade on the curve for a fill: the average price of its coins, rounded against the trader, and the curve after
it. -/
structure Cover where
  average : UInt64
  after : Curve

/- The vault buys the coins for `q` contracts, as far as the curve still has coins. -/
@[noinline] def coverBuy (x y yEnd stock q : UInt64) : SolanaM Cover := do
  let want ← checkedMul64 q 10000
  let left ← checkedSub64 y yEnd
  let n := lesser want (minus left 1)
  let average ← cl x 10000000000 (y - n)
  let after ← buyCoins x y stock n
  return ⟨average, after⟩

/- The vault sells the coins of `q` contracts, as far as it has coins. -/
@[noinline] def coverSell (x y stock q : UInt64) : SolanaM Cover := do
  let want ← checkedMul64 q 10000
  let after ← sellCoins x y stock want
  let average ← fl x 10000000000 after.y
  return ⟨average, after⟩

/- What a trader pays who buys, before the spread: the average of the coins. While `mark` is still above the vault's exit price it is as
much more than that. Core asks for more margin if a fill is further than `band` bps from the mark, so it is not less than that. -/
@[noinline] def fairBuy (average mark exit band : UInt64) : SolanaM UInt64 := do
  let late ← cl average mark exit
  let least ← cl mark (10000 - band) 10000
  return larger (larger average late) least

/- What a trader gets who sells, before the spread: the average, as much less than it as `mark` is still below the exit price, and no
more than Core's band. -/
@[noinline] def fairSell (average mark exit band : UInt64) : SolanaM UInt64 := do
  let late ← fl average mark exit
  let most ← fl mark (10000 + band) 10000
  return lesser (lesser average late) most

/- `fair`, or the mark if `fair` is `better` for the trader than the mark and the vault cannot pay that much on `q` contracts out of
`spare`. -/
@[noinline] def payable (q better fair mark spare : UInt64) : SolanaM UInt64 := do
  let loss ← value q better
  return if spare < loss then mark else fair

/- 1 if the mark is more than four steps on the wrong side of the exit price for a new position: the trader would lose the difference as
soon as the mark has followed. -/
@[noinline] def tooFar (mark exit step buys : UInt64) : SolanaM UInt64 := do
  let worse := if buys == 1 then mark else exit
  let better := if buys == 1 then exit else mark
  let most ← fl better (10000 + 4 * step) 10000
  return if most < worse then 1 else 0

/- The two sides of the vault after `own` grows by `q`: first the other side shrinks. -/
@[inline] def netAfter (own other q : UInt64) : UInt64 × UInt64 :=
  let c := lesser q other
  (own + (q - c), other - c)

/-! ## The price for Core -/

/- The next price: the vault's exit price `exit`, but while somebody holds a position no further from `mark` than a quarter of `step`
for each slot that has passed, and no more than `step`. Core would allow twice that speed. From the maintenance margin to the end of a
position it takes 44 slots or more with the tiers of SPEC 3, so a keeper has time to take it over. -/
@[noinline] def nextPrice (exit mark step passed held : UInt64) : SolanaM UInt64 := do
  let reach ← fl mark (step * lesser passed 4) 40000
  let high ← checkedAdd64 mark reach
  return if held == 0 then exit else lesser (larger exit (minus mark reach)) high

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

/- 1 if the price would rise to `next`, and the longs of the users would be more than 12% of the coins that the curve has at that
price. These are `sqrt(x y / next)`, so both sides are compared as squares. -/
@[noinline] def tooLarge (longs mark next x y : UInt64) : SolanaM UInt64 := do
  if next ≤ mark then return 0
  let worth ← value longs next
  let square ← fl worth longs x
  let most ← fl y 144 100000000
  return if most < square then 1 else 0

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

/- One tier: at most the leverage and the limits for which nobody has found a way to drain the vault (docs/ATTACKS.md). The maintenance
margin is between a half and three fifths of the initial one: with less a keeper has too little time, and with more Core's band is too
small for the trades of the vault. It is at least twelve steps of the price, and what Core asks for. Core's other rules follow from
these, and so does this: the vault's target is enough for a step of the price even if a sixteenth of it is missing. -/
@[noinline] def tierOk (im mm liq step maxLong maxShort : UInt64) : SolanaM Unit := do
  SolanaM.require (2000 ≤ im && im ≤ 10000 && mm ≤ im && im ≤ 2 * mm && 5 * mm ≤ 3 * im) E.params
  SolanaM.require (1 ≤ step && step ≤ 1000 && 12 * step ≤ mm && liq ≤ mm) E.params
  let five := 5 * step + (12 * (step * step) + 9999) / 10000
  SolanaM.require (five + liq + (liq * five + 9999) / 10000 ≤ mm) E.params
  SolanaM.require (1 ≤ maxLong && maxLong ≤ 300 && 1 ≤ maxShort && maxShort ≤ 300) E.params

/- The curve: all coins are placed, the coins kept for the two pools (`lp` for the coin's own, `out` for the one on Raydium) are enough
for a step from curve to pool in which the price does not jump, and the first price is large enough to move in small steps. The pools also
need nine tenths of the coins that are kept for them, because the limits for longs and shorts count with all of `lp`, and a side that is
large for its pool can drain the vault. -/
@[noinline] def curveOk (x0 y0 sale lp out stock : UInt64) : SolanaM Unit := do
  SolanaM.require (1000000 ≤ x0 && x0 ≤ supply && sale < y0 && y0 ≤ 10000000000000000) E.params
  SolanaM.require (0 < sale && sale ≤ supply && 0 < stock && stock ≤ supply) E.params
  SolanaM.require (1000000 ≤ lp && lp ≤ supply && 1000000 ≤ out && out ≤ supply) E.params
  SolanaM.require (sale + lp + out + stock == supply) E.params
  let raise ← fl x0 sale (y0 - sale)
  let sum ← checkedAdd64 x0 raise
  let fits ← fl raise (y0 - sale) sum
  SolanaM.require (1000000 ≤ fits && fits ≤ lp + out && 9 * (lp + out) ≤ 10 * fits) E.params
  let first ← price x0 y0
  SolanaM.require (10000 ≤ first) E.params

/- The fees and the spread. After his own part of the fee even the creator pays at least 50 bps for a trade, because he could be the one
who attacks. -/
@[noinline] def feesOk (feeBps vaultBps creatorBps minFee spread spreadCreator spreadProtocol : UInt64) : SolanaM Unit := do
  SolanaM.require (feeBps ≤ 500 && 1 ≤ minFee && minFee ≤ 100000 && spread ≤ 200) E.params
  SolanaM.require (vaultBps ≤ 10000 && creatorBps ≤ 10000 && vaultBps + creatorBps ≤ 10000) E.params
  SolanaM.require (500000 ≤ feeBps * (10000 - creatorBps)) E.params
  SolanaM.require (spreadCreator ≤ 10000 && spreadProtocol ≤ 10000 && spreadCreator + spreadProtocol ≤ 10000) E.params

end Pad
