import Pad.Launch
import Pad.Spot

/-! # The vault's money and the price for Core (SPEC 6.9)

The accounts of `tend`, by place: 0 coin, 1 market, 2 maker (the vault's portfolio), 3 hand, 4 SOL vault, 5 dex,
6 quote mint, 7 Core's vault, 8 Token, 9 Core. In all functions here `d` is the coin's data, `m` the market's and `p` the
portfolio's; `m` or `p` is 0 if there is none. -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/-! ## Calls to Core -/

/- Core's data: the op, and a number. -/
@[inline] def opWith (data : Ptr) (op : UInt8) (v : UInt64) : SolanaM Unit := do
  storeU8 data 0 op
  storeU64 data 1 v

/- Core's ops 6, 24, 25 and 21: money between the SOL vault and the account at `place`, signed by the coin account. -/
@[noinline] def moveMoney (accs d place : UInt64) (op : UInt8) (amount : UInt64) : SolanaM Unit := do
  let data ← room
  opWith data op amount
  let signer ← stackAlloc 64
  putCoin signer d
  call accs (shape 9 7 9 1) (list8 (r 5) (w (place &&& 3)) (s 0) (w 4) (r 6) (w 7) (r 8) 0) data signer

/- Core's op 7: money out of the vault's portfolio, signed by the hand. The market is passed if the vault has a place there. -/
@[noinline] def takeOut (accs d amount place : UInt64) : SolanaM Unit := do
  let data ← room
  opWith data 7 amount
  let signer ← stackAlloc 64
  putAddress signer 0 tagHand (d + Coin.mint) 0 (← loadU64 d Coin.handBump)
  call accs (shape 9 (7 + (place &&& 1)) 9 1) (list8 (r 5) (w 2) (s 3) (w 4) (r 6) (w 7) (r 8) (r 1)) data signer

/- Core's op 10 for the vault's portfolio. -/
@[noinline] def refresh (accs : Ptr) : SolanaM Unit := do
  let data ← room
  storeU8 data 0 10
  call accs (shape 9 3 1 0) (list3 (r 5) (w 2) (w 1)) data 0

/- Core's op 13 for the vault's portfolio: takes away units that are worth no contract. -/
@[noinline] def clearUnits (accs : Ptr) : SolanaM Unit := do
  let data ← room
  storeU8 data 0 13
  call accs (shape 9 2 1 0) (list2 (w 1) (w 2)) data 0

/-! ## Step 1: what Core has -/

/- 1 if the market is there and open for trades. -/
@[noinline] def isLive (m : Ptr) : SolanaM UInt64 := do
  if m == 0 then return 0
  let status ← loadU8 m Market.status
  return if status == 0 then 1 else 0

/- 1 if the vault has a place in the market. -/
@[noinline] def hasPlace (m p : Ptr) : SolanaM UInt64 := do
  if m == 0 || p == 0 then return 0
  let active ← loadU8 p Portfolio.active
  return if active == 0 then 0 else 1

/- The vault's position in Core: contracts that it is short, and contracts that it is long. -/
@[noinline] def position (m p : Ptr) : SolanaM (UInt64 × UInt64) := do
  if (← hasPlace m p) == 0 then return (0, 0)
  let side ← loadU8 p Portfolio.side
  let units ← loadU64 p Portfolio.raw
  if side == 2 then
    let held ← contractsOf units (← loadU64 m Market.oiShort) (← loadU64 m Market.rawShort)
    return (held, 0)
  if side == 1 then
    let held ← contractsOf units (← loadU64 m Market.oiLong) (← loadU64 m Market.rawLong)
    return (0, held)
  return (0, 0)

/- The coin's numbers become Core's. If longs were closed there because they were broke, the vault sells the coins it
held for them. If it was shorts, it buys coins back. When the market has ended it does that for all net shorts at once: Core gives it the
last price for them, whatever the curve does. -/
@[noinline] def sync (d m p : Ptr) : SolanaM Unit := do
  let (short, long) ← position m p
  let still := if (← isLive m) == 1 then long else 0
  releaseCoins d (minus (← loadU64 d Coin.netLong) short)
  takeBack d (minus (← loadU64 d Coin.netShort) still)
  storeU64 d Coin.netLong short
  storeU64 d Coin.netShort still
  if m == 0 then
    zeroWords d Coin.longs 2
  else
    storeU64 d Coin.longs (minus (← loadU64 m Market.oiLong) long)
    storeU64 d Coin.shorts (minus (← loadU64 m Market.oiShort) short)

/-! ## Step 2: the next price -/

/- Not 0 while somebody has a position in Core, or units that are left of one. -/
@[noinline] def inUse (m : Ptr) : SolanaM UInt64 := do
  let contracts := (← loadU64 m Market.oiLong) ||| (← loadU64 m Market.oiShort)
  let units := (← loadU64 m Market.rawLong) ||| (← loadU64 m Market.rawShort)
  return contracts ||| units

/- The price that Core should get now, and 1 if a new one is possible in this slot. A call with `back` gives none: it takes money
from Core, and a price that waits for money would use up the slot. -/
@[noinline] def aim (d m back : UInt64) : SolanaM (UInt64 × UInt64) := do
  let mark ← loadU64 m Market.mark
  let last ← loadU64 m Market.lastSlot
  let slot ← getClockSlot
  if back == 1 || slot ≤ last then return (mark, 0)
  let exit ← exitPrice (← loadU64 d Coin.x) (← loadU64 d Coin.y) (← loadU64 d Coin.netLong) (← loadU64 d Coin.netShort)
  let next ← nextPrice exit mark (← loadU64 m Market.maxMove) (slot - last) (← inUse m)
  return (next, 1)

/-! ## Steps 3 and 4: money for Core -/

/- What the SOL vault must keep: the fees that are owed, what waits for Raydium, and the part of the claim that always stays, or the whole
claim if `back` is 1. -/
@[noinline] def keepNow (d back : UInt64) : SolanaM UInt64 := do
  let fees ← checkedAdd64 (← loadU64 d Coin.creatorOwed) (← loadU64 d Coin.protocolOwed)
  let owed ← checkedAdd64 fees (← loadU64 d Coin.aside)
  let claim ← claimNow d
  let kept ← keptOf claim
  checkedAdd64 owed (if back == 1 then claim else kept)

/- How much of its money may go to Core. -/
@[noinline] def spareNow (accs d : Ptr) : SolanaM UInt64 := do
  let keep ← keepNow d 0
  return minus (← tokensIn (← account accs 4)) keep

/- What it lacks. -/
@[noinline] def missingNow (accs d back : UInt64) : SolanaM UInt64 := do
  let keep ← keepNow d back
  return minus keep (← tokensIn (← account accs 4))

/- What the market's buffer should have. 0.01 SOL are there before the first position opens. -/
@[noinline] def bufferNow (d m top : UInt64) : SolanaM UInt64 := do
  if (← inUse m) == 0 then return firstMoney
  bufferFor (larger (← loadU64 m Market.oiLong) (← loadU64 m Market.oiShort)) top (← loadU64 d Coin.step)
    (← loadU64 d Coin.x) (← loadU64 d Coin.im)

/- The market's buffer pays what broke positions cannot pay. If one of them empties it the market ends. It is filled from the fund only,
and that has nothing but fees and the first 0.01 SOL: so the curve's money pays no more than these, no matter how many go broke. -/
@[noinline] def fundBuffer (accs d m top back : UInt64) : SolanaM Unit := do
  if back == 1 && (← inUse m) == 0 then return ()
  let there ← loadU64 m Market.buffer
  let want ← bufferNow d m top
  if there < want then
    let fund ← loadU64 d Coin.fund
    let a := lesser (lesser (want + want / 2 - there) fund) (← spareNow accs d)
    if leastMove ≤ a then
      storeU64 d Coin.fund (fund - a)
      moveMoney accs d 1 24 a

/- What the vault's portfolio is worth: its money, less what its position lost and Core has not booked yet. -/
@[noinline] def equityNow (m p : Ptr) : SolanaM UInt64 := do
  let money ← checkedAdd64 (← loadU64 p Portfolio.capital) (← loadU64 p Portfolio.locked)
  if (← hasPlace m p) == 0 then return money
  let side ← loadU8 p Portfolio.side
  let index ← loadU64 m (if side == 1 then Market.kLong else Market.kShort)
  let lost ← lossOf (← loadU64 p Portfolio.raw) index (← loadU64 p Portfolio.entryK) (← loadU64 p Portfolio.pnl)
  return minus money lost

/- The contracts of the larger side of the users. -/
@[noinline] def bothNow (d : Ptr) : SolanaM UInt64 := do
  return larger (← loadU64 d Coin.longs) (← loadU64 d Coin.shorts)

/- What it should have. -/
@[noinline] def targetNow (d top : UInt64) : SolanaM UInt64 := do
  let limit ← limitOf (← loadU64 d Coin.x) (← loadU64 d Coin.y) (← loadU64 d Coin.lp) top
    (larger (← loadU64 d Coin.maxLong) (← loadU64 d Coin.maxShort))
  let size ← value (larger (← bothNow d) limit) top
  targetOf size (← loadU64 d Coin.im)

/- Fills the vault's portfolio. Returns 1 if money went in. -/
@[noinline] def fundMaker (accs d m p top : UInt64) : SolanaM UInt64 := do
  let target ← targetNow d top
  let missing := minus target (← equityNow m p)
  if missing ≤ target / 16 then return 0
  let a := lesser missing (← spareNow accs d)
  if a < leastMove then return 0
  moveMoney accs d 2 6 a
  return 1

/-! ## Steps 5 and 6: the price -/

/- 1 if the move to `next` has to wait for the longs of the users, or for losers who have not paid. -/
@[noinline] def mustWait (d m p mark next : UInt64) : SolanaM UInt64 := do
  let x ← loadU64 d Coin.x
  if (← tooLarge (← loadU64 d Coin.longs) mark next x (← loadU64 d Coin.y)) == 1 then return 1
  let debt := minus (← loadU64 m Market.owed) (← loadU64 m Market.pool)
  tooEarly (← loadU64 d Coin.netLong) (← loadU64 d Coin.netShort) mark next x (← loadU64 p Portfolio.pnl) debt

/- `next`, or the old price if the move has to wait: for one of the reasons above, or because the vault's portfolio could not
carry it. -/
@[noinline] def carried (d m p next : UInt64) : SolanaM UInt64 := do
  if p == 0 then return next
  let mark ← loadU64 m Market.mark
  if (← mustWait d m p mark next) == 1 then return mark
  let long ← loadU64 d Coin.netLong
  let held ← checkedAdd64 long (← loadU64 d Coin.netShort)
  let rate := rateOf (← loadU64 d Coin.longs) (← loadU64 d Coin.shorts) (← loadU64 d Coin.im) (← loadU64 d Coin.mm)
  let need ← needFor held long mark next (← bothNow d) rate
  let equity ← equityNow m p
  return if equity < need then mark else next

/- Core gets the price, and the coin account remembers it. -/
@[noinline] def setPrice (accs d m p next : UInt64) : SolanaM Unit := do
  let new ← carried d m p next
  let data ← room
  opWith data 4 new
  let signer ← stackAlloc 64
  putCoin signer d
  call accs (shape 9 2 9 1) (list2 (w 1) (s 0)) data signer
  storeU64 d Coin.mark new
  let x ← loadU64 d Coin.x
  let y ← loadU64 d Coin.y
  let exact ← price x y
  sysLog64 109 new exact x y

/-! ## Step 7: what the vault's position gained or lost -/

/- Core settles the vault's position. If a bankruptcy left the vault units that are worth no contract, they go: Core refuses
new positions on a side that has units but no contract. -/
@[noinline] def settle (accs m p : UInt64) : SolanaM Unit := do
  refresh accs
  let status ← loadU8 m Market.status
  let units ← loadU64 p Portfolio.raw
  let (short, long) ← position m p
  if status != 2 && units != 0 && (short ||| long) == 0 then clearUnits accs

/-! ## Steps 8 and 9: money back -/

/- How much comes back from the vault's portfolio. While the market is open the initial margin of the larger side of the users
stays, so that Core refuses no closing of the other side because the vault lacks money. -/
@[noinline] def surplus (accs d m p back : UInt64) : SolanaM UInt64 := do
  let capital ← loadU64 p Portfolio.capital
  let place ← hasPlace m p
  let live ← isLive m
  if live == 0 && place == 0 then return capital
  let mark ← loadU64 m Market.mark
  let equity ← equityNow m p
  let missing ← missingNow accs d back
  let target ← targetNow d mark
  let margin ← marginOf (← bothNow d) mark (← loadU64 d Coin.im)
  let above := if target + target / 2 < equity then equity - target else 0
  let a := lesser (larger missing above) (lesser capital (minus equity (larger (← loadU64 p Portfolio.totalIm) margin)))
  return if a < leastMove then 0 else a

@[noinline] def bringBack (accs d m p back : UInt64) : SolanaM Unit := do
  let a ← surplus accs d m p back
  if a != 0 then
    takeOut accs d a (← hasPlace m p)

/- 1 if a side has units but no contract. Core gives nothing back from the buffer then. -/
@[noinline] def uncleared (m : Ptr) : SolanaM UInt64 := do
  let long ← loadU64 m Market.oiLong
  let short ← loadU64 m Market.oiShort
  let longUnits ← loadU64 m Market.rawLong
  let shortUnits ← loadU64 m Market.rawShort
  return if (long == 0 && longUnits != 0) || (short == 0 && shortUnits != 0) then 1 else 0

/- What the buffer has above one and a half times of what it should have, while the market is open. -/
@[noinline] def bufferAbove (d m there : UInt64) : SolanaM UInt64 := do
  let live ← isLive m
  let waits ← uncleared m
  if live == 0 || waits == 1 then return 0
  let want ← bufferNow d m (← loadU64 m Market.mark)
  return minus there (want + want / 2)

/- How much comes back from the market's buffer: all of it after the end of the market, what the vault lacks while nobody has a
position, and else what the buffer has too much. -/
@[noinline] def bufferBack (accs d m back : UInt64) : SolanaM UInt64 := do
  let there ← loadU64 m Market.buffer
  let status ← loadU8 m Market.status
  if status == 2 then return there
  let used ← inUse m
  if used == 0 then return lesser there (← missingNow accs d back)
  bufferAbove d m there

/- The market's two pots: the buffer, and what Core has left over. What comes back from the buffer may go there again. -/
@[noinline] def emptyPots (accs d m back : UInt64) : SolanaM Unit := do
  let a ← bufferBack accs d m back
  let status ← loadU8 m Market.status
  if a != 0 && (status == 2 || leastMove ≤ a) then
    moveMoney accs d 1 25 a
    storeU64 d Coin.fund (← checkedAdd64 (← loadU64 d Coin.fund) a)
  if (← loadU64 m Market.reward) != 0 then moveMoney accs d 1 21 0

/- The fund keeps no more than what the buffer has less than `insuredOf`, and `relief` no more than a thousandth of `x`. The rest of the
fees stays with the vault for good. -/
@[noinline] def trimFund (d m : UInt64) : SolanaM Unit := do
  let there ← if m == 0 then pure 0 else loadU64 m Market.buffer
  let x ← loadU64 d Coin.x
  let most ← insuredOf x (← loadU64 d Coin.im)
  storeU64 d Coin.fund (lesser (← loadU64 d Coin.fund) (minus most there))
  storeU64 d Coin.relief (lesser (← loadU64 d Coin.relief) (x / 1000))

/-! ## The instruction -/

/- Steps 3 and 4. Returns 1 if money went into the vault's portfolio. -/
@[noinline] def fundBoth (accs d m p back top : UInt64) : SolanaM UInt64 := do
  fundBuffer accs d m top back
  if back == 1 || p == 0 then return 0
  fundMaker accs d m p top

/- Steps 2 to 6, for an open market. Returns 1 if money went into the vault's portfolio. -/
@[noinline] def keepUp (accs d m p back : UInt64) : SolanaM UInt64 := do
  if (← isLive m) == 0 then return 0
  let (next, new) ← aim d m back
  let went ← fundBoth accs d m p back (larger (← loadU64 m Market.mark) next)
  if new == 1 then setPrice accs d m p next
  return went

/- Op 8. Anybody may call it, and the caller decides nothing but whether the vault's spare money should come back. Then Core gets no
price. -/
@[noinline] def tend (accs ix prog : Ptr) : SolanaM Unit := do
  let d ← coinData (← account accs 0) prog
  requireStored (d + Coin.market) (← account accs 1)
  requireStored (d + Coin.maker) (← account accs 2)
  requireStored (d + Coin.solVault) (← account accs 4)
  requireCore (← account accs 9)
  let back := (← loadU8 ix 1).toUInt64
  SolanaM.require (back ≤ 1) E.call
  let m ← recordOf (← account accs 1) (← account accs 9) Market.size Market.magicValue
  let p ← recordOf (← account accs 2) (← account accs 9) Portfolio.size Portfolio.magicValue
  sync d m p
  let went ← keepUp accs d m p back
  if p != 0 then
    if (← hasPlace m p) == 1 then settle accs m p
    if went == 0 then bringBack accs d m p back
  if m != 0 then emptyPots accs d m back
  trimFund d m

end Pad
