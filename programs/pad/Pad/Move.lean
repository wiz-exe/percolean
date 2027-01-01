import Pad.Admin
import Pad.Spot

/-! # The move to Raydium (SPEC 6.13 to 6.15)

At the end of the sale three quarters of its money wait in the vault, with as many coins as they buy. Anybody may make a pool on Raydium
from them. Its LP tokens are burned at once, so nobody can take that money out again. Raydium's fee for the creator of the pool comes back
to the coin.

The accounts of `migrate`, by place: 0 payer, 1 coin, 2 SOL vault, 3 coin vault, 4 mover, 5 pool, 6 to 8 the mover's SOL, coins and LP
tokens, 9 config, 10 Raydium's record of the fees, 11 its authority, 12 mint of SOL, 13 mint of the coin, 14 mint of the LP tokens, 15 and
16 the pool's SOL and coins, 17 where Raydium gets its price for a pool, 18 its record of prices, 19 Token, 20 the program for associated
token accounts, 21 System, 22 Raydium. The mover is an address of this program that has nothing but the fees that Raydium owes the coin. -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/-! ## Raydium's instruction for a new pool: 19 accounts and 34 bytes -/

/- Account `i` of the call, as in `putAccount`. -/
@[noinline] def putOne (accs buf i what : UInt64) : SolanaM Unit := do
  let acc ← account accs what
  writeMeta (buf + (40 + 16 * (i &&& 31))) acc ((what >>> 5) &&& 1).toUInt8 ((what >>> 6) &&& 1).toUInt8
  writeAccountInfo (buf + (360 + 56 * (i &&& 31))) acc

/- `signers` has the mover and the pool. -/
@[noinline] def makePool (accs money coins : UInt64) (signers : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 2152
  putOne accs buf 0 (ws 4)
  putOne accs buf 1 (r 10)
  putOne accs buf 2 (r 11)
  putOne accs buf 3 (ws 5)
  putOne accs buf 4 (r 12)
  putOne accs buf 5 (r 13)
  putOne accs buf 6 (w 14)
  putOne accs buf 7 (w 6)
  putOne accs buf 8 (w 7)
  putOne accs buf 9 (w 8)
  putOne accs buf 10 (w 15)
  putOne accs buf 11 (w 16)
  putOne accs buf 12 (w 17)
  putOne accs buf 13 (w 18)
  putOne accs buf 14 (r 19)
  putOne accs buf 15 (r 19)
  putOne accs buf 16 (r 19)
  putOne accs buf 17 (r 20)
  putOne accs buf 18 (r 21)
  let data ← stackAlloc 40
  storeU64 data 0 Raydium.makePool
  storeU64 data 8 money
  storeU64 data 16 coins
  storeU64 data 24 0 /- open from the next second on -/
  storeU8 data 32 1  /- with a fee for the creator, -/
  storeU8 data 33 1  /- always in SOL -/
  let program ← account accs 22
  writeInstruction buf (AccountView.keyPtr program) (buf + 40) 19 data 34
  let seeds ← stackAlloc 176
  storeU64 seeds 144 seeds
  storeU64 seeds 152 4
  putSeeds seeds signers
  storeU64 seeds 160 (seeds + 72)
  storeU64 seeds 168 4
  putSeeds (seeds + 72) (signers + 32)
  let rc ← sysInvokeSignedC buf (buf + 360) 19 (seeds + 144) 2
  SolanaM.require (rc == 0) rc

/-! ## Op 14 -/

/- What the mover needs in lamports: Raydium's price for a pool, the rent of the pool's accounts, and 0.01 SOL for the payer. -/
@[noinline] def costOf (fees : AccountView) : SolanaM UInt64 := do
  let asked ← AccountView.readDataU64 fees Raydium.newPool
  SolanaM.require (asked ≤ 1000000000) E.params
  let rent ← rentFor Raydium.bytes
  checkedAdd64 (← checkedAdd64 asked rent) firstMoney

/- Burns the LP tokens, and the payer gets what the mover still has: two accounts that are not needed any more, and lamports. -/
@[noinline] def clearMover (accs : UInt64) (mover : Ptr) : SolanaM Unit := do
  let data ← room
  storeU8 data 0 8
  storeU64 data 1 (← tokensIn (← account accs 8))
  call accs (shape 19 3 9 1) (list3 (w 8) (w 14) (s 4)) data mover
  storeU8 data 0 9
  call accs (shape 19 3 1 1) (list3 (w 8) (w 0) (s 4)) data mover
  call accs (shape 19 3 1 1) (list3 (w 6) (w 0) (s 4)) data mover
  let rest ← AccountView.lamports (← account accs 4)
  if rest != 0 then
    storeU32 data 0 2
    storeU64 data 4 rest
    call accs (shape 21 2 12 1) (list2 (ws 4) (w 0)) data mover

/- The accounts that Raydium does not check. Returns the coin's data. -/
@[noinline] def moveAccounts (accs prog : Ptr) : SolanaM Ptr := do
  let d ← coinData (← account accs 1) prog
  let c ← configData (← account accs 9) prog
  requireStored (d + Coin.solVault) (← account accs 2)
  requireStored (d + Coin.coinVault) (← account accs 3)
  requireStored (c + Config.ammConfig) (← account accs 10)
  requireStored (c + Config.quoteMint) (← account accs 12)
  requireStored (d + Coin.mint) (← account accs 13)
  requireToken (← account accs 19)
  requireSystem (← account accs 21)
  requireId (← account accs 22) Raydium.id0 Raydium.id1 Raydium.id2 Raydium.id3
  return d

/- Anybody may call it, once. -/
@[noinline] def migrate (accs prog : Ptr) : SolanaM Unit := do
  let d ← moveAccounts accs prog
  let all ← loadU64 d Coin.aside
  let coins ← loadU64 d Coin.out
  SolanaM.require (all > 0) E.moved
  SolanaM.require (all ≤ (← tokensIn (← account accs 2))) E.cash
  let signers ← stackAlloc 64
  putAddress signers 0 tagMover (d + Coin.mint) 0 0
  requireAddress (← account accs 4) signers prog
  putAddress signers 1 tagPool (d + Coin.mint) 0 0
  requireAddress (← account accs 5) (signers + 32) prog
  let cost ← costOf (← account accs 10)
  SolanaM.require (cost < all) E.small
  let money := all - cost
  paySol accs 19 (list3 (w 2) (w 4) (s 1)) cost d
  let coin ← stackAlloc 64
  putCoin coin d
  transfer accs 19 (list4 (w 2) (r 12) (w 6) (s 1)) money 9 coin
  transfer accs 19 (list4 (w 3) (r 13) (w 7) (s 1)) coins 6 coin
  makePool accs money coins signers
  clearMover accs signers
  zeroWords d Coin.out 2 /- out and aside -/
  pubkeyCopy (d + Coin.pool) (AccountView.keyPtr (← account accs 5))
  sysLog64 113 money coins cost 0

/-! ## Op 15 -/

/- Raydium's own instruction `collect_creator_fee_permissionless`, in front of this one, brings the coin's fees to the mover. From there
they go into the vault, and the creator and the protocol are owed their parts. The accounts: 0 coin, 1 SOL vault, 2 mover, 3 the mover's
SOL, 4 mint of SOL, 5 Token. -/
@[noinline] def collect (accs prog : Ptr) : SolanaM Unit := do
  let d ← coinData (← account accs 0) prog
  requireStored (d + Coin.solVault) (← account accs 1)
  requireToken (← account accs 5)
  let mover ← stackAlloc 64
  putAddress mover 0 tagMover (d + Coin.mint) 0 0
  requireAddress (← account accs 2) mover prog
  let all ← loadU64 (← tokenRecord (← account accs 3) 165) tokenAmount
  SolanaM.require (all > 0) E.nothing
  transfer accs 5 (list4 (w 3) (r 4) (w 1) (s 2)) all 9 mover
  let part ← fl all (← loadU64 d Coin.feeCreator) 10000
  storeU64 d Coin.creatorOwed (← checkedAdd64 (← loadU64 d Coin.creatorOwed) part)
  storeU64 d Coin.protocolOwed (← checkedAdd64 (← loadU64 d Coin.protocolOwed) (← checkedSub64 all part))
  sysLog64 114 all part 0 0

/-! ## Op 16 -/

/- If Raydium takes no pool for `patience` slots, anybody may put the money and the coins into the coin's own pool, a part with every call.
In one step they would move the price, if it is not that of the sell-out any more, and who trades before and after it would win. A part
moves it by less than the fees of two trades. -/
@[noinline] def keep (accs prog : Ptr) : SolanaM Unit := do
  let d ← coinData (← account accs 0) prog
  let all ← loadU64 d Coin.aside
  let out ← loadU64 d Coin.out
  SolanaM.require (all > 0) E.moved
  let slot ← getClockSlot
  SolanaM.require ((← checkedAdd64 (← loadU64 d Coin.ended) patience) ≤ slot) E.early
  let x ← loadU64 d Coin.x
  let y ← loadU64 d Coin.y
  let money ← partOf x y all out
  let coins ← fl out money all
  let x' ← checkedAdd64 x money
  let y' ← checkedAdd64 y coins
  storeU64 d Coin.x x'
  storeU64 d Coin.y y'
  storeU64 d Coin.out (out - coins)
  storeU64 d Coin.aside (all - money)
  storeU64 d Coin.ended (slot - patience + pause)
  sysLog64 115 money coins x' y'

end Pad
