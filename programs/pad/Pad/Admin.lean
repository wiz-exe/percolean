import Pad.Base

/-! # The config, and who has a role (SPEC 6.2 and 6.12) -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

@[inline] def tierAt (t : Ptr) : SolanaM Unit := do
  tierOk (← loadU64 t 0) (← loadU64 t 8) (← loadU64 t 16) (← loadU64 t 24) (← loadU64 t 32) (← loadU64 t 40)

/- The 31 numbers at `t` are good terms. -/
@[noinline] def termsOk (t : Ptr) : SolanaM Unit := do
  curveOk (← loadU64 t 0) (← loadU64 t 8) (← loadU64 t 16) (← loadU64 t 24) (← loadU64 t 32) (← loadU64 t 40)
  feesOk (← loadU64 t 48) (← loadU64 t 56) (← loadU64 t 64) (← loadU64 t 72) (← loadU64 t 80) (← loadU64 t 88)
    (← loadU64 t 96)
  tierAt (t + 104)
  tierAt (t + 152)
  tierAt (t + 200)

/- The account belongs to the Token program and has `size` bytes. -/
@[noinline] def tokenRecord (acc : AccountView) (size : UInt64) : SolanaM Ptr := do
  requireWords (AccountView.ownerPtr acc) TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3 E.key
  SolanaM.require ((← AccountView.dataLen acc) == size) E.key
  return AccountView.dataPtr acc

/- Writes where the protocol's part goes, and the fees of the pools on Raydium: `treasury` is a wallet, and `fees` a record of Raydium. -/
@[noinline] def putPlaces (d : Ptr) (treasury fees : AccountView) : SolanaM Unit := do
  requireWords (AccountView.ownerPtr treasury) 0 0 0 0 E.key
  requireWords (AccountView.ownerPtr fees) Raydium.id0 Raydium.id1 Raydium.id2 Raydium.id3 E.key
  SolanaM.require ((← AccountView.dataLen fees) == Raydium.configSize) E.key
  pubkeyCopy (d + Config.treasury) (AccountView.keyPtr treasury)
  pubkeyCopy (d + Config.ammConfig) (AccountView.keyPtr fees)

/- Op 0. The admin key of the build makes the config and the dex, once. -/
@[noinline] def initConfig (accs ix prog : Ptr) : SolanaM Unit := do
  let admin ← account accs 0
  let quote ← account accs 3
  let core ← account accs 6
  requireSigner admin E.signer
  requireWords (AccountView.keyPtr admin) Params.admin0 Params.admin1 Params.admin2 Params.admin3 E.admin
  requireCore core
  requireToken (← account accs 7)
  requireSystem (← account accs 8)
  termsOk (ix + 1)
  requireWords (AccountView.keyPtr quote) Sol.mint0 Sol.mint1 Sol.mint2 Sol.mint3 E.key
  let address ← stackAlloc 64
  putAddress address 0 tagConfig 0 0 0
  create accs (new 1 8) address prog prog Config.size
  putAddress address 0 tagDex 0 0 0
  create accs (new 2 8) address prog (AccountView.keyPtr core) Dex.size
  /- Core op 0. The second byte would allow a mint that somebody can freeze -/
  let data ← room
  storeU8 data 0 0
  storeU8 data 1 0
  call accs (shape 6 6 2 1) (list8 (ws 2) (ws 0) (r 3) (w 4) (r 7) (r 8) 0 0) data address
  let d := AccountView.dataPtr (← account accs 1)
  storeU64 d Config.magic Config.magicValue
  storeU64 d Config.dexBump (← loadU64 address 24)
  pubkeyCopy (d + Config.admin) (AccountView.keyPtr admin)
  pubkeyCopy (d + Config.dex) (AccountView.keyPtr (← account accs 2))
  pubkeyCopy (d + Config.coreVault) (AccountView.keyPtr (← account accs 4))
  pubkeyCopy (d + Config.quoteMint) (AccountView.keyPtr quote)
  putPlaces d (← account accs 5) (← account accs 9)
  copyWords (d + Config.terms) (ix + 1) 31

/- Op 1. New terms for the launches after this one. -/
@[noinline] def setConfig (accs ix prog : Ptr) : SolanaM Unit := do
  let admin ← account accs 0
  let config ← account accs 1
  requireSigner admin E.signer
  requireWritable config E.config
  let d ← configData config prog
  requireKey admin (d + Config.admin) E.admin
  termsOk (ix + 1)
  putPlaces d (← account accs 2) (← account accs 3)
  copyWords (d + Config.terms) (ix + 1) 31

/- Where a config or a coin has the key of its role, and the error for anybody else. 32 bytes further is the key of the
one who was named to follow. -/
@[noinline] def roleOf (acc : AccountView) (prog : Ptr) : SolanaM (Ptr × UInt64) := do
  if (← AccountView.dataLen acc) == Config.size then
    requireWritable acc E.config
    let d ← configData acc prog
    return (d + Config.admin, E.admin)
  let d ← coinData acc prog
  return (d + Coin.creator, E.creator)

/- Op 12. The one who has the role names who follows. -/
@[noinline] def offer (accs ix prog : Ptr) : SolanaM Unit := do
  let who ← account accs 0
  let (role, err) ← roleOf (← account accs 1) prog
  requireSigner who E.signer
  requireKey who role err
  pubkeyCopy (role + 32) (ix + 1)

/- Op 13. The one who was named takes the role. -/
@[noinline] def accept (accs prog : Ptr) : SolanaM Unit := do
  let who ← account accs 0
  let (role, _) ← roleOf (← account accs 1) prog
  requireSigner who E.signer
  requireKey who (role + 32) E.pending
  pubkeyCopy role (role + 32)
  zeroWords role 32 4

end Pad
