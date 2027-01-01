import LeanSVM.CPI
import Kit.Checks
import Pad.Params
import Pad.Steps

/-!
# Accounts, addresses and calls to other programs

An instruction gets `accs`: a list of pointers to its accounts, in the order of SPEC 6. A call to another program names
its accounts by their places in that list, so one function makes every call.
-/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open LeanSVM.CPI Kit

/-! ## Accounts -/

/- The account at place `i`. The list has room for 32, and the mask shows the compiler that no place is outside. -/
@[inline] def account (accs : Ptr) (i : UInt64) : SolanaM AccountView := rawLoadU64 (accs + (i &&& 31) * 8)

theorem one_less (n : UInt64) (h : ¬n = 0) : (n - 1).toNat < n.toNat := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < n.toNat := by
    have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/- Puts the next `n` accounts, the first of which is at `cur`, into the list from place `i` on. An account that was passed twice is
refused: its second entry is only a mark. -/
def loadAccounts (accs cur i n : UInt64) : SolanaM Unit := do
  if h : n = 0 then return ()
  else
    AccountView.requireNonDup cur E.call
    rawStoreU64 (accs + (i &&& 31) * 8) cur
    let next ← AccountView.nextCursor cur
    loadAccounts accs next (i + 1) (n - 1)
termination_by n.toNat
decreasing_by exact one_less n h

/- Copies `n` words of 8 bytes. -/
def copyWords (dst src n : UInt64) : SolanaM Unit := do
  if h : n = 0 then return ()
  else
    let v ← rawLoadU64 src
    rawStoreU64 dst v
    copyWords (dst + 8) (src + 8) (n - 1)
termination_by n.toNat
decreasing_by exact one_less n h

/- 32 bytes of 0. -/
@[inline] def zeroKey (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 0
  storeU64 p 8 0
  storeU64 p 16 0
  storeU64 p 24 0

/- The key at `k` has these four words. -/
@[noinline] def requireWords (k a b c d err : UInt64) : SolanaM Unit := do
  let k0 ← loadU64 k 0
  let k1 ← loadU64 k 8
  let k2 ← loadU64 k 16
  let k3 ← loadU64 k 24
  SolanaM.require (k0 == a && k1 == b && k2 == c && k3 == d) err

/- The account is the program with this key. -/
@[inline] def requireId (acc : AccountView) (a b c d : UInt64) : SolanaM Unit :=
  requireWords (AccountView.keyPtr acc) a b c d E.program

@[inline] def requireSystem (acc : AccountView) : SolanaM Unit := requireId acc 0 0 0 0
@[inline] def requireToken (acc : AccountView) : SolanaM Unit :=
  requireId acc TOKEN_PROG_W0 TOKEN_PROG_W1 TOKEN_PROG_W2 TOKEN_PROG_W3
@[inline] def requireCore (acc : AccountView) : SolanaM Unit :=
  requireId acc Params.core0 Params.core1 Params.core2 Params.core3

/- The key at `place` is the key of `acc`. -/
@[noinline] def requireStored (place : Ptr) (acc : AccountView) : SolanaM Unit := requireKey acc place E.key

/- The data of a coin account of this program. The account is writable. -/
@[noinline] def coinData (acc : AccountView) (prog : Ptr) : SolanaM Ptr := do
  requireWritable acc E.coin
  requireOwner acc prog E.coin
  SolanaM.require ((← AccountView.dataLen acc) == Coin.size) E.coin
  SolanaM.require ((← AccountView.readDataU64 acc Coin.magic) == Coin.magicValue) E.coin
  return AccountView.dataPtr acc

/- Writes the curve and the vault's own coins. -/
@[inline] def putCurve (d : Ptr) (c : Curve) : SolanaM Unit := do
  storeU64 d Coin.x c.x
  storeU64 d Coin.y c.y
  storeU64 d Coin.stock c.stock

/- Of what the vault earns with a trade (`ours`), half goes into the fund for the market's buffer, and a quarter into `relief`, which
pays for closings that Core's band would stop. -/
@[noinline] def addFund (d ours : UInt64) : SolanaM Unit := do
  storeU64 d Coin.fund (← checkedAdd64 (← loadU64 d Coin.fund) (ours / 2))
  storeU64 d Coin.relief (← checkedAdd64 (← loadU64 d Coin.relief) (ours / 4))

/- The data of the config account. -/
@[noinline] def configData (acc : AccountView) (prog : Ptr) : SolanaM Ptr := do
  requireOwner acc prog E.config
  SolanaM.require ((← AccountView.dataLen acc) == Config.size) E.config
  SolanaM.require ((← AccountView.readDataU64 acc Config.magic) == Config.magicValue) E.config
  return AccountView.dataPtr acc

/- The data of an account of Core with this size and these first four letters. 0 for one that was never made or was
closed. -/
@[noinline] def recordOf (acc core : AccountView) (size : UInt64) (magic : UInt32) : SolanaM Ptr := do
  let ours ← pubkeyEq (AccountView.ownerPtr acc) (AccountView.keyPtr core)
  let len ← AccountView.dataLen acc
  if !ours || len != size then return 0
  let first ← AccountView.readDataU32 acc 0
  return if first == magic then AccountView.dataPtr acc else 0

/-! ## Addresses of this program

An address is described by 32 bytes: its four letters, a key, a second key (0: none), and the bump. A call takes a list of
two of them. -/

/- Puts an address into place `i` of a list. -/
@[inline] def putAddress (list : Ptr) (i : UInt64) (tag : UInt32) (key1 key2 : Ptr) (bump : UInt64) : SolanaM Unit := do
  storeU64 list (32 * i) tag.toUInt64
  storeU64 list (32 * i + 8) key1
  storeU64 list (32 * i + 16) key2
  storeU64 list (32 * i + 24) bump

/- Writes the seeds of an address as Solana wants them: a list of four in 64 bytes, then the letters and the bump. An empty
seed adds nothing to an address, so there are always four. -/
@[inline] def putSeeds (seeds address : Ptr) : SolanaM Unit := do
  let tag ← loadU64 address 0
  let key1 ← loadU64 address 8
  let key2 ← loadU64 address 16
  let bump ← loadU64 address 24
  storeU32 seeds 64 tag.toUInt32
  storeU8 seeds 68 bump.toUInt8
  storeU64 seeds 0 (seeds + 64)
  storeU64 seeds 8 4
  storeU64 seeds 16 key1
  storeU64 seeds 24 (if key1 == 0 then 0 else 32)
  storeU64 seeds 32 key2
  storeU64 seeds 40 (if key2 == 0 then 0 else 32)
  storeU64 seeds 48 (seeds + 68)
  storeU64 seeds 56 1

/- Finds the key and the bump of an address. The key goes to `out`, the bump into the address. -/
@[noinline] def findAddress (address prog out : Ptr) : SolanaM Unit := do
  let seeds ← stackAlloc 72
  putSeeds seeds address
  let rc ← sysTryFindProgramAddress seeds 3 prog out (seeds + 68)
  SolanaM.require (rc == 0) E.address
  let bump ← loadU8 seeds 68
  storeU64 address 24 bump.toUInt64

/- The key of `acc` is this address. The bump goes into the address. -/
@[noinline] def requireAddress (acc : AccountView) (address prog : Ptr) : SolanaM Unit := do
  let out ← stackAlloc 32
  findAddress address prog out
  requireKey acc out E.address

/-! ## Calls

An account in a call is a byte: its place, and whether the call may write to it (32) and whether it signs (64). -/

@[inline] def r (i : UInt64) : UInt64 := i
@[inline] def w (i : UInt64) : UInt64 := i + 32
@[inline] def s (i : UInt64) : UInt64 := i + 64
@[inline] def ws (i : UInt64) : UInt64 := i + 96

@[inline] def list2 (a b : UInt64) : UInt64 := a + b * 256
@[inline] def list3 (a b c : UInt64) : UInt64 := a + b * 256 + c * 65536
@[inline] def list4 (a b c d : UInt64) : UInt64 := a + b * 256 + c * 65536 + d * 16777216
@[inline] def list8 (a b c d e f g h : UInt64) : UInt64 := list4 a b c d + list4 e f g h * 4294967296

/- Which program is called, with how many accounts (1 to 8), how many bytes of data (at most 255), and how many addresses
of this program that sign (0 to 2). -/
@[inline] def shape (program accounts bytes signers : UInt64) : UInt64 :=
  program + (accounts - 1) * 256 + bytes * 65536 + signers * 16777216

/- Room for the data of a call. No call can read past it, since a shape has no more than 255 bytes. -/
@[inline] def room : SolanaM Ptr := stackAlloc 256

/- Writes the `i`-th account of a call: a meta of 16 bytes and an info of 56. -/
@[inline] def putAccount (accs buf list n i : UInt64) : SolanaM Unit := do
  if i < n then
    let what := list >>> (8 * i)
    let acc ← account accs what
    writeMeta (buf + (40 + 16 * i)) acc ((what >>> 5) &&& 1).toUInt8 ((what >>> 6) &&& 1).toUInt8
    writeAccountInfo (buf + (168 + 56 * i)) acc

/- The call itself, with the error of the other program as ours. -/
@[inline] def invoke (buf n signers many : UInt64) : SolanaM Unit := do
  let rc ← sysInvokeSignedC buf (buf + 168) n signers many
  SolanaM.require (rc == 0) rc

/- Calls a program. `signers` is a list of addresses, and not read if nobody signs. -/
@[noinline] def call (accs what list : UInt64) (data signers : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 616
  let n := ((what >>> 8) &&& 7) + 1
  putAccount accs buf list n 0
  putAccount accs buf list n 1
  putAccount accs buf list n 2
  putAccount accs buf list n 3
  putAccount accs buf list n 4
  putAccount accs buf list n 5
  putAccount accs buf list n 6
  putAccount accs buf list n 7
  let program ← account accs what
  writeInstruction buf (AccountView.keyPtr program) (buf + 40) n data ((what >>> 16) &&& 255)
  let many := what >>> 24
  if many == 0 then invoke buf n 0 0
  else
    let seeds ← stackAlloc 176
    storeU64 seeds 144 seeds
    storeU64 seeds 152 4
    putSeeds seeds signers
    if many == 1 then invoke buf n (seeds + 144) 1
    else
      storeU64 seeds 160 (seeds + 72)
      storeU64 seeds 168 4
      putSeeds (seeds + 72) (signers + 32)
      invoke buf n (seeds + 144) 2

/-! ## New accounts -/

/- What an account of `size` bytes must hold to stay. -/
@[noinline] def rentFor (size : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let perByte ← loadU64 buf 0
  let years ← loadU64 buf 8
  /- a floating point number, which is 1.0 on mainnet and 2.0 on older clusters -/
  let two := years == 0x4000000000000000
  SolanaM.require ((two || years == 0x3ff0000000000000) && perByte ≤ 1000000000) Err.unsupportedSysvar
  let one := (size + 128) * perByte
  return if two then one * 2 else one

/- The places of the payer (always 0), a new account and the System program. -/
@[inline] def new (place system : UInt64) : UInt64 := place + system * 256

/- Makes a new account at `address`: `size` bytes that belong to `owner`. Money that somebody sent there before counts for
the rent, so nobody can block it. The bump goes into the address. -/
@[noinline] def create (accs who : UInt64) (address prog owner : Ptr) (size : UInt64) : SolanaM Unit := do
  let place := who &&& 255
  let system := who >>> 8
  let acc ← account accs place
  requireAddress acc address prog
  SolanaM.require ((← AccountView.dataLen acc) == 0) E.address
  let need ← rentFor size
  let there ← AccountView.lamports acc
  let data ← room
  if there < need then
    storeU32 data 0 2
    storeU64 data 4 (need - there)
    call accs (shape system 2 12 0) (list2 (ws 0) (w place)) data 0
  storeU32 data 0 8
  storeU64 data 4 size
  call accs (shape system 1 12 1) (ws place) data address
  storeU32 data 0 1
  pubkeyCopy (data + 4) owner
  call accs (shape system 1 36 1) (ws place) data address

/-! ## Tokens -/

/- The coin account signs. `d` is its data. -/
@[inline] def putCoin (list d : Ptr) : SolanaM Unit := do
  putAddress list 0 tagCoin (d + Coin.mint) 0 (← loadU64 d Coin.bump)

/- SPL Token's TransferChecked. `list` has the places of source, mint, destination and authority. If the authority is an address of this
program, `signer` describes it, and else it is 0. Coins have 6 decimals and SOL has 9. -/
@[noinline] def transfer (accs token list amount decimals : UInt64) (signer : Ptr) : SolanaM Unit := do
  let data ← room
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 decimals.toUInt8
  call accs (shape token 4 10 (if signer == 0 then 0 else 1)) list data signer

/- SOL from the coin's vault to a wallet: SPL Token's UnwrapLamports. `list` has the places of the vault, the wallet and the coin account,
and `d` is the data of the latter. -/
@[noinline] def paySol (accs token list amount : UInt64) (d : Ptr) : SolanaM Unit := do
  let data ← room
  storeU8 data 0 45
  storeU8 data 1 1
  storeU64 data 2 amount
  let signer ← stackAlloc 64
  putCoin signer d
  call accs (shape token 3 10 1) list data signer

@[inline] def tokensIn (acc : AccountView) : SolanaM UInt64 := AccountView.readDataU64 acc tokenAmount

end Pad
