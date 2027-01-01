import Pad.Admin
import Pad.Launch
import Pad.Move
import Pad.Quote
import Pad.Spot
import Pad.Vault

/-! # The entry point -/
set_option autoImplicit false

namespace Pad
open LeanSVM hiding requireSigner requireWritable
open Kit

/- An op has exactly `count` accounts, all different, and `bytes` bytes of data. Fills the list of accounts. -/
@[noinline] def enter (accs first n len count bytes : UInt64) : SolanaM Unit := do
  SolanaM.require (n == count) E.call
  SolanaM.require (len == bytes) E.call
  loadAccounts accs first 0 count

def program (input : Ptr) : SolanaM Unit := do
  let (n, first, ix, prog) ← Input.parseIxOnly input
  SolanaM.require (ix.len > 0) E.call
  let op ← loadU8 ix.ptr 0
  let accs ← stackAlloc 256
  if op == 2 then
    enter accs first n ix.len 3 64
    quote accs ix.ptr prog
  else if op == 8 then
    enter accs first n ix.len 10 2
    tend accs ix.ptr prog
  else if op == 6 then
    enter accs first n ix.len 8 17
    buy accs ix.ptr prog
  else if op == 7 then
    enter accs first n ix.len 7 17
    sell accs ix.ptr prog
  else if op == 3 then
    enter accs first n ix.len 4 33
    newMint accs ix.ptr prog
  else if op == 4 then
    enter accs first n ix.len 9 2
    launch accs ix.ptr prog
  else if op == 5 then
    enter accs first n ix.len 10 1
    openMarket accs prog
  else if op == 9 then
    enter accs first n ix.len 5 1
    openPortfolio accs prog
  else if op == 10 then
    enter accs first n ix.len 4 1
    claimCreator accs prog
  else if op == 11 then
    enter accs first n ix.len 5 1
    claimProtocol accs prog
  else if op == 12 then
    enter accs first n ix.len 2 33
    offer accs ix.ptr prog
  else if op == 13 then
    enter accs first n ix.len 2 1
    accept accs prog
  else if op == 14 then
    enter accs first n ix.len 23 1
    migrate accs prog
  else if op == 15 then
    enter accs first n ix.len 6 1
    collect accs prog
  else if op == 16 then
    enter accs first n ix.len 1 1
    keep accs prog
  else if op == 0 then
    enter accs first n ix.len 10 249
    initConfig accs ix.ptr prog
  else if op == 1 then
    enter accs first n ix.len 4 249
    setConfig accs ix.ptr prog
  else SolanaM.fail E.call

end Pad
