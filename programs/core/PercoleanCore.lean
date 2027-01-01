import Percolator.Core.Program

/-!
# percolean's build of Percolator Core

Every operation runs the handler of upstream, and all accounts look the same. Four rows differ. After them the money of
a dex can be wrapped SOL, every market of a dex has the launchpad as its price source, and every new contract comes from
a trade with the launchpad's vault, Op 23. A takeover, Op 15, only moves a contract that exists from one trader to
another:

* Op 0, InitDex: the mint may be the one of wrapped SOL. All other checks are upstream's.
* Op 2, CreateMarket: the dex account must sign too.
* Op 11, Trade between two owners at any size: there is no row for it.
* Op 22, SetPortfolioMatcher: a fourth account, the dex. It must sign, and it must be the dex of the portfolio.

Upstream refuses wrapped SOL because the balance of such an account is its lamports less the rent minimum, and anybody
can have it counted again (SyncNative). If the minimum has risen since, the vault then holds less than Core has recorded.
What it lacks is the rise of the minimum for one token account, no matter how many people have money in it, and the one
who withdraws last would miss it. So the deployment puts 0.01 SOL more into the vault, and nobody can take them out
again. They cover a rise of the rent by 34,129 lamports per byte. Until September 2026 the whole rent was 6,960.

The dex account is an address of the launchpad program, so only the launchpad can sign for it. With Op 11 open, or with
a matcher of their own, two accounts of one person could put any size into a coin's market and end it with one broke
side, for the price of the fees.
-/
set_option autoImplicit false

namespace Percolean.Core
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.CheckedDispatch
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Rec (Dex Portfolio)

/-! ### Op 0 -/

section
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord
variable {n : Nat}

/- Upstream's step that makes a token account. `mintOk` is where it refuses the mint of wrapped SOL. -/
@[inline, dsl_unroll] def makeVault (mintOk : AccountView → SolanaM Unit) (vault : CreateTokenCall (Fin n))
    (signer : PdaSigner (Fin n)) (p : Cursor (Fin n)) : SolanaM Unit := do
  let signs ← AccountView.isSigner (p.slot vault.payer)
  SolanaM.require signs Err.missingRequiredSignature
  CPI.checkTokenProg (p.slot vault.tokenProgram)
  mintOk (p.slot vault.mint)
  let group ← signer.write p
  allocateRentExempt (p.slot vault.system) (p.slot vault.payer) (p.slot vault.address.account)
    (AccountView.keyPtr (p.slot vault.tokenProgram)) 165 (by decide) group
  CPI.tokenInitializeAccount3 (p.slot vault.tokenProgram) (p.slot vault.address.account) (p.slot vault.mint)
    (AccountView.keyPtr (p.slot vault.authority))

/- Upstream's entry of a handler that makes a token account, with this step. -/
@[inline, dsl_unroll] def makeEntry {k : Nat} {len : UInt64} {α β : Type} (mintOk : AccountView → SolanaM Unit)
    (vault : CreateTokenCall (Fin n)) (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (input : Ptr) :
    SolanaM Unit :=
  withPrefixTrailing n input Err.invalidAccountData fun cur =>
    runWithSigner vault.address.gate (fun signer p => Handler.slotNow >>= fun now =>
      ((h signer now).withStep fun _ _ _ => makeVault mintOk vault signer).run (Pure.pure now) p) cur vault.owned

/- With upstream's check in its place this is upstream's Op 0. So nothing else differs. -/
theorem init_of_upstream (input : Ptr) :
    Handler.createAccountEntry (.token dexVault) initDex (input := input) =
      makeEntry CreateTokenCall.requireNotWrappedSol dexVault initDex input := rfl

/- Upstream's Op 0, and every mint is good. -/
def initBody (input : Ptr) : SolanaM Unit :=
  unroll_entry (makeEntry (fun _ => Pure.pure ()) dexVault initDex input)

def initEntry (input : Ptr) : SolanaM Unit := exactly InitDexAcc.count initBody (input := input)

end

/-! ### Op 2 -/

open Percolator.Core.Impl.CreateMarket in
/- Upstream's Op 2, and the dex signs. -/
@[inline] def create (x : UInt64) : Handler 2 (Fin Create.count) 217 Seen UInt64 :=
  { CreateMarket.create x with
    specs := [(Create.dex, Dex.account { writable := true, signer := true }), (Create.market, unused)] }

def createEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly create LeanSVM.getClockSlot PErr.aliasedAccounts input

/-! ### Op 22 -/

accounts SetMatcher := pfl, owner, ctx, dex

open SetMatcher in
/- Upstream's Op 22, and the dex of the portfolio signs. -/
@[inline] def setMatcher (_ : UInt64) : Handler 1 (Fin SetMatcher.count) 1 Pubkey Unit where
  targets := fun _ => pfl
  specs := [(pfl, Portfolio.accountOf Portfolio.accountSize { writable := true }), (owner, { signer := true }),
    (dex, { signer := true })]
  errAlias := PErr.aliasedAccounts
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (Portfolio.q.owner pfl) (.account owner)) PErr.ownerMismatch
    check (← same (Portfolio.q.dex pfl) (.account dex)) PErr.dexMismatch
    readKey ctx
  compute := fun _ _ => Pure.pure ()
  fields := fun _ matcher _ _ => Portfolio.set [.matcherCtx matcher]
  event := fun _ slot _ => ⟨22, slot, 0, 0, 0⟩

def setMatcherEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly setMatcher LeanSVM.getClockSlot 1 input

/-! ### The program -/

/- The rows of upstream, in its order. Only `initDex`, `createMarket` and `setPortfolioMatcher` have another entry, and
`IxOp.trade` is missing. -/
def rows : OpcodeRows :=
  [(IxOp.initDex, initEntry),
   (IxOp.createMarket, createEntry),
   (IxOp.updateOracle, NewPrice.priceEntry),
   (IxOp.initPortfolio, NewPortfolio.initEntry),
   (IxOp.depositCollateral, Deposit.collateralEntry),
   (IxOp.withdrawCollateral, Withdraw.withdrawEntry),
   (IxOp.depositCrossMarginBuffer, Deposit.crossMarginBufferEntry),
   (IxOp.withdrawCrossMarginBuffer, PotPayout.crossMarginBufferEntry),
   (IxOp.refreshLeg, PortfolioProgram.refresh.entry),
   (IxOp.liquidate, PortfolioProgram.closeBroken.entry),
   (IxOp.clearDeadLeg, ClearPosition.clearEntry),
   (IxOp.startWindDown, StartWindDown.windDownEntry),
   (IxOp.takeover, TakeoverProgram.entry),
   (IxOp.resolveMarket, Resolve.resolveEntry),
   (IxOp.claimResolved, Claim.claimEntry),
   (IxOp.closeAccount, ClosePortfolio.closePortfolioEntry),
   (IxOp.claimReward, ClaimReward.claimEntry),
   (IxOp.setPortfolioMatcher, setMatcherEntry),
   (IxOp.tradeWithMatcher, TradeWithMatcher.entry),
   (IxOp.depositBankruptcyBuffer, Deposit.bankruptcyBufferEntry),
   (IxOp.withdrawBankruptcyBuffer, PotPayout.bankruptcyBufferEntry),
   (IxOp.closeMarket, CloseMarket.closeMarketEntry),
   (IxOp.closeEmptied, ClosePortfolio.closeEmptiedEntry)]

/- What a row of upstream is here. -/
def here (row : UInt8 × (Ptr → SolanaM Unit)) : Option (UInt8 × (Ptr → SolanaM Unit)) :=
  if row.1 = IxOp.trade then none
  else if row.1 = IxOp.initDex then some (row.1, initEntry)
  else if row.1 = IxOp.createMarket then some (row.1, createEntry)
  else if row.1 = IxOp.setPortfolioMatcher then some (row.1, setMatcherEntry)
  else some row

/- The table is upstream's, with its handlers and in its order: `IxOp.trade` is left out, three rows have an entry of this
file, and every other row is the same row. -/
theorem rows_of_upstream : rows = Percolator.Core.rows.filterMap here := rfl

def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end Percolean.Core
