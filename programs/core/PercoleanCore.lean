import Percolator.Core.Program

/-!
# percolean's build of Percolator Core

Every operation runs the handler of upstream, and all accounts look the same. Three rows differ. After them every
market of a dex has the launchpad as its price source, and every new contract comes from a trade with the launchpad's
vault, Op 23. A takeover, Op 15, only moves a contract that exists from one trader to another:

* Op 2, CreateMarket: the dex account must sign too.
* Op 11, Trade between two owners at any size: there is no row for it.
* Op 22, SetPortfolioMatcher: a fourth account, the dex. It must sign, and it must be the dex of the portfolio.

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

/- The rows of upstream, in its order. Only `createMarket` and `setPortfolioMatcher` have another entry, and
`IxOp.trade` is missing. -/
def rows : OpcodeRows :=
  [(IxOp.initDex, initDexEntry),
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
  else if row.1 = IxOp.createMarket then some (row.1, createEntry)
  else if row.1 = IxOp.setPortfolioMatcher then some (row.1, setMatcherEntry)
  else some row

/- The table is upstream's, with its handlers and in its order: `IxOp.trade` is left out, two rows have an entry of this
file, and every other row is the same row. -/
theorem rows_of_upstream : rows = Percolator.Core.rows.filterMap here := rfl

def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)

end Percolean.Core
