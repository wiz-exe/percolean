import Pad.Vault
import Proofs.Price
import Proofs.Vault
import Proofs.Program

/-!
# `tend`: what it decides with the numbers in the accounts (SPEC 6.9)

`Proofs.Vault` is about the arithmetic alone. This file is about the functions of `Pad.Vault` that read the accounts and decide:

1. What has to stay in the coin's vault, what it can spare and what it lacks (I7). What waits for Raydium always stays.
2. The next price goes towards the vault's exit price, at the pace of the tier and inside Core's step. A call with `back` = 1 gives none.
3. What goes into Core is never more than the vault can spare, so I7 holds right after it. What goes into the market's buffer is no more
   than the fund either, and the fund has exactly that much less.
4. Whichever price Core gets, the vault can pay the move, and what I8 asks for at that price is still there.
5. What comes back from Core leaves what I8 asks for.
6. While somebody has a position, what comes back from the market's buffer leaves one and a half times of what it should have. Whatever
   comes back, the fund has exactly that much more. In the end the fund and `relief` are cut to their limits.
7. The coin's numbers become Core's (I5, I6). For longs that ended there the vault sells coins on the curve, for shorts it buys coins back.
   It pays no more for them than these contracts are worth at the last price that Core got. That never fails, and no coin gets lost (I1).

A call to another program can change every account that it gets. So the theorems about payments say what is true right before
the call, and how much is in it. What Core and the Token program do with it is outside of these proofs. -/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. What has to stay in the vault (I7) -/

/- What the coin owes to its creator and to the protocol. -/
def owed (s : SvmState) (d : UInt64) : Nat := num s d Coin.creatorOwed + num s d Coin.protocolOwed

/- The SOL in the coin's own vault. That is the account at place 4 of the list. -/
def inVault (s : SvmState) (accs : UInt64) : Nat :=
  (s.readU64 (s.readU64 (accs + 4 * 8) + (ABI.accDataOffset + tokenAmount))).toNat

/- What the program reads there. -/
private theorem inVault_ok {accs vault sol : UInt64} {s1 s2 : SvmState} (h1 : account accs 4 s = .ok vault s1)
    (h2 : tokensIn vault s1 = .ok sol s2) : inVault s accs = sol.toNat ∧ s2 = s := by
  cases h1
  cases h2
  exact ⟨rfl, rfl⟩

/- The claim: what everybody who holds coins would get if all of them sold now, with the numbers in the coin account. The coins that are
kept for the coin's own pool (`lp`) and for the one on Raydium (`out`) are nobody's. -/
theorem claimNow_ok {d claim : UInt64} (h : claimNow d s = .ok claim s') :
    let others := 10 ^ 15 - (num s d Coin.y - num s d Coin.yEnd) - (num s d Coin.lp + num s d Coin.out) - num s d Coin.stock
    claim.toNat = num s d Coin.x * others / (num s d Coin.y + others) ∧ s' = s := by
  intro others
  unfold claimNow at h
  obtain ⟨lp, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlp, rfl⟩ := load_num h1
  obtain ⟨out, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hout, rfl⟩ := load_num h2
  obtain ⟨both, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hboth, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨x, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hx, rfl⟩ := load_num h4
  obtain ⟨y, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hy, rfl⟩ := load_num h5
  obtain ⟨yEnd, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hyEnd, rfl⟩ := load_num h6
  obtain ⟨stock, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hstock, rfl⟩ := load_num h7
  obtain ⟨_, _, _, hclaim, rfl⟩ := claimOf_ok k7
  refine ⟨?_, rfl⟩
  rw [hclaim, hboth, ← hx, ← hy, ← hyEnd, ← hlp, ← hout, ← hstock]

/- What has to stay: the fees that are owed, what waits for Raydium (`aside`), and three quarters of the claim. If the caller asks for the
money in Core (`back` = 1), the whole claim. -/
theorem keepNow_ok {d back keep : UInt64} (h : keepNow d back s = .ok keep s') :
    ∃ claim : UInt64, claimNow d s = .ok claim s ∧
      keep.toNat = owed s d + num s d Coin.aside + (if back = 1 then claim.toNat else claim.toNat * 3 / 4) ∧ s' = s := by
  unfold keepNow at h
  obtain ⟨creator, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hcreator, rfl⟩ := load_num h1
  obtain ⟨protocol, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hprotocol, rfl⟩ := load_num h2
  obtain ⟨fees, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hfees, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨aside, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨haside, rfl⟩ := load_num h4
  obtain ⟨sum, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h5
  obtain ⟨claim, s6, h6, k6⟩ := bind_ok k5
  cases (claimNow_ok h6).2
  obtain ⟨kept, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hkept, rfl⟩ := keptOf_ok h7
  obtain ⟨hkeep, _, rfl⟩ := checkedAdd64_ok k7
  refine ⟨claim, h6, ?_, rfl⟩
  unfold owed
  rw [hkeep, hsum, hfees, hcreator, hprotocol, haside]
  by_cases hb : back = 1
  · rw [ite_eq_left hb, ite_eq_left (beq_iff_eq.mpr hb)]
  · rw [ite_eq_right hb, ite_eq_right (mt beq_iff_eq.mp hb), hkept]

/- What may go to Core is what the vault has beyond that. -/
theorem spareNow_ok {accs d spare : UInt64} (h : spareNow accs d s = .ok spare s') :
    ∃ claim : UInt64, claimNow d s = .ok claim s ∧
      spare.toNat = inVault s accs - (owed s d + num s d Coin.aside + claim.toNat * 3 / 4) ∧ s' = s := by
  unfold spareNow at h
  obtain ⟨keep, s1, h1, k1⟩ := bind_ok h
  obtain ⟨claim, hclaim, hkeep, rfl⟩ := keepNow_ok h1
  obtain ⟨vault, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨sol, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hsol, rfl⟩ := inVault_ok h2 h3
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  exact ⟨claim, hclaim, by rw [minus_toNat, hkeep, hsol, ite_eq_right (by decide)], rfl⟩

/- I7 for every payment into Core: whatever part `a` of the spare money goes there, the fees that are owed, what waits for Raydium and three
quarters of the claim stay in the coin's vault. -/
theorem spareNow_keeps {accs d spare claim : UInt64} {s1 : SvmState} (h : spareNow accs d s = .ok spare s')
    (hc : claimNow d s = .ok claim s1) {a : Nat} (ha : a ≤ spare.toNat) :
    a = 0 ∨ owed s d + num s d Coin.aside + claim.toNat * 3 / 4 + a ≤ inVault s accs := by
  obtain ⟨claim', h1, hspare, _⟩ := spareNow_ok h
  rw [h1] at hc
  cases hc
  omega

/- The vault can pay `a` and keeps what has to stay: the fees that are owed, what waits for Raydium, and three quarters of the claim. -/
def Spares (accs d a : UInt64) (s : SvmState) : Prop :=
  ∃ claim : UInt64, claimNow d s = .ok claim s ∧ owed s d + num s d Coin.aside + claim.toNat * 3 / 4 + a.toNat ≤ inVault s accs

/- What the vault lacks. If all of it comes back from Core, the vault can pay every holder with `back` = 1, and three
quarters of the claim with `back` = 0, and what waits for Raydium is there too. -/
theorem missingNow_ok {accs d back missing : UInt64} (h : missingNow accs d back s = .ok missing s') :
    ∃ claim : UInt64, claimNow d s = .ok claim s ∧
      missing.toNat = owed s d + num s d Coin.aside + (if back = 1 then claim.toNat else claim.toNat * 3 / 4) - inVault s accs ∧
      s' = s := by
  unfold missingNow at h
  obtain ⟨keep, s1, h1, k1⟩ := bind_ok h
  obtain ⟨claim, hclaim, hkeep, rfl⟩ := keepNow_ok h1
  obtain ⟨vault, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨sol, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hsol, rfl⟩ := inVault_ok h2 h3
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  exact ⟨claim, hclaim, by rw [minus_toNat, hkeep, hsol], rfl⟩

/-! ## 2. The next price -/

/- Nobody has a position in the market, nor units that are left of one. -/
def Unused (s : SvmState) (m : UInt64) : Prop :=
  num s m Market.oiLong = 0 ∧ num s m Market.oiShort = 0 ∧ num s m Market.rawLong = 0 ∧ num s m Market.rawShort = 0

/- What `inUse` reads is 0 exactly if the market is unused. -/
theorem inUse_ok {m used : UInt64} (h : inUse m s = .ok used s') : (used = 0 ↔ Unused s m) ∧ s' = s := by
  unfold inUse at h
  obtain ⟨a, s1, h1, k1⟩ := bind_ok h
  obtain ⟨ha, rfl⟩ := load_num h1
  obtain ⟨b, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hb, rfl⟩ := load_num h2
  obtain ⟨c, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hc, rfl⟩ := load_num h3
  obtain ⟨e, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨he, rfl⟩ := load_num h4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  refine ⟨?_, rfl⟩
  unfold Unused
  have zero (v : UInt64) : v = 0 ↔ v.toNat = 0 := by
    rw [← UInt64.toNat_inj]
    rfl
  rw [ha, hb, hc, he, UInt64.or_eq_zero_iff, UInt64.or_eq_zero_iff, UInt64.or_eq_zero_iff, zero, zero, zero, zero, and_assoc]

/- The data of an account is above the stack and far below the end of the memory. -/
def IsData (d : UInt64) : Prop := ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 63

/- Reading the clock changes no account. It is written to the stack. -/
theorem clock_ok {slot : UInt64} (h : getClockSlot s = .ok slot s') :
    slot = s.slot ∧ ∀ d o : UInt64, IsData d → o.toNat < 2 ^ 32 → s'.readU64 (d + o) = s.readU64 (d + o) := by
  have lo : ACC_MEM_LO.toNat = 2 ^ 34 := rfl
  have most : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
  have apart {t : SvmState} {a b v : UInt64} (hab : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) (ha : a.toNat + 8 < 2 ^ 64)
      (hb : b.toNat + 8 < 2 ^ 64) : (t.writeU64 a v).readU64 b = t.readU64 b := by
    have ea : (a + 8).toNat = a.toNat + 8 := add_toNat ha
    have eb : (b + 8).toNat = b.toNat + 8 := add_toNat hb
    refine SvmState.readU64_writeU64_disjoint _ _ _ _ ?_ ?_ ?_
    · rw [le_toNat, le_toNat, ea, eb]
      exact hab
    · rw [le_toNat, most]
      omega
    · rw [le_toNat, most]
      omega
  unfold getClockSlot at h
  obtain ⟨buf, s1, h1, k1⟩ := bind_ok h
  have e1 : s1 = { s with stackSp := buf } := by
    cases h1
    rfl
  subst e1
  obtain ⟨rc, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hrc, rfl⟩ := require_ok h3
  cases k3
  unfold getClock sysGetClock at h2
  split at h2
  · cases h2
    exact absurd hrc (by decide)
  split at h2
  · cases h2
  rename_i hc
  rw [Bool.or_eq_true, not_or, decide_eq_true_eq, lo] at hc
  have hbuf : buf.toNat < 2 ^ 34 := by omega
  have at_ (k : UInt64) (hk : k.toNat ≤ 32) : (buf + k).toNat = buf.toNat + k.toNat := add_toNat (by omega)
  have p8 := at_ 8 (by decide)
  have p16 := at_ 16 (by decide)
  have p24 := at_ 24 (by decide)
  have p32 := at_ 32 (by decide)
  rw [show (8 : UInt64).toNat = 8 from rfl] at p8
  rw [show (16 : UInt64).toNat = 16 from rfl] at p16
  rw [show (24 : UInt64).toNat = 24 from rfl] at p24
  rw [show (32 : UInt64).toNat = 32 from rfl] at p32
  cases h2
  constructor
  · rw [apart, apart, apart, apart, SvmState.readU64_writeU64_same] <;> omega
  · intro d o hd ho
    have ed : (d + o).toNat = d.toNat + o.toNat := add_toNat (by unfold IsData at hd; omega)
    unfold IsData at hd
    rw [lo] at hd
    rw [apart, apart, apart, apart, apart] <;> first | rfl | omega

/- What step 2 gives. Core gets a new price only if the caller does not ask for money back, and once in a slot. It is the one
of SPEC 6.9, from the vault's exit price and the numbers in the accounts. -/
theorem aim_ok {d m back next new : UInt64} (h : aim d m back s = .ok (next, new) s') (hd : IsData d) (hm : IsData m) :
    (new = 0 ∧ next = s.readU64 (m + Market.mark) ∧ (back = 1 ∨ s.slot.toNat ≤ num s m Market.lastSlot)) ∨
    (new = 1 ∧ back ≠ 1 ∧ num s m Market.lastSlot < s.slot.toNat ∧ ∃ exit passed used : UInt64,
      exit.toNat = exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort) ∧
      passed.toNat = s.slot.toNat - num s m Market.lastSlot ∧ (used = 0 ↔ Unused s m) ∧
      nextPrice exit (s.readU64 (m + Market.mark)) (s.readU64 (m + Market.maxMove)) passed used s' = .ok next s') := by
  unfold aim at h
  obtain ⟨mark, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, e1⟩ := load_ok h1
  subst e1
  obtain ⟨last, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hlast, e2⟩ := load_num h2
  subst e2
  obtain ⟨slot, t, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, same⟩ := clock_ok h3
  have hc : (back == 1 || decide (s2.slot ≤ last)) = true ↔ back = 1 ∨ s2.slot.toNat ≤ num s2 m Market.lastSlot := by
    rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, le_toNat, hlast]
  split at k3
  · rename_i hw
    obtain ⟨hp, _⟩ := pure_ok k3
    cases hp
    exact .inl ⟨rfl, rfl, hc.mp hw⟩
  · rename_i hw
    have hw := not_or.mp (mt hc.mpr hw)
    obtain ⟨x, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨rfl, e4⟩ := load_ok h4
    subst e4
    obtain ⟨y, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨rfl, e5⟩ := load_ok h5
    subst e5
    obtain ⟨netLong, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨rfl, e6⟩ := load_ok h6
    subst e6
    obtain ⟨netShort, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨rfl, e7⟩ := load_ok h7
    subst e7
    obtain ⟨exit, s8, h8, k8⟩ := bind_ok k7
    obtain ⟨hexit, e8⟩ := exitPrice_ok h8
    subst e8
    obtain ⟨move, s9, h9, k9⟩ := bind_ok k8
    obtain ⟨rfl, e9⟩ := load_ok h9
    subst e9
    obtain ⟨used, s10, h10, k10⟩ := bind_ok k9
    obtain ⟨hused, e10⟩ := inUse_ok h10
    subst e10
    obtain ⟨p, s11, h11, k11⟩ := bind_ok k10
    obtain ⟨_, e11⟩ := nextPrice_ok h11
    subst e11
    obtain ⟨hp, e12⟩ := pure_ok k11
    subst e12
    cases hp
    refine .inr ⟨rfl, hw.1, Nat.lt_of_not_le hw.2, exit, s2.slot - last, used, ?_, ?_, ?_, ?_⟩
    · rw [hexit, same d _ hd (by decide +kernel), same d _ hd (by decide +kernel), same d _ hd (by decide +kernel),
        same d _ hd (by decide +kernel)]
      rfl
    · rw [hlast] at hw ⊢
      exact sub_toNat (by omega)
    · rw [hused]
      unfold Unused num
      rw [same m _ hm (by decide +kernel), same m _ hm (by decide +kernel), same m _ hm (by decide +kernel),
        same m _ hm (by decide +kernel)]
    · rw [same m _ hm (by decide +kernel)] at h11
      exact h11

/- A call with `back` = 1 leaves the price alone: step 2 gives the price that Core has, and says that there is no new one. -/
theorem aim_back {d m next new : UInt64} (h : aim d m 1 s = .ok (next, new) s') :
    next = s.readU64 (m + Market.mark) ∧ new = 0 := by
  unfold aim at h
  obtain ⟨mark, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, _⟩ := load_ok h1
  obtain ⟨last, s2, _, k2⟩ := bind_ok k1
  obtain ⟨slot, t, _, k3⟩ := bind_ok k2
  rw [ite_eq_left (by rw [show ((1 : UInt64) == 1) = true from rfl, Bool.true_or])] at k3
  obtain ⟨hp, _⟩ := pure_ok k3
  cases hp
  exact ⟨rfl, rfl⟩

/- Every new price is one that Core takes: above 0, at most 10 ^ 12, and while somebody has a position no further from the mark than Core
allows it (`coreStep`). It is no further away than the pace of the market either: a quarter of `maxMove` bps of the mark for each slot since
the last price, but for no more than four of them. A new market has the mark 0, but then nobody has a position yet. -/
theorem aim_inside {d m back next : UInt64} (h : aim d m back s = .ok (next, 1) s') (hd : IsData d) (hm : IsData m) :
    let mark := num s m Market.mark
    let step := num s m Market.maxMove
    let passed := s.slot.toNat - num s m Market.lastSlot
    let core := mark * coreStep step passed / 10 ^ 4
    let reach := mark * (step * min passed 4)
    (¬ Unused s m → 1 ≤ mark ∧ mark ≤ 10 ^ 12) →
    1 ≤ next.toNat ∧ next.toNat ≤ 10 ^ 12 ∧ (¬ Unused s m → (mark ≤ next.toNat + core ∧ next.toNat ≤ mark + core) ∧
      mark * 40000 ≤ next.toNat * 40000 + reach ∧ next.toNat * 40000 ≤ mark * 40000 + reach) := by
  intro mark step passed core reach hmark
  rcases aim_ok h hd hm with ⟨h0, _⟩ | ⟨_, _, _, exit, passed', used, hexit, hpassed, hused, hnext⟩
  · exact absurd h0 (by decide)
  · have he : 1 ≤ exit.toNat ∧ exit.toNat ≤ 10 ^ 12 := by
      rw [hexit]
      exact priceAt_range _ _
    by_cases hu : Unused s m
    · obtain ⟨hv, _⟩ := nextPrice_ok hnext
      rw [ite_eq_left (hused.mpr hu)] at hv
      exact ⟨by omega, by omega, fun hn => absurd hu hn⟩
    · obtain ⟨h1, h2⟩ := nextPrice_range hnext he (hmark hu)
      have hr := nextPrice_core hnext (mt hused.mp hu)
      have hs := nextPrice_slots hnext (mt hused.mp hu)
      rw [hpassed] at hr hs
      exact ⟨h1, h2, fun _ => ⟨hr, hs⟩⟩

/- So the mark can arrive: the next price is the exit price itself as soon as that is inside the reach of this pace, and always while
nobody has a position. Whether Core gets it now or the move has to wait is decided in step 5 (`carried`). Every market has a step far below
`hstep`. -/
theorem aim_arrives {d m back next : UInt64} (h : aim d m back s = .ok (next, 1) s') (hd : IsData d) (hm : IsData m)
    (hstep : num s m Market.maxMove * 4 < 2 ^ 64) :
    let mark := num s m Market.mark
    let passed := s.slot.toNat - num s m Market.lastSlot
    let reach := mark * (num s m Market.maxMove * min passed 4) / 40000
    let exit := exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort)
    (¬ Unused s m → mark ≤ exit + reach ∧ exit ≤ mark + reach) → next.toNat = exit := by
  intro mark passed reach exit hnear
  rcases aim_ok h hd hm with ⟨h0, _⟩ | ⟨_, _, _, exit', passed', used, hexit, hpassed, hused, hnext⟩
  · exact absurd h0 (by decide)
  · have hexit : exit'.toNat = exit := hexit
    by_cases hu : Unused s m
    · obtain ⟨hv, _⟩ := nextPrice_ok hnext
      rw [ite_eq_left (hused.mpr hu)] at hv
      exact hv.trans hexit
    · have hk := hnear hu
      rw [← hexit] at hk ⊢
      refine nextPrice_arrives hnext ?_ ?_ <;> rw [pace_ok passed' hstep, hpassed]
      · exact hk.1
      · exact hk.2

/-! ## 3. Money into Core -/

/- What the market's buffer should have: 0.01 SOL before the first position, and then six steps of the larger side in Core, but no more than
`insured` and never less than 0.01 SOL. One and a half times of it fits into a word. -/
theorem bufferNow_ok {d m top want : UInt64} (h : bufferNow d m top s = .ok want s') (hstep : num s d Coin.step ≤ 10 ^ 4)
    (him : num s d Coin.im ≤ 10 ^ 4) :
    let side := max (num s m Market.oiLong) (num s m Market.oiShort)
    (Unused s m → want.toNat = 10 ^ 7) ∧
    (¬ Unused s m → want.toNat = max (10 ^ 7) (min ((worth side top.toNat * (6 * num s d Coin.step) + 9999) / 10 ^ 4)
      (insured (num s d Coin.x) (num s d Coin.im)))) ∧
    (want + want / 2).toNat = want.toNat + want.toNat / 2 ∧ s' = s := by
  intro side
  unfold bufferNow at h
  obtain ⟨used, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hused, e1⟩ := inUse_ok h1
  subst e1
  split at k1
  · rename_i hu
    obtain ⟨rfl, rfl⟩ := pure_ok k1
    exact ⟨fun _ => rfl, fun hn => absurd (hused.mp (beq_iff_eq.mp hu)) hn, rfl, rfl⟩
  · rename_i hu
    obtain ⟨long, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hlong, e2⟩ := load_num h2
    subst e2
    obtain ⟨short, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hshort, e3⟩ := load_num h3
    subst e3
    obtain ⟨step, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hs, e4⟩ := load_num h4
    subst e4
    obtain ⟨x, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨hx, e5⟩ := load_num h5
    subst e5
    obtain ⟨im, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨hm, e6⟩ := load_num h6
    subst e6
    rw [hs] at hstep
    rw [hm] at him
    obtain ⟨hwant, e7⟩ := bufferFor_ok k6 (by omega)
    subst e7
    refine ⟨fun hn => absurd (beq_iff_eq.mpr (hused.mpr hn)) hu, fun _ => ?_, bufferFor_half k6 (by omega) him, rfl⟩
    rw [hwant, larger_toNat, hs, hx, hm, ← hlong, ← hshort]

/- `bufferNow` only reads, whatever the numbers in the coin account are. -/
private theorem bufferNow_same {d m top want : UInt64} (h : bufferNow d m top s = .ok want s') : s' = s := by
  unfold bufferNow at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (inUse_ok h1).2
  split at k1
  · exact (pure_ok k1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (load_ok h2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (load_ok h4).2
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases (load_ok h5).2
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases (load_ok h6).2
  unfold bufferFor at k6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  cases (value_ok h7).2
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases (cl_ok h8).2.2
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  cases (insuredOf_ok h9).2
  exact (pure_ok k9).2

/- Step 3 leaves the market's buffer alone if it has what it should have, or if what could go there is not worth a transfer, and
with `back` = 1 also if nobody uses the market. If not, the buffer gets what is missing to one and a half times of what it
should have, but no more than the fund and no more than what the vault can spare. The fund has exactly this much less before the payment,
and nothing else in the coin account changes. What is owed, what waits for Raydium and three quarters of the claim stay (I7). -/
theorem fundBuffer_ok {accs d m top back : UInt64} (h : fundBuffer accs d m top back s = .ok () s') (hd : d.toNat < 2 ^ 63)
    (hstep : num s d Coin.step ≤ 10 ^ 4) (him : num s d Coin.im ≤ 10 ^ 4) :
    (s' = s ∧ back = 1 ∧ Unused s m) ∨ ∃ want : UInt64, bufferNow d m top s = .ok want s ∧
      let missing := min (want.toNat + want.toNat / 2 - num s m Market.buffer) (num s d Coin.fund)
      (s' = s ∧ (want.toNat ≤ num s m Market.buffer ∨
        ∃ spare : UInt64, spareNow accs d s = .ok spare s ∧ min missing spare.toNat < 500000)) ∨
      ∃ (a spare claim : UInt64) (t : SvmState), moveMoney accs d 1 24 a t = .ok () s' ∧
        num t d Coin.fund + a.toNat = num s d Coin.fund ∧ OnlyAt d [Coin.fund] s t ∧ spareNow accs d s = .ok spare s ∧
        claimNow d s = .ok claim s ∧ num s m Market.buffer < want.toNat ∧ a.toNat = min missing spare.toNat ∧
        500000 ≤ a.toNat ∧ owed s d + num s d Coin.aside + claim.toNat * 3 / 4 + a.toNat ≤ inVault s accs := by
  unfold fundBuffer at h
  obtain ⟨used, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hused, e1⟩ := inUse_ok h1
  subst e1
  split at k1
  · rename_i hu
    rw [Bool.and_eq_true] at hu
    exact .inl ⟨(pure_ok k1).2, beq_iff_eq.mp hu.1, hused.mp (beq_iff_eq.mp hu.2)⟩
  obtain ⟨there, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hthere, e2⟩ := load_num h2
  subst e2
  obtain ⟨want, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, _, hhalf, e3⟩ := bufferNow_ok h3 hstep him
  subst e3
  refine .inr ⟨want, h3, ?_⟩
  intro missing
  split at k3
  · rename_i hw
    obtain ⟨fund, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hfund, e4⟩ := load_num h4
    subst e4
    obtain ⟨spare, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨claim, hclaim, _, e5⟩ := spareNow_ok h5
    subst e5
    rw [lt_toNat] at hw
    have ha := lesser_toNat (lesser (want + want / 2 - there) fund) spare
    rw [lesser_toNat (want + want / 2 - there), sub_toNat (by omega), hhalf, ← hthere, ← hfund] at ha
    dsimp only at k5
    generalize lesser (lesser (want + want / 2 - there) fund) spare = a at ha k5
    have ha : a.toNat = min missing spare.toNat := ha
    have hmost : missing ≤ num s5 d Coin.fund := Nat.min_le_right _ _
    split at k5
    · rename_i hc
      have hc : 500000 ≤ a.toNat := le_toNat.mp hc
      have h7 := spareNow_keeps h5 hclaim (a := a.toNat) (by omega)
      obtain ⟨_, t, h6, k6⟩ := bind_ok k5
      obtain ⟨hleft, o⟩ := store_ok h6 hd
      rw [sub_toNat (by omega), ← hfund] at hleft
      exact .inr ⟨a, spare, claim, t, k6, by omega, o, h5, hclaim, by omega, ha, hc, by omega⟩
    · rename_i hc
      have hc : ¬ 500000 ≤ a.toNat := fun hn => hc (le_toNat.mpr hn)
      exact .inl ⟨(pure_ok k5).2, .inr ⟨spare, h5, by omega⟩⟩
  · rename_i hw
    rw [lt_toNat] at hw
    exact .inl ⟨(pure_ok k3).2, .inl (by omega)⟩

/- The same without what the amount is, for whatever numbers: step 3 does nothing, or it pays something into the buffer that the fund has
and the vault can spare, and right before the payment the fund has exactly this much less. -/
theorem fundBuffer_pays {accs d m top back : UInt64} (h : fundBuffer accs d m top back s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    s' = s ∨ ∃ (a : UInt64) (t : SvmState), moveMoney accs d 1 24 a t = .ok () s' ∧
      num t d Coin.fund + a.toNat = num s d Coin.fund ∧ OnlyAt d [Coin.fund] s t ∧ Spares accs d a s := by
  unfold fundBuffer at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (inUse_ok h1).2
  split at k1
  · exact .inl (pure_ok k1).2
  obtain ⟨there, s2, h2, k2⟩ := bind_ok k1
  cases (load_ok h2).2
  obtain ⟨want, s3, h3, k3⟩ := bind_ok k2
  cases bufferNow_same h3
  split at k3
  · obtain ⟨fund, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hfund, rfl⟩ := load_num h4
    obtain ⟨spare, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨claim, hclaim, _, e5⟩ := spareNow_ok h5
    subst e5
    have ha := lesser_toNat (lesser (want + want / 2 - there) fund) spare
    rw [lesser_toNat (want + want / 2 - there)] at ha
    dsimp only at k5
    generalize lesser (lesser (want + want / 2 - there) fund) spare = a at ha k5
    split at k5
    · rename_i hc
      have hc : 500000 ≤ a.toNat := le_toNat.mp hc
      have h7 := spareNow_keeps h5 hclaim (a := a.toNat) (by omega)
      obtain ⟨_, t, h6, k6⟩ := bind_ok k5
      obtain ⟨hleft, o⟩ := store_ok h6 hd
      rw [sub_toNat (by omega)] at hleft
      exact .inr ⟨a, t, k6, by omega, o, claim, hclaim, by omega⟩
    · exact .inl (pure_ok k5).2
  · exact .inl (pure_ok k3).2

/- The market of the coin is there and open. -/
def Live (s : SvmState) (m : UInt64) : Prop := m ≠ 0 ∧ s.readU8 (m + Market.status) = 0

/- The vault has a position in the market, or a place that waits for its gain. -/
def HasPlace (s : SvmState) (m p : UInt64) : Prop := m ≠ 0 ∧ p ≠ 0 ∧ s.readU8 (p + Portfolio.active) ≠ 0

/- `isLive` tells whether the market is open. -/
theorem isLive_ok {m live : UInt64} (h : isLive m s = .ok live s') :
    (live = 1 ∧ Live s m ∨ live = 0 ∧ ¬ Live s m) ∧ s' = s := by
  unfold isLive at h
  split at h
  · rename_i hm
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨.inr ⟨rfl, fun hl => hl.1 (beq_iff_eq.mp hm)⟩, rfl⟩
  · rename_i hm
    obtain ⟨status, s1, h1, k1⟩ := bind_ok h
    obtain ⟨rfl, e1⟩ := load8_ok h1
    subst e1
    obtain ⟨hv, rfl⟩ := pure_ok k1
    refine ⟨?_, rfl⟩
    by_cases hs : s'.readU8 (m + Market.status) = 0
    · exact .inl ⟨by rw [← hv, ite_eq_left (beq_iff_eq.mpr hs)], mt beq_iff_eq.mpr hm, hs⟩
    · exact .inr ⟨by rw [← hv, ite_eq_right (mt beq_iff_eq.mp hs)], fun hl => hs hl.2⟩

/- `hasPlace` tells whether the vault has one. -/
theorem hasPlace_ok {m p place : UInt64} (h : hasPlace m p s = .ok place s') :
    (place = 1 ∧ HasPlace s m p ∨ place = 0 ∧ ¬ HasPlace s m p) ∧ s' = s := by
  unfold hasPlace at h
  split at h
  · rename_i hm
    obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hm
    exact ⟨.inr ⟨rfl, fun hl => hm.elim hl.1 hl.2.1⟩, rfl⟩
  · rename_i hm
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, not_or] at hm
    obtain ⟨active, s1, h1, k1⟩ := bind_ok h
    obtain ⟨rfl, e1⟩ := load8_ok h1
    subst e1
    obtain ⟨hv, rfl⟩ := pure_ok k1
    refine ⟨?_, rfl⟩
    by_cases hs : s'.readU8 (p + Portfolio.active) = 0
    · exact .inr ⟨by rw [← hv, ite_eq_left (beq_iff_eq.mpr hs)], fun hl => hl.2.2 hs⟩
    · exact .inl ⟨by rw [← hv, ite_eq_right (mt beq_iff_eq.mp hs)], hm.1, hm.2, hs⟩

/- What the vault has in Core: its money, less what its position lost and Core has not booked yet. -/
theorem equityNow_ok {m p equity : UInt64} (h : equityNow m p s = .ok equity s') :
    let money := num s p Portfolio.capital + num s p Portfolio.locked
    let index := num s m (if s.readU8 (p + Portfolio.side) == 1 then Market.kLong else Market.kShort)
    let lost := (num s p Portfolio.raw * (num s p Portfolio.entryK - index) + 10 ^ 10 - 1) / 10 ^ 10 - num s p Portfolio.pnl
    (HasPlace s m p → equity.toNat = money - lost) ∧ (¬ HasPlace s m p → equity.toNat = money) ∧ s' = s := by
  intro money index lost
  unfold equityNow at h
  obtain ⟨capital, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hcapital, e1⟩ := load_num h1
  subst e1
  obtain ⟨locked, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hlocked, e2⟩ := load_num h2
  subst e2
  obtain ⟨all, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hall, _, e3⟩ := checkedAdd64_ok h3
  subst e3
  have hall : all.toNat = money := by rw [hall, ← hcapital, ← hlocked]
  obtain ⟨place, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hplace, e4⟩ := hasPlace_ok h4
  subst e4
  rcases hplace with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · rw [ite_eq_right (by decide)] at k4
    obtain ⟨side, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨rfl, e5⟩ := load8_ok h5
    subst e5
    obtain ⟨k, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨hk, e6⟩ := load_num h6
    subst e6
    obtain ⟨raw, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨hraw, e7⟩ := load_num h7
    subst e7
    obtain ⟨entry, s8, h8, k8⟩ := bind_ok k7
    obtain ⟨hentry, e8⟩ := load_num h8
    subst e8
    obtain ⟨pnl, s9, h9, k9⟩ := bind_ok k8
    obtain ⟨hpnl, e9⟩ := load_num h9
    subst e9
    obtain ⟨gone, s10, h10, k10⟩ := bind_ok k9
    obtain ⟨hgone, e10⟩ := lossOf_ok h10
    subst e10
    obtain ⟨rfl, rfl⟩ := pure_ok k10
    refine ⟨fun _ => ?_, fun hn => absurd hp hn, rfl⟩
    rw [minus_toNat, hgone, hall, ← hraw, ← hentry, ← hpnl, ← hk]
  · rw [ite_eq_left (by rfl)] at k4
    obtain ⟨rfl, rfl⟩ := pure_ok k4
    exact ⟨fun hn => absurd hn hp, fun _ => hall, rfl⟩

/- The contracts of the larger side of the users. -/
def both (s : SvmState) (d : UInt64) : Nat := max (num s d Coin.longs) (num s d Coin.shorts)

/- `bothNow` reads them. -/
theorem bothNow_ok {d q : UInt64} (h : bothNow d s = .ok q s') : q.toNat = both s d ∧ s' = s := by
  unfold bothNow at h
  obtain ⟨longs, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hl, e1⟩ := load_num h1
  subst e1
  obtain ⟨shorts, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hs, e2⟩ := load_num h2
  subst e2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  exact ⟨by rw [larger_toNat, ← hl, ← hs]; rfl, rfl⟩

/- The steps of `targetNow`: the target is made for a side `q` that is not smaller than the larger side of the users. -/
private theorem target_parts {d top target : UInt64} (h : targetNow d top s = .ok target s') :
    s' = s ∧ ∃ q size : UInt64, q.toNat = max (both s d)
        (coinsFor (num s d Coin.x) (num s d Coin.y) (num s d Coin.lp) top.toNat *
          max (num s d Coin.maxLong) (num s d Coin.maxShort) / 10 ^ 8) ∧
      value q top s = .ok size s ∧ targetOf size (s.readU64 (d + Coin.im)) s = .ok target s := by
  unfold targetNow at h
  obtain ⟨x, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hx, e1⟩ := load_num h1
  subst e1
  obtain ⟨y, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hy, e2⟩ := load_num h2
  subst e2
  obtain ⟨lp, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hlp, e3⟩ := load_num h3
  subst e3
  obtain ⟨long, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hlong, e4⟩ := load_num h4
  subst e4
  obtain ⟨short, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hshort, e5⟩ := load_num h5
  subst e5
  obtain ⟨limit, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hlimit, e6⟩ := limitOf_ok h6
  subst e6
  obtain ⟨q, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hq, e7⟩ := bothNow_ok h7
  subst e7
  obtain ⟨size, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨_, e8⟩ := value_ok h8
  subst e8
  obtain ⟨im, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨rfl, e9⟩ := load_ok h9
  subst e9
  obtain ⟨_, rfl⟩ := targetOf_ok k9
  exact ⟨rfl, _, size, by rw [larger_toNat, hq, hlimit, larger_toNat, hx, hy, hlp, hlong, hshort], h8, k9⟩

/- What the vault should have in Core at the price `top`: the initial margin of the largest side that the limits allow at this price, or of
the larger side of the users if that is more, with a quarter on top, and 0.01 SOL. -/
theorem targetNow_ok {d top target : UInt64} (h : targetNow d top s = .ok target s') :
    let largest := max (num s d Coin.maxLong) (num s d Coin.maxShort)
    let limit := coinsFor (num s d Coin.x) (num s d Coin.y) (num s d Coin.lp) top.toNat * largest / 10 ^ 8
    let size := worth (max (both s d) limit) top.toNat
    target.toNat = ((size + size / 4) * num s d Coin.im + 9999) / 10 ^ 4 + 10 ^ 7 ∧ s' = s := by
  intro largest limit size
  obtain ⟨hs, q, size', hq, hsize, htarget⟩ := target_parts h
  refine ⟨?_, hs⟩
  rw [(targetOf_ok htarget).1, (value_ok hsize).1, hq]
  rfl

/- Step 4 leaves the vault's portfolio alone if it lacks no more than 1 / 16 of its target or if what the vault can spare is
not worth a transfer. If not, the portfolio gets what it lacks, or all that the vault can spare. What is owed, what waits for Raydium and
three quarters of the claim stay (I7). -/
theorem fundMaker_ok {accs d m p top went : UInt64} (h : fundMaker accs d m p top s = .ok went s') :
    ∃ target equity : UInt64, targetNow d top s = .ok target s ∧ equityNow m p s = .ok equity s ∧
      let missing := target.toNat - equity.toNat
      (went = 0 ∧ s' = s ∧ (missing ≤ target.toNat / 16 ∨
        ∃ spare : UInt64, spareNow accs d s = .ok spare s ∧ min missing spare.toNat < 500000)) ∨
      (went = 1 ∧ ∃ a spare claim : UInt64, moveMoney accs d 2 6 a s = .ok () s' ∧ spareNow accs d s = .ok spare s ∧
        claimNow d s = .ok claim s ∧ a.toNat = min missing spare.toNat ∧ 500000 ≤ a.toNat ∧
        owed s d + num s d Coin.aside + claim.toNat * 3 / 4 + a.toNat ≤ inVault s accs) := by
  unfold fundMaker at h
  obtain ⟨target, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, e1⟩ := targetNow_ok h1
  subst e1
  obtain ⟨equity, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, _, e2⟩ := equityNow_ok h2
  subst e2
  refine ⟨target, equity, h1, h2, ?_⟩
  intro missing
  have hmissing : (minus target equity).toNat = missing := minus_toNat _ _
  have hpart : (target / 16).toNat = target.toNat / 16 := UInt64.toNat_div target 16
  dsimp only at k2
  split at k2
  · rename_i hc
    rw [le_toNat, hmissing, hpart] at hc
    obtain ⟨rfl, rfl⟩ := pure_ok k2
    exact .inl ⟨rfl, rfl, .inl hc⟩
  obtain ⟨spare, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨claim, hclaim, _, e3⟩ := spareNow_ok h3
  subst e3
  have ha := lesser_toNat (minus target equity) spare
  rw [hmissing] at ha
  split at k3
  · rename_i hc
    have hc : (lesser (minus target equity) spare).toNat < 500000 := lt_toNat.mp hc
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    exact .inl ⟨rfl, rfl, .inr ⟨spare, h3, by omega⟩⟩
  · rename_i hc
    have hc : ¬ (lesser (minus target equity) spare).toNat < 500000 := fun hn => hc (lt_toNat.mpr hn)
    obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨rfl, rfl⟩ := pure_ok k4
    have h7 := spareNow_keeps h3 hclaim (a := (lesser (minus target equity) spare).toNat) (by omega)
    exact .inr ⟨rfl, _, spare, claim, h4, h3, hclaim, ha, by omega, by omega⟩

/- Steps 2 to 6 of a call with `back` = 1: Core gets no price and the vault's portfolio no money. All that happens is that
the clock is read, and that the market's buffer is filled if somebody uses the market. So nobody can use such a call to hold
the mark down. -/
theorem keepUp_back {accs d m p went : UInt64} (h : keepUp accs d m p 1 s = .ok went s') :
    went = 0 ∧ (s' = s ∨ ∃ (slot top : UInt64) (t : SvmState), getClockSlot s = .ok slot t ∧
      fundBuffer accs d m top 1 t = .ok () s') := by
  unfold keepUp at h
  obtain ⟨live, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, e1⟩ := isLive_ok h1
  subst e1
  split at k1
  · obtain ⟨rfl, rfl⟩ := pure_ok k1
    exact ⟨rfl, .inl rfl⟩
  obtain ⟨⟨next, new⟩, t, h2, k2⟩ := bind_ok k1
  obtain ⟨_, rfl⟩ := aim_back h2
  have hclock : ∃ slot, getClockSlot s1 = .ok slot t := by
    unfold aim at h2
    obtain ⟨_, u1, a1, b1⟩ := bind_ok h2
    obtain ⟨_, e⟩ := load_ok a1
    subst e
    obtain ⟨_, u2, a2, b2⟩ := bind_ok b1
    obtain ⟨_, e⟩ := load_ok a2
    subst e
    obtain ⟨slot, u3, a3, b3⟩ := bind_ok b2
    rw [ite_eq_left (by rw [show ((1 : UInt64) == 1) = true from rfl, Bool.true_or])] at b3
    obtain ⟨_, e⟩ := pure_ok b3
    subst e
    exact ⟨slot, a3⟩
  obtain ⟨slot, hclock⟩ := hclock
  obtain ⟨top, t1, h3, k3⟩ := bind_ok k2
  obtain ⟨_, e3⟩ := load_ok h3
  subst e3
  obtain ⟨w, t2, h4, k4⟩ := bind_ok k3
  unfold fundBoth at h4
  obtain ⟨_, t3, h5, k5⟩ := bind_ok h4
  rw [ite_eq_left (by rw [show ((1 : UInt64) == 1) = true from rfl, Bool.true_or])] at k5
  obtain ⟨rfl, rfl⟩ := pure_ok k5
  rw [ite_eq_right (by decide)] at k4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  exact ⟨rfl, .inr ⟨slot, _, _, hclock, h5⟩⟩

/-! ## 4. The price that Core gets -/

/- When a move of the price has to wait, whatever the vault's money is: a rise after which the longs of the users would be more than
12% of the coins that the curve has at that price, and a move from which the vault gains while losers owe it more than 15 bps of the
curve's money. -/
theorem mustWait_ok {d m p mark next wait : UInt64} (h : mustWait d m p mark next s = .ok wait s') :
    let x := num s d Coin.x
    let debt := num s m Market.owed - num s m Market.pool
    let large := mark.toNat < next.toNat ∧
      num s d Coin.y * 144 / 10 ^ 8 < worth (num s d Coin.longs) next.toNat * num s d Coin.longs / x
    let early := (next.toNat < mark.toNat ∧ 0 < num s d Coin.netLong ∨ mark.toNat < next.toNat ∧ 0 < num s d Coin.netShort) ∧
      x * 15 / 10 ^ 4 < min (num s p Portfolio.pnl) debt
    (wait = 1 ∧ (large ∨ early) ∨ wait = 0 ∧ ¬ (large ∨ early)) ∧ s' = s := by
  intro x debt large early
  unfold mustWait at h
  obtain ⟨x', s1, h1, k1⟩ := bind_ok h
  obtain ⟨hx, e1⟩ := load_num h1
  subst e1
  obtain ⟨longs, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hlongs, e2⟩ := load_num h2
  subst e2
  obtain ⟨y, s0, h0, k0⟩ := bind_ok k2
  obtain ⟨hy, e0⟩ := load_num h0
  subst e0
  obtain ⟨w, s3, h3, k3⟩ := bind_ok k0
  obtain ⟨hw, e3⟩ := tooLarge_ok h3
  subst e3
  rw [← hx, ← hlongs, ← hy] at hw
  by_cases hl : large
  · rw [ite_eq_left hl] at hw
    subst hw
    rw [ite_eq_left (by rfl)] at k3
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    exact ⟨.inl ⟨rfl, .inl hl⟩, rfl⟩
  · rw [ite_eq_right hl] at hw
    subst hw
    rw [ite_eq_right (by decide)] at k3
    obtain ⟨owes, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨howes, e4⟩ := load_num h4
    subst e4
    obtain ⟨pool, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨hpool, e5⟩ := load_num h5
    subst e5
    obtain ⟨long, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨hlong, e6⟩ := load_num h6
    subst e6
    obtain ⟨short, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨hshort, e7⟩ := load_num h7
    subst e7
    obtain ⟨pnl, s8, h8, k8⟩ := bind_ok k7
    obtain ⟨hpnl, e8⟩ := load_num h8
    subst e8
    obtain ⟨hwait, rfl⟩ := tooEarly_ok k8
    rw [minus_toNat, ← hlong, ← hshort, ← hx, ← hpnl, ← howes, ← hpool] at hwait
    refine ⟨?_, rfl⟩
    by_cases he : early
    · exact .inl ⟨hwait.trans (ite_eq_left he), .inr he⟩
    · exact .inr ⟨hwait.trans (ite_eq_right he), fun hn => hn.elim hl he⟩

/- What I8 asks for at the price `p`, with the open positions and the tier in the coin account. -/
def mustAt (s : SvmState) (d : UInt64) (p : Nat) : Nat :=
  must (num s d Coin.longs) (num s d Coin.shorts) p (num s d Coin.im) (num s d Coin.mm)

/- What `carried` does if the vault has a portfolio: the last price stays if the move has to wait, or if the vault has less than `needFor`
asks for. -/
private theorem carried_parts {d m p next new equity : UInt64} {s1 : SvmState} (h : carried d m p next s = .ok new s')
    (hp : p ≠ 0) (he : equityNow m p s = .ok equity s1) (him : num s d Coin.im ≤ 10 ^ 4)
    (hmm : num s d Coin.mm ≤ num s d Coin.im) :
    s' = s ∧ ((mustWait d m p (s.readU64 (m + Market.mark)) next s = .ok 1 s ∧ new = s.readU64 (m + Market.mark)) ∨
      ∃ held netLong longs shorts im mm need : UInt64, mustWait d m p (s.readU64 (m + Market.mark)) next s = .ok 0 s ∧
        held.toNat = num s d Coin.netLong + num s d Coin.netShort ∧ num s d Coin.netLong = netLong.toNat ∧
        num s d Coin.longs = longs.toNat ∧ num s d Coin.shorts = shorts.toNat ∧ num s d Coin.im = im.toNat ∧
        num s d Coin.mm = mm.toNat ∧
        needFor held netLong (s.readU64 (m + Market.mark)) next (larger longs shorts) (rateOf longs shorts im mm) s = .ok need s ∧
        new = if equity < need then s.readU64 (m + Market.mark) else next) := by
  unfold carried at h
  rw [ite_eq_right (mt beq_iff_eq.mp hp)] at h
  obtain ⟨mark, s2, h2, k2⟩ := bind_ok h
  obtain ⟨rfl, e2⟩ := load_ok h2
  subst e2
  obtain ⟨wait, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hwait, e3⟩ := mustWait_ok h3
  subst e3
  rcases hwait with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rw [ite_eq_left (by rfl)] at k3
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    exact ⟨rfl, .inl ⟨h3, rfl⟩⟩
  · rw [ite_eq_right (by decide)] at k3
    obtain ⟨long, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hlong, e4⟩ := load_num h4
    subst e4
    obtain ⟨short, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨hshort, e5⟩ := load_num h5
    subst e5
    obtain ⟨held, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨hheld, _, e6⟩ := checkedAdd64_ok h6
    subst e6
    obtain ⟨longs, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨hlongs, e7⟩ := load_num h7
    subst e7
    obtain ⟨shorts, s8, h8, k8⟩ := bind_ok k7
    obtain ⟨hshorts, e8⟩ := load_num h8
    subst e8
    obtain ⟨im, s9, h9, k9⟩ := bind_ok k8
    obtain ⟨him', e9⟩ := load_num h9
    subst e9
    obtain ⟨mm, s10, h10, k10⟩ := bind_ok k9
    obtain ⟨hmm', e10⟩ := load_num h10
    subst e10
    obtain ⟨q, s11, h11, k11⟩ := bind_ok k10
    obtain ⟨hq, e11⟩ := bothNow_ok h11
    subst e11
    have hq : q = larger longs shorts := by
      rw [← UInt64.toNat_inj, hq, larger_toNat, ← hlongs, ← hshorts]
      rfl
    subst hq
    obtain ⟨need, s12, h12, k12⟩ := bind_ok k11
    have hrate : (rateOf longs shorts im mm).toNat + 20 < 2 ^ 64 := by
      have hle := rateFor_le (longs := longs.toNat) (shorts := shorts.toNat) (im := im.toNat) (mm := mm.toNat) (by omega)
      rw [rateOf_ok]
      omega
    cases (needFor_ok h12 hrate).2
    obtain ⟨equity', s13, h13, k13⟩ := bind_ok k12
    cases (equityNow_ok h13).2.2
    rw [he] at h13
    cases h13
    obtain ⟨rfl, rfl⟩ := pure_ok k13
    exact ⟨rfl, .inr ⟨held, long, longs, shorts, im, mm, need, h3, by rw [hheld, hlong, hshort], hlong, hlongs, hshorts, him',
      hmm', h12, rfl⟩⟩

/- Every price keeps I8. If the vault had what I8 asks for at the last price, then what it has left after the loss of the
move is not below what I8 asks for at the price that Core gets, whichever this is. -/
theorem carried_keeps {d m p next new equity : UInt64} {s1 : SvmState} (h : carried d m p next s = .ok new s') (hp : p ≠ 0)
    (he : equityNow m p s = .ok equity s1) (him : num s d Coin.im ≤ 10 ^ 4) (hmm : num s d Coin.mm ≤ num s d Coin.im) :
    let mark := num s m Market.mark
    let held := num s d Coin.netLong + num s d Coin.netShort
    (mustAt s d mark ≤ equity.toNat →
      mustAt s d new.toNat ≤ equity.toNat - loss held (num s d Coin.netLong) mark new.toNat) ∧ s' = s := by
  intro mark held
  obtain ⟨hs, ⟨_, hnew⟩ | ⟨held', netLong, longs, shorts, im, mm, need, _, hheld, hnet, hlongs, hshorts, him', hmm', hneed,
    hnew⟩⟩ := carried_parts h hp he him hmm <;> refine ⟨fun hbefore => ?_, hs⟩
  · rw [hnew, show (s.readU64 (m + Market.mark)).toNat = mark from rfl, loss_same]
    exact hbefore
  · unfold mustAt at hbefore ⊢
    rw [hlongs, hshorts, him', hmm'] at hbefore ⊢
    rw [him'] at him hmm
    rw [hmm'] at hmm
    have hk := price_keeps (equity := equity) hneed him hmm hbefore
    rw [hheld, ← hnet] at hk
    rw [hnew]
    exact hk

/- With 15 / 16 of its target in Core the vault never makes the price wait for its money: Core gets the next price, unless
one of the first two reasons of SPEC 4 holds. `top` is the higher one of the two prices, and `hstep` is what step 2 says about
the next one. -/
theorem carried_pays {d m p next new equity top target mm liq maxLong maxShort : UInt64} {s1 s2 s2' s3 : SvmState}
    (h : carried d m p next s = .ok new s') (hp : p ≠ 0) (he : equityNow m p s = .ok equity s1)
    (hterms : tierOk (s.readU64 (d + Coin.im)) mm liq (s.readU64 (d + Coin.step)) maxLong maxShort s2 = .ok () s2')
    (hmm : num s d Coin.mm ≤ num s d Coin.im)
    (htarget : targetNow d top s = .ok target s3) (hequity : target.toNat - target.toNat / 16 ≤ equity.toNat)
    (hheld : num s d Coin.netLong + num s d Coin.netShort ≤ both s d) :
    let mark := num s m Market.mark
    let reach := mark * num s d Coin.step / 10 ^ 4
    mark ≤ top.toNat → (both s d ≠ 0 → mark ≤ next.toNat + reach ∧ next.toNat ≤ mark + reach) →
    new = next ∨ mustWait d m p (s.readU64 (m + Market.mark)) next s = .ok 1 s := by
  intro mark reach htop hstep
  have him : num s d Coin.im ≤ 10 ^ 4 := (tierOk_ok hterms).2.2.2.2.1
  obtain ⟨_, ⟨hwait, _⟩ | ⟨held, netLong, longs, shorts, im, mm', need, _, hheld', hnet, hlongs, hshorts, him', hmm', hneed,
    hnew⟩⟩ := carried_parts h hp he him hmm
  · exact .inr hwait
  refine .inl ?_
  rw [hnew, ite_eq_right]
  rw [lt_toNat, Nat.not_lt]
  have hrate : (rateOf longs shorts im mm').toNat ≤ (s.readU64 (d + Coin.im)).toNat := by
    rw [rateOf_ok]
    refine Nat.le_trans (rateFor_le (by rw [← hmm', ← him']; exact hmm)) (Nat.le_of_eq him'.symm)
  have hboth : (larger longs shorts).toNat = both s d := by
    rw [larger_toNat, ← hlongs, ← hshorts]
    rfl
  by_cases h0 : both s d = 0
  · have him2 : (s.readU64 (d + Coin.im)).toNat ≤ 10 ^ 4 := him
    obtain ⟨hn, _⟩ := needFor_ok hneed (by omega)
    have h1 : loss held.toNat netLong.toNat (s.readU64 (m + Market.mark)).toNat next.toNat = 0 := by
      rw [show held.toNat = 0 by omega]
      unfold loss worth
      rw [Nat.zero_mul]
    have h2 : margin (larger longs shorts).toNat next.toNat (rateOf longs shorts im mm').toNat = 0 :=
      ite_eq_left (by rw [hboth, h0])
    rw [h1, h2, ite_eq_left (Nat.zero_le _)] at hn
    rw [hn]
    exact Nat.zero_le _
  · obtain ⟨_, q, size, hq, hsize, htarget⟩ := target_parts htarget
    exact target_carries hterms hsize htarget hneed hrate (by rw [hboth, hq]; exact Nat.le_max_left _ _) htop
      (by rw [hheld', hboth]; exact hheld) (hstep h0).1 (hstep h0).2 hequity

/- `marginOf`, `needFor` and `carried` only read. -/
private theorem marginOf_same {q p rate v : UInt64} (h : marginOf q p rate s = .ok v s') : s' = s := by
  unfold marginOf at h
  split at h
  · exact (pure_ok h).2
  · obtain ⟨_, s1, h1, k1⟩ := bind_ok h
    cases (value_ok h1).2
    obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
    cases (cl_ok h2).2.2
    exact (pure_ok k2).2

private theorem needFor_same {held netLong mark next q rate v : UInt64} (h : needFor held netLong mark next q rate s = .ok v s') :
    s' = s := by
  unfold needFor at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (value_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases marginOf_same h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases marginOf_same h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (checkedAdd64_ok h4).2.2
  exact (pure_ok k4).2

private theorem carried_same {d m p next new : UInt64} (h : carried d m p next s = .ok new s') : s' = s := by
  unfold carried at h
  split at h
  · exact (pure_ok h).2
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (load_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (mustWait_ok h2).2
  split at k2
  · exact (pure_ok k2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (load_ok h4).2
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases (checkedAdd64_ok h5).2.2
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases (load_ok h6).2
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  cases (load_ok h7).2
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases (load_ok h8).2
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  cases (load_ok h9).2
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9
  cases (bothNow_ok h10).2
  obtain ⟨_, s11, h11, k11⟩ := bind_ok k10
  cases needFor_same h11
  obtain ⟨_, s12, h12, k12⟩ := bind_ok k11
  cases (equityNow_ok h12).2.2
  exact (pure_ok k12).2

/- Step 6: the mark that the coin account remembers after it, and that sales and the next calls go by, is the price that step 5
allows, whatever Core did in between. -/
theorem setPrice_ok {accs d m p next : UInt64} (h : setPrice accs d m p next s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    ∃ new : UInt64, carried d m p next s = .ok new s ∧ num s' d Coin.mark = new.toNat := by
  unfold setPrice at h
  obtain ⟨new, s1, h1, k1⟩ := bind_ok h
  cases carried_same h1
  refine ⟨new, h1, ?_⟩
  obtain ⟨_, s2, _, k2⟩ := bind_ok k1
  obtain ⟨_, s3, _, k3⟩ := bind_ok k2
  obtain ⟨_, s4, _, k4⟩ := bind_ok k3
  obtain ⟨_, s5, _, k5⟩ := bind_ok k4
  obtain ⟨_, s6, _, k6⟩ := bind_ok k5
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hmark, _⟩ := store_ok h7 hd
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases (load_ok h8).2
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  cases (load_ok h9).2
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9
  cases (price_range h10).2.2
  cases k10
  exact hmark

/-! ## 5. Money back from Core -/

/- An amount that is not worth a transfer is 0. -/
private theorem zero_or {c : Prop} [Decidable c] {a b : UInt64} (h : (if c then 0 else a) = b) : b = 0 ∨ b = a := by
  split at h
  · exact .inl h.symm
  · exact .inr h.symm

/- What `surplus` does: everything after the end of the market, and else `b`, if it is worth a transfer. -/
private theorem surplus_parts {accs d m p back a : UInt64} (h : surplus accs d m p back s = .ok a s') :
    s' = s ∧ (¬ Live s m ∧ ¬ HasPlace s m p ∧ a = s.readU64 (p + Portfolio.capital) ∨
      (Live s m ∨ HasPlace s m p) ∧ ∃ equity missing target q keep above b : UInt64, equityNow m p s = .ok equity s ∧
        missingNow accs d back s = .ok missing s ∧ targetNow d (s.readU64 (m + Market.mark)) s = .ok target s ∧
        q.toNat = both s d ∧ marginOf q (s.readU64 (m + Market.mark)) (s.readU64 (d + Coin.im)) s = .ok keep s ∧
        above = (if target + target / 2 < equity then equity - target else 0) ∧
        b = lesser (larger missing above) (lesser (s.readU64 (p + Portfolio.capital))
          (minus equity (larger (s.readU64 (p + Portfolio.totalIm)) keep))) ∧
        a = if b < leastMove then 0 else b) := by
  unfold surplus at h
  obtain ⟨capital, t1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, e1⟩ := load_ok h1
  subst e1
  obtain ⟨place, t2, h2, k2⟩ := bind_ok k1
  obtain ⟨hp, e2⟩ := hasPlace_ok h2
  subst e2
  obtain ⟨live, t3, h3, k3⟩ := bind_ok k2
  obtain ⟨hl, e3⟩ := isLive_ok h3
  subst e3
  split at k3
  · rename_i hc
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    refine ⟨rfl, .inl ⟨hl.elim (fun hn => ?_) And.right, hp.elim (fun hn => ?_) And.right, rfl⟩⟩
    · exact absurd (hn.1.symm.trans hc.1) (by decide)
    · exact absurd (hn.1.symm.trans hc.2) (by decide)
  · rename_i hc
    have hopen : Live t3 m ∨ HasPlace t3 m p := by
      rcases hl with ⟨_, hl⟩ | ⟨rfl, _⟩
      · exact .inl hl
      · rcases hp with ⟨_, hp⟩ | ⟨rfl, _⟩
        · exact .inr hp
        · exact absurd rfl hc
    obtain ⟨mark, t4, h4, k4⟩ := bind_ok k3
    obtain ⟨rfl, e4⟩ := load_ok h4
    subst e4
    obtain ⟨equity, t5, h5, k5⟩ := bind_ok k4
    cases (equityNow_ok h5).2.2
    obtain ⟨missing, t6, h6, k6⟩ := bind_ok k5
    obtain ⟨_, _, _, e6⟩ := missingNow_ok h6
    subst e6
    obtain ⟨target, t7, h7, k7⟩ := bind_ok k6
    cases (targetNow_ok h7).2
    obtain ⟨q, t8, h8, k8⟩ := bind_ok k7
    obtain ⟨hq, e8⟩ := bothNow_ok h8
    subst e8
    obtain ⟨im, t9, h9, k9⟩ := bind_ok k8
    obtain ⟨rfl, e9⟩ := load_ok h9
    subst e9
    obtain ⟨keep, t10, h10, k10⟩ := bind_ok k9
    cases marginOf_same h10
    obtain ⟨own, t11, h11, k11⟩ := bind_ok k10
    obtain ⟨rfl, e11⟩ := load_ok h11
    subst e11
    obtain ⟨rfl, rfl⟩ := pure_ok k11
    exact ⟨rfl, .inr ⟨hopen, equity, missing, target, q, keep, _, _, h5, h6, h7, hq, h10, rfl, rfl, rfl⟩⟩

/- Step 8, while the market is open or the vault has a place in it: what comes back from the vault's portfolio is what the vault
lacks, or what the portfolio has above its target if it has more than one and a half times of that, whichever is more. But it
is no more than its free money, and it leaves the initial margin of the larger side of the users and of the vault's own
position. Less than 0.0005 SOL are not worth a transfer. The target of a coin is always far below `hfit`. -/
theorem surplus_ok {accs d m p back a equity missing target : UInt64} {s1 s2 s3 : SvmState}
    (h : surplus accs d m p back s = .ok a s') (hopen : Live s m ∨ HasPlace s m p) (he : equityNow m p s = .ok equity s1)
    (hmissing : missingNow accs d back s = .ok missing s2)
    (htarget : targetNow d (s.readU64 (m + Market.mark)) s = .ok target s3) (him : num s d Coin.im ≤ 10 ^ 4)
    (hfit : target.toNat < 2 ^ 63) :
    let above := if target.toNat + target.toNat / 2 < equity.toNat then equity.toNat - target.toNat else 0
    let keep := max (num s p Portfolio.totalIm) (margin (both s d) (num s m Market.mark) (num s d Coin.im))
    let b := min (max missing.toNat above) (min (num s p Portfolio.capital) (equity.toNat - keep))
    a.toNat = (if b < 500000 then 0 else b) ∧ s' = s := by
  intro above keep b
  obtain ⟨hs, ⟨h1, h2, _⟩ | ⟨_, equity', missing', target', q, keep', above', b', he', hm', ht', hq, hkeep, habove, hb, ha⟩⟩ :=
    surplus_parts h
  · exact absurd hopen (not_or.mpr ⟨h1, h2⟩)
  refine ⟨?_, hs⟩
  rw [he] at he'
  cases he'
  rw [hmissing] at hm'
  cases hm'
  rw [htarget] at ht'
  cases ht'
  have him' : (s.readU64 (d + Coin.im)).toNat ≤ 10 ^ 4 := him
  obtain ⟨hk, _⟩ := marginOf_ok hkeep (by omega)
  rw [hq] at hk
  have hhalf : (target + target / 2).toNat = target.toNat + target.toNat / 2 := by
    have h2 : (target / 2).toNat = target.toNat / 2 := UInt64.toNat_div target 2
    rw [add_toNat (by omega), h2]
  have habove' : above'.toNat = above := by
    rw [habove]
    by_cases hc : target + target / 2 < equity
    · have hc' := lt_toNat.mp hc
      rw [hhalf] at hc'
      rw [ite_eq_left hc, sub_toNat (by omega)]
      exact (ite_eq_left hc').symm
    · have hc' := mt lt_toNat.mpr hc
      rw [hhalf] at hc'
      rw [ite_eq_right hc]
      exact (ite_eq_right hc').symm
  have hb' : b'.toNat = b := by
    rw [hb, lesser_toNat, larger_toNat, lesser_toNat, minus_toNat, larger_toNat, habove', hk]
    rfl
  rw [ha]
  by_cases hc : b' < leastMove
  · have hc' : b < 500000 := by
      rw [← hb']
      exact lt_toNat.mp hc
    rw [ite_eq_left hc, ite_eq_left hc']
    rfl
  · have hc' : ¬ b < 500000 := by
      rw [← hb']
      exact fun hn => hc (lt_toNat.mpr hn)
    rw [ite_eq_right hc, ite_eq_right hc', hb']

/- What step 8 takes out of Core leaves I8 while the market is open: the vault still has the initial margin of the larger
side, which is at least what I8 asks for, also if a side is empty. It has what Core wants for its own position too, so Core
does not refuse the payment, and it is never more than Core lets it take. -/
theorem surplus_leaves {accs d m p back a equity : UInt64} {s1 : SvmState} (h : surplus accs d m p back s = .ok a s')
    (hlive : Live s m) (he : equityNow m p s = .ok equity s1) (him : num s d Coin.im ≤ 10 ^ 4)
    (hmm : num s d Coin.mm ≤ num s d Coin.im) :
    (a.toNat = 0 ∨ a.toNat ≤ num s p Portfolio.capital ∧ num s p Portfolio.totalIm + a.toNat ≤ equity.toNat ∧
      margin (both s d) (num s m Market.mark) (num s d Coin.im) + a.toNat ≤ equity.toNat ∧
      mustAt s d (num s m Market.mark) ≤ equity.toNat - a.toNat) ∧ s' = s := by
  obtain ⟨hs, ⟨hn, _⟩ | ⟨_, equity', missing, target, q, keep, above, b, he', _, _, hq, hkeep, _, hb, ha⟩⟩ := surplus_parts h
  · exact absurd hlive hn
  refine ⟨?_, hs⟩
  rw [he] at he'
  cases he'
  rcases zero_or ha.symm with h0 | h0
  · exact .inl (by rw [h0]; rfl)
  · have him' : (s.readU64 (d + Coin.im)).toNat ≤ 10 ^ 4 := him
    rcases surplus_keeps (missing := missing) (above := above) (capital := s.readU64 (p + Portfolio.capital)) (equity := equity)
      (own := s.readU64 (p + Portfolio.totalIm)) hkeep (by omega) with h1 | ⟨h1, h2, h3⟩
    · exact .inl (by rw [h0, hb]; exact h1)
    · rw [← hb, ← h0] at h1 h2 h3
      rw [hq] at h3
      have h3 : margin (both s d) (num s m Market.mark) (num s d Coin.im) + a.toNat ≤ equity.toNat := h3
      have hle : mustAt s d (num s m Market.mark) ≤ margin (both s d) (num s m Market.mark) (num s d Coin.im) := must_le hmm
      exact .inr ⟨h1, h2, h3, Nat.le_trans hle (by omega)⟩

/- After the end of the market all free money of the vault's portfolio comes back as soon as the vault has no place there. -/
theorem surplus_all {accs d m p back a : UInt64} (h : surplus accs d m p back s = .ok a s') (hlive : ¬ Live s m)
    (hplace : ¬ HasPlace s m p) : a.toNat = num s p Portfolio.capital ∧ s' = s := by
  obtain ⟨hs, ⟨_, _, ha⟩ | ⟨hn, _⟩⟩ := surplus_parts h
  · exact ⟨by rw [ha]; rfl, hs⟩
  · exact absurd hn (not_or.mpr ⟨hlive, hplace⟩)

/- Step 8 as a whole: nothing, or a payment out of Core of exactly this amount. -/
theorem bringBack_ok {accs d m p back : UInt64} (h : bringBack accs d m p back s = .ok () s') :
    ∃ a : UInt64, surplus accs d m p back s = .ok a s ∧
      (a = 0 ∧ s' = s ∨ a ≠ 0 ∧ ∃ place : UInt64, hasPlace m p s = .ok place s ∧ takeOut accs d a place s = .ok () s') := by
  unfold bringBack at h
  obtain ⟨a, s1, h1, k1⟩ := bind_ok h
  have e1 : s1 = s := (surplus_parts h1).1
  subst e1
  refine ⟨a, h1, ?_⟩
  split at k1
  · rename_i ha
    obtain ⟨place, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨_, e2⟩ := hasPlace_ok h2
    subst e2
    exact .inr ⟨bne_iff_ne.mp ha, place, h2, k2⟩
  · rename_i ha
    refine .inl ⟨Classical.not_not.mp (mt bne_iff_ne.mpr ha), (pure_ok k1).2⟩

/-! ## 6. The market's two pots -/

/- A side of the market has units that belong to nobody's contracts any more. Core gives nothing back from the buffer then. -/
def Uncleared (s : SvmState) (m : UInt64) : Prop :=
  num s m Market.oiLong = 0 ∧ num s m Market.rawLong ≠ 0 ∨ num s m Market.oiShort = 0 ∧ num s m Market.rawShort ≠ 0

/- `uncleared` tells whether this is so. -/
theorem uncleared_ok {m waits : UInt64} (h : uncleared m s = .ok waits s') :
    (waits = 1 ∧ Uncleared s m ∨ waits = 0 ∧ ¬ Uncleared s m) ∧ s' = s := by
  unfold uncleared at h
  obtain ⟨long, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlong, e1⟩ := load_num h1
  subst e1
  obtain ⟨short, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hshort, e2⟩ := load_num h2
  subst e2
  obtain ⟨longUnits, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hlongUnits, e3⟩ := load_num h3
  subst e3
  obtain ⟨shortUnits, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hshortUnits, e4⟩ := load_num h4
  subst e4
  obtain ⟨hv, rfl⟩ := pure_ok k4
  have zero (v : UInt64) : v = 0 ↔ v.toNat = 0 := by
    rw [← UInt64.toNat_inj]
    rfl
  have hc : (long == 0 && longUnits != 0 || short == 0 && shortUnits != 0) = true ↔ Uncleared s' m := by
    unfold Uncleared
    rw [hlong, hshort, hlongUnits, hshortUnits, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
      bne_iff_ne, bne_iff_ne, Ne, Ne, zero, zero, zero, zero]
  refine ⟨?_, rfl⟩
  by_cases hu : Uncleared s' m
  · exact .inl ⟨by rw [← hv, ite_eq_left (hc.mpr hu)], hu⟩
  · exact .inr ⟨by rw [← hv, ite_eq_right (mt hc.mp hu)], hu⟩

/- What the buffer gives back while somebody has a position: nothing if the market is not open or a side is not cleared, and
else what it has above one and a half times of what it should have. -/
theorem bufferAbove_ok {d m there a : UInt64} (h : bufferAbove d m there s = .ok a s') (hstep : num s d Coin.step ≤ 10 ^ 4)
    (him : num s d Coin.im ≤ 10 ^ 4) :
    (¬ Live s m ∨ Uncleared s m → a = 0) ∧
    (Live s m → ¬ Uncleared s m → ∃ want : UInt64, bufferNow d m (s.readU64 (m + Market.mark)) s = .ok want s ∧
      a.toNat = there.toNat - (want.toNat + want.toNat / 2)) ∧ s' = s := by
  unfold bufferAbove at h
  obtain ⟨live, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hl, e1⟩ := isLive_ok h1
  subst e1
  obtain ⟨waits, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hw, e2⟩ := uncleared_ok h2
  subst e2
  rcases hl with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · rcases hw with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · rw [ite_eq_left (by rfl)] at k2
      obtain ⟨rfl, rfl⟩ := pure_ok k2
      exact ⟨fun _ => rfl, fun _ hn => absurd hw hn, rfl⟩
    · rw [ite_eq_right (by decide)] at k2
      obtain ⟨mark, s3, h3, k3⟩ := bind_ok k2
      obtain ⟨rfl, e3⟩ := load_ok h3
      subst e3
      obtain ⟨want, s4, h4, k4⟩ := bind_ok k3
      obtain ⟨_, _, hhalf, e4⟩ := bufferNow_ok h4 hstep him
      subst e4
      obtain ⟨rfl, rfl⟩ := pure_ok k4
      exact ⟨fun hn => absurd hn (not_or.mpr ⟨not_not_intro hl, hw⟩), fun _ _ => ⟨want, h4, by rw [minus_toNat, hhalf]⟩, rfl⟩
  · rw [ite_eq_left (by rfl)] at k2
    obtain ⟨rfl, rfl⟩ := pure_ok k2
    exact ⟨fun _ => rfl, fun hn => absurd hn hl, rfl⟩

/- The buffer is there for losses that broke positions cannot pay. While somebody has a position it never gives back so much
that less than one and a half times of what it should have at this price stays. -/
theorem bufferAbove_leaves {d m there a : UInt64} (h : bufferAbove d m there s = .ok a s') (hstep : num s d Coin.step ≤ 10 ^ 4)
    (him : num s d Coin.im ≤ 10 ^ 4) :
    a = 0 ∨ ∃ want : UInt64, bufferNow d m (s.readU64 (m + Market.mark)) s = .ok want s ∧
      want.toNat + want.toNat / 2 + a.toNat = there.toNat := by
  obtain ⟨h0, h1, _⟩ := bufferAbove_ok h hstep him
  by_cases hc : ¬ Live s m ∨ Uncleared s m
  · exact .inl (h0 hc)
  · obtain ⟨hl, hu⟩ := not_or.mp hc
    obtain ⟨want, hwant, ha⟩ := h1 (Classical.not_not.mp hl) hu
    by_cases hz : a.toNat = 0
    · exact .inl (UInt64.toNat_inj.mp hz)
    · exact .inr ⟨want, hwant, by omega⟩

/- Step 9: how much comes back from the buffer. After the end of the market it is all of it, while nobody has a position it
is no more than what the vault lacks, and else it is what `bufferAbove` says. -/
theorem bufferBack_ok {accs d m back a : UInt64} (h : bufferBack accs d m back s = .ok a s')
    (hstep : num s d Coin.step ≤ 10 ^ 4) (him : num s d Coin.im ≤ 10 ^ 4) :
    let over := s.readU8 (m + Market.status) = 2
    (over → a.toNat = num s m Market.buffer) ∧
    (¬ over → Unused s m → ∃ missing : UInt64, missingNow accs d back s = .ok missing s ∧
      a.toNat = min (num s m Market.buffer) missing.toNat) ∧
    (¬ over → ¬ Unused s m → ∃ there : UInt64, num s m Market.buffer = there.toNat ∧ bufferAbove d m there s = .ok a s) ∧
    s' = s := by
  intro over
  unfold bufferBack at h
  obtain ⟨there, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hthere, e1⟩ := load_num h1
  subst e1
  obtain ⟨status, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hstatus, e2⟩ := load8_ok h2
  subst e2
  by_cases ho : over
  · rw [ite_eq_left (beq_iff_eq.mpr (hstatus.trans ho))] at k2
    obtain ⟨rfl, rfl⟩ := pure_ok k2
    exact ⟨fun _ => hthere.symm, fun hn => absurd ho hn, fun hn => absurd ho hn, rfl⟩
  · rw [ite_eq_right fun hn => ho (hstatus.symm.trans (beq_iff_eq.mp hn))] at k2
    obtain ⟨used, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hused, e3⟩ := inUse_ok h3
    subst e3
    refine ⟨fun hn => absurd hn ho, ?_⟩
    by_cases hu : Unused s3 m
    · rw [ite_eq_left (beq_iff_eq.mpr (hused.mpr hu))] at k3
      obtain ⟨missing, s4, h4, k4⟩ := bind_ok k3
      obtain ⟨_, _, _, e4⟩ := missingNow_ok h4
      subst e4
      obtain ⟨rfl, rfl⟩ := pure_ok k4
      exact ⟨fun _ _ => ⟨missing, h4, by rw [lesser_toNat, hthere]⟩, fun _ hn => absurd hu hn, rfl⟩
    · rw [ite_eq_right fun hn => hu (hused.mp (beq_iff_eq.mp hn))] at k3
      obtain ⟨_, _, e4⟩ := bufferAbove_ok k3 hstep him
      subst e4
      exact ⟨fun _ hn => absurd hn hu, fun _ _ => ⟨there, hthere, k3⟩, rfl⟩

/- `bufferAbove` and `bufferBack` only read, whatever the numbers in the coin account are. -/
private theorem bufferAbove_same {d m there a : UInt64} (h : bufferAbove d m there s = .ok a s') : s' = s := by
  unfold bufferAbove at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (isLive_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (uncleared_ok h2).2
  split at k2
  · exact (pure_ok k2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases bufferNow_same h4
  exact (pure_ok k4).2

private theorem bufferBack_same {accs d m back a : UInt64} (h : bufferBack accs d m back s = .ok a s') : s' = s := by
  unfold bufferBack at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (load_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (load8_ok h2).2
  split at k2
  · exact (pure_ok k2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (inUse_ok h3).2
  split at k3
  · obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨_, _, _, e4⟩ := missingNow_ok h4
    subst e4
    exact (pure_ok k4).2
  · exact bufferAbove_same k3

/- Step 9 as a whole: first this amount comes back from the buffer, if the market is over or if it is worth a transfer, and the fund gets
exactly this much. Then everything comes that Core has left over, and that is not for the fund. -/
theorem emptyPots_ok {accs d m back : UInt64} (h : emptyPots accs d m back s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    let over := s.readU8 (m + Market.status) = 2
    ∃ (a : UInt64) (t : SvmState), bufferBack accs d m back s = .ok a s ∧
      (t = s ∧ (a = 0 ∨ ¬ over ∧ a.toNat < 500000) ∨ a ≠ 0 ∧ (over ∨ 500000 ≤ a.toNat) ∧
        ∃ u : SvmState, moveMoney accs d 1 25 a s = .ok () u ∧ num t d Coin.fund = num u d Coin.fund + a.toNat ∧
          OnlyAt d [Coin.fund] u t) ∧
      (s' = t ∨ moveMoney accs d 1 21 0 t = .ok () s') := by
  intro over
  unfold emptyPots at h
  obtain ⟨a, s1, h1, k1⟩ := bind_ok h
  have e1 := bufferBack_same h1
  subst e1
  obtain ⟨status, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hstatus, e2⟩ := load8_ok h2
  subst e2
  have last {t : SvmState} (k : (loadU64 m Market.reward >>= fun reward =>
      if (reward != 0) = true then moveMoney accs d 1 21 0 else pure ()) t = .ok () s') :
      s' = t ∨ moveMoney accs d 1 21 0 t = .ok () s' := by
    obtain ⟨reward, t1, g1, g2⟩ := bind_ok k
    obtain ⟨_, e⟩ := load_ok g1
    subst e
    split at g2
    · exact .inr g2
    · exact .inl (pure_ok g2).2
  have hc : (a != 0 && (status == 2 || decide (leastMove ≤ a))) = true ↔ a ≠ 0 ∧ (over ∨ 500000 ≤ a.toNat) := by
    rw [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, le_toNat, hstatus]
    rfl
  split at k2
  · rename_i hw
    obtain ⟨_, u, h3, k3⟩ := bind_ok k2
    obtain ⟨fund, u1, h4, k4⟩ := bind_ok k3
    obtain ⟨hfund, e4⟩ := load_num h4
    subst e4
    obtain ⟨sum, u2, h5, k5⟩ := bind_ok k4
    obtain ⟨hsum, _, e5⟩ := checkedAdd64_ok h5
    subst e5
    obtain ⟨_, t, h6, k6⟩ := bind_ok k5
    obtain ⟨hleft, o⟩ := store_ok h6 hd
    exact ⟨a, t, h1, .inr ⟨(hc.mp hw).1, (hc.mp hw).2, _, h3, by rw [hleft, hsum, hfund], o⟩, last k6⟩
  · rename_i hw
    have hw := mt hc.mpr hw
    refine ⟨a, _, h1, .inl ⟨rfl, ?_⟩, last k2⟩
    by_cases hz : a = 0
    · exact .inl hz
    · obtain ⟨h3, h4⟩ := not_or.mp fun hn => hw ⟨hz, hn⟩
      exact .inr ⟨h3, Nat.lt_of_not_le h4⟩

/- Step 10, the last one: the fund has no more than what the market's buffer lacks of `insured`, and `relief` has no more than a thousandth
of `x`. Without a market nothing is in a buffer. Nothing else in the coin account changes. -/
theorem trimFund_ok {d m : UInt64} (h : trimFund d m s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    let there := if m = 0 then 0 else num s m Market.buffer
    num s' d Coin.fund = min (num s d Coin.fund) (insured (num s d Coin.x) (num s d Coin.im) - there) ∧
    num s' d Coin.relief = min (num s d Coin.relief) (num s d Coin.x / 1000) ∧ OnlyAt d [Coin.fund, Coin.relief] s s' := by
  intro there
  have part (x : UInt64) : (x / 1000).toNat = x.toNat / 1000 := UInt64.toNat_div x 1000
  unfold trimFund at h
  /- what the buffer has is read, and then the same happens with a market and without one -/
  have hread : ∃ b : UInt64, b.toNat = there ∧ ((loadU64 d Coin.x >>= fun x => loadU64 d Coin.im >>= fun im =>
      insuredOf x im >>= fun most => loadU64 d Coin.fund >>= fun fund => storeU64 d Coin.fund (lesser fund (minus most b)) >>= fun _ =>
      loadU64 d Coin.relief >>= fun relief => storeU64 d Coin.relief (lesser relief (x / 1000))) s = .ok () s') := by
    split at h <;> rename_i hm <;> obtain ⟨b, s1, h1, k1⟩ := bind_ok h
    · obtain ⟨rfl, rfl⟩ := pure_ok h1
      exact ⟨0, (ite_eq_left (beq_iff_eq.mp hm)).symm, k1⟩
    · obtain ⟨hv, rfl⟩ := load_num h1
      exact ⟨b, hv.symm.trans (ite_eq_right (mt beq_iff_eq.mpr hm)).symm, k1⟩
  obtain ⟨b, hb, k1⟩ := hread
  obtain ⟨x, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hx, rfl⟩ := load_num h2
  obtain ⟨im, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨him, rfl⟩ := load_num h3
  obtain ⟨most, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmost, rfl⟩ := insuredOf_ok h4
  obtain ⟨fund, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hfund, rfl⟩ := load_num h5
  obtain ⟨_, t, h6, k6⟩ := bind_ok k5
  obtain ⟨w1, o1⟩ := store_ok h6 hd
  obtain ⟨relief, t1, h7, k7⟩ := bind_ok k6
  obtain ⟨hrelief, rfl⟩ := load_num h7
  obtain ⟨w2, o2⟩ := store_ok k7 hd
  refine ⟨?_, ?_, o1.trans o2⟩
  · rw [o2.get hd (o := Coin.fund), w1, lesser_toNat, minus_toNat, hmost, hb, hfund, hx, him]
  · rw [w2, lesser_toNat, part, ← hrelief, o1.get hd (o := Coin.relief), hx]

/-! ## 7. What Core has -/

/- The contracts of a position of `units` in Core, on a side with `oi` contracts and `all` units. After a bankruptcy a side
can have more units than contracts, and then every position has its share of them. -/
def contracts (units oi all : Nat) : Nat := if all ≤ oi then units else units * oi / all

/- A position is never more than its side. -/
theorem contracts_le {units oi all : Nat} (h : units ≤ all) : contracts units oi all ≤ oi := by
  unfold contracts
  split
  · omega
  · exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h)

/- The vault's position in Core is on one side at most (I6), and it has the contracts that its units are worth there. -/
theorem position_ok {m p short long : UInt64} (h : position m p s = .ok (short, long) s') :
    let short' := contracts (num s p Portfolio.raw) (num s m Market.oiShort) (num s m Market.rawShort)
    let long' := contracts (num s p Portfolio.raw) (num s m Market.oiLong) (num s m Market.rawLong)
    let side := s.readU8 (p + Portfolio.side)
    (short.toNat = 0 ∧ long.toNat = 0 ∨ HasPlace s m p ∧ side = 2 ∧ short.toNat = short' ∧ long.toNat = 0 ∨
      HasPlace s m p ∧ side = 1 ∧ short.toNat = 0 ∧ long.toNat = long') ∧ s' = s := by
  intro short' long' side
  have zero : (0 : UInt64).toNat = 0 := rfl
  unfold position at h
  obtain ⟨place, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hplace, e1⟩ := hasPlace_ok h1
  subst e1
  rcases hplace with ⟨rfl, hp⟩ | ⟨rfl, _⟩
  · rw [ite_eq_right (by decide)] at k1
    obtain ⟨side', s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hside, e2⟩ := load8_ok h2
    subst e2
    obtain ⟨units, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hunits, e3⟩ := load_num h3
    subst e3
    split at k3
    · rename_i h2'
      obtain ⟨oi, s4, h4, k4⟩ := bind_ok k3
      obtain ⟨hoi, e4⟩ := load_num h4
      subst e4
      obtain ⟨raw, s5, h5, k5⟩ := bind_ok k4
      obtain ⟨hraw, e5⟩ := load_num h5
      subst e5
      obtain ⟨held, s6, h6, k6⟩ := bind_ok k5
      obtain ⟨hheld, e6⟩ := contractsOf_ok h6
      subst e6
      obtain ⟨hp', e7⟩ := pure_ok k6
      subst e7
      cases hp'
      refine ⟨.inr (.inl ⟨hp, hside.symm.trans (beq_iff_eq.mp h2'), ?_, zero⟩), rfl⟩
      rw [hheld, ← hunits, ← hoi, ← hraw]
      rfl
    · split at k3
      · rename_i h1'
        obtain ⟨oi, s4, h4, k4⟩ := bind_ok k3
        obtain ⟨hoi, e4⟩ := load_num h4
        subst e4
        obtain ⟨raw, s5, h5, k5⟩ := bind_ok k4
        obtain ⟨hraw, e5⟩ := load_num h5
        subst e5
        obtain ⟨held, s6, h6, k6⟩ := bind_ok k5
        obtain ⟨hheld, e6⟩ := contractsOf_ok h6
        subst e6
        obtain ⟨hp', e7⟩ := pure_ok k6
        subst e7
        cases hp'
        refine ⟨.inr (.inr ⟨hp, hside.symm.trans (beq_iff_eq.mp h1'), zero, ?_⟩), rfl⟩
        rw [hheld, ← hunits, ← hoi, ← hraw]
        rfl
      · obtain ⟨hp', e7⟩ := pure_ok k3
        subst e7
        cases hp'
        exact ⟨.inl ⟨zero, zero⟩, rfl⟩
  · rw [ite_eq_left (by rfl)] at k1
    obtain ⟨hp', e7⟩ := pure_ok k1
    subst e7
    cases hp'
    exact ⟨.inl ⟨zero, zero⟩, rfl⟩

/- The vault sells the coins of `held` contracts on the curve, and nothing else in the coin account changes. The product of the
reserves does not fall, and no coin gets lost. -/
theorem releaseCoins_ok {d held : UInt64} (h : releaseCoins d held s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    let m := min (held.toNat * 10 ^ 4) (num s d Coin.stock)
    num s' d Coin.y = num s d Coin.y + m ∧ num s' d Coin.stock = num s d Coin.stock - m ∧
    num s d Coin.x * num s d Coin.y ≤ num s' d Coin.x * num s' d Coin.y ∧ num s' d Coin.x ≤ num s d Coin.x ∧
    OnlyAt d [Coin.x, Coin.y, Coin.stock] s s' := by
  intro m
  unfold releaseCoins at h
  split at h
  · obtain ⟨n, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hn, _, e1⟩ := checkedMul64_ok h1
    subst e1
    obtain ⟨x, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hx, e2⟩ := load_num h2
    subst e2
    obtain ⟨y, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hy, e3⟩ := load_num h3
    subst e3
    obtain ⟨stock, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hstock, e4⟩ := load_num h4
    subst e4
    obtain ⟨c, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨hpos, hcx, hcy, hcs, e5⟩ := sellCoins_ok h5
    subst e5
    have hm : m = min n.toNat stock.toNat := by
      show min _ _ = _
      rw [hn, hstock]
      rfl
    rw [← hm] at hpos hcx hcy hcs
    unfold putCurve at k5
    obtain ⟨_, t1, g1, j1⟩ := bind_ok k5
    obtain ⟨w1, o1⟩ := store_ok g1 hd
    obtain ⟨_, t2, g2, j2⟩ := bind_ok j1
    obtain ⟨w2, o2⟩ := store_ok g2 hd
    obtain ⟨w3, o3⟩ := store_ok j2 hd
    have ex : num s' d Coin.x = c.x.toNat := (o3.get hd).trans ((o2.get hd).trans w1)
    have ey : num s' d Coin.y = c.y.toNat := (o3.get hd).trans w2
    refine ⟨by rw [ey, hcy, hy], by rw [w3, hcs, hstock], ?_, ?_, (o1.trans o2).trans o3⟩
    · rw [ex, ey, hx, hy, hcx, hcy]
      exact (product_after_in _ _ _ _ rfl hpos).1
    · rw [ex, hx, hcx]
      exact Nat.sub_le _ _
  · rename_i hz
    obtain ⟨_, rfl⟩ := pure_ok h
    have hz : held = 0 := Classical.not_not.mp (mt bne_iff_ne.mpr hz)
    have hm : m = 0 := by
      show min (held.toNat * _) _ = 0
      rw [hz, show (0 : UInt64).toNat = 0 from rfl]
      omega
    exact ⟨by omega, by omega, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

/- Core has ended `held` contracts of the users' net longs at the price `mark`, and the vault sells the coins that it held for them. While
the mark is not above the vault's exit price, the curve pays at least what these contracts are worth there, rounded down: they cost the
vault nothing but Core's rounding. `hstock` is true while the vault still has these coins, and `hone` while a contract costs at least one
lamport. -/
theorem releaseCoins_free {d held : UInt64} (h : releaseCoins d held s = .ok () s') (hd : d.toNat < 2 ^ 63)
    (hheld : held.toNat ≤ num s d Coin.netLong) (hstock : held.toNat * 10 ^ 4 ≤ num s d Coin.stock)
    (hone : num s d Coin.y + num s d Coin.netLong * 10 ^ 4 ≤ num s d Coin.x * 10 ^ 10) {mark : Nat}
    (hmark : mark ≤ exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) 0) :
    held.toNat * mark / 10 ^ 6 ≤ num s d Coin.x - num s' d Coin.x := by
  unfold releaseCoins at h
  split at h
  · obtain ⟨n, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hn, _, e1⟩ := checkedMul64_ok h1
    subst e1
    obtain ⟨x, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hx, e2⟩ := load_num h2
    subst e2
    obtain ⟨y, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hy, e3⟩ := load_num h3
    subst e3
    obtain ⟨stock, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hs, e4⟩ := load_num h4
    subst e4
    obtain ⟨c, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨_, _, _, _, e5⟩ := sellCoins_ok h5
    subst e5
    unfold putCurve at k5
    obtain ⟨_, t1, g1, j1⟩ := bind_ok k5
    obtain ⟨w1, _⟩ := store_ok g1 hd
    obtain ⟨_, t2, g2, j2⟩ := bind_ok j1
    obtain ⟨_, o2⟩ := store_ok g2 hd
    obtain ⟨_, o3⟩ := store_ok j2 hd
    have ex : num s' d Coin.x = c.x.toNat := (o3.get hd).trans ((o2.get hd).trans w1)
    rw [hx, hy] at hone hmark
    rw [hs] at hstock
    rw [ex, hx]
    exact exit_longs_free h5 (hn.trans rfl) hheld hstock hone hmark
  · rename_i hz
    have hz : held = 0 := Classical.not_not.mp (mt bne_iff_ne.mpr hz)
    rw [hz, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_div]
    exact Nat.zero_le _

/- How many coins the vault buys back for `gone` contracts of net shorts that ended at `mark`: all that it had sold for them, but no more
than the curve gives for what they are worth at that price (the second claim), and one coin or more of those for sale stays. -/
theorem backFor_ok {gone mark x y yEnd n : UInt64} (h : backFor gone mark x y yEnd s = .ok n s') :
    let money := gone.toNat * mark.toNat / 10 ^ 6
    n.toNat = min (min (gone.toNat * 10 ^ 4) (y.toNat * money / (x.toNat + money))) (y.toNat - yEnd.toNat - 1) ∧
    n.toNat * (x.toNat + money) ≤ y.toNat * money ∧ s' = s := by
  intro money
  unfold backFor at h
  obtain ⟨m, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hm, e1⟩ := fl_ok h1
  subst e1
  obtain ⟨sum, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hsum, _, e2⟩ := checkedAdd64_ok h2
  subst e2
  obtain ⟨most, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hmost, e3⟩ := fl_ok h3
  subst e3
  obtain ⟨sold, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hsold, _, e4⟩ := checkedMul64_ok h4
  subst e4
  obtain ⟨left, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hleft, _, e5⟩ := checkedSub64_ok h5
  subst e5
  obtain ⟨rfl, e6⟩ := pure_ok k5
  have hm : m.toNat = money := hm
  rw [hsum, hm] at hmost
  have hn : (lesser (lesser sold most) (minus left 1)).toNat =
      min (min (gone.toNat * 10 ^ 4) (y.toNat * money / (x.toNat + money))) (y.toNat - yEnd.toNat - 1) := by
    rw [lesser_toNat, lesser_toNat, minus_toNat, hsold, hmost, hleft]
    rfl
  refine ⟨hn, ?_, e6⟩
  rw [hn]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))) (Nat.div_mul_le_self _ _)

/- The vault buys `n` coins on the curve, no more than it had sold for `gone` contracts, and nothing else in the coin account changes. The
curve gets no more money for them than these contracts are worth at the mark. Core brings that, but for what broke shorts could not pay.
While the sale runs, the vault never ends it. The product of the reserves does not fall, and no coin gets lost. -/
theorem takeBack_ok {d gone : UInt64} (h : takeBack d gone s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    ∃ n ≤ gone.toNat * 10 ^ 4, num s' d Coin.y + n = num s d Coin.y ∧ num s' d Coin.stock = num s d Coin.stock + n ∧
      num s d Coin.x ≤ num s' d Coin.x ∧ num s' d Coin.x ≤ num s d Coin.x + gone.toNat * num s d Coin.mark / 10 ^ 6 ∧
      (num s d Coin.yEnd < num s d Coin.y → num s d Coin.yEnd < num s' d Coin.y) ∧
      num s d Coin.x * num s d Coin.y ≤ num s' d Coin.x * num s' d Coin.y ∧ OnlyAt d [Coin.x, Coin.y, Coin.stock] s s' := by
  unfold takeBack at h
  split at h
  · obtain ⟨x, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hx, e1⟩ := load_num h1
    subst e1
    obtain ⟨y, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hy, e2⟩ := load_num h2
    subst e2
    obtain ⟨mark, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hmark, e3⟩ := load_num h3
    subst e3
    obtain ⟨yEnd, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hend, e4⟩ := load_num h4
    subst e4
    obtain ⟨n, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨hn, hmost, e5⟩ := backFor_ok h5
    subst e5
    obtain ⟨stock, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨hstock, e6⟩ := load_num h6
    subst e6
    obtain ⟨c, s7, h7, k7⟩ := bind_ok k6
    obtain ⟨hlt, hcx, hcy, hcs, e7⟩ := buyCoins_ok h7
    subst e7
    have hproduct : x.toNat * y.toNat ≤ c.x.toNat * c.y.toNat := by
      rw [hcx, hcy]
      exact product_after_out _ _ _ _ hlt rfl
    unfold putCurve at k7
    obtain ⟨_, t1, g1, j1⟩ := bind_ok k7
    obtain ⟨w1, o1⟩ := store_ok g1 hd
    obtain ⟨_, t2, g2, j2⟩ := bind_ok j1
    obtain ⟨w2, o2⟩ := store_ok g2 hd
    obtain ⟨w3, o3⟩ := store_ok j2 hd
    have ex : num s' d Coin.x = c.x.toNat := (o3.get hd).trans ((o2.get hd).trans w1)
    have ey : num s' d Coin.y = c.y.toNat := (o3.get hd).trans w2
    rw [hx, hy, hmark, hend, hstock, ex, ey, w3]
    generalize gone.toNat * mark.toNat / 10 ^ 6 = money at hn hmost ⊢
    /- what the curve gets for `n` coins -/
    have hcost : (x.toNat * n.toNat + (y.toNat - n.toNat) - 1) / (y.toNat - n.toNat) ≤ money := by
      rw [ceil_le (by omega), Nat.mul_sub, Nat.mul_comm x.toNat, Nat.mul_comm money, Nat.mul_comm money]
      rw [Nat.mul_add] at hmost
      omega
    exact ⟨n.toNat, by omega, by omega, hcs, hcx ▸ Nat.le_add_right _ _, hcx ▸ Nat.add_le_add_left hcost _, fun _ => by omega, hproduct,
      (o1.trans o2).trans o3⟩
  · obtain ⟨_, rfl⟩ := pure_ok h
    exact ⟨0, Nat.zero_le _, rfl, rfl, Nat.le_refl _, Nat.le_add_right _ _, id, Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem fl_runs {a b d : UInt64} (hd : 0 < d.toNat) (h : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q : UInt64, fl a b d s = .ok q s ∧ q.toNat = a.toNat * b.toNat / d.toNat :=
  ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat),
    (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨hd, UInt64.toNat_ofNat_of_lt' h, rfl⟩, UInt64.toNat_ofNat_of_lt' h⟩

private theorem add_runs {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : checkedAdd64 a b s = .ok (a + b) s := by
  rw [checkedAdd64_eq, ite_eq_left (by omega)]

private theorem cl_runs {a b d : UInt64} (hd : 0 < d.toNat) (h : a.toNat * b.toNat / d.toNat + 1 < 2 ^ 64) :
    ∃ q : UInt64, cl a b d s = .ok q s := by
  obtain ⟨q, e1, v1⟩ := fl_runs (s := s) hd (show a.toNat * b.toNat / d.toNat < 2 ^ 64 by omega)
  have e2 : checkedAdd64 q 1 s = .ok (q + 1) s := add_runs (by rw [v1]; exact h)
  have h0 : (d != 0) = true := bne_iff_ne.mpr fun e => by
    rw [e] at hd
    exact absurd hd (by decide)
  unfold fl at e1
  unfold cl LeanSVM.Math.mulDiv64Ceil
  simp only [bind_apply, require_apply, h0, ite_true]
  split
  · exact ⟨0, rfl⟩
  · rw [bind_apply, e1]
    dsimp only
    split <;> split <;> first | exact ⟨_, rfl⟩ | exact ⟨_, e2⟩

private theorem backFor_runs {gone mark x y yEnd : UInt64} (hx : 0 < x.toNat) (hend : yEnd.toNat ≤ y.toNat)
    (hsum : x.toNat + gone.toNat * mark.toNat / 10 ^ 6 < 2 ^ 64) (hgone : gone.toNat * 10 ^ 4 < 2 ^ 64) :
    ∃ n, backFor gone mark x y yEnd s = .ok n s := by
  obtain ⟨money, e1, v1⟩ := fl_runs (s := s) (a := gone) (b := mark) (d := 1000000) (by decide)
    (show gone.toNat * mark.toNat / 10 ^ 6 < 2 ^ 64 by omega)
  have v1 : money.toNat = gone.toNat * mark.toNat / 10 ^ 6 := v1
  have e2 := add_runs (s := s) (a := x) (b := money) (by omega)
  have v2 : (x + money).toNat = x.toNat + money.toNat := add_toNat (by omega)
  have hmost : y.toNat * money.toNat / (x + money).toNat ≤ y.toNat := Nat.div_le_of_le_mul (by
    rw [v2, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  obtain ⟨most, e3, _⟩ := fl_runs (s := s) (a := y) (b := money) (d := x + money) (by omega) (Nat.lt_of_le_of_lt hmost y.toNat_lt)
  have e4 : checkedMul64 gone 10000 s = .ok (gone * 10000) s := by
    rw [checkedMul64_eq, ite_eq_left (show gone.toNat * UInt64.toNat 10000 < 2 ^ 64 from hgone)]
  have e5 : (checkedSub64 y yEnd : SolanaM UInt64) s = .ok (y - yEnd) s := by rw [checkedSub64_eq, ite_eq_left hend]
  refine ⟨lesser (lesser (gone * 10000) most) (minus (y - yEnd) 1), ?_⟩
  simp only [backFor, bind_apply, e1, e2, e3, e4, e5, pure_apply]

/- To buy coins back never fails, so it cannot block `tend`: nothing overflows, and the curve keeps a coin. I4 gives `hend`, and the
numbers of a coin are far below the limits of the last two. -/
theorem takeBack_succeeds {d gone : UInt64} (hx : 0 < num s d Coin.x) (hy : 0 < num s d Coin.y)
    (hend : num s d Coin.yEnd ≤ num s d Coin.y) (hsum : num s d Coin.x + gone.toNat * num s d Coin.mark / 10 ^ 6 < 2 ^ 63)
    (hcoins : num s d Coin.stock + gone.toNat * 10 ^ 4 < 2 ^ 63) : ∃ t, takeBack d gone s = .ok () t := by
  unfold takeBack
  split
  · unfold num at hx hy hend hsum hcoins
    have load (o : UInt64) : loadU64 d o s = .ok (s.readU64 (d + o)) s := rfl
    simp only [bind_apply, load]
    generalize s.readU64 (d + Coin.x) = x at hx hsum ⊢
    generalize s.readU64 (d + Coin.y) = y at hy hend ⊢
    generalize s.readU64 (d + Coin.mark) = mark at hsum ⊢
    generalize s.readU64 (d + Coin.yEnd) = yEnd at hend ⊢
    obtain ⟨n, e1⟩ := backFor_runs (s := s) (gone := gone) (mark := mark) hx hend (by omega) (by omega)
    obtain ⟨hn, hmost, _⟩ := backFor_ok e1
    generalize gone.toNat * mark.toNat / 10 ^ 6 = money at hsum hn hmost
    have hlt : n.toNat < y.toNat := by omega
    have hcoins : n.toNat ≤ gone.toNat * 10 ^ 4 := by omega
    have e2 : (checkedSub64 y n : SolanaM UInt64) s = .ok (y - n) s := by rw [checkedSub64_eq, ite_eq_left (Nat.le_of_lt hlt)]
    have v2 : (y - n).toNat = y.toNat - n.toNat := sub_toNat (Nat.le_of_lt hlt)
    have hcost : x.toNat * n.toNat ≤ money * (y.toNat - n.toNat) := by
      rw [Nat.mul_sub, Nat.mul_comm x.toNat, Nat.mul_comm money, Nat.mul_comm money]
      rw [Nat.mul_add] at hmost
      omega
    obtain ⟨cost, e3⟩ := cl_runs (s := s) (a := x) (b := n) (d := y - n) (by omega) (by
      rw [v2]
      have := Nat.div_le_of_le_mul (Nat.mul_comm money _ ▸ hcost)
      omega)
    obtain ⟨_, v3, _⟩ := cl_ok e3
    rw [v2] at v3
    have v3 : cost.toNat ≤ money := v3 ▸ (ceil_le (by omega)).mpr hcost
    have e4 := add_runs (s := s) (a := x) (b := cost) (by omega)
    have e5 := add_runs (s := s) (a := s.readU64 (d + Coin.stock)) (b := n) (by omega)
    simp only [e1, load, buyCoins, bind_apply, e2, e3, e4, e5, pure_apply]
    exact ⟨_, rfl⟩
  · exact ⟨s, rfl⟩

/- Step 1: the coin's numbers become Core's. The vault's position is the one in Core, and all other contracts there belong to
the users. The coins of longs that Core has closed because they were broke go back to the curve. For shorts that it has closed the vault
buys coins back, and the curve gets no more for them than what they are worth at the mark. After the end of the market these are all net
shorts, and then there are none for which a buyer would have to pay. The two accounts do not overlap. -/
theorem sync_ok {d m p : UInt64} (h : sync d m p s = .ok () s') (hd : d.toNat < 2 ^ 63) (hm : m.toNat < 2 ^ 63)
    (hapart : m.toNat + Market.size.toNat ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ m.toNat) :
    ∃ short long : UInt64, position m p s = .ok (short, long) s ∧
      num s' d Coin.netLong = short.toNat ∧ (Live s m → num s' d Coin.netShort = long.toNat) ∧
      (¬ Live s m → num s' d Coin.netShort = 0) ∧
      num s' d Coin.longs = (if m = 0 then 0 else num s m Market.oiLong - long.toNat) ∧
      num s' d Coin.shorts = (if m = 0 then 0 else num s m Market.oiShort - short.toNat) ∧
      num s d Coin.x * num s d Coin.y ≤ num s' d Coin.x * num s' d Coin.y ∧
      num s' d Coin.y + num s' d Coin.stock = num s d Coin.y + num s d Coin.stock ∧
      num s' d Coin.x ≤ num s d Coin.x + (num s d Coin.netShort - num s' d Coin.netShort) * num s d Coin.mark / 10 ^ 6 ∧
      (num s d Coin.yEnd < num s d Coin.y → num s d Coin.yEnd < num s' d Coin.y) ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock, Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts] s s' := by
  have size : Market.size.toNat = 472 := rfl
  rw [size] at hapart
  unfold sync at h
  obtain ⟨⟨short, long⟩, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, e1⟩ := position_ok h1
  subst e1
  refine ⟨short, long, h1, ?_⟩
  obtain ⟨live, s0, h0, k0⟩ := bind_ok k1
  obtain ⟨hlive, e0⟩ := isLive_ok h0
  subst e0
  dsimp only at k0
  generalize hstill : (if (live == 1) = true then long else 0) = still at k0
  have hnet : (Live s0 m → still.toNat = long.toNat) ∧ (¬ Live s0 m → still.toNat = 0) := by
    rw [← hstill]
    rcases hlive with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact ⟨fun _ => rfl, fun hn => absurd hl hn⟩
    · exact ⟨fun hn => absurd hn hl, fun _ => rfl⟩
  obtain ⟨net, s2, h2, k2⟩ := bind_ok k0
  obtain ⟨_, e2⟩ := load_num h2
  subst e2
  obtain ⟨_, t1, g1, j1⟩ := bind_ok k2
  obtain ⟨c1, c2, c3, c4, o1⟩ := releaseCoins_ok g1 hd
  obtain ⟨net', t0, g0, j2⟩ := bind_ok j1
  obtain ⟨hgone, e3⟩ := load_num g0
  subst e3
  obtain ⟨_, u, gu, k3⟩ := bind_ok j2
  /- what the vault buys back -/
  obtain ⟨n, _, b1, b2, _, b3, b4, b5, o2⟩ := takeBack_ok gu hd
  rw [minus_toNat, ← hgone, o1.get hd (o := Coin.netShort), o1.get hd (o := Coin.mark)] at b3
  rw [o1.get hd (o := Coin.yEnd)] at b4
  have r1 := Nat.le_trans c3 b5
  have r2 : num u d Coin.y + num u d Coin.stock = num s2 d Coin.y + num s2 d Coin.stock := by omega
  have r3 : num u d Coin.x ≤ num s2 d Coin.x + (num s2 d Coin.netShort - still.toNat) * num s2 d Coin.mark / 10 ^ 6 := by omega
  have r4 : num s2 d Coin.yEnd < num s2 d Coin.y → num s2 d Coin.yEnd < num u d Coin.y := fun hy => b4 (by omega)
  have o1 := o1.trans o2
  obtain ⟨_, t2, g2, k4⟩ := bind_ok k3
  obtain ⟨w2, o2⟩ := store_ok g2 hd
  obtain ⟨_, t3, g3, k5⟩ := bind_ok k4
  obtain ⟨w3, o3⟩ := store_ok g3 hd
  have o := (o1.trans o2).trans o3
  have done {a b : UInt64} {t4 : SvmState} (g4 : storeU64 d Coin.longs a t3 = .ok () t4)
      (g5 : storeU64 d Coin.shorts b t4 = .ok () s') :
      num s' d Coin.netLong = short.toNat ∧ num s' d Coin.netShort = still.toNat ∧ num s' d Coin.longs = a.toNat ∧
      num s' d Coin.shorts = b.toNat ∧ num s2 d Coin.x * num s2 d Coin.y ≤ num s' d Coin.x * num s' d Coin.y ∧
      num s' d Coin.y + num s' d Coin.stock = num s2 d Coin.y + num s2 d Coin.stock ∧
      num s' d Coin.x ≤ num s2 d Coin.x + (num s2 d Coin.netShort - num s' d Coin.netShort) * num s2 d Coin.mark / 10 ^ 6 ∧
      (num s2 d Coin.yEnd < num s2 d Coin.y → num s2 d Coin.yEnd < num s' d Coin.y) ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock, Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts] s2 s' := by
    obtain ⟨w4, o4⟩ := store_ok g4 hd
    obtain ⟨w5, o5⟩ := store_ok g5 hd
    have o' := ((o2.trans o3).trans o4).trans o5
    have ex : num s' d Coin.x = num u d Coin.x := o'.get hd
    have ey : num s' d Coin.y = num u d Coin.y := o'.get hd
    have es : num s' d Coin.stock = num u d Coin.stock := o'.get hd
    have en : num s' d Coin.netShort = still.toNat := (o5.get hd).trans ((o4.get hd).trans w3)
    rw [ex, ey, es, en]
    exact ⟨(o5.get hd).trans ((o4.get hd).trans ((o3.get hd).trans w2)), rfl, (o5.get hd).trans w4, w5, r1, r2, r3, r4,
      ((o.trans o4).trans o5).mono⟩
  split at k5
  · rename_i hz
    have hz := beq_iff_eq.mp hz
    rw [CPI.zeroWords, dite_eq_right (by decide)] at k5
    obtain ⟨_, t4, g4, k6⟩ := bind_ok k5
    rw [CPI.zeroWords, dite_eq_right (by decide)] at k6
    obtain ⟨_, t5, g5, k7⟩ := bind_ok k6
    rw [CPI.zeroWords, dite_eq_left (by decide)] at k7
    obtain ⟨_, rfl⟩ := pure_ok k7
    obtain ⟨r1, r2, r3, r4, r5⟩ := done g4 g5
    exact ⟨r1, fun hl => r2.trans (hnet.1 hl), fun hn => r2.trans (hnet.2 hn), by rw [ite_eq_left hz]; exact r3,
      by rw [ite_eq_left hz]; exact r4, r5⟩
  · rename_i hz
    have hz := mt beq_iff_eq.mpr hz
    obtain ⟨oiLong, t4, g4, k6⟩ := bind_ok k5
    obtain ⟨hlong, e4⟩ := load_num g4
    subst e4
    obtain ⟨_, t5, g5, k7⟩ := bind_ok k6
    obtain ⟨oiShort, t6, g6, k8⟩ := bind_ok k7
    obtain ⟨hshort, e6⟩ := load_num g6
    subst e6
    obtain ⟨w4, o4⟩ := store_ok g5 hd
    obtain ⟨r1, r2, r3, r4, r5⟩ := done g5 k8
    have l1 : num t4 m Market.oiLong = num s2 m Market.oiLong :=
      o.other (by rw [show Market.oiLong.toNat = 320 from rfl]; omega) (by rw [show Market.oiLong.toNat = 320 from rfl]; omega)
    have l2 : num t6 m Market.oiShort = num s2 m Market.oiShort :=
      (o.trans o4).other (by rw [show Market.oiShort.toNat = 328 from rfl]; omega)
        (by rw [show Market.oiShort.toNat = 328 from rfl]; omega)
    refine ⟨r1, fun hl => r2.trans (hnet.1 hl), fun hn => r2.trans (hnet.2 hn), ?_, ?_, r5⟩
    · rw [ite_eq_right hz, r3, minus_toNat, ← hlong, l1]
    · rw [ite_eq_right hz, r4, minus_toNat, ← hshort, l2]

/- After step 1 the difference between the longs and the shorts of the users is what the vault holds, while the market is open (I5). The
vault is on one side only (I6), and its position is not larger than the larger side of the users. In Core every long has a short, so both
sides have the same number of contracts, and the vault's units are a part of all units of its side. -/
theorem sync_sides {d m p : UInt64} (h : sync d m p s = .ok () s') (hd : d.toNat < 2 ^ 63) (hm : m.toNat < 2 ^ 63)
    (hapart : m.toNat + Market.size.toNat ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ m.toNat)
    (hoi : num s m Market.oiLong = num s m Market.oiShort)
    (hlong : s.readU8 (p + Portfolio.side) = 1 → num s p Portfolio.raw ≤ num s m Market.rawLong)
    (hshort : s.readU8 (p + Portfolio.side) = 2 → num s p Portfolio.raw ≤ num s m Market.rawShort) :
    (Live s m → num s' d Coin.longs + num s' d Coin.netShort = num s' d Coin.shorts + num s' d Coin.netLong) ∧
    (num s' d Coin.netLong = 0 ∨ num s' d Coin.netShort = 0) ∧
    num s' d Coin.netLong + num s' d Coin.netShort ≤ both s' d := by
  obtain ⟨short, long, hp, h1, hopen, hover, h3, h4, _⟩ := sync_ok h hd hm hapart
  have h2 : num s' d Coin.netShort ≤ long.toNat := by
    by_cases hl : Live s m
    · exact Nat.le_of_eq (hopen hl)
    · exact hover hl ▸ Nat.zero_le _
  obtain ⟨hside, _⟩ := position_ok hp
  have hone : short.toNat = 0 ∨ long.toNat = 0 := by
    rcases hside with ⟨h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩
    · exact .inl h
    · exact .inr h
    · exact .inl h
  unfold both
  rw [h1, h3, h4]
  by_cases hz : m = 0
  · have hnone : ¬ HasPlace s m p := fun hn => hn.1 hz
    rcases hside with ⟨a, b⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact ⟨fun hl => by rw [hopen hl]; omega, by omega, by omega⟩
    · exact absurd hn hnone
    · exact absurd hn hnone
  · have hs : short.toNat ≤ num s m Market.oiShort := by
      rcases hside with ⟨h, _⟩ | ⟨_, hs, h, _⟩ | ⟨_, _, h, _⟩
      · omega
      · rw [h]
        exact contracts_le (hshort hs)
      · omega
    have hl : long.toNat ≤ num s m Market.oiLong := by
      rcases hside with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, hs, _, h⟩
      · omega
      · omega
      · rw [h]
        exact contracts_le (hlong hs)
    rw [ite_eq_right hz, ite_eq_right hz]
    exact ⟨fun hl => by rw [hopen hl]; omega, by omega, by omega⟩

end Pad.Proofs
