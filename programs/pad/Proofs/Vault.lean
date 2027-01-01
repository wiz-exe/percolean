import Proofs.Terms

/-!
# The vault's money in Core (SPEC 4 and 6.9)

The vault takes the other side of every position. When the smaller side of the users closes, the vault's own position grows,
at most to the size of the larger side, and Core asks for the initial margin of it. While the smaller side is empty no closing
makes that position larger, and the maintenance margin is enough. So the vault's money in Core is never below `must` (I8), and
no closing waits for it. This file says how `tend` keeps that:

1. I8 is enough for every position that the vault can get.
2. The amounts of `tend` are the formulas of SPEC 6.9 on unbounded numbers, so no sum wrapped.
3. The price only moves if the vault can pay what it loses and still has what I8 asks for at the new price.
4. With 15 / 16 of its target in Core the vault can always do that, for every step that its tier allows.
5. What comes back from Core leaves the initial margin of the larger side there.
6. The market's buffer should have six steps of the price on the larger side, but no more than `insured`, which is between 10 and 50 bps
   of the curve's money, and at least 0.01 SOL. What it gives back leaves one and a half times of that.

What `quote` does for I8 is in `Proofs.Quote`, and what stays in the coin's own vault (I7) in `Proofs.Terms`.

`both` are the contracts of the larger side of the users, `held` those of the vault, and `netLong` is above 0 if the users are
net long, so that the vault is short. `floor(a b / d)` is written `a * b / d`, and `ceil(a b / d)` is written
`(a * b + d - 1) / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. What I8 is for -/

/- What step 1 finds in Core. An open market has as many contracts long as short (`all`), and the vault is on one side at
most. So it holds what the two sides of the users differ by (I5), and that is never more than the larger side. -/
theorem sides_ok {all netLong netShort : Nat} (hl : netLong ≤ all) (hs : netShort ≤ all) (h : netLong = 0 ∨ netShort = 0) :
    let longs := all - netShort
    let shorts := all - netLong
    longs + netShort = shorts + netLong ∧ netLong + netShort ≤ max longs shorts := by
  intro longs shorts
  omega

/- Core's margin for a position of `held` contracts at the price `p`: `rate` bps of what it is worth, rounded up, but at least
0.001 SOL. -/
def coreMargin (held p rate : Nat) : Nat := if held = 0 then 0 else max 1000000 ((worth held p * rate + 9999) / 10 ^ 4)

/- For every position up to the size of the larger side Core's margin is not above `margin`. -/
theorem margin_core {held both p rate : Nat} (h : held ≤ both) : coreMargin held p rate ≤ margin both p rate := by
  have h1 := Nat.mul_le_mul (worth_mono h (Nat.le_refl p)) (Nat.le_add_right rate 20)
  unfold coreMargin margin
  split
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega)]
    omega

/- The vault always has at least the maintenance margin of its own position. So nobody can take that position over or close
it. -/
theorem must_core {held longs shorts p im mm : Nat} (h : held ≤ max longs shorts) (hmm : mm ≤ im) :
    coreMargin held p mm ≤ must longs shorts p im mm := by
  refine Nat.le_trans (margin_core h) (margin_mono (Nat.le_refl _) (Nat.le_refl _) ?_)
  unfold rateFor
  split <;> omega

/- A closing of `q` contracts that uses up `other`, the vault's position on one side, and adds the rest to `own`: before it both sides of
the users had contracts, and after it `own` is not above the side that nobody closed. -/
private theorem closing_side {side facing own other q : Nat} (h : side + own = facing + other) (hq : q ≤ side) (ho : other < q) :
    0 < side ∧ 0 < facing ∧ own + (q - other) ≤ facing := by omega

/- No closing waits for the vault's money. Core asks for the initial margin of the vault's position only if a closing of `q`
contracts adds to it or turns it round, and with I8 the vault has it. For such a closing the vault pays nothing at once (`quote_pays` in
`Proofs.Program`), so `equity` is what it has after the fill too. The first line is about longs that close, the second one about shorts. -/
theorem closing_fits {longs shorts netLong netShort q p im mm equity : Nat} (hsides : longs + netShort = shorts + netLong)
    (h8 : must longs shorts p im mm ≤ equity) :
    (q ≤ longs → netLong < q → coreMargin (netShort + (q - netLong)) p im ≤ equity) ∧
    (q ≤ shorts → netShort < q → coreMargin (netLong + (q - netShort)) p im ≤ equity) := by
  constructor <;> intro hq ho
  · obtain ⟨hl, hs, hle⟩ := closing_side hsides hq ho
    rw [must_both hl hs] at h8
    exact Nat.le_trans (margin_core (Nat.le_trans hle (Nat.le_max_right _ _))) h8
  · obtain ⟨hs, hl, hle⟩ := closing_side hsides.symm hq ho
    rw [must_both hl hs] at h8
    exact Nat.le_trans (margin_core (Nat.le_trans hle (Nat.le_max_left _ _))) h8

/- Core's margin on a side that it has cut against broke positions: it counts a part of a contract as a whole size unit, so
`size` can be one more than the contracts, and adds half a lamport for every contract. -/
def coreMarginCut (size p rate : Nat) : Nat :=
  max 1000000 ((worth size p * rate + 9999) / 10 ^ 4 + (size + 1999999) / (2 * 10 ^ 6))

/- The sums in `margin_core_cut`, about plain numbers: `w` is what the side is worth, and `z` that times `im`. -/
private theorem cut_parts {p both n w : Nat} (hp : 2000 * p ≤ n) (hb : both * 500 ≤ n) (hn : n ≤ w * 10 ^ 6) :
    p / 10 ^ 6 * 2000 ≤ w ∧ both / (2 * 10 ^ 6) * 1000 ≤ w := by
  have h1 : p ≤ w * 500 := by omega
  have h2 : both ≤ w * 2000 := by omega
  clear hp hb hn
  omega
private theorem cut_sum {w z p b core : Nat} (hz : z ≤ w * 10 ^ 4) (hcore : core ≤ z + (p + 1) * 10 ^ 4) (hp : p * 2000 ≤ w)
    (hb : b * 1000 ≤ w) : max 1000000 ((core + 9999) / 10 ^ 4 + (b + 1)) ≤ max 1000000 ((z + w * 20 + 9999) / 10 ^ 4) := by
  omega

/- The 20 bps in `margin` are for the sides that Core has cut: they cover its extra as soon as the larger side has 20 coins
and a contract costs 500 lamports. -/
theorem margin_core_cut {size both p rate : Nat} (h : size ≤ both + 1) (hrate : rate ≤ 10 ^ 4) (hboth : 2000 ≤ both)
    (hp : 500 ≤ p) : coreMarginCut size p rate ≤ margin both p rate := by
  have h1 : size * p ≤ both * p + p := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right p h
  have h2 : both * 500 ≤ both * p := Nat.mul_le_mul_left both hp
  have h3 : 2000 * p ≤ both * p := Nat.mul_le_mul_right p hboth
  have h4 : worth size p ≤ worth both p + (p / 10 ^ 6 + 1) ∧ both * p ≤ worth both p * 10 ^ 6 := by
    unfold worth
    generalize size * p = a at h1 ⊢
    generalize both * p = b at h1 ⊢
    omega
  have h5 := Nat.mul_le_mul_right rate h4.1
  rw [Nat.add_mul] at h5
  have h6 : (p / 10 ^ 6 + 1) * rate ≤ (p / 10 ^ 6 + 1) * 10 ^ 4 := Nat.mul_le_mul_left _ hrate
  have h7 : (size + 1999999) / (2 * 10 ^ 6) ≤ both / (2 * 10 ^ 6) + 1 := by omega
  have h8 := cut_parts h3 h2 h4.2
  have hsum := cut_sum (Nat.mul_le_mul_left (worth both p) hrate) (Nat.le_trans h5 (Nat.add_le_add_left h6 _)) h8.1 h8.2
  unfold coreMarginCut margin
  rw [ite_eq_right (by omega), Nat.mul_add]
  exact Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_left h7 _) (Nat.le_max_right _ _)⟩) hsum

/- The same is true on such a side, as long as the larger side has 20 coins and a contract costs 500 lamports. -/
theorem closing_fits_cut {longs shorts netLong netShort q size p im mm equity : Nat}
    (hsides : longs + netShort = shorts + netLong) (h8 : must longs shorts p im mm ≤ equity) (him : im ≤ 10 ^ 4)
    (hboth : 2000 ≤ max longs shorts) (hp : 500 ≤ p) :
    (q ≤ longs → netLong < q → size ≤ netShort + (q - netLong) + 1 → coreMarginCut size p im ≤ equity) ∧
    (q ≤ shorts → netShort < q → size ≤ netLong + (q - netShort) + 1 → coreMarginCut size p im ≤ equity) := by
  constructor <;> intro hq ho hsize
  · obtain ⟨hl, hs, hle⟩ := closing_side hsides hq ho
    rw [must_both hl hs] at h8
    exact Nat.le_trans (margin_core_cut (by omega) him hboth hp) h8
  · obtain ⟨hs, hl, hle⟩ := closing_side hsides.symm hq ho
    rw [must_both hl hs] at h8
    exact Nat.le_trans (margin_core_cut (by omega) him hboth hp) h8

/-! ## 2. The amounts of `tend` -/

/- A position has as many contracts as units, until Core has closed a part of its side against broke positions. From then on it
has its share of the contracts that are left, rounded down. -/
theorem contractsOf_ok {units contracts all held : UInt64} (h : contractsOf units contracts all s = .ok held s') :
    held.toNat = (if all.toNat ≤ contracts.toNat then units.toNat else units.toNat * contracts.toNat / all.toNat) ∧
    s' = s := by
  unfold contractsOf at h
  split at h <;> rename_i hc <;> rw [le_toNat] at hc
  · obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [ite_eq_left hc]
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, hheld, rfl⟩ := fl_ok h
    rw [ite_eq_right hc]
    exact ⟨hheld, rfl⟩

/- What a position lost and Core has not booked yet, rounded up. Core first takes it from the gain that it still owes the
position (`pnl`), so only the rest is missing in the vault's portfolio. -/
theorem lossOf_ok {raw index entry pnl lost : UInt64} (h : lossOf raw index entry pnl s = .ok lost s') :
    lost.toNat = (raw.toNat * (entry.toNat - index.toNat) + 10 ^ 10 - 1) / 10 ^ 10 - pnl.toNat ∧ s' = s := by
  unfold lossOf at h
  obtain ⟨all, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hall, rfl⟩ := cl_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  rw [minus_toNat, show (10000000000 : UInt64).toNat = 10 ^ 10 from rfl] at hall
  exact ⟨by rw [minus_toNat, hall], rfl⟩

/- What the vault's portfolio should have for a side that is worth `size`: the initial margin, rounded up, with a quarter on
top, and 0.01 SOL. -/
theorem targetOf_ok {size im target : UInt64} (h : targetOf size im s = .ok target s') :
    target.toNat = ((size.toNat + size.toNat / 4) * im.toNat + 9999) / 10 ^ 4 + 10 ^ 7 ∧ s' = s := by
  unfold targetOf at h
  obtain ⟨sum, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨part, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hpart, rfl⟩ := cl_ok h2
  obtain ⟨htarget, _, rfl⟩ := checkedAdd64_ok k2
  rw [UInt64.toNat_div, show (4 : UInt64).toNat = 4 from rfl] at hsum
  rw [hsum, show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hpart
  rw [show firstMoney.toNat = 10 ^ 7 from rfl] at htarget
  generalize (size.toNat + size.toNat / 4) * im.toNat = n at hpart ⊢
  exact ⟨by omega, rfl⟩

/- What the vault's contracts lose when the price goes from `mark` to `next`, rounded up. A move in the vault's favour costs
nothing. -/
def loss (held netLong mark next : Nat) : Nat := worth held (if 0 < netLong then next - mark else mark - next)

/- What the vault needs for a move of the price: its loss, and then the margin of the larger side at the new price. If that
is not more than the margin now, it needs nothing new. `rate` is the one of I8. -/
theorem needFor_ok {held netLong mark next both rate need : UInt64}
    (h : needFor held netLong mark next both rate s = .ok need s') (hrate : rate.toNat + 20 < 2 ^ 64) :
    let all := loss held.toNat netLong.toNat mark.toNat next.toNat + margin both.toNat next.toNat rate.toNat
    need.toNat = (if all ≤ margin both.toNat mark.toNat rate.toNat then 0 else all) ∧ s' = s := by
  intro all
  unfold needFor at h
  obtain ⟨lost, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlost, rfl⟩ := value_ok h1
  obtain ⟨now, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hnow, rfl⟩ := marginOf_ok h2 hrate
  obtain ⟨after, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hafter, rfl⟩ := marginOf_ok h3 hrate
  obtain ⟨sum, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  have hmove : (if netLong > 0 then minus next mark else minus mark next).toNat =
      if 0 < netLong.toNat then next.toNat - mark.toNat else mark.toNat - next.toNat := by
    rw [← minus_toNat, ← minus_toNat, ← apply_ite UInt64.toNat]
    congr 1
  have e : sum.toNat = all := by rw [hsum, hlost, hafter, hmove]; rfl
  refine ⟨?_, rfl⟩
  by_cases hc : sum ≤ now
  · rw [ite_eq_left hc, ite_eq_left (by rw [← e, ← hnow]; exact le_toNat.mp hc)]
    rfl
  · rw [ite_eq_right hc, ite_eq_right fun hn => hc (le_toNat.mpr (by rw [e, hnow]; exact hn)), e]

/- A rise waits exactly if the longs of the users would be more than 12% of the coins that the curve has when it is at that price
itself, compared as squares: `worth * longs / x` is `longs ^ 2 * next / x` with other units, and at the price `next` the curve
has `sqrt (x y / next)` coins. So when the price of the curve comes back to the mark, the longs are not worth more than 12% of its
money, however high it has been. Shorts do not hold a rise back, because they pay for it. -/
theorem tooLarge_ok {longs mark next x y wait : UInt64} (h : tooLarge longs mark next x y s = .ok wait s') :
    wait = (if mark.toNat < next.toNat ∧ y.toNat * 144 / 10 ^ 8 < worth longs.toNat next.toNat * longs.toNat / x.toNat
      then 1 else 0) ∧ s' = s := by
  unfold tooLarge at h
  split at h
  · rename_i hc
    rw [le_toNat] at hc
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨by rw [ite_eq_right fun hn => by omega], rfl⟩
  · rename_i hc
    rw [le_toNat] at hc
    obtain ⟨all, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hall, rfl⟩ := value_ok h1
    obtain ⟨square, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨_, hsquare, rfl⟩ := fl_ok h2
    obtain ⟨most, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨_, hmost, rfl⟩ := fl_ok h3
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    rw [show (144 : UInt64).toNat = 144 from rfl, show (100000000 : UInt64).toNat = 10 ^ 8 from rfl] at hmost
    rw [hall] at hsquare
    refine ⟨?_, rfl⟩
    by_cases hw : most < square
    · rw [ite_eq_left hw, ite_eq_left ⟨by omega, by rw [← hmost, ← hsquare]; exact lt_toNat.mp hw⟩]
    · rw [ite_eq_right hw, ite_eq_right fun hn => hw (lt_toNat.mpr (by rw [hmost, hsquare]; exact hn.2))]

/- The contracts on which the vault gains by a move of the price: a fall is good for it while the users are net long, and a
rise while they are net short. -/
theorem gaining_ok (netLong netShort mark next : UInt64) :
    (gaining netLong netShort mark next).toNat =
      if next.toNat < mark.toNat then netLong.toNat else if mark.toNat < next.toNat then netShort.toNat else 0 := by
  unfold gaining
  split <;> rename_i h1 <;> rw [lt_toNat] at h1
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    split <;> rename_i h2 <;> rw [lt_toNat] at h2
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      rfl

/- A move from which the vault gains waits exactly if more than 15 bps of the curve's money, which the vault has won before, is
neither paid to it (`unpaid`) nor collected from the losers (`debt`). That is a fall while the users are net long, and a rise
while they are net short. -/
theorem tooEarly_ok {netLong netShort mark next x unpaid debt wait : UInt64}
    (h : tooEarly netLong netShort mark next x unpaid debt s = .ok wait s') :
    wait = (if (next.toNat < mark.toNat ∧ 0 < netLong.toNat ∨ mark.toNat < next.toNat ∧ 0 < netShort.toNat) ∧
      x.toNat * 15 / 10 ^ 4 < min unpaid.toNat debt.toNat then 1 else 0) ∧ s' = s := by
  have hc : (gaining netLong netShort mark next == 0) = true ↔
      ¬ (next.toNat < mark.toNat ∧ 0 < netLong.toNat ∨ mark.toNat < next.toNat ∧ 0 < netShort.toNat) := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, gaining_ok, show (0 : UInt64).toNat = 0 from rfl]
    split
    · omega
    · split <;> omega
  unfold tooEarly at h
  split at h
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨by rw [ite_eq_right fun ht => hc.mp hn ht.1], rfl⟩
  · rename_i hn
    obtain ⟨most, s1, h1, k1⟩ := bind_ok h
    obtain ⟨_, hmost, rfl⟩ := fl_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok k1
    rw [show (15 : UInt64).toNat = 15 from rfl, show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hmost
    refine ⟨?_, rfl⟩
    by_cases hw : most < lesser unpaid debt
    · rw [ite_eq_left hw, ite_eq_left ⟨Classical.not_not.mp (mt hc.mpr hn), by
        rw [← hmost, ← lesser_toNat]; exact lt_toNat.mp hw⟩]
    · rw [ite_eq_right hw, ite_eq_right fun ht => hw (lt_toNat.mpr (by rw [hmost, lesser_toNat]; exact ht.2))]

/-! ## 3. The price keeps I8 -/

/- If the vault has what step 5 asks for, its money after the loss is not below the margin of the larger side at the new
price. If its money was below the margin before (which I8 excludes), the move at least does not make the gap larger. -/
theorem needFor_keeps {held netLong mark next both rate need : UInt64} {equity : Nat}
    (h : needFor held netLong mark next both rate s = .ok need s') (hrate : rate.toNat + 20 < 2 ^ 64)
    (hequity : need.toNat ≤ equity) :
    loss held.toNat netLong.toNat mark.toNat next.toNat + margin both.toNat next.toNat rate.toNat ≤
      max equity (margin both.toNat mark.toNat rate.toNat) := by
  obtain ⟨hneed, _⟩ := needFor_ok h hrate
  split at hneed <;> omega

/- A price that does not move costs nothing. -/
theorem loss_same (held netLong mark : Nat) : loss held netLong mark mark = 0 := by
  unfold loss worth
  rw [Nat.sub_self, ite_self, Nat.mul_zero]

/- The price that Core gets keeps I8. It is the next price if the vault has what step 5 asks for, and otherwise the mark
again, which changes nothing: in both cases the vault's money pays the loss, and what I8 asks for is still there. -/
theorem price_keeps {held netLong mark next longs shorts im mm need equity : UInt64}
    (h : needFor held netLong mark next (larger longs shorts) (rateOf longs shorts im mm) s = .ok need s')
    (him : im.toNat ≤ 10 ^ 4) (hmm : mm.toNat ≤ im.toNat)
    (hbefore : must longs.toNat shorts.toNat mark.toNat im.toNat mm.toNat ≤ equity.toNat) :
    let new := if equity < need then mark else next
    must longs.toNat shorts.toNat new.toNat im.toNat mm.toNat ≤
      equity.toNat - loss held.toNat netLong.toNat mark.toNat new.toNat := by
  intro new
  by_cases hc : equity < need
  · rw [show new = mark from ite_eq_left hc, loss_same]
    exact hbefore
  · rw [show new = next from ite_eq_right hc]
    have hle := rateFor_le (longs := longs.toNat) (shorts := shorts.toNat) hmm
    have hk := needFor_keeps h (by rw [rateOf_ok]; omega) (Nat.not_lt.mp (mt lt_toNat.mpr hc))
    rw [larger_toNat, rateOf_ok] at hk
    unfold must at hbefore ⊢
    omega

/- What Core books for the move is not more than `loss`, whatever it had not booked before. On a side that was never cut a
unit is a contract, and its index moves by 10 ^ 4 times the price. -/
theorem lossOf_move {raw index index' entry pnl lost lost' : UInt64} {s1 s1' : SvmState} {move : Nat}
    (h : lossOf raw index entry pnl s = .ok lost s') (h' : lossOf raw index' entry pnl s1 = .ok lost' s1')
    (hmove : index.toNat ≤ index'.toNat + move * 10 ^ 4) :
    lost'.toNat ≤ lost.toNat + worth raw.toNat move := by
  obtain ⟨hl, _⟩ := lossOf_ok h
  obtain ⟨hl', _⟩ := lossOf_ok h'
  have h1 : raw.toNat * (entry.toNat - index'.toNat) ≤ raw.toNat * (entry.toNat - index.toNat) + raw.toNat * move * 10 ^ 4 := by
    rw [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold worth
  generalize raw.toNat * (entry.toNat - index'.toNat) = a at hl' h1
  generalize raw.toNat * (entry.toNat - index.toNat) = b at hl h1
  generalize raw.toNat * move = c at h1 ⊢
  omega

/- The sum in `lossOf_move_cut`: four amounts, each rounded up, are not less than all of them rounded up together. -/
private theorem four_up {n b d h m r l u v w : Nat} (hn : n ≤ b + d) (hd : d ≤ h * 10 ^ 4 + m * 10 ^ 4 + r)
    (hb : b ≤ l * 10 ^ 10) (hu : h ≤ u * 10 ^ 6) (hv : m ≤ v * 10 ^ 6) (hr : r ≤ w * 10 ^ 10) :
    n ≤ (l + u + v + w) * 10 ^ 10 := by
  omega

/- On a side that Core has cut, `all` units share the move of its `contracts`, and the index is rounded against the vault.
Then Core can book a few lamports more than `loss`: what one more size unit loses, and one for every 10 ^ 10 units of the
position. -/
theorem lossOf_move_cut {raw index index' entry pnl lost lost' : UInt64} {s1 s1' : SvmState} {contracts all move : Nat}
    (h : lossOf raw index entry pnl s = .ok lost s') (h' : lossOf raw index' entry pnl s1 = .ok lost' s1') (hall : 0 < all)
    (hmove : index.toNat ≤ index'.toNat + (move * 10 ^ 4 * contracts + all - 1) / all) :
    lost'.toNat ≤
      lost.toNat + worth (raw.toNat * contracts / all) move + worth 1 move + (raw.toNat + 10 ^ 10 - 1) / 10 ^ 10 := by
  obtain ⟨hl, _⟩ := lossOf_ok h
  obtain ⟨hl', _⟩ := lossOf_ok h'
  have hshare := (ceil_bounds (move * 10 ^ 4 * contracts) all hall).2
  have hheld := (floor_bounds (raw.toNat * contracts) all hall).2
  generalize (move * 10 ^ 4 * contracts + all - 1) / all = d at hmove hshare
  generalize raw.toNat * contracts / all = held at hheld ⊢
  /- what all units of the position lose by the move of the index -/
  have h1 : raw.toNat * d ≤ held * move * 10 ^ 4 + move * 10 ^ 4 + raw.toNat := by
    refine Nat.le_of_mul_le_mul_right (c := all) ?_ hall
    calc raw.toNat * d * all = raw.toNat * (d * all) := Nat.mul_assoc _ _ _
      _ ≤ raw.toNat * (move * 10 ^ 4 * contracts + all) := Nat.mul_le_mul_left _ (Nat.le_of_lt hshare)
      _ = raw.toNat * contracts * (move * 10 ^ 4) + raw.toNat * all := by
        rw [Nat.mul_add, Nat.mul_comm (move * 10 ^ 4), Nat.mul_assoc]
      _ ≤ (held + 1) * all * (move * 10 ^ 4) + raw.toNat * all :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt hheld)) _
      _ = (held * move * 10 ^ 4 + move * 10 ^ 4 + raw.toNat) * all := by
        rw [Nat.mul_right_comm, ← Nat.add_mul, Nat.add_mul held, Nat.one_mul, Nat.mul_assoc held]
  have h2 : raw.toNat * (entry.toNat - index'.toNat) ≤ raw.toNat * (entry.toNat - index.toNat) + raw.toNat * d := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hten : 0 < 10 ^ 10 := by decide
  have h3 : 1 * move ≤ worth 1 move * 10 ^ 6 := worth_le.mp (Nat.le_refl _)
  rw [Nat.one_mul] at h3
  have h4 := (ceil_le hten).mpr (four_up h2 h1 (ceil_bounds _ _ hten).1 (worth_le.mp (Nat.le_refl _)) h3 (ceil_bounds _ _ hten).1)
  omega

/- Steps 5 to 7 of `tend` keep I8. Core gets the next price, or the mark again if the vault's `money` could not carry the
move. Then it books what the vault lost, and what is left is not below what I8 asks for at the new price. This is about a side
that was never cut: a unit is a contract there. -/
theorem tend_keeps {held netLong mark next longs shorts im mm need index index' entry pnl lost lost' money : UInt64}
    {s1 s1' s2 s2' : SvmState} (him : im.toNat ≤ 10 ^ 4) (hmm : mm.toNat ≤ im.toNat)
    (hlost : lossOf held index entry pnl s1 = .ok lost s1')
    (h : needFor held netLong mark next (larger longs shorts) (rateOf longs shorts im mm) s = .ok need s')
    (hbefore : must longs.toNat shorts.toNat mark.toNat im.toNat mm.toNat ≤ money.toNat - lost.toNat) :
    let new := if minus money lost < need then mark else next
    let move := if 0 < netLong.toNat then new.toNat - mark.toNat else mark.toNat - new.toNat
    index.toNat ≤ index'.toNat + move * 10 ^ 4 → lossOf held index' entry pnl s2 = .ok lost' s2' →
    must longs.toNat shorts.toNat new.toNat im.toNat mm.toNat ≤ money.toNat - lost'.toNat := by
  intro new move hindex hlost'
  have h1 := price_keeps h him hmm (by rw [minus_toNat]; exact hbefore)
  have h2 := lossOf_move hlost hlost' hindex
  rw [minus_toNat] at h1
  change must longs.toNat shorts.toNat new.toNat im.toNat mm.toNat ≤ money.toNat - lost.toNat - worth held.toNat move at h1
  omega

/- The same on a side that Core has cut, where `all` units (`raw` of them the vault's) share `contracts`. Core rounds more
there, and as SPEC 5.4 says, `value(1, move) + cl(raw, 1, 10^10)` lamports may be missing. -/
theorem tend_keeps_cut {held netLong mark next longs shorts im mm need raw index index' entry pnl lost lost' money : UInt64}
    {s1 s1' s2 s2' : SvmState} {contracts all : Nat} (him : im.toNat ≤ 10 ^ 4) (hmm : mm.toNat ≤ im.toNat) (hall : 0 < all)
    (hheld : held.toNat = raw.toNat * contracts / all) (hlost : lossOf raw index entry pnl s1 = .ok lost s1')
    (h : needFor held netLong mark next (larger longs shorts) (rateOf longs shorts im mm) s = .ok need s')
    (hbefore : must longs.toNat shorts.toNat mark.toNat im.toNat mm.toNat ≤ money.toNat - lost.toNat) :
    let new := if minus money lost < need then mark else next
    let move := if 0 < netLong.toNat then new.toNat - mark.toNat else mark.toNat - new.toNat
    index.toNat ≤ index'.toNat + (move * 10 ^ 4 * contracts + all - 1) / all → lossOf raw index' entry pnl s2 = .ok lost' s2' →
    must longs.toNat shorts.toNat new.toNat im.toNat mm.toNat ≤
      money.toNat - lost'.toNat + (worth 1 move + (raw.toNat + 10 ^ 10 - 1) / 10 ^ 10) := by
  intro new move hindex hlost'
  have h1 := price_keeps h him hmm (by rw [minus_toNat]; exact hbefore)
  have h2 := lossOf_move_cut hlost hlost' hall hindex
  rw [minus_toNat] at h1
  change must longs.toNat shorts.toNat new.toNat im.toNat mm.toNat ≤ money.toNat - lost.toNat - worth held.toNat move at h1
  rw [← hheld] at h2
  generalize (raw.toNat + 10 ^ 10 - 1) / 10 ^ 10 = part at h2 ⊢
  omega

/-! ## 4. With its target in Core the vault never makes the price wait -/

/- Small steps for `target_enough`, about plain numbers, because `omega` is slow next to products. -/
private theorem worth_up {a b : Nat} (h : a ≤ b * 100) : (a + 999999) / 10 ^ 6 * 10 ^ 4 ≤ b + 10 ^ 4 := by omega
private theorem two_parts {n p r a b : Nat} (h : n ≤ p + r) (hp : p ≤ a * 10 ^ 6) (hr : r ≤ b * 100) :
    n ≤ (a * 10 ^ 4 + b) * 100 := by omega
private theorem part_up {n a im : Nat} (h : n ≤ a + (im + 20)) :
    (n + 9999) / 10 ^ 4 * 10 ^ 4 ≤ a + im + 20 + 9999 := by omega
private theorem margin_le (q p im : Nat) : margin q p im ≤ 1000000 + (worth q p * (im + 20) + 9999) / 10 ^ 4 := by
  unfold margin
  split <;> omega
private theorem add_up {a b c d im lost part keep target : Nat} (him : im ≤ 10 ^ 4) (hloss : lost * 10 ^ 4 ≤ b + 10 ^ 4)
    (hpart : part * 10 ^ 4 ≤ a + im + 20 + 9999) (hkeep : keep ≤ 1000000 + part) (hrule : 64 * (a + b) ≤ 75 * c)
    (hquarter : c ≤ d * 4 + 3 * im) (htarget : target = (c + d + 9999) / 10 ^ 4 + 10 ^ 7) :
    lost + keep ≤ target - target / 16 := by omega

/- The arithmetic behind `target_carries`: 15 / 16 of the target are more than the loss in one step of the price and the
margin after it. The smallest margin and all that is lost by rounding are far less than the 0.01 SOL in the target. -/
private theorem target_enough {im step after both held mark next size move target : Nat} (him : im ≤ 10 ^ 4)
    (hafter : (10 ^ 4 + step) * (im + 20) ≤ after * 10 ^ 4) (hrule : 64 * (after + step) ≤ 75 * im)
    (hsize : both * mark ≤ size * 10 ^ 6) (hheld : held ≤ both) (hmove : move ≤ mark * step / 10 ^ 4)
    (hnext : next ≤ mark + mark * step / 10 ^ 4) (htarget : target = ((size + size / 4) * im + 9999) / 10 ^ 4 + 10 ^ 7) :
    worth held move + margin both next im ≤ target - target / 16 := by
  have hreach : both * (mark * step / 10 ^ 4) ≤ size * step * 100 := by
    refine Nat.le_of_mul_le_mul_right (c := 10 ^ 4) ?_ (by decide)
    calc both * (mark * step / 10 ^ 4) * 10 ^ 4 = both * (mark * step / 10 ^ 4 * 10 ^ 4) := Nat.mul_assoc _ _ _
      _ ≤ both * (mark * step) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = both * mark * step := (Nat.mul_assoc _ _ _).symm
      _ ≤ size * 10 ^ 6 * step := Nat.mul_le_mul_right _ hsize
      _ = size * step * (100 * 10 ^ 4) := Nat.mul_right_comm _ _ _
      _ = size * step * 100 * 10 ^ 4 := (Nat.mul_assoc _ _ _).symm
  /- the loss is `step` bps of the size, and the side is worth `step` bps more after the move -/
  have hloss : worth held move * 10 ^ 4 ≤ size * step + 10 ^ 4 :=
    worth_up (Nat.le_trans (Nat.mul_le_mul hheld hmove) hreach)
  have hgrown : both * next ≤ both * mark + both * (mark * step / 10 ^ 4) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left both hnext
  have hworth : worth both next * 10 ^ 4 ≤ size * 10 ^ 4 + size * step + 10 ^ 4 := worth_up (two_parts hgrown hsize hreach)
  /- the margin of that, which the rule of the tier bounds -/
  have hmargin : worth both next * (im + 20) ≤ size * after + (im + 20) := by
    refine Nat.le_of_mul_le_mul_right (c := 10 ^ 4) ?_ (by decide)
    calc worth both next * (im + 20) * 10 ^ 4 = worth both next * 10 ^ 4 * (im + 20) := Nat.mul_right_comm _ _ _
      _ ≤ (size * 10 ^ 4 + size * step + 10 ^ 4) * (im + 20) := Nat.mul_le_mul_right _ hworth
      _ = size * ((10 ^ 4 + step) * (im + 20)) + 10 ^ 4 * (im + 20) := by rw [Nat.add_mul, ← Nat.mul_add, Nat.mul_assoc]
      _ ≤ size * (after * 10 ^ 4) + 10 ^ 4 * (im + 20) := Nat.add_le_add_right (Nat.mul_le_mul_left _ hafter) _
      _ = (size * after + (im + 20)) * 10 ^ 4 := by rw [Nat.add_mul, Nat.mul_assoc size, Nat.mul_comm (im + 20)]
  have hall : 64 * (size * after + size * step) ≤ 75 * (size * im) := by
    calc 64 * (size * after + size * step) = size * (64 * (after + step)) := by rw [← Nat.mul_add, Nat.mul_left_comm]
      _ ≤ size * (75 * im) := Nat.mul_le_mul_left _ hrule
      _ = 75 * (size * im) := Nat.mul_left_comm _ _ _
  have hquarter : size * im ≤ size / 4 * im * 4 + 3 * im := by
    calc size * im ≤ (size / 4 * 4 + 3) * im := Nat.mul_le_mul_right _ (by omega)
      _ = size / 4 * im * 4 + 3 * im := by rw [Nat.add_mul, Nat.mul_right_comm]
  rw [Nat.add_mul] at htarget
  exact add_up him hloss (part_up hmargin) (margin_le _ _ _) hall hquarter htarget

/- A vault that has 15 / 16 of its target has what step 5 asks for, whichever price inside the step of its tier comes next.
So the price only waits for money if the vault has none to spare. The target may be the one from before the move (`top` =
`mark`), the side may be smaller than the one that the target was made for (`q`), and the rate may be the lower one of I8. -/
theorem target_carries {im mm liq step maxLong maxShort q top size target held netLong mark next both rate need : UInt64}
    {s1 s1' s2 s2' s3 s3' : SvmState} {equity : Nat}
    (hterms : tierOk im mm liq step maxLong maxShort s1 = .ok () s1')
    (hsize : value q top s2 = .ok size s2') (htarget : targetOf size im s3 = .ok target s3')
    (h : needFor held netLong mark next both rate s = .ok need s') (hrate : rate.toNat ≤ im.toNat)
    (hq : both.toNat ≤ q.toNat) (htop : mark.toNat ≤ top.toNat) (hheld : held.toNat ≤ both.toNat)
    (hdown : mark.toNat ≤ next.toNat + mark.toNat * step.toNat / 10 ^ 4)
    (hup : next.toNat ≤ mark.toNat + mark.toNat * step.toNat / 10 ^ 4)
    (hequity : target.toNat - target.toNat / 16 ≤ equity) : need.toNat ≤ equity := by
  obtain ⟨_, _, _, _, him, _, hrule, _⟩ := tierOk_ok hterms
  obtain ⟨hworth, _⟩ := value_ok hsize
  obtain ⟨ht, _⟩ := targetOf_ok htarget
  obtain ⟨hneed, _⟩ := needFor_ok h (by omega)
  have hsize : both.toNat * mark.toNat ≤ size.toNat * 10 ^ 6 :=
    Nat.le_trans (Nat.mul_le_mul hq htop) (worth_le.mp (Nat.le_of_eq hworth.symm))
  have hmove : (if 0 < netLong.toNat then next.toNat - mark.toNat else mark.toNat - next.toNat) ≤
      mark.toNat * step.toNat / 10 ^ 4 := by
    split <;> omega
  have hall := target_enough him (ceil_bounds _ _ (by decide)).1 hrule hsize hheld hmove hup ht
  change loss held.toNat netLong.toNat mark.toNat next.toNat + margin both.toNat next.toNat im.toNat ≤ _ at hall
  have hless := margin_mono (Nat.le_refl both.toNat) (Nat.le_refl next.toNat) hrate
  split at hneed <;> omega

/- The same for the price that step 2 gives, wherever the exit price is. While nobody holds a position (`used` is 0) that price can be any,
but then the vault needs nothing. -/
theorem nextPrice_carried
    {im mm liq step maxLong maxShort q top size target held netLong exit mark passed used next both rate need : UInt64}
    {s1 s1' s2 s2' s3 s3' s4 s4' : SvmState} {equity : Nat}
    (hterms : tierOk im mm liq step maxLong maxShort s1 = .ok () s1')
    (hsize : value q top s2 = .ok size s2') (htarget : targetOf size im s3 = .ok target s3')
    (hnext : nextPrice exit mark step passed used s4 = .ok next s4')
    (h : needFor held netLong mark next both rate s = .ok need s') (hrate : rate.toNat ≤ im.toNat)
    (hq : both.toNat ≤ q.toNat) (htop : mark.toNat ≤ top.toNat) (hheld : held.toNat ≤ both.toNat)
    (hused : used = 0 → both.toNat = 0)
    (hequity : target.toNat - target.toNat / 16 ≤ equity) : need.toNat ≤ equity := by
  obtain ⟨_, _, _, _, him, _⟩ := tierOk_ok hterms
  by_cases h0 : used = 0
  · obtain ⟨hneed, _⟩ := needFor_ok h (by omega)
    have hb := hused h0
    have h1 : loss held.toNat netLong.toNat mark.toNat next.toNat = 0 := by
      rw [show held.toNat = 0 by omega]
      unfold loss worth
      rw [Nat.zero_mul]
    have h2 : margin both.toNat next.toNat rate.toNat = 0 := ite_eq_left hb
    rw [h1, h2, ite_eq_left (Nat.zero_le _)] at hneed
    omega
  · obtain ⟨hdown, hup⟩ := (nextPrice_step hnext h0).1
    exact target_carries hterms hsize htarget h hrate hq htop hheld hdown hup hequity

/- After step 4 the vault has 15 / 16 of its target, or the coin's vault has less than 0.0005 SOL of spare money left. So a
price can only wait for money if there is none. `paid` is what step 4 pays: all that is missing or all that is spare, but
nothing if a sixteenth or less is missing, and nothing below 0.0005 SOL. -/
theorem fund_enough {size im target equity spare : UInt64} (htarget : targetOf size im s = .ok target s') :
    let missing := minus target equity
    let a := lesser missing spare
    let paid := if missing ≤ target / 16 then 0 else if a < leastMove then 0 else a
    target.toNat - target.toNat / 16 ≤ equity.toNat + paid.toNat ∨ spare.toNat - paid.toNat < 500000 := by
  intro missing a paid
  obtain ⟨ht, _⟩ := targetOf_ok htarget
  have hm : missing.toNat = target.toNat - equity.toNat := minus_toNat _ _
  have ha : a.toNat = min missing.toNat spare.toNat := lesser_toNat _ _
  have hpart : (target / 16).toNat = target.toNat / 16 := UInt64.toNat_div _ _
  have hpaid : paid.toNat = if missing.toNat ≤ target.toNat / 16 then 0 else if a.toNat < 500000 then 0 else a.toNat := by
    show (if missing ≤ target / 16 then (0 : UInt64) else if a < leastMove then 0 else a).toNat = _
    rw [← hpart]
    split <;> rename_i h1 <;> rw [le_toNat] at h1
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1]
      split <;> rename_i h2 <;> rw [lt_toNat, show leastMove.toNat = 500000 from rfl] at h2
      · rw [ite_eq_left h2]; rfl
      · rw [ite_eq_right h2]
  generalize (size.toNat + size.toNat / 4) * im.toNat = n at ht
  split at hpaid
  · omega
  · split at hpaid <;> omega

/-! ## 5. What comes back from Core -/

/- What step 8 takes out leaves the initial margin of the larger side, so I8 holds after it whether a side of the users is
empty or not. It leaves Core's own margins (`own`) too, so Core does not refuse it. -/
theorem surplus_keeps {missing above capital equity own both mark im keep : UInt64}
    (h : marginOf both mark im s = .ok keep s') (him : im.toNat + 20 < 2 ^ 64) :
    let a := lesser (larger missing above) (lesser capital (minus equity (larger own keep)))
    a.toNat = 0 ∨ a.toNat ≤ capital.toNat ∧ own.toNat + a.toNat ≤ equity.toNat ∧
      margin both.toNat mark.toNat im.toNat + a.toNat ≤ equity.toNat := by
  intro a
  obtain ⟨hkeep, _⟩ := marginOf_ok h him
  have ha : a.toNat = min (max missing.toNat above.toNat) (min capital.toNat (equity.toNat - max own.toNat keep.toNat)) := by
    show (lesser (larger missing above) (lesser capital (minus equity (larger own keep)))).toNat = _
    rw [lesser_toNat, larger_toNat, lesser_toNat, minus_toNat, larger_toNat]
  omega

/-! ## 6. The market's buffer -/

/- The limit for what the market's buffer should have: a two hundredth of `im` bps of the curve's money, rounded down. After every `tend`
the fund behind it has no more than what the buffer lacks of this (`trimFund_ok`). -/
def insured (x im : Nat) : Nat := x * im / (2 * 10 ^ 6)

/- The program's `insuredOf` is the formula. -/
theorem insuredOf_ok {x im most : UInt64} (h : insuredOf x im s = .ok most s') : most.toNat = insured x.toNat im.toNat ∧ s' = s := by
  obtain ⟨_, hmost, hs⟩ := fl_ok h
  exact ⟨hmost, hs⟩

/- That is 10 bps of the curve's money for an initial margin of 20%, the lowest that a tier can have, and 50 bps for one of 100%. -/
theorem insured_range {x im : Nat} (hleast : 2000 ≤ im) (him : im ≤ 10 ^ 4) :
    x * 10 / 10 ^ 4 ≤ insured x im ∧ insured x im ≤ x * 50 / 10 ^ 4 := by
  have h1 := Nat.mul_le_mul_left x hleast
  have h2 := Nat.mul_le_mul_left x him
  unfold insured
  omega

/- What the market's buffer should have: six steps of the price on all contracts of the larger side, rounded up, but no more than
`insured`, and at least 0.01 SOL. A tier has a step of at most 1000, so the product with 6 does not wrap. -/
theorem bufferFor_ok {q top step x im want : UInt64} (h : bufferFor q top step x im s = .ok want s')
    (hstep : 6 * step.toNat < 2 ^ 64) :
    want.toNat = max (10 ^ 7) (min ((worth q.toNat top.toNat * (6 * step.toNat) + 9999) / 10 ^ 4) (insured x.toNat im.toNat)) ∧
    s' = s := by
  unfold bufferFor at h
  obtain ⟨all, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hall, rfl⟩ := value_ok h1
  obtain ⟨part, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hpart, rfl⟩ := cl_ok h2
  obtain ⟨most, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hmost, rfl⟩ := insuredOf_ok h3
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  rw [hall, show (6 * step).toNat = 6 * step.toNat from mul_toNat hstep, show (10000 : UInt64).toNat = 10 ^ 4 from rfl]
    at hpart
  generalize worth q.toNat top.toNat * (6 * step.toNat) = n at hpart ⊢
  rw [larger_toNat, lesser_toNat, hmost, show part.toNat = (n + 9999) / 10 ^ 4 by omega,
    show firstMoney.toNat = 10 ^ 7 from rfl]
  exact ⟨rfl, rfl⟩

/- One and a half times of that is what step 3 fills the buffer up to, and what step 9 leaves in it. The sum does not wrap,
because 50 bps of the curve's money are far from the end of a word. -/
theorem bufferFor_half {q top step x im want : UInt64} (h : bufferFor q top step x im s = .ok want s')
    (hstep : 6 * step.toNat < 2 ^ 64) (him : im.toNat ≤ 10 ^ 4) : (want + want / 2).toNat = want.toNat + want.toNat / 2 := by
  obtain ⟨hwant, _⟩ := bufferFor_ok h hstep
  have hx := x.toNat_lt
  have hmost : insured x.toNat im.toNat ≤ x.toNat * 10 ^ 4 / (2 * 10 ^ 6) := Nat.div_le_div_right (Nat.mul_le_mul_left _ him)
  have hpart : (want / 2).toNat = want.toNat / 2 := UInt64.toNat_div want 2
  rw [add_toNat (by omega), hpart]

end Pad.Proofs
