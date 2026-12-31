import Proofs.Basic

/-!
# The price for Core (SPEC 6.1 and 6.9, step 2)

This file says what every success of these functions means:

1. The price of the curve is the one of SPEC, and Core can always take it.
2. The next price goes from the mark towards the price of the curve, never past it, and never further than Core allows.

Whether the vault can carry the next price is in `Proofs.Vault`. `floor(a b / d)` is written `a * b / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. The price of the curve -/

/- `price(x, y)`: what a contract, which is 10 ^ 10 coin base units, is worth on the curve, rounded down, but at least 1 and at
most 10 ^ 12. -/
def priceAt (x y : Nat) : Nat := min (10 ^ 12) (max 1 (x * 10 ^ 10 / y))

/- The program's `price` is the formula, also where it answers early because the quotient could be too large for a word. -/
theorem price_ok {x y p : UInt64} (h : price x y s = .ok p s') (hy : 0 < y.toNat) :
    p.toNat = priceAt x.toNat y.toNat ∧ s' = s := by
  unfold priceAt
  unfold price at h
  have part : (x / 100).toNat = x.toNat / 100 := UInt64.toNat_div x 100
  split at h
  · rename_i hc
    rw [le_toNat, part] at hc
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have hbig : 10 ^ 12 ≤ x.toNat * 10 ^ 10 / y.toNat := (Nat.le_div_iff_mul_le hy).mpr (by omega)
    rw [show topPrice.toNat = 10 ^ 12 from rfl]
    exact ⟨by omega, rfl⟩
  · rename_i hc
    rw [le_toNat, part] at hc
    obtain ⟨q, s1, h1, k1⟩ := bind_ok h
    obtain ⟨_, hq, rfl⟩ := fl_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok k1
    have hsmall : x.toNat * 10 ^ 10 / y.toNat < 10 ^ 12 := (Nat.div_lt_iff_lt_mul hy).mpr (by omega)
    rw [larger_toNat, hq, show (10000000000 : UInt64).toNat = 10 ^ 10 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    exact ⟨by omega, rfl⟩

/- The price of the curve is always one that Core takes: at least 1 and at most 10 ^ 12. -/
theorem price_range {x y p : UInt64} (h : price x y s = .ok p s') : 1 ≤ p.toNat ∧ p.toNat ≤ 10 ^ 12 ∧ s' = s := by
  by_cases hy : 0 < y.toNat
  · obtain ⟨hp, hs⟩ := price_ok h hy
    unfold priceAt at hp
    exact ⟨by omega, by omega, hs⟩
  · unfold price at h
    rw [ite_eq_left (le_toNat.mpr (by omega))] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [show topPrice.toNat = 10 ^ 12 from rfl]
    exact ⟨by omega, by omega, rfl⟩

/-! ## 2. The next price -/

/- Core allows the price a whole step, and half of it, rounded down, in the slot right after the last price. A step of 1 is
not halved. -/
theorem stepNow_ok (step passed : UInt64) :
    (stepNow step passed).toNat = if passed.toNat = 1 ∧ 1 < step.toNat then step.toNat / 2 else step.toNat := by
  have hc : (passed == 1 && decide (step > 1)) = true ↔ passed.toNat = 1 ∧ 1 < step.toNat := by
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt, lt_toNat, ← UInt64.toNat_inj,
      show (1 : UInt64).toNat = 1 from rfl]
  unfold stepNow
  split <;> rename_i h
  · rw [ite_eq_left (hc.mp h)]
    exact UInt64.toNat_div step 2
  · rw [ite_eq_right (mt hc.mpr h)]

/- If a step is allowed at all, some move is always allowed, and never more than a whole step. -/
theorem stepNow_range {step : UInt64} (passed : UInt64) (h : 1 ≤ step.toNat) :
    1 ≤ (stepNow step passed).toNat ∧ (stepNow step passed).toNat ≤ step.toNat := by
  rw [stepNow_ok]
  split <;> omega

/- The next price is the curve's. While somebody holds a position it is cut to what Core allows: `reach` below or above the
mark, a share of `stepNow` bps of the mark, rounded down. -/
theorem nextPrice_ok {x y mark step passed held next : UInt64} (h : nextPrice x y mark step passed held s = .ok next s') :
    ∃ p : UInt64, price x y s = .ok p s ∧ s' = s ∧
      next.toNat = if held = 0 then p.toNat else
        min (max p.toNat (mark.toNat - mark.toNat * (stepNow step passed).toNat / 10 ^ 4))
          (mark.toNat + mark.toNat * (stepNow step passed).toNat / 10 ^ 4) := by
  unfold nextPrice at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, _, rfl⟩ := price_range h1
  obtain ⟨reach, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hreach, rfl⟩ := fl_ok h2
  obtain ⟨high, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hhigh, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  rw [show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hreach
  refine ⟨p, h1, rfl, ?_⟩
  by_cases hheld : held = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hheld), ite_eq_left hheld]
  · rw [ite_eq_right (mt beq_iff_eq.mp hheld), ite_eq_right hheld, lesser_toNat, larger_toNat, minus_toNat, hhigh, hreach]

/- While somebody holds a position, the price moves from the mark by at most the share that Core allows, so Core never refuses
it, and no position loses more than one step at once. -/
theorem nextPrice_reach {x y mark step passed held next : UInt64}
    (h : nextPrice x y mark step passed held s = .ok next s') (hheld : held ≠ 0) :
    mark.toNat ≤ next.toNat + mark.toNat * (stepNow step passed).toNat / 10 ^ 4 ∧
    next.toNat ≤ mark.toNat + mark.toNat * (stepNow step passed).toNat / 10 ^ 4 := by
  obtain ⟨p, _, _, hnext⟩ := nextPrice_ok h
  rw [ite_eq_right hheld] at hnext
  omega

/- The next price lies between the mark and the price `p` of the curve. So it never overshoots: nobody is liquidated by a move
that the curve did not make. -/
theorem nextPrice_between {x y mark step passed held next p : UInt64} {s1 : SvmState}
    (h : nextPrice x y mark step passed held s = .ok next s') (hp : price x y s = .ok p s1) :
    min mark.toNat p.toNat ≤ next.toNat ∧ next.toNat ≤ max mark.toNat p.toNat := by
  obtain ⟨p', hp', _, hnext⟩ := nextPrice_ok h
  rw [hp] at hp'
  injection hp' with e
  subst e
  split at hnext <;> omega

/- If the mark is a price that Core takes, the next one is too: at least 1 and at most 10 ^ 12. -/
theorem nextPrice_range {x y mark step passed held next : UInt64}
    (h : nextPrice x y mark step passed held s = .ok next s') (hmark : 1 ≤ mark.toNat ∧ mark.toNat ≤ 10 ^ 12) :
    1 ≤ next.toNat ∧ next.toNat ≤ 10 ^ 12 := by
  obtain ⟨p, hp, _, _⟩ := nextPrice_ok h
  obtain ⟨h1, h2, _⟩ := price_range hp
  have hb := nextPrice_between h hp
  omega

/- The mark never stands still away from the curve while the step that Core allows is at least 1 at this mark. From the first
price of a config on, which is at least 10 ^ 4, it always is. Below it a step of 1 rounds to 0. -/
theorem nextPrice_moves {x y mark step passed held next p : UInt64} {s1 : SvmState}
    (h : nextPrice x y mark step passed held s = .ok next s') (hp : price x y s = .ok p s1)
    (hreach : 10 ^ 4 ≤ mark.toNat * (stepNow step passed).toNat) (hne : p.toNat ≠ mark.toNat) : next.toNat ≠ mark.toNat := by
  obtain ⟨p', hp', _, hnext⟩ := nextPrice_ok h
  rw [hp] at hp'
  injection hp' with e
  subst e
  split at hnext <;> omega

end Pad.Proofs
