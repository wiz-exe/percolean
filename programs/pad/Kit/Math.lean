/-
From the Lean Solana Kit v0.2.0, https://github.com/Lean-Client/lean-solana-kit
Copyright 2026 MidTermDev and contributors. Apache License 2.0.
Changed here: the multiplication and the 128 bit division are lean-svm's own, with its own theorems.
-/
import Kit.Step
import LeanSVM.Verify.DslArith

/-!
# Overflow-safe arithmetic

lean-svm's checked addition and subtraction, a checked multiplication, and the 128-bit multiply-and-divide,
each with its exact meaning on the numbers the words stand for: a step succeeds exactly when the true result
fits in 64 bits, gives that result, and changes nothing. The `_ok` corollaries give the result as a natural
number equation, the form a proof about a program uses.
-/

namespace Kit

open LeanSVM

theorem add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem mul_toNat {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem checkedAdd64_eq (a b : UInt64) (s : SvmState) :
    checkedAdd64 a b s =
      if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) s else .err Err.arithmeticOverflow s := by
  unfold checkedAdd64
  simp only [bind_apply, require_apply, pure_apply]
  have hb := b.toNat_lt
  have : (a + b ≥ a) ↔ a.toNat + b.toNat < 2 ^ 64 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add]
    constructor
    · intro h; apply Classical.byContradiction; intro hn
      have : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · intro h; rw [Nat.mod_eq_of_lt h]; omega
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · simp [h, this.mpr h]
  · have : ¬ (a + b ≥ a) := fun h' => h (this.mp h')
    simp [h, this]

theorem checkedSub64_eq (a b : UInt64) (err : UInt64) (s : SvmState) :
    checkedSub64 a b err s = if b.toNat ≤ a.toNat then .ok (a - b) s else .err err s := by
  unfold checkedSub64
  simp only [bind_apply, require_apply, pure_apply]
  by_cases h : b.toNat ≤ a.toNat
  · have : a ≥ b := UInt64.le_iff_toNat_le.mpr h
    simp [h, this]
  · have : ¬ (a ≥ b) := fun h' => h (UInt64.le_iff_toNat_le.mp h')
    simp [h, this]

theorem checkedMul64_eq (a b : UInt64) (s : SvmState) :
    checkedMul64 a b s =
      if a.toNat * b.toNat < 2 ^ 64 then .ok (a * b) s else .err Err.arithmeticOverflow s := by
  unfold checkedMul64
  by_cases ha : a = 0
  · subst ha; simp
  · have ha' : 0 < a.toNat := by
      have : a.toNat ≠ 0 := fun h => ha (UInt64.toNat_inj.mp (by simpa using h))
      omega
    have hab : (a == 0) = false := by simpa using ha
    simp only [hab, bind_apply, require_apply, pure_apply, Bool.false_eq_true, ite_false]
    have key : (a * b / a == b) = true ↔ a.toNat * b.toNat < 2 ^ 64 := by
      rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_mul]
      constructor
      · intro h; apply Classical.byContradiction; intro hn
        have hlt : (a.toNat * b.toNat) % 2 ^ 64 < a.toNat * b.toNat :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by omega)
        have : (a.toNat * b.toNat) % 2 ^ 64 / a.toNat < b.toNat :=
          (Nat.div_lt_iff_lt_mul ha').mpr (by rw [Nat.mul_comm b.toNat]; exact hlt)
        omega
      · intro h; rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ ha']
    by_cases h : a.toNat * b.toNat < 2 ^ 64
    · simp [h, key.mpr h]
    · have : ¬ ((a * b / a == b) = true) := fun h' => h (key.mp h')
      simp [h, this]

theorem checkedAdd64_ok {a b r : UInt64} {s s' : SvmState} (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ a.toNat + b.toNat < 2 ^ 64 ∧ s' = s := by
  rw [checkedAdd64_eq] at h; split at h <;> cases h; exact ⟨add_toNat (by assumption), by assumption, rfl⟩

theorem checkedSub64_ok {a b err r : UInt64} {s s' : SvmState} (h : checkedSub64 a b err s = .ok r s') :
    r.toNat = a.toNat - b.toNat ∧ b.toNat ≤ a.toNat ∧ s' = s := by
  rw [checkedSub64_eq] at h; split at h <;> cases h; exact ⟨sub_toNat (by assumption), by assumption, rfl⟩

theorem checkedMul64_ok {a b r : UInt64} {s s' : SvmState} (h : checkedMul64 a b s = .ok r s') :
    r.toNat = a.toNat * b.toNat ∧ a.toNat * b.toNat < 2 ^ 64 ∧ s' = s := by
  rw [checkedMul64_eq] at h; split at h <;> cases h; exact ⟨mul_toNat (by assumption), by assumption, rfl⟩

/-- On success the quotient is `⌊a·b/d⌋` of the unbounded product, `d` was not zero, and nothing changed. -/
theorem mulDiv64_ok {a b d q : UInt64} {s s' : SvmState} (h : LeanSVM.Math.mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ s' = s :=
  (LeanSVM.Math.mulDiv64_ok_iff ..).mp h

/-- The same for the rounded-up quotient `⌈a·b/d⌉`. -/
theorem mulDiv64Ceil_ok {a b d q : UInt64} {s s' : SvmState} (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ s' = s := by
  rw [LeanSVM.Verify.DslArith.mulDiv64Ceil_eval] at h
  split at h
  · rename_i hd
    cases h
    have hp : 0 < d.toNat := Nat.pos_of_ne_zero fun he => hd.1 (UInt64.toNat_inj.mp he)
    exact ⟨hp, by simp [Nat.mod_eq_of_lt hd.2], rfl⟩
  · cases h

end Kit
