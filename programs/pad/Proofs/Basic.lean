import Kit.Math
import Pad.Steps

/-!
# What the small functions of `Pad.Steps` say about natural numbers

Every proof about the arithmetic goes the same way: `unfold` the function, take it apart with `Kit.bind_ok`, and turn each
step into an equation between natural numbers with a lemma of this file or of `Kit.Math`. What is left is a statement
about `Nat`, and the lemmas for those are at the end, with the two formulas that nearly every proof needs.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

/-! ## Words -/

/- Words are in the same order as the numbers that they stand for. -/
theorem le_toNat {a b : UInt64} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
/- The same for `<`. -/
theorem lt_toNat {a b : UInt64} : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt

/- `lesser` is the smaller of two amounts. -/
theorem lesser_toNat (a b : UInt64) : (lesser a b).toNat = min a.toNat b.toNat := by
  unfold lesser
  split <;> rename_i h <;> rw [le_toNat] at h <;> omega

/- `larger` is the larger of two amounts. -/
theorem larger_toNat (a b : UInt64) : (larger a b).toNat = max a.toNat b.toNat := by
  unfold larger
  split <;> rename_i h <;> rw [le_toNat] at h <;> omega

/- `minus` stops at 0, like subtraction of natural numbers. -/
theorem minus_toNat (a b : UInt64) : (minus a b).toNat = a.toNat - b.toNat := by
  unfold minus
  split <;> rename_i h <;> rw [le_toNat] at h
  · exact sub_toNat h
  · have : (0 : UInt64).toNat = 0 := rfl
    omega

/- `fl` is the quotient of the unbounded product, rounded down. -/
theorem fl_ok {a b d q : UInt64} {s s' : SvmState} (h : fl a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ s' = s := mulDiv64_ok h

/- `cl` is the quotient of the unbounded product, rounded up. -/
theorem cl_ok {a b d q : UInt64} {s s' : SvmState} (h : cl a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ s' = s := mulDiv64Ceil_ok h

/-! ## Rounding -/

/- What rounding down gives, as two bounds. -/
theorem floor_bounds (n d : Nat) (hd : 0 < d) : n / d * d ≤ n ∧ n < (n / d + 1) * d :=
  ⟨Nat.div_mul_le_self n d, by rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hd⟩

/- What rounding up gives, as two bounds. -/
theorem ceil_bounds (n d : Nat) (hd : 0 < d) : n ≤ (n + d - 1) / d * d ∧ (n + d - 1) / d * d < n + d := by
  have h1 := Nat.div_mul_le_self (n + d - 1) d
  have h2 : n + d - 1 < (n + d - 1) / d * d + d := Nat.lt_div_mul_add hd
  omega

/- A quotient rounded up is the least whole number that is not below it. -/
theorem ceil_le {n d q : Nat} (hd : 0 < d) : (n + d - 1) / d ≤ q ↔ n ≤ q * d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

/- Coins `n` join the reserve `y`, and the curve pays at most their share: the product does not fall. -/
theorem product_after_in (x y n out : Nat) (h : out = x * n / (y + n)) (hy : 0 < y + n) :
    x * y ≤ (x - out) * (y + n) ∧ out ≤ x := by
  have hb := (floor_bounds (x * n) (y + n) hy).1
  rw [← h] at hb
  have hx : out * (y + n) ≤ x * (y + n) := by
    calc out * (y + n) ≤ x * n := hb
      _ ≤ x * (y + n) := Nat.mul_le_mul_left x (Nat.le_add_left n y)
  have hle : out ≤ x := Nat.le_of_mul_le_mul_right hx hy
  refine ⟨?_, hle⟩
  rw [Nat.sub_mul]
  have : x * (y + n) = x * y + x * n := Nat.mul_add x y n
  omega

/- Coins `n` leave the reserve `y`, and the curve gets at least their price: the product does not fall. -/
theorem product_after_out (x y n cost : Nat) (hn : n < y) (h : cost = (x * n + (y - n) - 1) / (y - n)) :
    x * y ≤ (x + cost) * (y - n) := by
  have hb := (ceil_bounds (x * n) (y - n) (by omega)).1
  rw [← h] at hb
  rw [Nat.add_mul]
  have : x * y = x * (y - n) + x * n := by rw [← Nat.mul_add]; congr 1; omega
  omega

/-! ## Worth, margin, I8 and the free part (SPEC 2, 4 and 6.1)

Nearly every theorem about the vault's money needs the first four formulas, so they have names. -/

/- `value(q, p)`: what `q` size units are worth at the price `p`, rounded up. -/
def worth (q p : Nat) : Nat := (q * p + 999999) / 10 ^ 6

/- `margin(q, p, rate)`: `rate + 20` bps of that, rounded up, but at least 100,000. No contracts need no margin. -/
def margin (q p rate : Nat) : Nat := if q = 0 then 0 else max 100000 ((worth q p * (rate + 20) + 9999) / 10 ^ 4)

/- The rate of I8: the initial margin while both sides of the users have contracts, and the maintenance margin while one of
them is empty. -/
def rateFor (longs shorts im mm : Nat) : Nat := if longs = 0 ∨ shorts = 0 then mm else im

/- `must(p)`: what the vault must have in Core at the price `p` while the market is open (I8). -/
def must (longs shorts p im mm : Nat) : Nat := margin (max longs shorts) p (rateFor longs shorts im mm)

/- A word is 0 exactly if its number is. -/
private theorem zero_toNat {a : UInt64} : (a == 0) = true ↔ a.toNat = 0 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj]
  rfl

/- The program's `value` is the formula. -/
theorem value_ok {q p v : UInt64} {s s' : SvmState} (h : value q p s = .ok v s') :
    v.toNat = worth q.toNat p.toNat ∧ s' = s := by
  unfold value at h
  obtain ⟨_, hv, hs⟩ := cl_ok h
  rw [show (1000000 : UInt64).toNat = 10 ^ 6 from rfl] at hv
  refine ⟨?_, hs⟩
  unfold worth
  generalize q.toNat * p.toNat = n at hv ⊢
  omega

/- The program's `marginOf` is the formula. A tier has rates of at most 10 ^ 4, so `rate + 20` does not wrap. -/
theorem marginOf_ok {q p rate m : UInt64} {s s' : SvmState} (h : marginOf q p rate s = .ok m s')
    (hrate : rate.toNat + 20 < 2 ^ 64) : m.toNat = margin q.toNat p.toNat rate.toNat ∧ s' = s := by
  unfold marginOf at h
  unfold margin
  split at h
  · rename_i hq
    obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [ite_eq_left (zero_toNat.mp hq)]
    exact ⟨rfl, rfl⟩
  · rename_i hq
    obtain ⟨v, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hv, rfl⟩ := value_ok h1
    obtain ⟨part, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨_, hpart, rfl⟩ := cl_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok k2
    rw [hv, show (rate + 20).toNat = rate.toNat + 20 from add_toNat hrate, show (10000 : UInt64).toNat = 10 ^ 4 from rfl]
      at hpart
    rw [ite_eq_right (mt zero_toNat.mpr hq), larger_toNat, show (100000 : UInt64).toNat = 100000 from rfl]
    generalize worth q.toNat p.toNat * (rate.toNat + 20) = n at hpart ⊢
    exact ⟨by omega, rfl⟩

/- The program's `rateOf` is the rate of I8. -/
theorem rateOf_ok (longs shorts im mm : UInt64) :
    (rateOf longs shorts im mm).toNat = rateFor longs.toNat shorts.toNat im.toNat mm.toNat := by
  have hc : (longs == 0 || shorts == 0) = true ↔ longs.toNat = 0 ∨ shorts.toNat = 0 := by
    rw [Bool.or_eq_true, zero_toNat, zero_toNat]
  unfold rateOf rateFor
  split <;> rename_i h
  · rw [ite_eq_left (hc.mp h)]
  · rw [ite_eq_right (mt hc.mpr h)]

/- What a sale may add to the vault's risk without paying for it: 10 bps of the curve's money, rounded down. -/
theorem freeOf_ok {x free : UInt64} {s s' : SvmState} (h : freeOf x s = .ok free s') :
    free.toNat = x.toNat * 10 / 10 ^ 4 ∧ s' = s := by
  obtain ⟨_, hfree, hs⟩ := fl_ok h
  exact ⟨hfree, hs⟩

/- Contracts are worth at most `w` whole base units exactly if they are before the rounding. -/
theorem worth_le {q p w : Nat} : worth q p ≤ w ↔ q * p ≤ w * 10 ^ 6 := by
  unfold worth
  generalize q * p = n
  omega

/- Fewer contracts or a lower price are never worth more. -/
theorem worth_mono {q q' p p' : Nat} (hq : q ≤ q') (hp : p ≤ p') : worth q p ≤ worth q' p' :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hq hp) _)

/- Fewer contracts, a lower price or a lower rate never need more margin. -/
theorem margin_mono {q q' p p' r r' : Nat} (hq : q ≤ q') (hp : p ≤ p') (hr : r ≤ r') : margin q p r ≤ margin q' p' r' := by
  have h := Nat.mul_le_mul (worth_mono hq hp) (Nat.add_le_add_right hr 20)
  unfold margin
  split
  · exact Nat.zero_le _
  · rw [ite_eq_right (by omega)]
    omega

/- No tier has a maintenance margin above its initial margin, so the vault never needs more than the initial margin. -/
theorem rateFor_le {longs shorts im mm : Nat} (h : mm ≤ im) : rateFor longs shorts im mm ≤ im := by
  unfold rateFor
  split <;> omega

/- I8 never asks for more than the initial margin of the larger side of the users. -/
theorem must_le {longs shorts p im mm : Nat} (h : mm ≤ im) :
    must longs shorts p im mm ≤ margin (max longs shorts) p im :=
  margin_mono (Nat.le_refl _) (Nat.le_refl _) (rateFor_le h)

/- While both sides of the users have contracts, I8 asks for exactly that. -/
theorem must_both {longs shorts p im mm : Nat} (hl : 0 < longs) (hs : 0 < shorts) :
    must longs shorts p im mm = margin (max longs shorts) p im := by
  unfold must rateFor
  rw [ite_eq_right (by omega)]

/- Whatever closes, on either side and for whatever reason, the vault needs no more money in Core than before. The same is true
when the price falls. -/
theorem must_mono {longs longs' shorts shorts' p p' im mm : Nat} (h : mm ≤ im) (hl : longs' ≤ longs) (hs : shorts' ≤ shorts)
    (hp : p' ≤ p) : must longs' shorts' p' im mm ≤ must longs shorts p im mm := by
  refine margin_mono (by omega) hp ?_
  unfold rateFor
  split <;> split <;> omega

end Pad.Proofs
