import Proofs.CurveFormulas

/-!
# The prices: on the curve, at the vault's exit, and the next one for Core (SPEC 6.1 and 6.9, step 2)

This file says what every success of these functions means:

1. The price of the curve is the one of SPEC, and Core can always take it.
2. The exit price is the average price of the coins with which the vault can end all its contracts on the curve. So contracts of its
   position that end at a mark which is not on the wrong side of it cost the vault nothing but rounding. Core rounds every loss that it
   books up to a whole lamport, and every gain down. These lamports are not counted here.
3. The next price goes from the mark towards the exit price, never past it. While somebody holds a position it goes no further than a
   quarter of a step for each slot since the last price, and no further than a whole step in one call. This is never more than Core
   allows. It arrives as soon as the exit price is inside that reach.
4. So a price needs time for every way, however often somebody calls. `tierOk_long` and `tierOk_short` in `Proofs.Terms` say what this
   means for a position that has only its maintenance margin left.

Whether the vault can carry the next price is in `Proofs.Vault`. `floor(a b / d)` is written `a * b / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. The price of the curve -/

/- `price(x, y)`: what a contract, which is 10 ^ 10 coin base units, is worth on the curve in lamports, rounded down, but at least 1 and
at most 10 ^ 12. Without any coins it is the highest price. -/
def priceAt (x y : Nat) : Nat := if y = 0 then 10 ^ 12 else min (10 ^ 12) (max 1 (x * 10 ^ 10 / y))

/- The program's `price` is the formula, also where it answers early because the quotient could be too large for a word. -/
theorem price_ok {x y p : UInt64} (h : price x y s = .ok p s') : p.toNat = priceAt x.toNat y.toNat ∧ s' = s := by
  unfold priceAt
  unfold price at h
  have part : (x / 100).toNat = x.toNat / 100 := UInt64.toNat_div x 100
  split at h
  · rename_i hc
    rw [le_toNat, part] at hc
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨?_, rfl⟩
    rw [show topPrice.toNat = 10 ^ 12 from rfl]
    split
    · rfl
    · rename_i hy
      have hbig : 10 ^ 12 ≤ x.toNat * 10 ^ 10 / y.toNat := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hy)).mpr (by omega)
      omega
  · rename_i hc
    rw [le_toNat, part] at hc
    obtain ⟨q, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hy, hq, rfl⟩ := fl_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok k1
    have hsmall : x.toNat * 10 ^ 10 / y.toNat < 10 ^ 12 := (Nat.div_lt_iff_lt_mul hy).mpr (by omega)
    rw [ite_eq_right (by omega), larger_toNat, hq, show (10000000000 : UInt64).toNat = 10 ^ 10 from rfl,
      show (1 : UInt64).toNat = 1 from rfl]
    exact ⟨by omega, rfl⟩

/- It is always a price that Core takes: at least 1 and at most 10 ^ 12. -/
theorem priceAt_range (x y : Nat) : 1 ≤ priceAt x y ∧ priceAt x y ≤ 10 ^ 12 := by
  unfold priceAt
  split <;> omega

/- The same for the program's `price`. -/
theorem price_range {x y p : UInt64} (h : price x y s = .ok p s') : 1 ≤ p.toNat ∧ p.toNat ≤ 10 ^ 12 ∧ s' = s := by
  obtain ⟨hp, hs⟩ := price_ok h
  have hr := priceAt_range x.toNat y.toNat
  exact ⟨by omega, by omega, hs⟩

/- For the same money more coins never have a higher price. -/
theorem priceAt_mono {y y' : Nat} (x : Nat) (h : y ≤ y') : priceAt x y' ≤ priceAt x y := by
  by_cases hy : y = 0
  · rw [show priceAt x y = 10 ^ 12 from ite_eq_left hy]
    exact (priceAt_range x y').2
  · have hle : x * 10 ^ 10 / y' ≤ x * 10 ^ 10 / y := Nat.div_le_div_left h (Nat.pos_of_ne_zero hy)
    unfold priceAt
    rw [ite_eq_right hy, ite_eq_right (by omega)]
    omega

/-! ## 2. The exit price of the vault -/

/- `exit(x, y)`: the money of the curve is divided by the coins that it has after the vault has sold those that it holds for the net longs
of the users, or has bought back those that it sold for their net shorts. If it could not buy that many, this is the highest price. -/
def exitAt (x y netLong netShort : Nat) : Nat := priceAt x (y + netLong * 10 ^ 4 - netShort * 10 ^ 4)

/- The program's `exitPrice` is the formula. -/
theorem exitPrice_ok {x y netLong netShort p : UInt64} (h : exitPrice x y netLong netShort s = .ok p s') :
    p.toNat = exitAt x.toNat y.toNat netLong.toNat netShort.toNat ∧ s' = s := by
  unfold exitPrice at h
  obtain ⟨sells, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsells, _, rfl⟩ := checkedMul64_ok h1
  obtain ⟨buys, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hbuys, _, rfl⟩ := checkedMul64_ok h2
  obtain ⟨all, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hall, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨hp, hs⟩ := price_ok k3
  refine ⟨?_, hs⟩
  rw [hp, minus_toNat, hall, hsells, hbuys]
  rfl

/- The exit price is always one that Core takes too. -/
theorem exitPrice_range {x y netLong netShort p : UInt64} (h : exitPrice x y netLong netShort s = .ok p s') :
    1 ≤ p.toNat ∧ p.toNat ≤ 10 ^ 12 ∧ s' = s := by
  obtain ⟨hp, hs⟩ := exitPrice_ok h
  have hr := priceAt_range x.toNat (y.toNat + netLong.toNat * 10 ^ 4 - netShort.toNat * 10 ^ 4)
  unfold exitAt at hp
  exact ⟨by omega, by omega, hs⟩

/- It is the price of the curve while the vault holds nothing, not above that while the users are net long, and not below it while they are
net short. -/
theorem exitAt_side (x y n : Nat) :
    exitAt x y 0 0 = priceAt x y ∧ exitAt x y n 0 ≤ priceAt x y ∧ priceAt x y ≤ exitAt x y 0 n :=
  ⟨congrArg (priceAt x) (by omega), priceAt_mono x (by omega), priceAt_mono x (by omega)⟩

/- The coins of `q` contracts and the unit of a price, 10 ^ 10, with the unit of `worth`. -/
private theorem by_contracts (x q : Nat) : x * (q * 10 ^ 4) * 10 ^ 6 = q * (x * 10 ^ 10) := by
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm]

/- `q` contracts at a price that is not above the average of the coins `d` behind them are worth less than one lamport more than
`10 ^ 4 * q` coins bring. -/
private theorem brings {x q d p : Nat} (hd : 0 < d) (hp : p * d ≤ x * 10 ^ 10) :
    q * p < (x * (q * 10 ^ 4) / d + 1) * 10 ^ 6 := by
  have h1 := (floor_bounds (x * (q * 10 ^ 4)) d hd).2
  generalize x * (q * 10 ^ 4) / d = out at h1 ⊢
  refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
  calc q * p * d = q * (p * d) := Nat.mul_assoc _ _ _
    _ ≤ q * (x * 10 ^ 10) := Nat.mul_le_mul_left _ hp
    _ = x * (q * 10 ^ 4) * 10 ^ 6 := (by_contracts x q).symm
    _ < (out + 1) * d * 10 ^ 6 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
    _ = (out + 1) * 10 ^ 6 * d := Nat.mul_right_comm _ _ _

/- The users are net long by `n` contracts, and `q` of them end at the price `mark`. Core takes what they are worth there, here rounded
down, from the vault, and the vault sells the coins that it holds for them. These bring at least as much, as far as `mark` is not above the
exit price. If it is, the vault loses no more than that difference on the `q` contracts. `hone` says that a contract costs at least one
lamport: below that the price is rounded up to 1. -/
theorem exit_longs {x y stock m : UInt64} {c : Curve} {q n : Nat} (h : sellCoins x y stock m s = .ok c s')
    (hm : m.toNat = q * 10 ^ 4) (hq : q ≤ n) (hstock : q * 10 ^ 4 ≤ stock.toNat)
    (hone : y.toNat + n * 10 ^ 4 ≤ x.toNat * 10 ^ 10) (mark : Nat) :
    q * mark / 10 ^ 6 ≤ x.toNat - c.x.toNat + worth q (mark - exitAt x.toNat y.toNat n 0) := by
  obtain ⟨hd, hx, _⟩ := sellCoins_ok h
  rw [hm, Nat.min_eq_left hstock] at hd hx
  have hout : x.toNat - c.x.toNat = x.toNat * (q * 10 ^ 4) / (y.toNat + q * 10 ^ 4) := by
    rw [hx]
    exact Nat.sub_sub_self (product_after_in _ _ _ _ rfl hd).2
  /- the exit price is not above the average of these coins -/
  have hexit : exitAt x.toNat y.toNat n 0 * (y.toNat + q * 10 ^ 4) ≤ x.toNat * 10 ^ 10 := by
    have hcoins : y.toNat + q * 10 ^ 4 ≤ y.toNat + n * 10 ^ 4 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
    have hall : 0 < y.toNat + n * 10 ^ 4 := Nat.lt_of_lt_of_le hd hcoins
    have hfull : 1 ≤ x.toNat * 10 ^ 10 / (y.toNat + n * 10 ^ 4) := (Nat.le_div_iff_mul_le hall).mpr (by omega)
    have hle : exitAt x.toNat y.toNat n 0 ≤ x.toNat * 10 ^ 10 / (y.toNat + n * 10 ^ 4) := by
      unfold exitAt priceAt
      rw [Nat.zero_mul, Nat.sub_zero, ite_eq_right (by omega), Nat.max_eq_right hfull]
      exact Nat.min_le_right _ _
    exact Nat.le_trans (Nat.mul_le_mul hle hcoins) (Nat.div_mul_le_self _ _)
  rw [hout]
  have h1 := brings (q := q) hd hexit
  generalize x.toNat * (q * 10 ^ 4) / (y.toNat + q * 10 ^ 4) = out at h1 ⊢
  generalize exitAt x.toNat y.toNat n 0 = p at h1 ⊢
  have h2 : q * (mark - p) ≤ worth q (mark - p) * 10 ^ 6 := worth_le.mp (Nat.le_refl _)
  have h3 : q * mark ≤ q * p + q * (mark - p) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize worth q (mark - p) = rest at h2 ⊢
  omega

/- So while the mark is not above the exit price the end of net longs costs the vault nothing but Core's rounding, whichever part of them
ends. -/
theorem exit_longs_free {x y stock m : UInt64} {c : Curve} {q n mark : Nat} (h : sellCoins x y stock m s = .ok c s')
    (hm : m.toNat = q * 10 ^ 4) (hq : q ≤ n) (hstock : q * 10 ^ 4 ≤ stock.toNat)
    (hone : y.toNat + n * 10 ^ 4 ≤ x.toNat * 10 ^ 10) (hmark : mark ≤ exitAt x.toNat y.toNat n 0) :
    q * mark / 10 ^ 6 ≤ x.toNat - c.x.toNat := by
  have h1 := exit_longs h hm hq hstock hone mark
  have h0 : worth q (mark - exitAt x.toNat y.toNat n 0) = 0 := by
    unfold worth
    rw [Nat.sub_eq_zero_of_le hmark, Nat.mul_zero]
  omega

/- The users are net short by `n` contracts, and `q` of them end at a mark that is not below the exit price. Core pays the vault what they
are worth at `mark`. For that the vault can buy back the coins that it sold for them: they cost no more than the `q` contracts at a price
that is one unit higher, because the exit price is rounded down. At the highest price, 10 ^ 12, this is not so. If the mark is below the
exit price, the coins cost no more than this and the difference on the `q` contracts (`exit_shorts`). -/
theorem exit_shorts_free {x y stock m : UInt64} {c : Curve} {q n mark : Nat} (h : buyCoins x y stock m s = .ok c s')
    (hm : m.toNat = q * 10 ^ 4) (hq : q ≤ n) (hcap : exitAt x.toNat y.toNat 0 n < 10 ^ 12)
    (hmark : exitAt x.toNat y.toNat 0 n ≤ mark) : c.x.toNat - x.toNat ≤ worth q (mark + 1) := by
  obtain ⟨hlt, hx, _⟩ := buyCoins_ok h
  rw [hm] at hlt hx
  rw [hx, Nat.add_sub_cancel_left]
  /- the average of these coins is below the exit price and one unit -/
  have haverage : x.toNat * 10 ^ 10 ≤ (mark + 1) * (y.toNat - q * 10 ^ 4) := by
    unfold exitAt priceAt at hcap hmark
    rw [Nat.zero_mul, Nat.add_zero] at hcap hmark
    split at hcap
    · omega
    · rename_i hy
      rw [ite_eq_right hy] at hmark
      have hup := (floor_bounds (x.toNat * 10 ^ 10) (y.toNat - n * 10 ^ 4) (by omega)).2
      generalize x.toNat * 10 ^ 10 / (y.toNat - n * 10 ^ 4) = p at hcap hmark hup
      exact Nat.le_trans (Nat.le_of_lt hup) (Nat.mul_le_mul (by omega) (by omega))
  have hd : 0 < y.toNat - q * 10 ^ 4 := by omega
  rw [ceil_le hd]
  have h1 : q * (mark + 1) ≤ worth q (mark + 1) * 10 ^ 6 := worth_le.mp (Nat.le_refl _)
  refine Nat.le_of_mul_le_mul_right (c := 10 ^ 6) ?_ (by decide)
  calc x.toNat * (q * 10 ^ 4) * 10 ^ 6 = q * (x.toNat * 10 ^ 10) := by_contracts _ _
    _ ≤ q * ((mark + 1) * (y.toNat - q * 10 ^ 4)) := Nat.mul_le_mul_left _ haverage
    _ = q * (mark + 1) * (y.toNat - q * 10 ^ 4) := (Nat.mul_assoc _ _ _).symm
    _ ≤ worth q (mark + 1) * 10 ^ 6 * (y.toNat - q * 10 ^ 4) := Nat.mul_le_mul_right _ h1
    _ = worth q (mark + 1) * (y.toNat - q * 10 ^ 4) * 10 ^ 6 := Nat.mul_right_comm _ _ _

theorem exit_shorts {x y stock m : UInt64} {c : Curve} {q n : Nat} (h : buyCoins x y stock m s = .ok c s')
    (hm : m.toNat = q * 10 ^ 4) (hq : q ≤ n) (hcap : exitAt x.toNat y.toNat 0 n < 10 ^ 12) (mark : Nat) :
    c.x.toNat - x.toNat ≤ worth q (mark + 1) + worth q (exitAt x.toNat y.toNat 0 n - mark) := by
  refine Nat.le_trans (exit_shorts_free h hm hq hcap (mark := max mark (exitAt x.toNat y.toNat 0 n)) (Nat.le_max_right _ _)) ?_
  generalize exitAt x.toNat y.toNat 0 n = p
  have h1 : q * (mark + 1) ≤ worth q (mark + 1) * 10 ^ 6 := worth_le.mp (Nat.le_refl _)
  have h2 : q * (p - mark) ≤ worth q (p - mark) * 10 ^ 6 := worth_le.mp (Nat.le_refl _)
  rw [worth_le, show max mark p + 1 = mark + 1 + (p - mark) by omega, Nat.mul_add q, Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-! ## 3. The next price -/

/- How far the price may go, in quarters of a basis point of the mark: `step` for each slot since the last price, but for no more than
four of them. -/
def pace (step passed : UInt64) : Nat := (step * lesser passed 4).toNat

/- It is never more than this product. -/
theorem pace_le (step passed : UInt64) : pace step passed ≤ step.toNat * min passed.toNat 4 := by
  unfold pace
  rw [UInt64.toNat_mul, lesser_toNat]
  exact Nat.mod_le _ _

/- It is this product for every step that `tierOk` takes: those are at most 1,000. -/
theorem pace_ok {step : UInt64} (passed : UInt64) (h : step.toNat * 4 < 2 ^ 64) :
    pace step passed = step.toNat * min passed.toNat 4 := by
  have hle := Nat.mul_le_mul_left step.toNat (Nat.min_le_right passed.toNat 4)
  unfold pace
  rw [UInt64.toNat_mul, lesser_toNat, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]

/- From the first slot on it is at least a quarter of a step, and it is never more than a whole one. -/
theorem pace_range {step passed : UInt64} (hstep : step.toNat * 4 < 2 ^ 64) (hpassed : 1 ≤ passed.toNat) :
    step.toNat ≤ pace step passed ∧ pace step passed ≤ 4 * step.toNat := by
  have h1 := Nat.mul_le_mul_left step.toNat (show 1 ≤ min passed.toNat 4 by omega)
  have h4 := Nat.mul_le_mul_left step.toNat (Nat.min_le_right passed.toNat 4)
  rw [pace_ok passed hstep]
  omega

/- The next price is the exit price. While somebody holds a position it is cut to this reach: `pace` quarters of a basis point of the
mark, rounded down, below or above it. -/
theorem nextPrice_ok {exit mark step passed held next : UInt64} (h : nextPrice exit mark step passed held s = .ok next s') :
    next.toNat = (if held = 0 then exit.toNat else
        min (max exit.toNat (mark.toNat - mark.toNat * pace step passed / 40000))
          (mark.toNat + mark.toNat * pace step passed / 40000)) ∧ s' = s := by
  unfold nextPrice at h
  obtain ⟨reach, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hreach, rfl⟩ := fl_ok h1
  obtain ⟨high, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hhigh, _, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  change reach.toNat = mark.toNat * pace step passed / 40000 at hreach
  refine ⟨?_, rfl⟩
  by_cases hheld : held = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hheld), ite_eq_left hheld]
  · rw [ite_eq_right (mt beq_iff_eq.mp hheld), ite_eq_right hheld, lesser_toNat, larger_toNat, minus_toNat, hhigh, hreach]

/- While somebody holds a position, the price moves from the mark by at most this reach. -/
theorem nextPrice_reach {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') (hheld : held ≠ 0) :
    mark.toNat ≤ next.toNat + mark.toNat * pace step passed / 40000 ∧
    next.toNat ≤ mark.toNat + mark.toNat * pace step passed / 40000 := by
  obtain ⟨hnext, _⟩ := nextPrice_ok h
  rw [ite_eq_right hheld] at hnext
  omega

/- The same without the rounding: a quarter of `step` bps of the mark for each slot since the last price, but for no more than four. -/
theorem nextPrice_slots {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') (hheld : held ≠ 0) :
    mark.toNat * 40000 ≤ next.toNat * 40000 + mark.toNat * (step.toNat * min passed.toNat 4) ∧
    next.toNat * 40000 ≤ mark.toNat * 40000 + mark.toNat * (step.toNat * min passed.toNat 4) := by
  obtain ⟨hdown, hup⟩ := nextPrice_reach h hheld
  have h1 := Nat.div_mul_le_self (mark.toNat * pace step passed) 40000
  have h2 := Nat.mul_le_mul_left mark.toNat (pace_le step passed)
  omega

/- So no call takes the price further from the mark than `step` bps of it, however long nobody has called. One slot after the last price
this is no more than a quarter of that. No position loses more at once. -/
theorem nextPrice_step {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') (hheld : held ≠ 0) :
    (mark.toNat ≤ next.toNat + mark.toNat * step.toNat / 10 ^ 4 ∧ next.toNat ≤ mark.toNat + mark.toNat * step.toNat / 10 ^ 4) ∧
    (passed.toNat ≤ 1 → mark.toNat ≤ next.toNat + mark.toNat * step.toNat / 10 ^ 4 / 4 ∧
      next.toNat ≤ mark.toNat + mark.toNat * step.toNat / 10 ^ 4 / 4) := by
  obtain ⟨hdown, hup⟩ := nextPrice_slots h hheld
  refine ⟨?_, fun hone => ?_⟩
  · have hle : mark.toNat * (step.toNat * min passed.toNat 4) ≤ mark.toNat * step.toNat * 4 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.min_le_right _ _))
    generalize mark.toNat * (step.toNat * min passed.toNat 4) = move at hdown hup hle
    generalize mark.toNat * step.toNat = all at hle ⊢
    omega
  · have hle := Nat.mul_le_mul_left mark.toNat (Nat.mul_le_mul_left step.toNat (show min passed.toNat 4 ≤ 1 by omega))
    rw [Nat.mul_one] at hle
    generalize mark.toNat * (step.toNat * min passed.toNat 4) = move at hdown hup hle
    generalize mark.toNat * step.toNat = all at hle ⊢
    omega

/- What Core allows, in bps: a whole step, and half of it, rounded down, in the slot right after the last price. A step of 1 is not
halved. -/
def coreStep (step passed : Nat) : Nat := if passed = 1 ∧ 1 < step then step / 2 else step

/- Core never refuses the next price for its distance from the mark. -/
theorem nextPrice_core {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') (hheld : held ≠ 0) :
    mark.toNat ≤ next.toNat + mark.toNat * coreStep step.toNat passed.toNat / 10 ^ 4 ∧
    next.toNat ≤ mark.toNat + mark.toNat * coreStep step.toNat passed.toNat / 10 ^ 4 := by
  obtain ⟨hdown, hup⟩ := nextPrice_slots h hheld
  have hle : mark.toNat * (step.toNat * min passed.toNat 4) ≤ mark.toNat * coreStep step.toNat passed.toNat * 4 := by
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    unfold coreStep
    split <;> rename_i hc
    · rw [show min passed.toNat 4 = 1 by omega]
      omega
    · exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  generalize mark.toNat * (step.toNat * min passed.toNat 4) = move at hdown hup hle
  generalize mark.toNat * coreStep step.toNat passed.toNat = all at hle ⊢
  omega

/- The next price lies between the mark and the exit price. So it never overshoots: nobody is liquidated by a move that leads away from
the exit price. -/
theorem nextPrice_between {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') :
    min mark.toNat exit.toNat ≤ next.toNat ∧ next.toNat ≤ max mark.toNat exit.toNat := by
  obtain ⟨hnext, _⟩ := nextPrice_ok h
  split at hnext <;> omega

/- If the mark and the exit price are prices that Core takes, the next one is too: at least 1 and at most 10 ^ 12. `exitPrice_range` says
so of every exit price. -/
theorem nextPrice_range {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') (hexit : 1 ≤ exit.toNat ∧ exit.toNat ≤ 10 ^ 12)
    (hmark : 1 ≤ mark.toNat ∧ mark.toNat ≤ 10 ^ 12) : 1 ≤ next.toNat ∧ next.toNat ≤ 10 ^ 12 := by
  have hb := nextPrice_between h
  omega

/- The mark never stands still away from the exit price while its reach is at least 1. From the first price of a config on, which is at
least 10 ^ 4, a step of 4 is enough for that one slot after the last price, and a step of 1 four slots after it. -/
theorem nextPrice_moves {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s') (hreach : 40000 ≤ mark.toNat * pace step passed)
    (hne : exit.toNat ≠ mark.toNat) : next.toNat ≠ mark.toNat := by
  obtain ⟨hnext, _⟩ := nextPrice_ok h
  split at hnext <;> omega

/- The mark arrives: as soon as the exit price is inside the reach, the next price is the exit price itself. -/
theorem nextPrice_arrives {exit mark step passed held next : UInt64}
    (h : nextPrice exit mark step passed held s = .ok next s')
    (hdown : mark.toNat ≤ exit.toNat + mark.toNat * pace step passed / 40000)
    (hup : exit.toNat ≤ mark.toNat + mark.toNat * pace step passed / 40000) : next.toNat = exit.toNat := by
  obtain ⟨hnext, _⟩ := nextPrice_ok h
  split at hnext <;> omega

/-! ## 4. How long a price needs -/

/- Call after call takes the price from `p` to `q` while somebody holds a position. `n` are the slots from the one in which Core got `p` to
the one of the last call. The exit price and the contracts may be others in every call. -/
inductive Walk (step p : UInt64) : UInt64 → Nat → Prop
  | start : Walk step p p 0
  | call {mark exit passed held next : UInt64} {n : Nat} {s s' : SvmState} (before : Walk step p mark n) (hheld : held ≠ 0)
      (h : nextPrice exit mark step passed held s = .ok next s') : Walk step p next (n + passed.toNat)

/- For each slot the price falls by no more than a quarter of `step` bps of the price at the start, whatever it does on its way. -/
theorem walk_falls {step p q : UInt64} {n : Nat} (walk : Walk step p q n) :
    p.toNat * 40000 ≤ q.toNat * 40000 + p.toNat * (step.toNat * n) := by
  induction walk with
  | start => exact Nat.le_add_right _ _
  | @call mark exit passed held next n s s' before hheld h ih =>
    have hone := (nextPrice_slots h hheld).1
    have hslots := Nat.mul_le_mul_left mark.toNat (Nat.mul_le_mul_left step.toNat (Nat.min_le_left passed.toNat 4))
    generalize 40000 = d at ih hone ⊢
    rw [Nat.mul_add step.toNat, Nat.mul_add p.toNat]
    generalize step.toNat * passed.toNat = k at hslots ⊢
    have hmove := Nat.le_trans hone (Nat.add_le_add_left hslots _)
    clear hone hslots h
    by_cases hc : mark.toNat ≤ p.toNat
    · have := Nat.mul_le_mul_right k hc
      omega
    · /- above the start: even the share of the higher price leaves enough -/
      have hle : p.toNat * d ≤ next.toNat * d + p.toNat * k := by
        by_cases hk : d ≤ k
        · exact Nat.le_trans (Nat.mul_le_mul_left _ hk) (Nat.le_add_left _ _)
        · have h1 := Nat.mul_le_mul_right (d - k) (show p.toNat ≤ mark.toNat by omega)
          rw [Nat.mul_sub, Nat.mul_sub] at h1
          omega
      omega

/- A share of `m` slots at once is never more than `m` shares one after the other. -/
private theorem at_once (d r m : Nat) : (d + r * m) * d ^ m ≤ d * (d + r) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.mul_le_mul_right d ih
    have h2 : d ^ m ≤ (d + r) ^ m := Nat.pow_le_pow_left (Nat.le_add_right d r) m
    have h3 := Nat.mul_le_mul_left (r * d) h2
    calc (d + r * (m + 1)) * d ^ (m + 1) = (d + r * m) * d ^ m * d + r * d * d ^ m := by
          rw [Nat.pow_succ, Nat.mul_succ, ← Nat.add_assoc, Nat.add_mul, ← Nat.mul_assoc (d + r * m), Nat.mul_right_comm r,
            Nat.mul_assoc r]
      _ ≤ d * (d + r) ^ m * d + r * d * (d + r) ^ m := Nat.add_le_add h1 h3
      _ = d * (d + r) ^ (m + 1) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_add, Nat.mul_comm r d, Nat.mul_right_comm d r]

/- For each slot the price rises by no more than a quarter of `step` bps of the price at that time. -/
theorem walk_rises {step p q : UInt64} {n : Nat} (walk : Walk step p q n) :
    q.toNat * 40000 ^ n ≤ p.toNat * (40000 + step.toNat) ^ n := by
  induction walk with
  | start => exact Nat.le_refl _
  | @call mark exit passed held next n s s' before hheld h ih =>
    have hone := (nextPrice_slots h hheld).2
    have hslots := Nat.mul_le_mul_left mark.toNat (Nat.mul_le_mul_left step.toNat (Nat.min_le_left passed.toNat 4))
    have hmany := at_once 40000 step.toNat passed.toNat
    have hd : 0 < 40000 := by decide
    generalize 40000 = d at ih hone hmany hd ⊢
    have hnext : next.toNat * d ≤ mark.toNat * (d + step.toNat * passed.toNat) := by
      rw [Nat.mul_add]
      exact Nat.le_trans hone (Nat.add_le_add_left hslots _)
    refine Nat.le_of_mul_le_mul_right (c := d) ?_ hd
    calc next.toNat * d ^ (n + passed.toNat) * d = next.toNat * d * (d ^ n * d ^ passed.toNat) := by
          rw [Nat.pow_add, Nat.mul_right_comm]
      _ ≤ mark.toNat * (d + step.toNat * passed.toNat) * (d ^ n * d ^ passed.toNat) := Nat.mul_le_mul_right _ hnext
      _ = mark.toNat * d ^ n * ((d + step.toNat * passed.toNat) * d ^ passed.toNat) := Nat.mul_mul_mul_comm _ _ _ _
      _ ≤ p.toNat * (d + step.toNat) ^ n * (d * (d + step.toNat) ^ passed.toNat) := Nat.mul_le_mul ih hmany
      _ = p.toNat * (d + step.toNat) ^ (n + passed.toNat) * d := by
          rw [Nat.pow_add, Nat.mul_comm d, ← Nat.mul_assoc, ← Nat.mul_assoc]

end Pad.Proofs
