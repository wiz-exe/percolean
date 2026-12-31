import Proofs.CurveFormulas
import Proofs.Price

/-!
# What a seller gets, and what he pays for the longs (SPEC 4 and 6.8)

The vault holds the coins of every open long. If the longs ended now, Core would pay them at the mark, and the coins would
bring the price of the curve. The difference is the exposure, `value(net_long, mark -. price)`. A sale that raises it pays for
that on top of the fee, except for a free part of 10 bps of the curve's money. This file says:

1. The extra is the formula of SPEC on unbounded numbers. It is 0 while the users are not net long, and while the mark is not
   above the price after the sale.
2. A sale leaves the vault at most the free part of the exposure that it adds. There is one free part, however a sale is
   divided.
3. The seller gets what the curve pays less the fee and the extra: more than nothing, and less than the curve pays.

`floor(a b / d)` is written `a * b / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. The formula -/

/- What `n` contracts of longs cost the vault if they ended while the curve has the price `p`. Nothing if the mark is not
above it. -/
theorem exposure_ok {n mark p cost : UInt64} (h : exposure n mark p s = .ok cost s') :
    cost.toNat = worth n.toNat (mark.toNat - p.toNat) ∧ s' = s := by
  obtain ⟨hcost, hs⟩ := value_ok h
  exact ⟨by rw [hcost, minus_toNat], hs⟩

/- What a sale pays on top of the fee: what the longs cost the vault after it, less the larger of what they cost before and
the free part of 10 bps of the curve's money. The curve has coins before and after every trade (I4). -/
theorem extraOf_ok {x y x' y' n mark extra : UInt64} (h : extraOf x y x' y' n mark s = .ok extra s')
    (hy : 0 < y.toNat) (hy' : 0 < y'.toNat) :
    let before := worth n.toNat (mark.toNat - priceAt x.toNat y.toNat)
    let after := worth n.toNat (mark.toNat - priceAt x'.toNat y'.toNat)
    extra.toNat = after - max before (x.toNat * 10 / 10 ^ 4) ∧ s' = s := by
  intro before after
  unfold extraOf at h
  split at h
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have h0 : after = 0 := by
      show worth n.toNat _ = 0
      rw [beq_iff_eq.mp hn, show (0 : UInt64).toNat = 0 from rfl]
      unfold worth
      rw [Nat.zero_mul]
    rw [h0, Nat.zero_sub]
    exact ⟨rfl, rfl⟩
  · obtain ⟨p, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hp, rfl⟩ := price_ok h1 hy
    obtain ⟨cost, s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hcost, rfl⟩ := exposure_ok h2
    obtain ⟨p', s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hp', rfl⟩ := price_ok h3 hy'
    obtain ⟨cost', s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hcost', rfl⟩ := exposure_ok h4
    obtain ⟨free, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨hfree, rfl⟩ := freeOf_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok k5
    rw [minus_toNat, larger_toNat, hcost, hcost', hfree, hp, hp']
    exact ⟨rfl, rfl⟩

/- While the users are not net long a sale pays only the fee, and also while the price after it is not below the mark. -/
theorem extraOf_zero {x y x' y' n mark extra : UInt64} (h : extraOf x y x' y' n mark s = .ok extra s')
    (hy : 0 < y.toNat) (hy' : 0 < y'.toNat) (hnone : n.toNat = 0 ∨ mark.toNat ≤ priceAt x'.toNat y'.toNat) :
    extra.toNat = 0 := by
  obtain ⟨he, _⟩ := extraOf_ok h hy hy'
  have h0 : worth n.toNat (mark.toNat - priceAt x'.toNat y'.toNat) = 0 := by
    unfold worth
    rcases hnone with hn | hn
    · rw [hn, Nat.zero_mul]
    · rw [Nat.sub_eq_zero_of_le hn, Nat.mul_zero]
  rw [he, h0, Nat.zero_sub]

/-! ## 2. What a sale leaves to the vault -/

/- After a sale the longs cost the vault, without what the seller paid extra, no more than the larger of what they cost
before and the free part. So of the exposure that a sale adds the vault bears at most 10 bps of the curve's money. -/
theorem extraOf_covers {x y x' y' n mark extra : UInt64} (h : extraOf x y x' y' n mark s = .ok extra s')
    (hy : 0 < y.toNat) (hy' : 0 < y'.toNat) :
    let before := worth n.toNat (mark.toNat - priceAt x.toNat y.toNat)
    let after := worth n.toNat (mark.toNat - priceAt x'.toNat y'.toNat)
    after - extra.toNat ≤ max before (x.toNat * 10 / 10 ^ 4) ∧ after - before ≤ x.toNat * 10 / 10 ^ 4 + extra.toNat := by
  intro before after
  have he : extra.toNat = after - max before _ := (extraOf_ok h hy hy').1
  omega

/- The sum in `extraOf_split`: `b`, `a1`, `a2` are the costs of the longs, `f` and `f1` the free parts. -/
private theorem split_sum {b a1 a2 f f1 e e1 e2 : Nat} (h : e = a2 - max b f) (h1 : e1 = a1 - max b f)
    (h2 : e2 = a2 - max a1 f1) (hf : f1 ≤ f) : e ≤ e1 + e2 := by omega

/- Who divides a sale does not pay less: if two sales, one after the other, bring the curve to where one sale would bring it,
their extras are together not below the extra of that one. This holds as long as Core gets no new price between them. -/
theorem extraOf_split {x y x1 y1 x2 y2 n mark extra first second : UInt64} {s1 s1' s2 s2' : SvmState}
    (h : extraOf x y x2 y2 n mark s = .ok extra s') (h1 : extraOf x y x1 y1 n mark s1 = .ok first s1')
    (h2 : extraOf x1 y1 x2 y2 n mark s2 = .ok second s2') (hy : 0 < y.toNat) (hy1 : 0 < y1.toNat) (hy2 : 0 < y2.toNat)
    (hx : x1.toNat ≤ x.toNat) : extra.toNat ≤ first.toNat + second.toNat :=
  split_sum (extraOf_ok h hy hy2).1 (extraOf_ok h1 hy hy1).1 (extraOf_ok h2 hy1 hy2).1
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ hx))

/-! ## 3. What the seller gets -/

/- What the curve pays is divided without a rest: the seller gets it less the fee and the extra. He gets something, but less
than the curve pays, and the curve never pays more than it has. The smallest fee of a config is above 0. -/
theorem sale_paid {x y amount gross feeBps vaultBps creatorBps minFee extra costs : UInt64} {f : Fee} {s1 s1' s2 s2' : SvmState}
    (hgross : spotSell x y amount s = .ok gross s') (hfee : feeOf gross feeBps vaultBps creatorBps minFee s1 = .ok f s1')
    (hcosts : checkedAdd64 f.fee extra s2 = .ok costs s2') (hlt : costs < gross) (hmin : 0 < minFee.toNat) :
    let paid := gross - costs
    paid.toNat + f.fee.toNat + extra.toNat = gross.toNat ∧ 0 < paid.toNat ∧ paid.toNat < gross.toNat ∧
    gross.toNat ≤ x.toNat := by
  intro paid
  rw [lt_toNat] at hlt
  obtain ⟨hd, hg, _⟩ := spotSell_ok hgross
  obtain ⟨hf, _⟩ := feeOf_ok hfee
  obtain ⟨hc, _⟩ := checkedAdd64_ok hcosts
  have hp : paid.toNat = gross.toNat - costs.toNat := sub_toNat (Nat.le_of_lt hlt)
  have hx := (product_after_in _ _ _ _ hg hd).2
  generalize gross.toNat * feeBps.toNat / 10000 = part at hf
  omega

end Pad.Proofs
