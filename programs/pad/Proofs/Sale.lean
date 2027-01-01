import Proofs.CurveFormulas
import Proofs.Price

/-!
# What a trade on the curve pays for the positions of others (SPEC 4, 6.6 and 6.8)

The vault holds the coins of every open long. If the net longs of the users ended now, Core would pay them at the mark, and the vault would
sell the coins that it holds for them at the exit price. The difference is the exposure, `value(net_long, mark -. exit)`. A sale that
raises it pays for that on top of the fee, except for a free part of 3 bps of the curve's money. For net shorts the vault has sold coins
that it buys back, and their exposure is `value(net_short, exit -. mark)`. A buy that raises it pays with coins. This file says:

1. What a sale pays is the formula of SPEC on unbounded numbers. It is 0 while the users are not net long, and while the mark is not
   above the exit price after the sale.
2. The exposure is what the coins lack to pay for the net longs. A sale leaves the vault at most the free part of the exposure that it adds.
   There is one free part, however a sale is divided.
3. The seller gets what the curve pays less the fee and the extra: more than nothing, and less than the curve pays.
4. The same three for a buy: the formula, 0 while the users are not net short and while the mark is not below the exit price after the buy.
   The exposure is what the vault lacks to buy the coins of the net shorts back. At the price after the buy, the coins that stay are worth
   all that it adds but the free part. Only the last buy of the sale leaves less if these would be all of its coins (`buy_moves`). Who
   divides a buy saves no more than the free part of the money of the first one.

`floor(a b / d)` is written `a * b / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. The formula -/

/- What the `n` net longs cost the vault if they ended now: their worth at what the mark is above the exit price, and nothing if it is not
above it. -/
theorem exposure_ok {n mark x y cost : UInt64} (h : exposure n mark x y s = .ok cost s') :
    cost.toNat = worth n.toNat (mark.toNat - exitAt x.toNat y.toNat n.toNat 0) ∧ s' = s := by
  unfold exposure at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hp, rfl⟩ := exitPrice_ok h1
  obtain ⟨hcost, hs⟩ := value_ok k1
  refine ⟨?_, hs⟩
  rw [hcost, minus_toNat, hp]
  rfl

/- What a sale pays on top of the fee: what the longs cost the vault after it, less the larger of what they cost before and
the free part of 3 bps of the curve's money. -/
theorem extraOf_ok {x y x' y' n mark extra : UInt64} (h : extraOf x y x' y' n mark s = .ok extra s') :
    let before := worth n.toNat (mark.toNat - exitAt x.toNat y.toNat n.toNat 0)
    let after := worth n.toNat (mark.toNat - exitAt x'.toNat y'.toNat n.toNat 0)
    extra.toNat = after - max before (x.toNat * 3 / 10 ^ 4) ∧ s' = s := by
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
  · obtain ⟨cost, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hcost, rfl⟩ := exposure_ok h1
    obtain ⟨cost', s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hcost', rfl⟩ := exposure_ok h2
    obtain ⟨free, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hfree, rfl⟩ := freeOf_ok h3
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    rw [minus_toNat, larger_toNat, hcost, hcost', hfree]
    exact ⟨rfl, rfl⟩

/- While the users are not net long a sale pays only the fee, and also while the exit price after it is not below the mark. -/
theorem extraOf_zero {x y x' y' n mark extra : UInt64} (h : extraOf x y x' y' n mark s = .ok extra s')
    (hnone : n.toNat = 0 ∨ mark.toNat ≤ exitAt x'.toNat y'.toNat n.toNat 0) : extra.toNat = 0 := by
  obtain ⟨he, _⟩ := extraOf_ok h
  have h0 : worth n.toNat (mark.toNat - exitAt x'.toNat y'.toNat n.toNat 0) = 0 := by
    unfold worth
    rcases hnone with hn | hn
    · rw [hn, Nat.zero_mul]
    · rw [Nat.sub_eq_zero_of_le hn, Nat.mul_zero]
  rw [he, h0, Nat.zero_sub]

/-! ## 2. What a sale leaves to the vault -/

/- All net longs end at the mark, and Core takes from the vault what they are worth. The vault sells the coins that it holds for them: what
these bring and the exposure are enough for that. `hstock` is true while the vault still has these coins, and `hone` while a contract costs
at least one lamport. -/
theorem exposure_covers {n mark x y cost stock m : UInt64} {c : Curve} {s1 s1' : SvmState}
    (h : exposure n mark x y s = .ok cost s') (hsell : sellCoins x y stock m s1 = .ok c s1')
    (hm : m.toNat = n.toNat * 10 ^ 4) (hstock : n.toNat * 10 ^ 4 ≤ stock.toNat)
    (hone : y.toNat + n.toNat * 10 ^ 4 ≤ x.toNat * 10 ^ 10) :
    n.toNat * mark.toNat / 10 ^ 6 ≤ x.toNat - c.x.toNat + cost.toNat := by
  rw [(exposure_ok h).1]
  exact exit_longs hsell hm (Nat.le_refl _) hstock hone _

/- After a sale the longs cost the vault, without what the seller paid extra, no more than the larger of what they cost
before and the free part. So of the exposure that a sale adds the vault bears at most 3 bps of the curve's money. -/
theorem extraOf_covers {x y x' y' n mark extra : UInt64} (h : extraOf x y x' y' n mark s = .ok extra s') :
    let before := worth n.toNat (mark.toNat - exitAt x.toNat y.toNat n.toNat 0)
    let after := worth n.toNat (mark.toNat - exitAt x'.toNat y'.toNat n.toNat 0)
    after - extra.toNat ≤ max before (x.toNat * 3 / 10 ^ 4) ∧ after - before ≤ x.toNat * 3 / 10 ^ 4 + extra.toNat := by
  intro before after
  have he : extra.toNat = after - max before _ := (extraOf_ok h).1
  omega

/- The sum in `extraOf_split`: `b`, `a1`, `a2` are the costs of the longs, `f` and `f1` the free parts. -/
private theorem split_sum {b a1 a2 f f1 e e1 e2 : Nat} (h : e = a2 - max b f) (h1 : e1 = a1 - max b f)
    (h2 : e2 = a2 - max a1 f1) (hf : f1 ≤ f) : e ≤ e1 + e2 := by omega

/- Who divides a sale does not pay less: if two sales, one after the other, bring the curve to where one sale would bring it,
their extras are together not below the extra of that one. This holds as long as Core gets no new price between them. -/
theorem extraOf_split {x y x1 y1 x2 y2 n mark extra first second : UInt64} {s1 s1' s2 s2' : SvmState}
    (h : extraOf x y x2 y2 n mark s = .ok extra s') (h1 : extraOf x y x1 y1 n mark s1 = .ok first s1')
    (h2 : extraOf x1 y1 x2 y2 n mark s2 = .ok second s2') (hx : x1.toNat ≤ x.toNat) :
    extra.toNat ≤ first.toNat + second.toNat :=
  split_sum (extraOf_ok h).1 (extraOf_ok h1).1 (extraOf_ok h2).1 (Nat.div_le_div_right (Nat.mul_le_mul_right _ hx))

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

/-! ## 4. The coins of a buy that stay with the vault -/

/- What the `n` net shorts cost the vault if they ended now: their worth at what the exit price is above the mark, and nothing if it is not
above it. -/
theorem exposureUp_ok {n mark x y cost : UInt64} (h : exposureUp n mark x y s = .ok cost s') :
    cost.toNat = worth n.toNat (exitAt x.toNat y.toNat 0 n.toNat - mark.toNat) ∧ s' = s := by
  unfold exposureUp at h
  obtain ⟨p, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hp, rfl⟩ := exitPrice_ok h1
  obtain ⟨hcost, hs⟩ := value_ok k1
  refine ⟨?_, hs⟩
  rw [hcost, minus_toNat, hp]
  rfl

/- What the shorts cost the vault after the buy, less the larger of what they cost before and the free part of 3 bps of the curve's money.
These are the coins for that at the curve's price after the buy, rounded up. -/
theorem keptOn_ok {x y x' y' n mark back : UInt64} (h : keptOn x y x' y' n mark s = .ok back s') :
    let before := worth n.toNat (exitAt x.toNat y.toNat 0 n.toNat - mark.toNat)
    let after := worth n.toNat (exitAt x'.toNat y'.toNat 0 n.toNat - mark.toNat)
    back.toNat = ((after - max before (x.toNat * 3 / 10 ^ 4)) * y'.toNat + x'.toNat - 1) / x'.toNat ∧ s' = s := by
  intro before after
  unfold keptOn at h
  split at h
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have h0 : after = 0 := by
      show worth n.toNat _ = 0
      rw [beq_iff_eq.mp hn, show (0 : UInt64).toNat = 0 from rfl]
      unfold worth
      rw [Nat.zero_mul]
    rw [h0, Nat.zero_sub, Nat.zero_mul, Nat.zero_add]
    exact ⟨(Nat.div_eq_zero_iff.mpr (by omega)).symm, rfl⟩
  · obtain ⟨cost, s1, h1, k1⟩ := bind_ok h
    obtain ⟨hcost, rfl⟩ := exposureUp_ok h1
    obtain ⟨cost', s2, h2, k2⟩ := bind_ok k1
    obtain ⟨hcost', rfl⟩ := exposureUp_ok h2
    obtain ⟨free, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨hfree, rfl⟩ := freeOf_ok h3
    obtain ⟨_, hback, hs⟩ := cl_ok k3
    rw [minus_toNat, larger_toNat, hcost, hcost', hfree] at hback
    exact ⟨hback, hs⟩

/- While the users are not net short the buyer gets every coin, and also while the exit price after the buy is not above the mark. -/
theorem keptOn_zero {x y x' y' n mark back : UInt64} (h : keptOn x y x' y' n mark s = .ok back s')
    (hnone : n.toNat = 0 ∨ exitAt x'.toNat y'.toNat 0 n.toNat ≤ mark.toNat) : back.toNat = 0 := by
  obtain ⟨hb, _⟩ := keptOn_ok h
  have h0 : worth n.toNat (exitAt x'.toNat y'.toNat 0 n.toNat - mark.toNat) = 0 := by
    unfold worth
    rcases hnone with hn | hn
    · rw [hn, Nat.zero_mul]
    · rw [Nat.sub_eq_zero_of_le hn, Nat.mul_zero]
  rw [hb, h0, Nat.zero_sub, Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_zero_iff.mpr (by omega)

/- All net shorts end at the mark, and Core brings the vault what they are worth. The vault buys back the coins that it sold for them: that
and the exposure are enough for it, but for one unit of the price. At the highest price, 10 ^ 12, this is not so. -/
theorem exposureUp_covers {n mark x y cost stock m : UInt64} {c : Curve} {s1 s1' : SvmState}
    (h : exposureUp n mark x y s = .ok cost s') (hbuy : buyCoins x y stock m s1 = .ok c s1')
    (hm : m.toNat = n.toNat * 10 ^ 4) (hcap : exitAt x.toNat y.toNat 0 n.toNat < 10 ^ 12) :
    c.x.toNat - x.toNat ≤ worth n.toNat (mark.toNat + 1) + cost.toNat := by
  rw [(exposureUp_ok h).1]
  exact exit_shorts hbuy hm (Nat.le_refl _) hcap _

/- After a buy the shorts cost the vault no more than the larger of what they cost before and the free part, and what the coins that stay
are worth at the curve's price then, `x' / y'`. -/
theorem keptOn_covers {x y x' y' n mark back : UInt64} (h : keptOn x y x' y' n mark s = .ok back s') (hx : 0 < x'.toNat) :
    let before := worth n.toNat (exitAt x.toNat y.toNat 0 n.toNat - mark.toNat)
    let after := worth n.toNat (exitAt x'.toNat y'.toNat 0 n.toNat - mark.toNat)
    after * y'.toNat ≤ max before (x.toNat * 3 / 10 ^ 4) * y'.toNat + back.toNat * x'.toNat := by
  intro before after
  have hb : back.toNat = ((after - max before _) * y'.toNat + x'.toNat - 1) / x'.toNat := (keptOn_ok h).1
  have h1 := (ceil_bounds ((after - max before (x.toNat * 3 / 10 ^ 4)) * y'.toNat) x'.toNat hx).1
  rw [← hb, Nat.sub_mul] at h1
  omega

/- What is added in `keptOn_split`, before it becomes coins: `b`, `a1`, `a2` are the costs of the shorts, `f` and `f1` the free parts. -/
private theorem split_parts (b a1 a2 : Nat) {f f1 : Nat} (hf : f ≤ f1) :
    a2 - max b f ≤ a1 - max b f + (a2 - max a1 f1) + (f1 - f) := by omega

/- Money that is changed into coins at a price, rounded up, is not more coins than its three parts at prices that are not higher. -/
private theorem split_coins {e e1 e2 f x1 y1 x2 y2 : Nat} (h : e ≤ e1 + e2 + f) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (hprice : x1 * y2 ≤ x2 * y1) :
    (e * y2 + x2 - 1) / x2 ≤ (e1 * y1 + x1 - 1) / x1 + (e2 * y2 + x2 - 1) / x2 + (f * y2 + x2 - 1) / x2 := by
  have h1 := (ceil_bounds (e1 * y1) x1 hx1).1
  have h2 := (ceil_bounds (e2 * y2) x2 hx2).1
  have h3 := (ceil_bounds (f * y2) x2 hx2).1
  generalize (e1 * y1 + x1 - 1) / x1 = c1 at h1 ⊢
  generalize (e2 * y2 + x2 - 1) / x2 = c2 at h2 ⊢
  generalize (f * y2 + x2 - 1) / x2 = c3 at h3 ⊢
  rw [ceil_le hx2, Nat.add_mul, Nat.add_mul]
  /- the first part at the later price -/
  have h4 : e1 * y2 ≤ c1 * x2 := by
    refine Nat.le_of_mul_le_mul_right (c := x1) ?_ hx1
    calc e1 * y2 * x1 = e1 * (x1 * y2) := by rw [Nat.mul_assoc, Nat.mul_comm y2]
      _ ≤ e1 * (x2 * y1) := Nat.mul_le_mul_left _ hprice
      _ = e1 * y1 * x2 := by rw [Nat.mul_comm x2, Nat.mul_assoc]
      _ ≤ c1 * x1 * x2 := Nat.mul_le_mul_right _ h1
      _ = c1 * x2 * x1 := Nat.mul_right_comm _ _ _
  have h5 := Nat.mul_le_mul_right y2 h
  rw [Nat.add_mul, Nat.add_mul] at h5
  omega

/- Who divides a buy: two of them, one after the other, bring the curve to where one would bring it. Together they leave at least the coins
of that one, but for the free part of the money that the first one put in, 3 bps of it. The fee on that money is more. This holds as long as
Core gets no new price between them. -/
theorem keptOn_split {x y x1 y1 x2 y2 n mark back first second : UInt64} {s1 s1' s2 s2' : SvmState}
    (h : keptOn x y x2 y2 n mark s = .ok back s') (h1 : keptOn x y x1 y1 n mark s1 = .ok first s1')
    (h2 : keptOn x1 y1 x2 y2 n mark s2 = .ok second s2') (hx : x.toNat ≤ x1.toNat) (hx1 : 0 < x1.toNat) (hx2 : 0 < x2.toNat)
    (hprice : x1.toNat * y2.toNat ≤ x2.toNat * y1.toNat) :
    let free := x1.toNat * 3 / 10 ^ 4 - x.toNat * 3 / 10 ^ 4
    back.toNat ≤ first.toNat + second.toNat + (free * y2.toNat + x2.toNat - 1) / x2.toNat := by
  intro free
  rw [(keptOn_ok h).1, (keptOn_ok h1).1, (keptOn_ok h2).1]
  exact split_coins (split_parts _ _ _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ hx))) hx1 hx2 hprice

end Pad.Proofs
