import Proofs.CurveFormulas

/-!
# The curve, part two: what the formulas mean for the money

`Proofs.CurveFormulas` shows that the functions of `Pad.Steps` compute the formulas of SPEC. This file says what follows
for everybody whose money or coins are in a coin:

1. The product of the reserves never falls (I3). So nobody gets money out of the curve by trading to and fro.
2. Nobody pays more than he offered, nobody gets more than there is, and a fee is divided without a rest.
3. The sale ends exactly at `yEnd` (I4).
4. The step from curve to the coin's own pool does not lower the price, and it cannot fail.
5. No coin appears and none is lost (I1, I2).

All theorems are about the functions that the program is compiled from, and about every success of them. `s` and `s'` are
the states of the machine before and after. That they are equal is a part of each formula theorem.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. The product of the reserves never falls (I3) -/

/- What the vault gets for its coins is not more than they are worth on the curve. -/
theorem sellCoins_product {x y stock n : UInt64} {c : Curve} (h : sellCoins x y stock n s = .ok c s') :
    x.toNat * y.toNat ≤ c.x.toNat * c.y.toNat := by
  obtain ⟨hd, hx, hy, _, _⟩ := sellCoins_ok h
  rw [hx, hy]
  exact (product_after_in _ _ _ _ rfl hd).1

/- What the vault owes the curve for the coins that it buys is not less than they are worth there. -/
theorem buyCoins_product {x y stock n : UInt64} {c : Curve} (h : buyCoins x y stock n s = .ok c s') :
    x.toNat * y.toNat ≤ c.x.toNat * c.y.toNat := by
  obtain ⟨hn, hx, hy, _, _⟩ := buyCoins_ok h
  rw [hx, hy]
  exact product_after_out _ _ _ _ hn rfl

/- A buyer pays the curve at least what his coins are worth there, also for the last coins of the sale. -/
theorem spotBuy_product {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') :
    x.toNat * y.toNat ≤ (x.toNat + b.used.toNat) * (y.toNat - b.out.toNat) := by
  obtain ⟨hd, hend, _, hb⟩ := spotBuy_ok h
  split at hb
  · obtain ⟨hpos, hused, hout, _⟩ := hb
    have e : y.toNat - (y.toNat - yEnd.toNat) = yEnd.toNat := by omega
    rw [hout]
    exact product_after_out _ _ _ _ (by omega) (by rw [e]; exact hused)
  · obtain ⟨hused, hout, _⟩ := hb
    rw [hused, hout, Nat.mul_comm x.toNat, Nat.mul_comm (x.toNat + _)]
    exact (product_after_in _ _ _ _ rfl hd).1

/- A seller gets at most what his coins are worth on the curve. -/
theorem spotSell_product {x y amount gross : UInt64} (h : spotSell x y amount s = .ok gross s') :
    x.toNat * y.toNat ≤ (x.toNat - gross.toNat) * (y.toNat + amount.toNat) := by
  obtain ⟨hd, hgross, _⟩ := spotSell_ok h
  exact (product_after_in _ _ _ _ hgross hd).1

/- As long as the product does not fall, neither the money nor the coins of the curve can run out. -/
theorem never_empty {x y x' y' : Nat} (hx : 0 < x) (hy : 0 < y) (h : x * y ≤ x' * y') : 0 < x' ∧ 0 < y' := by
  have h' : 0 < x' * y' := Nat.lt_of_lt_of_le (Nat.mul_pos hx hy) h
  exact ⟨Nat.pos_of_mul_pos_right h', Nat.pos_of_mul_pos_left h'⟩

/-! ## 2. Nobody pays or gets too much -/

/- All coins that are left for sale cost no more than an amount for which the formula gives at least as many. -/
theorem last_price_le {x left yEnd amount : Nat} (hEnd : 0 < yEnd) (hd : 0 < x + amount)
    (h : left ≤ (left + yEnd) * amount / (x + amount)) : (x * left + yEnd - 1) / yEnd ≤ amount := by
  have h1 := (Nat.le_div_iff_mul_le hd).mp h
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm left x, Nat.mul_comm yEnd amount] at h1
  rw [ceil_le hEnd]
  omega

/- A buyer never pays more than he offered, also when he gets the last coins of the sale. -/
theorem spotBuy_used {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') : b.used.toNat ≤ amount.toNat := by
  obtain ⟨hd, hend, _, hb⟩ := spotBuy_ok h
  split at hb
  · rename_i hlast
    obtain ⟨hpos, hused, _, _⟩ := hb
    have hleft := hlast.2
    have e : y.toNat = y.toNat - yEnd.toNat + yEnd.toNat := by omega
    rw [hused]
    exact last_price_le hpos hd (by rw [← e]; exact hleft)
  · rw [hb.1]
    exact Nat.le_refl _

/- A buyer never gets more coins than the curve has. -/
theorem spotBuy_out {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') : b.out.toNat ≤ y.toNat := by
  obtain ⟨hd, _, _, hb⟩ := spotBuy_ok h
  split at hb
  · rw [hb.2.2.1]
    exact Nat.sub_le _ _
  · rw [hb.2.1]
    exact (product_after_in _ _ _ _ rfl hd).2

/- A seller never gets more money than the curve has. -/
theorem spotSell_gross {x y amount gross : UInt64} (h : spotSell x y amount s = .ok gross s') :
    gross.toNat ≤ x.toNat := by
  obtain ⟨hd, hgross, _⟩ := spotSell_ok h
  exact (product_after_in _ _ _ _ hgross hd).2

/- The parts of the vault, the creator and the protocol are the whole fee: nothing is lost, and nothing is given twice. -/
theorem feeOf_parts {sum feeBps vaultBps creatorBps minFee : UInt64} {f : Fee}
    (h : feeOf sum feeBps vaultBps creatorBps minFee s = .ok f s') :
    f.fee.toNat * vaultBps.toNat / 10000 + f.toCreator.toNat + f.toProtocol.toNat = f.fee.toNat := by
  obtain ⟨_, _, hle, hrest, _⟩ := feeOf_ok h
  omega

/- The holders can never claim more money than the curve has. What waits for Raydium is not a part of it. -/
theorem claimOf_le {x y yEnd lp stock claim : UInt64} (h : claimOf x y yEnd lp stock s = .ok claim s') :
    claim.toNat ≤ x.toNat := by
  obtain ⟨_, _, hd, hclaim, _⟩ := claimOf_ok h
  exact (product_after_in _ _ _ _ hclaim hd).2

/-! ## 3. The sale ends exactly at `yEnd` (I4)

While the status is 1 there are coins left for sale: `yEnd < y`. In the pool `yEnd` is 0. What a user sells only adds to `y`. -/

/- A buyer who does not get the last coins leaves some for sale. -/
theorem spotBuy_left {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') (hs : status = 1) (hl : b.last ≠ 1) :
    yEnd.toNat < y.toNat - b.out.toNat := by
  obtain ⟨_, hend, _, hb⟩ := spotBuy_ok h
  split at hb
  · exact absurd hb.2.2.2 hl
  · rename_i hc
    have hn : ¬ y.toNat - yEnd.toNat ≤ y.toNat * amount.toNat / (x.toNat + amount.toNat) := fun hn => hc ⟨hs, hn⟩
    rw [← hb.2.1] at hn
    omega

/- The buyer of the last coins gets all that are left for sale and not one of those that are kept for the two pools. -/
theorem spotBuy_last {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') (hl : b.last = 1) :
    status = 1 ∧ y.toNat - b.out.toNat = yEnd.toNat := by
  obtain ⟨_, hend, _, hb⟩ := spotBuy_ok h
  split at hb
  · rename_i hc
    rw [hb.2.2.1]
    exact ⟨hc.1, by omega⟩
  · rw [hb.2.2] at hl
    exact absurd hl (by decide)

/- A buyer never gets coins that are not for sale. In the pool, where all coins are for sale, `yEnd` is 0. -/
theorem spotBuy_end {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') (hs : status = 1 ∨ yEnd = 0) :
    yEnd.toNat ≤ y.toNat - b.out.toNat := by
  rcases hs with hs | hs
  · by_cases hl : b.last = 1
    · exact Nat.le_of_eq (spotBuy_last h hl).2.symm
    · exact Nat.le_of_lt (spotBuy_left h hs hl)
  · rw [hs]
    exact Nat.zero_le _

/- What the vault sells only adds to the coins that are for sale. -/
theorem sellCoins_end {x y stock n : UInt64} {c : Curve} (h : sellCoins x y stock n s = .ok c s') :
    y.toNat ≤ c.y.toNat := by
  rw [(sellCoins_ok h).2.2.1]
  exact Nat.le_add_right _ _

/- If the vault buys fewer coins than are for sale, some are left. -/
theorem buyCoins_end {x y stock n : UInt64} {c : Curve} (h : buyCoins x y stock n s = .ok c s') {yEnd : Nat}
    (hn : n.toNat < y.toNat - yEnd) : yEnd < c.y.toNat := by
  rw [(buyCoins_ok h).2.2.1]
  omega

/-! ## 4. From curve to pool

A coin costs `x / y`. So "`a / b` is not above `c / d`" is written `a * d ≤ c * b`. `x0` is the money that does not go into the coin's own
pool: the virtual money, and the part of what the sale brought that waits for Raydium. `lp` are the coins that are kept for this pool. -/

/- The price does not fall when the pool opens: a coin costs at least as much as at the end of the sale. -/
theorem openPool_price {x y x0 lp stock : UInt64} {c : Curve} (h : openPool x y x0 lp stock s = .ok c s') :
    c.y.toNat * x.toNat ≤ c.x.toNat * y.toNat := by
  obtain ⟨_, _, hx, hy, _⟩ := openPool_ok h
  have hle : c.y.toNat ≤ c.x.toNat * y.toNat / x.toNat := by
    rw [hx, hy]
    exact Nat.min_le_right _ _
  exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.div_mul_le_self _ _)

/- If the coins kept for the pool are enough, the price does not rise either: with one base unit of a coin more in the pool
it would be below the last price of the curve. -/
theorem openPool_same_price {x y x0 lp stock : UInt64} {c : Curve} (h : openPool x y x0 lp stock s = .ok c s')
    (hlp : (x.toNat - x0.toNat) * y.toNat / x.toNat ≤ lp.toNat) :
    c.x.toNat * y.toNat < (c.y.toNat + 1) * x.toNat := by
  obtain ⟨_, hpos, hx, hy, _⟩ := openPool_ok h
  rw [Nat.min_eq_right hlp, ← hx] at hy
  rw [hy]
  exact (floor_bounds _ _ hpos).2

/- The pool starts with money and with coins. -/
theorem openPool_not_empty {x y x0 lp stock : UInt64} {c : Curve} (h : openPool x y x0 lp stock s = .ok c s') :
    0 < c.x.toNat ∧ 0 < c.y.toNat := by
  obtain ⟨_, hpos, _, _, hy, _, _⟩ := openPool_ok h
  have hprice := Nat.lt_of_lt_of_le (Nat.mul_pos hy hpos) (openPool_price h)
  exact ⟨Nat.pos_of_mul_pos_right hprice, hy⟩

/- If the product did not fall since the launch, at least as many coins fit the price at the end of the sale as the config
counted on. These are the coins of both pools together. -/
theorem pool_fits {x0 sale x y : Nat} (hy : 0 < y) (hx : x0 * (y + sale) ≤ x * y) :
    x0 ≤ x ∧ x0 * sale / y * y / (x0 + x0 * sale / y) ≤ (x - x0) * y / x := by
  have hle : x0 ≤ x := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left x0 (Nat.le_add_right y sale)) hx) hy
  refine ⟨hle, ?_⟩
  obtain ⟨real, rfl⟩ : ∃ real, x = x0 + real := ⟨x - x0, by omega⟩
  rw [Nat.mul_add, Nat.add_mul] at hx
  have hraise : x0 * sale / y ≤ real := (Nat.div_le_iff_le_mul_add_pred hy).mpr (by rw [Nat.mul_comm y]; omega)
  generalize x0 * sale / y = raise at hraise
  obtain ⟨more, rfl⟩ : ∃ more, real = raise + more := ⟨real - raise, by omega⟩
  rcases Nat.eq_zero_or_pos (x0 + raise) with h | hpos
  · rw [h, Nat.div_zero]
    exact Nat.zero_le _
  have h1 := Nat.div_mul_le_self (raise * y) (x0 + raise)
  have h2 : raise * y / (x0 + raise) ≤ y := Nat.div_le_of_le_mul (Nat.mul_le_mul_right y (Nat.le_add_left raise x0))
  generalize raise * y / (x0 + raise) = fits at h1 h2 ⊢
  have h3 := Nat.mul_le_mul_right more h2
  rw [Nat.le_div_iff_mul_le (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc, Nat.mul_add, Nat.add_mul,
    Nat.mul_comm more]
  omega

/- The two pools share the money of the sale (`real`) like the coins that are kept for them, and the part for Raydium is rounded down. So if
`fits` coins fit the price with all of the money, and that is nine tenths of the kept coins, nine tenths of `lp` fit it with the rest. -/
private theorem rest_fits {real x y lp out fits : Nat} (hboth : 0 < lp + out) (hx : 0 < x) (hfits : fits * x ≤ real * y)
    (hnine : 9 * (lp + out) ≤ 10 * fits) : 9 * lp / 10 ≤ (real - real * out / (lp + out)) * y / x := by
  rw [Nat.le_div_iff_mul_le hx]
  have hpart := Nat.div_mul_le_self (real * out) (lp + out)
  generalize real * out / (lp + out) = money at hpart ⊢
  have h1 : real * lp ≤ (real - money) * (lp + out) := by
    rw [Nat.sub_mul, Nat.mul_add]
    omega
  have h2 : 9 * lp * x * (lp + out) ≤ 10 * ((real - money) * y) * (lp + out) :=
    calc 9 * lp * x * (lp + out) = lp * x * (9 * (lp + out)) := by ac_rfl
      _ ≤ lp * x * (10 * fits) := Nat.mul_le_mul_left _ hnine
      _ = 10 * lp * (fits * x) := by ac_rfl
      _ ≤ 10 * lp * (real * y) := Nat.mul_le_mul_left _ hfits
      _ = 10 * y * (real * lp) := by ac_rfl
      _ ≤ 10 * y * ((real - money) * (lp + out)) := Nat.mul_le_mul_left _ h1
      _ = 10 * ((real - money) * y) * (lp + out) := by ac_rfl
  have h3 := Nat.le_of_mul_le_mul_right h2 hboth
  have h4 := Nat.mul_le_mul_right x (Nat.div_mul_le_self (9 * lp) 10)
  rw [Nat.mul_right_comm] at h4
  omega

/- The buy of the last coins cannot fail because of the coin's own pool. If `curveOk` accepted the numbers of the launch and the product
did not fall since then, this pool opens with the money that does not wait for Raydium. It gets nine tenths of the coins that are kept for
it, or more. `gone` is the virtual money and the part for Raydium together, as `partFor` divides what the sale brought. -/
theorem openPool_succeeds {x0 y0 sale lp out stock0 : UInt64} {u : Unit}
    (hc : curveOk x0 y0 sale lp out stock0 s = .ok u s') {x y gone stock : UInt64} (hy : y.toNat = y0.toNat - sale.toNat)
    (hx : x0.toNat * y0.toNat ≤ x.toNat * y.toNat)
    (hgone : gone.toNat = x0.toNat + (x.toNat - x0.toNat) * out.toNat / (lp.toNat + out.toNat))
    (hstock : stock.toNat + lp.toNat ≤ 10 ^ 15) (t : SvmState) :
    ∃ c, openPool x y gone lp stock t = .ok c t ∧ 9 * lp.toNat / 10 ≤ c.y.toNat ∧ 0 < c.y.toNat := by
  unfold curveOk at hc
  obtain ⟨_, s1, h1, k1⟩ := bind_ok hc
  obtain ⟨hsale, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hboth, rfl⟩ := require_ok h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, rfl⟩ := require_ok h4
  obtain ⟨raise, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hd, hraise, rfl⟩ := fl_ok h5
  obtain ⟨sum, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h6
  obtain ⟨planned, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨_, hplanned, rfl⟩ := fl_ok h7
  obtain ⟨_, s8, h8, _⟩ := bind_ok k7
  obtain ⟨hnine, rfl⟩ := require_ok h8
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_toNat, lt_toNat, UInt64.reduceToNat] at hsale hboth hnine
  have hsale := hsale.1.2
  obtain ⟨⟨⟨hlp, hlp'⟩, hout⟩, hout'⟩ := hboth
  rw [show supply.toNat = 10 ^ 15 from rfl] at hlp' hout'
  obtain ⟨⟨_, hmost⟩, hnine⟩ := hnine
  have hall : (lp + out).toNat = lp.toNat + out.toNat := add_toNat (by omega)
  rw [hall] at hmost
  rw [show (9 * (lp + out)).toNat = 9 * (lp + out).toNat from mul_toNat (show 9 * (lp + out).toNat < 2 ^ 64 by omega), hall,
    show (10 * planned).toNat = 10 * planned.toNat from mul_toNat (show 10 * planned.toNat < 2 ^ 64 by omega)] at hnine
  rw [sub_toNat (Nat.le_of_lt hsale), ← hy] at hd hraise hplanned
  rw [hsum, hraise] at hplanned
  obtain ⟨hx0, hmore⟩ := pool_fits hd (by rw [show y.toNat + sale.toNat = y0.toNat by omega]; exact hx)
  rw [← hplanned] at hmore
  have hpos : 0 < x.toNat := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.div_zero] at hmore
    omega
  have hmany := rest_fits (real := x.toNat - x0.toNat) (lp := lp.toNat) (out := out.toNat) (by omega) hpos
    (Nat.le_trans (Nat.mul_le_mul_right _ hmore) (Nat.div_mul_le_self _ _)) hnine
  have hpart : (x.toNat - x0.toNat) * out.toNat / (lp.toNat + out.toNat) ≤ x.toNat - x0.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hle : gone.toNat ≤ x.toNat := by omega
  rw [show x.toNat - x0.toNat - (x.toNat - x0.toNat) * out.toNat / (lp.toNat + out.toNat) = x.toNat - gone.toNat by omega] at hmany
  have hlt : (x.toNat - gone.toNat) * y.toNat / x.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) y.toNat_lt
  have hfits := UInt64.toNat_ofNat_of_lt' hlt
  generalize UInt64.ofNat ((x.toNat - gone.toNat) * y.toNat / x.toNat) = fits at hfits
  have hkept := lesser_toNat lp fits
  have hrest := sub_toNat (a := lp) (b := lesser lp fits) (by omega)
  have e1 : (checkedSub64 x gone : SolanaM UInt64) t = .ok (x - gone) t := by rw [checkedSub64_eq, ite_eq_left hle]
  have e2 : fl (x - gone) y x t = .ok fits t :=
    (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨hpos, by rw [hfits, sub_toNat hle], rfl⟩
  have e3 : lesser lp fits > 0 := lt_toNat.mpr (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega)
  have e4 : checkedAdd64 stock (lp - lesser lp fits) t = .ok (stock + (lp - lesser lp fits)) t := by
    rw [checkedAdd64_eq, ite_eq_left (by omega)]
  refine ⟨⟨x - gone, lesser lp fits, stock + (lp - lesser lp fits)⟩, ?_, ?_⟩
  · simp only [openPool, bind_apply, e1, e2, e3, e4, require_apply, decide_true, ite_true, pure_apply]
  · show 9 * lp.toNat / 10 ≤ (lesser lp fits).toNat ∧ 0 < (lesser lp fits).toNat
    omega

/-! ## 5. No coin appears and none is lost (I1, I2) -/

/- The coins that must be in the coin vault: those for sale, those kept for the coin's own pool (`lp`) and for the one on Raydium (`out`),
and the vault's own (I1). All other coins, `10 ^ 15 - kept`, belong to other people (I2). -/
def kept (y yEnd lp out stock : Nat) : Nat := (y - yEnd) + lp + out + stock

/- Coins that the vault gives to the curve stay in the coin vault. -/
theorem kept_give {y yEnd lp out stock m : Nat} (hy : yEnd ≤ y) (hm : m ≤ stock) :
    kept (y + m) yEnd lp out (stock - m) = kept y yEnd lp out stock := by
  unfold kept
  omega

/- Coins that the vault takes from those for sale stay in the coin vault. -/
theorem kept_take {y yEnd lp out stock m : Nat} (hm : m ≤ y - yEnd) :
    kept (y - m) yEnd lp out (stock + m) = kept y yEnd lp out stock := by
  unfold kept
  omega

/- What the vault sells on the curve only moves from its own coins to those for sale. -/
theorem sellCoins_kept {x y stock n : UInt64} {c : Curve} (h : sellCoins x y stock n s = .ok c s') {yEnd lp out : Nat}
    (hy : yEnd ≤ y.toNat) : kept c.y.toNat yEnd lp out c.stock.toNat = kept y.toNat yEnd lp out stock.toNat := by
  obtain ⟨_, _, hy', hstock, _⟩ := sellCoins_ok h
  rw [hy', hstock]
  exact kept_give hy (Nat.min_le_right _ _)

/- What the vault buys on the curve only moves from the coins for sale to its own. -/
theorem buyCoins_kept {x y stock n : UInt64} {c : Curve} (h : buyCoins x y stock n s = .ok c s') {yEnd lp out : Nat}
    (hn : n.toNat ≤ y.toNat - yEnd) : kept c.y.toNat yEnd lp out c.stock.toNat = kept y.toNat yEnd lp out stock.toNat := by
  obtain ⟨_, _, hy, hstock, _⟩ := buyCoins_ok h
  rw [hy, hstock]
  exact kept_take hn

/- A buy takes exactly the buyer's coins out of the coin vault. Of those that leave the curve he gets `given`, and the vault keeps `left` as
its own. -/
theorem spotBuy_kept {x y yEnd status amount : UInt64} {b : Bought}
    (h : spotBuy x y yEnd status amount s = .ok b s') (hs : status = 1 ∨ yEnd = 0) {lp out stock given left : Nat}
    (hall : given + left = b.out.toNat) :
    kept (y.toNat - b.out.toNat) yEnd.toNat lp out (stock + left) + given = kept y.toNat yEnd.toNat lp out stock := by
  have hout := spotBuy_out h
  have hend := spotBuy_end h hs
  unfold kept
  omega

/- A sale puts exactly the seller's coins into the coin vault. -/
theorem spotSell_kept {y yEnd lp out stock amount : Nat} (hy : yEnd ≤ y) :
    kept (y + amount) yEnd lp out stock = kept y yEnd lp out stock + amount := by
  unfold kept
  omega

/- When the coin's own pool opens, every coin that was kept for it is in the pool or belongs to the vault. -/
theorem openPool_kept {x y x0 lp stock : UInt64} {c : Curve} (h : openPool x y x0 lp stock s = .ok c s') {out : Nat} :
    kept c.y.toNat 0 0 out c.stock.toNat = kept y.toNat y.toNat lp.toNat out stock.toNat := by
  obtain ⟨_, _, _, hy, _, hstock, _⟩ := openPool_ok h
  have hle : c.y.toNat ≤ lp.toNat := by
    rw [hy]
    exact Nat.min_le_left _ _
  unfold kept
  omega

/- The whole buy of the last coins, with the end of the sale in it, takes exactly the buyer's coins out of the coin vault. Of the coins that
were kept for Raydium `coins` wait for the move, and the vault gets the others before the coin's own pool opens. -/
theorem lastBuy_kept {x y yEnd status amount x' y' gone lp out coins stock stock' : UInt64} {b : Bought} {c : Curve} {given left : Nat}
    {s1 s1' : SvmState} (hb : spotBuy x y yEnd status amount s = .ok b s1) (hl : b.last = 1) (hy : y'.toNat = y.toNat - b.out.toNat)
    (hall : given + left = b.out.toNat) (hcoins : coins.toNat ≤ out.toNat)
    (hstock : stock'.toNat = stock.toNat + left + (out.toNat - coins.toNat)) (hc : openPool x' y' gone lp stock' s1' = .ok c s') :
    kept c.y.toNat 0 0 coins.toNat c.stock.toNat + given = kept y.toNat yEnd.toNat lp.toNat out.toNat stock.toNat := by
  obtain ⟨hs, hlast⟩ := spotBuy_last hb hl
  rw [openPool_kept hc, ← spotBuy_kept hb (.inl hs) hall, hy, hlast]
  unfold kept
  omega

/- However the other people divide the sale of all their coins, together they get no more than the claim. `x'` is the money
that the curve still has when all these coins are in its reserve; the product did not fall on the way (I3). `both` are the coins that are
kept for the two pools. -/
theorem claimOf_most {x y yEnd both stock claim : UInt64} (h : claimOf x y yEnd both stock s = .ok claim s') {x' lp out : Nat}
    (hboth : both.toNat = lp + out) (hx : x.toNat * y.toNat ≤ x' * (y.toNat + (10 ^ 15 - kept y.toNat yEnd.toNat lp out stock.toNat))) :
    x.toNat - x' ≤ claim.toNat := by
  obtain ⟨_, _, hd, hclaim, _⟩ := claimOf_ok h
  rw [hboth, Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc, ← Nat.add_assoc] at hd hclaim
  rw [hclaim]
  refine (Nat.le_div_iff_mul_le hd).mpr ?_
  rw [Nat.sub_mul, Nat.mul_add]
  unfold kept at hx
  omega

end Pad.Proofs
