import Proofs.Basic

/-!
# The curve, part one: every result is the formula of SPEC

The functions of `Pad.Steps` that move the curve or divide money, one by one. Each theorem says: if the function
succeeds, its results are the formulas of SPEC 6.1, 6.6 and 6.8 on unbounded numbers, and the state of the machine has
not changed. So no sum wrapped, nothing was rounded in another way, and no account was touched. What the formulas mean for
the money is in `Proofs.Curve`.

`floor(a b / d)` is written `a * b / d`, and `ceil(a b / d)` is written `(a * b + d - 1) / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## The vault's trades on the curve (SPEC 6.1) -/

/- The vault sells what it should, but at most what it has, and the curve pays these coins' share of its money, rounded
down. -/
theorem sellCoins_ok {x y stock n : UInt64} {c : Curve} (h : sellCoins x y stock n s = .ok c s') :
    let m := min n.toNat stock.toNat
    0 < y.toNat + m ∧
    c.x.toNat = x.toNat - x.toNat * m / (y.toNat + m) ∧
    c.y.toNat = y.toNat + m ∧
    c.stock.toNat = stock.toNat - m ∧ s' = s := by
  unfold sellCoins at h
  obtain ⟨y', s1, h1, k1⟩ := bind_ok h
  obtain ⟨hy, _, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨out, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hd, hout, rfl⟩ := fl_ok h2
  obtain ⟨x', s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hx, _, rfl⟩ := checkedSub64_ok h3
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  have hm := lesser_toNat n stock
  have hstock := sub_toNat (a := stock) (b := lesser n stock) (by omega)
  rw [hm] at hy hout hstock
  rw [hy] at hd hout
  exact ⟨hd, by rw [hx, hout], hy, hstock, rfl⟩

/- The vault buys `n` coins on credit: they leave the reserve, and the curve counts their price, rounded up, as money that it
has. -/
theorem buyCoins_ok {x y stock n : UInt64} {c : Curve} (h : buyCoins x y stock n s = .ok c s') :
    n.toNat < y.toNat ∧
    c.x.toNat = x.toNat + (x.toNat * n.toNat + (y.toNat - n.toNat) - 1) / (y.toNat - n.toNat) ∧
    c.y.toNat = y.toNat - n.toNat ∧
    c.stock.toNat = stock.toNat + n.toNat ∧ s' = s := by
  unfold buyCoins at h
  obtain ⟨y', s1, h1, k1⟩ := bind_ok h
  obtain ⟨hy, _, rfl⟩ := checkedSub64_ok h1
  obtain ⟨cost, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hd, hcost, rfl⟩ := cl_ok h2
  obtain ⟨x', s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hx, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨stock', s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hstock, _, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  rw [hy] at hd hcost
  exact ⟨by omega, by rw [hx, hcost], hy, hstock, rfl⟩

/-! ## Spot trades (SPEC 6.6 and 6.8) -/

/- A buyer gets the share of his money in the new reserve, rounded down. If these are all coins that are left for sale, or
more, he gets those that are left and pays their price, rounded up. -/
theorem spotBuy_ok {x y yEnd status amount : UInt64} {b : Bought} (h : spotBuy x y yEnd status amount s = .ok b s') :
    let out := y.toNat * amount.toNat / (x.toNat + amount.toNat)
    let left := y.toNat - yEnd.toNat
    0 < x.toNat + amount.toNat ∧ yEnd.toNat ≤ y.toNat ∧ s' = s ∧
    if status = 1 ∧ left ≤ out then
      0 < yEnd.toNat ∧ b.used.toNat = (x.toNat * left + yEnd.toNat - 1) / yEnd.toNat ∧ b.out.toNat = left ∧ b.last = 1
    else b.used = amount ∧ b.out.toNat = out ∧ b.last = 0 := by
  unfold spotBuy at h
  obtain ⟨sum, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h1
  obtain ⟨out, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hd, hout, rfl⟩ := fl_ok h2
  obtain ⟨left, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hleft, hend, rfl⟩ := checkedSub64_ok h3
  rw [hsum] at hd hout
  have hc : (status == 1 && decide (left ≤ out)) = true ↔
      status = 1 ∧ y.toNat - yEnd.toNat ≤ y.toNat * amount.toNat / (x.toNat + amount.toNat) := by
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_toNat, hleft, hout]
  refine ⟨hd, hend, ?_⟩
  split at k3
  · rename_i hlast
    obtain ⟨used, s4, h4, k4⟩ := bind_ok k3
    obtain ⟨hpos, hused, rfl⟩ := cl_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok k4
    rw [hleft] at hused
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left (hc.mp hlast)]
    exact ⟨hpos, hused, hleft, rfl⟩
  · rename_i hlast
    obtain ⟨rfl, rfl⟩ := pure_ok k3
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right fun hn => hlast (hc.mpr hn)]
    exact ⟨rfl, hout, rfl⟩

/- The coins of a seller join the reserve, and the curve pays their share of its money, rounded down. The fee is not taken
off yet. -/
theorem spotSell_ok {x y amount gross : UInt64} (h : spotSell x y amount s = .ok gross s') :
    0 < y.toNat + amount.toNat ∧ gross.toNat = x.toNat * amount.toNat / (y.toNat + amount.toNat) ∧ s' = s := by
  unfold spotSell at h
  obtain ⟨y', s1, h1, k1⟩ := bind_ok h
  obtain ⟨hy, _, rfl⟩ := checkedAdd64_ok h1
  rw [← hy]
  exact fl_ok k1

/- When the sale is over, `x0` goes: the virtual money, and the part of the other money that waits for Raydium. The coin's own pool gets
the rest, and as many of the coins kept for it as fit the price, rounded down, but at most all of them. The vault gets the others. -/
theorem openPool_ok {x y x0 lp stock : UInt64} {c : Curve} (h : openPool x y x0 lp stock s = .ok c s') :
    x0.toNat ≤ x.toNat ∧ 0 < x.toNat ∧
    c.x.toNat = x.toNat - x0.toNat ∧
    c.y.toNat = min lp.toNat ((x.toNat - x0.toNat) * y.toNat / x.toNat) ∧ 0 < c.y.toNat ∧
    c.stock.toNat = stock.toNat + lp.toNat - c.y.toNat ∧ s' = s := by
  unfold openPool at h
  obtain ⟨real, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hreal, hx0, rfl⟩ := checkedSub64_ok h1
  obtain ⟨fits, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hx, hfits, rfl⟩ := fl_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hpos, rfl⟩ := require_ok h3
  obtain ⟨stock', s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hstock, _, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  have hkept := lesser_toNat lp fits
  rw [sub_toNat (by omega)] at hstock
  rw [hreal] at hfits
  refine ⟨hx0, hx, hreal, by rw [← hfits]; exact hkept, lt_toNat.mp (of_decide_eq_true hpos), ?_, rfl⟩
  show stock'.toNat = stock.toNat + lp.toNat - (lesser lp fits).toNat
  omega

/- A fee is a share of the sum, rounded down, but never less than `minFee`. The vault and the creator get their shares of
it, rounded down, and the protocol gets the rest. -/
theorem feeOf_ok {sum feeBps vaultBps creatorBps minFee : UInt64} {f : Fee}
    (h : feeOf sum feeBps vaultBps creatorBps minFee s = .ok f s') :
    let toVault := f.fee.toNat * vaultBps.toNat / 10000
    f.fee.toNat = max (sum.toNat * feeBps.toNat / 10000) minFee.toNat ∧
    f.toCreator.toNat = f.fee.toNat * creatorBps.toNat / 10000 ∧
    toVault + f.toCreator.toNat ≤ f.fee.toNat ∧
    f.toProtocol.toNat = f.fee.toNat - toVault - f.toCreator.toNat ∧ s' = s := by
  unfold feeOf at h
  obtain ⟨part, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hpart, rfl⟩ := fl_ok h1
  obtain ⟨toVault, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hvault, rfl⟩ := fl_ok h2
  obtain ⟨toCreator, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hcreator, rfl⟩ := fl_ok h3
  obtain ⟨given, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hgiven, _, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨toProtocol, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hrest, hle, rfl⟩ := checkedSub64_ok h5
  obtain ⟨rfl, rfl⟩ := pure_ok k5
  have ten : (10000 : UInt64).toNat = 10000 := rfl
  rw [ten] at hpart hvault hcreator
  refine ⟨by rw [← hpart]; exact larger_toNat part minFee, hcreator, ?_, ?_, rfl⟩
  · rw [← hvault, ← hgiven]; exact hle
  · rw [← hvault, Nat.sub_sub, ← hgiven]; exact hrest

/-! ## The claim, and the limit of a side (SPEC 6.1) -/

/- The claim is what the curve would pay, rounded down, if all coins that are not in the vault were sold at once. `lp` stands for all coins
that are kept for a pool, also those that wait for Raydium. -/
theorem claimOf_ok {x y yEnd lp stock claim : UInt64} (h : claimOf x y yEnd lp stock s = .ok claim s') :
    let others := 10 ^ 15 - (y.toNat - yEnd.toNat) - lp.toNat - stock.toNat
    yEnd.toNat ≤ y.toNat ∧ y.toNat - yEnd.toNat + lp.toNat + stock.toNat ≤ 10 ^ 15 ∧
    0 < y.toNat + others ∧ claim.toNat = x.toNat * others / (y.toNat + others) ∧ s' = s := by
  unfold claimOf at h
  obtain ⟨sale, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hsale, hend, rfl⟩ := checkedSub64_ok h1
  obtain ⟨own, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hown, _, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨ours, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hours, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨others, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hothers, hle, rfl⟩ := checkedSub64_ok h4
  obtain ⟨all, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hall, _, rfl⟩ := checkedAdd64_ok h5
  obtain ⟨hd, hclaim, rfl⟩ := fl_ok k5
  have all15 : (supply : UInt64).toNat = 10 ^ 15 := rfl
  rw [hours, hown, hsale, all15] at hle
  have e : others.toNat = 10 ^ 15 - (y.toNat - yEnd.toNat) - lp.toNat - stock.toNat := by
    rw [hothers, hours, hown, hsale, all15, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc]
  rw [hall, e] at hd hclaim
  exact ⟨hend, hle, hd, hclaim, rfl⟩

/- The coins that the limit of a side is a share of. Before the coin's own pool opens (`lp` is not 0 then) these are the coins that are
kept for it. Later they are the coins in it, but no more than its money buys at the price `mark`. -/
def coinsFor (x y lp mark : Nat) : Nat := if lp = 0 then y * x / max x (y * mark / 10 ^ 10) else lp

/- In the pool that is never more than the coins that the pool has. At `mark` they are worth no more than its money, or less than one
lamport more, because the program rounds. -/
theorem coinsFor_worth (x y mark : Nat) :
    coinsFor x y 0 mark ≤ y ∧ coinsFor x y 0 mark * mark < (x + 1) * 10 ^ 10 := by
  unfold coinsFor
  rw [ite_eq_left rfl]
  have hw := (floor_bounds (y * mark) (10 ^ 10) (by decide)).2
  generalize y * mark / 10 ^ 10 = w at hw ⊢
  have hle : y * x / max x w ≤ y :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right y (Nat.le_max_left x w))
  refine ⟨hle, ?_⟩
  by_cases hc : w ≤ x
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right mark hle)
      (Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right _ (Nat.add_le_add_right hc 1)))
  · have hwx : x < w := Nat.lt_of_not_le hc
    rw [Nat.max_eq_right (Nat.le_of_lt hwx)]
    have hdiv := Nat.div_mul_le_self (y * x) w
    generalize y * x / w = c at hdiv ⊢
    refine Nat.lt_of_mul_lt_mul_right (a := w) ?_
    calc c * mark * w = c * w * mark := Nat.mul_right_comm _ _ _
      _ ≤ y * x * mark := Nat.mul_le_mul_right _ hdiv
      _ = x * (y * mark) := by rw [Nat.mul_comm y x, Nat.mul_assoc]
      _ ≤ x * ((w + 1) * 10 ^ 10) := Nat.mul_le_mul_left _ (Nat.le_of_lt hw)
      _ = (x * w + x) * 10 ^ 10 := by rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      _ < (x * w + w) * 10 ^ 10 := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hwx _) (by decide)
      _ = (x + 1) * 10 ^ 10 * w := by rw [← Nat.succ_mul, Nat.mul_right_comm]

/- While `mark` is not above the price of the pool, all its coins count. -/
theorem coinsFor_all {x y mark : Nat} (hx : 0 < x) (h : y * mark ≤ x * 10 ^ 10) : coinsFor x y 0 mark = y := by
  unfold coinsFor
  have hw : y * mark / 10 ^ 10 ≤ x := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (10 ^ 10)]; exact h)
  rw [ite_eq_left rfl, Nat.max_eq_left hw]
  exact Nat.mul_div_cancel y hx

/- A sale in front of an order brings the pool from `x` and `y` to `x'` and `y'`. After it no more coins count than the money from before
the sale buys at `mark`. So while `mark` is not below the price of the pool before the sale, the sale raises no limit. While `mark` is
below it, which as a rule is so while the users are net long, a sale can raise the limit, but only up to that number. -/
theorem coinsFor_sale {x y x' mark : Nat} (y' : Nat) (hx : x' < x) :
    coinsFor x' y' 0 mark * mark < x * 10 ^ 10 ∧
    (x * 10 ^ 10 ≤ y * mark → coinsFor x' y' 0 mark ≤ coinsFor x y 0 mark) := by
  have h1 := Nat.lt_of_lt_of_le (coinsFor_worth x' y' mark).2 (Nat.mul_le_mul_right (10 ^ 10) hx)
  refine ⟨h1, fun hmark => ?_⟩
  generalize coinsFor x' y' 0 mark = c at h1
  unfold coinsFor
  rw [ite_eq_left rfl]
  have hw : x ≤ y * mark / 10 ^ 10 := (Nat.le_div_iff_mul_le (by decide)).mpr hmark
  have hdiv := Nat.div_mul_le_self (y * mark) (10 ^ 10)
  generalize y * mark / 10 ^ 10 = w at hw hdiv
  rw [Nat.max_eq_right hw, Nat.le_div_iff_mul_le (by omega)]
  refine Nat.le_of_mul_le_mul_right (c := 10 ^ 10) ?_ (by decide)
  calc c * w * 10 ^ 10 = c * (w * 10 ^ 10) := Nat.mul_assoc _ _ _
    _ ≤ c * (y * mark) := Nat.mul_le_mul_left _ hdiv
    _ = y * (c * mark) := Nat.mul_left_comm _ _ _
    _ ≤ y * (x * 10 ^ 10) := Nat.mul_le_mul_left _ (Nat.le_of_lt h1)
    _ = y * x * 10 ^ 10 := (Nat.mul_assoc _ _ _).symm

/- A side may stand for `bps` of these coins, rounded down. The limit is in size units of 10 ^ 4 base units of the coin, so the
divisor is 10 ^ 4 for the bps times 10 ^ 4. -/
theorem limitOf_ok {x y lp mark bps limit : UInt64} (h : limitOf x y lp mark bps s = .ok limit s') :
    limit.toNat = coinsFor x.toNat y.toNat lp.toNat mark.toNat * bps.toNat / 10 ^ 8 ∧ s' = s := by
  unfold limitOf at h
  obtain ⟨worth, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hworth, rfl⟩ := fl_ok h1
  obtain ⟨inPool, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hpool, rfl⟩ := fl_ok h2
  obtain ⟨_, hlimit, rfl⟩ := fl_ok k2
  rw [larger_toNat, hworth, show (10000000000 : UInt64).toNat = 10 ^ 10 from rfl] at hpool
  have e : (if lp != 0 then lp else inPool).toNat = coinsFor x.toNat y.toNat lp.toNat mark.toNat := by
    unfold coinsFor
    by_cases hlp : lp = 0
    · subst hlp
      rw [ite_eq_right (by decide), ite_eq_left (by rfl), hpool]
    · have hn : lp.toNat ≠ 0 := fun hn => hlp (UInt64.toNat_inj.mp hn)
      rw [ite_eq_left (bne_iff_ne.mpr hlp), ite_eq_right hn]
  rw [e, show (100000000 : UInt64).toNat = 10 ^ 8 from rfl] at hlimit
  exact ⟨hlimit, rfl⟩

end Pad.Proofs
