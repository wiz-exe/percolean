import Proofs.Price

/-!
# The terms of a config, and the money that always stays (SPEC 6.1 and 6.2)

The checks of a config use sums and products of words, which could wrap. These theorems say that they do not: a config that is
accepted keeps the rules of SPEC 6.2 on unbounded numbers. The rules for the margins are those of Percolator Core for a new
market. So Core takes the terms of every coin, and the limits, the fees and the spread are inside the bounds of SPEC.

The last part is about the claim: whatever goes to Core or is paid to the creator and the protocol, three quarters of the
claim stay in the vault (I7).

`floor(a b / d)` is written `a * b / d`, and `ceil(a b / d)` is written `(a * b + d - 1) / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## The terms -/

/- A share in bps, rounded up as `tierOk` does it, is exact if the sum fits into a word. -/
private theorem bpsUp_toNat {w : UInt64} (h : w.toNat + 9999 < 2 ^ 64) :
    ((w + 9999) / 10000).toNat = (w.toNat + 9999) / 10 ^ 4 := by
  rw [UInt64.toNat_div, add_toNat h]
  rfl

/- An accepted tier keeps Core's rules: a new position survives one step of the price, and the maintenance margin pays for
five steps in a row and the fee of a liquidation. After one more step the margin of a side and what it lost are together not
more than 75 / 64 of the initial margin, which is what 15 / 16 of the vault's target are made of. The limits for the users'
longs and shorts are at most 5% of the coins that the curve still has. -/
theorem tierOk_ok {im mm liq step maxLong maxShort : UInt64}
    (h : tierOk im mm liq step maxLong maxShort s = .ok () s') :
    let five := 5 * step.toNat + (12 * step.toNat ^ 2 + 9999) / 10 ^ 4
    1 ≤ step.toNat ∧ step.toNat ≤ 1000 ∧ mm.toNat + step.toNat ≤ im.toNat ∧ im.toNat ≤ 10 ^ 4 ∧
    five + liq.toNat + (liq.toNat * five + 9999) / 10 ^ 4 ≤ mm.toNat ∧
    64 * (((10 ^ 4 + step.toNat) * (im.toNat + 20) + 9999) / 10 ^ 4 + step.toNat) ≤ 75 * im.toNat ∧
    1 ≤ maxLong.toNat ∧ maxLong.toNat ≤ 500 ∧ 1 ≤ maxShort.toNat ∧ maxShort.toNat ≤ 500 ∧ s' = s := by
  intro five
  have hdef : five = 5 * step.toNat + (12 * step.toNat ^ 2 + 9999) / 10 ^ 4 := rfl
  clear_value five
  unfold tierOk at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc1, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hc2, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hc3, rfl⟩ := require_ok h3
  obtain ⟨hc4, rfl⟩ := require_ok k3
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_toNat, UInt64.reduceToNat] at hc1 hc2 hc3 hc4
  obtain ⟨⟨⟨⟨hstep, hstep'⟩, him⟩, hmm⟩, hliq⟩ := hc1
  have hsquare : step.toNat ^ 2 ≤ 1000 ^ 2 := Nat.pow_le_pow_left hstep' 2
  have e1 : (step * step).toNat = step.toNat ^ 2 := by
    rw [Nat.pow_two] at hsquare ⊢
    exact mul_toNat (by omega)
  have e2 : (12 * (step * step)).toNat = 12 * step.toNat ^ 2 := by
    rw [← e1] at hsquare ⊢
    exact mul_toNat (show 12 * (step * step).toNat < 2 ^ 64 by omega)
  have e3 := bpsUp_toNat (w := 12 * (step * step)) (by omega)
  have e4 : (5 * step).toNat = 5 * step.toNat := mul_toNat (show 5 * step.toNat < 2 ^ 64 by omega)
  have hfive : (5 * step + (12 * (step * step) + 9999) / 10000).toNat = five := by
    rw [add_toNat (by omega), e4, e3, e2, hdef]
  generalize 5 * step + (12 * (step * step) + 9999) / 10000 = w at hc2 hfive
  have hproduct : liq.toNat * five ≤ 10 ^ 4 * 6201 := Nat.mul_le_mul (by omega) (by omega)
  have e5 : (liq * w).toNat = liq.toNat * five := by rw [mul_toNat (by rw [hfive]; omega), hfive]
  have e6 := bpsUp_toNat (w := liq * w) (by omega)
  have e7 : (w + liq).toNat = five + liq.toNat := by rw [add_toNat (by omega), hfive]
  have e8 : (w + liq + (liq * w + 9999) / 10000).toNat = five + liq.toNat + (liq.toNat * five + 9999) / 10 ^ 4 := by
    rw [add_toNat (by omega), e7, e6, e5]
  have e9 : (mm + step).toNat = mm.toNat + step.toNat := add_toNat (by omega)
  rw [e8, e9] at hc2
  have f1 : (10000 + step).toNat = 10 ^ 4 + step.toNat := add_toNat (show 10 ^ 4 + step.toNat < 2 ^ 64 by omega)
  have f2 : (im + 20).toNat = im.toNat + 20 := add_toNat (show im.toNat + 20 < 2 ^ 64 by omega)
  have hafter : (10 ^ 4 + step.toNat) * (im.toNat + 20) ≤ 11000 * 10020 := Nat.mul_le_mul (by omega) (by omega)
  have f3 : ((10000 + step) * (im + 20)).toNat = (10 ^ 4 + step.toNat) * (im.toNat + 20) := by
    rw [mul_toNat (by rw [f1, f2]; omega), f1, f2]
  have f4 := bpsUp_toNat (w := (10000 + step) * (im + 20)) (by omega)
  rw [f3] at f4
  generalize ((10000 + step) * (im + 20) + 9999) / 10000 = after at hc3 f4
  have f5 : (after + step).toNat = after.toNat + step.toNat := add_toNat (by omega)
  have f6 : (64 * (after + step)).toNat = 64 * (after + step).toNat :=
    mul_toNat (show 64 * (after + step).toNat < 2 ^ 64 by omega)
  have f7 : (75 * im).toNat = 75 * im.toNat := mul_toNat (show 75 * im.toNat < 2 ^ 64 by omega)
  rw [f6, f7, f5, f4] at hc3
  exact ⟨hstep, hstep', hc2.1, him, hc2.2, hc3, hc4.1.1.1, hc4.1.1.2, hc4.1.2, hc4.2, rfl⟩

/- Accepted terms of a curve place every coin of the supply, and keep enough coins for a pool that starts at the last price
of the curve. `raise` is the money that the sale brings. The first price is at least 10 ^ 4, so one bps of it is one unit or
more. -/
theorem curveOk_ok {x0 y0 sale lp stock : UInt64} (h : curveOk x0 y0 sale lp stock s = .ok () s') :
    let left := y0.toNat - sale.toNat
    let raise := x0.toNat * sale.toNat / left
    10 ^ 6 ≤ x0.toNat ∧ x0.toNat ≤ 10 ^ 15 ∧ sale.toNat < y0.toNat ∧ y0.toNat ≤ 10 ^ 16 ∧
    0 < sale.toNat ∧ 0 < lp.toNat ∧ 0 < stock.toNat ∧ sale.toNat + lp.toNat + stock.toNat = 10 ^ 15 ∧
    10 ^ 6 ≤ raise * left / (x0.toNat + raise) ∧ raise * left / (x0.toNat + raise) ≤ lp.toNat ∧
    10 ^ 4 ≤ priceAt x0.toNat y0.toNat ∧ s' = s := by
  unfold curveOk at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc1, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hc2, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hc3, rfl⟩ := require_ok h3
  obtain ⟨raise, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, hraise, rfl⟩ := fl_ok h4
  obtain ⟨sum, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h5
  obtain ⟨fits, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨_, hfits, rfl⟩ := fl_ok h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hc4, rfl⟩ := require_ok h7
  obtain ⟨first, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hc5, hs⟩ := require_ok k8
  have all15 : supply.toNat = 10 ^ 15 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_toNat, lt_toNat, all15, UInt64.reduceToNat] at hc1 hc2 hc4 hc5
  obtain ⟨⟨⟨hx0, hx0'⟩, hsale⟩, hy0⟩ := hc1
  obtain ⟨⟨⟨⟨⟨hsale0, hsale1⟩, hlp0⟩, hlp1⟩, hstock0⟩, hstock1⟩ := hc2
  have hall : sale.toNat + lp.toNat + stock.toNat = 10 ^ 15 := by
    rw [← all15, ← beq_iff_eq.mp hc3, add_toNat (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
  have hleft := sub_toNat (a := y0) (b := sale) (by omega)
  rw [hleft] at hraise hfits
  rw [hfits, hsum, hraise] at hc4
  obtain ⟨hfirst, rfl⟩ := price_ok h8 (by omega)
  rw [hfirst] at hc5
  exact ⟨hx0, hx0', hsale, hy0, hsale0, hlp0, hstock0, hall, hc4.1, hc4.2, hc5, hs⟩

/- Accepted fees: a spot trade costs between 0.1% and 5%, but at least `minFee` of at most ten cents, the spread is at most
2%, and the shares of the fee and of the spread are never more than the whole. -/
theorem feesOk_ok {feeBps vaultBps creatorBps minFee spread spreadCreator spreadProtocol : UInt64}
    (h : feesOk feeBps vaultBps creatorBps minFee spread spreadCreator spreadProtocol s = .ok () s') :
    10 ≤ feeBps.toNat ∧ feeBps.toNat ≤ 500 ∧ vaultBps.toNat + creatorBps.toNat ≤ 10 ^ 4 ∧
    1 ≤ minFee.toNat ∧ minFee.toNat ≤ 100000 ∧ spread.toNat ≤ 200 ∧
    spreadCreator.toNat + spreadProtocol.toNat ≤ 10 ^ 4 ∧ s' = s := by
  unfold feesOk at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc1, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hc2, rfl⟩ := require_ok h2
  obtain ⟨hc3, rfl⟩ := require_ok k2
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_toNat, UInt64.reduceToNat] at hc1 hc2 hc3
  rw [add_toNat (by omega)] at hc2 hc3
  exact ⟨hc1.1.1.1.1, hc1.1.1.1.2, hc2.2, hc1.1.1.2, hc1.1.2, hc1.2, hc3.2, rfl⟩

/-! ## What always stays in the vault (I7)

`usdc` is the money in the vault and `owed` the part of it that belongs to the creator and the protocol. -/

/- Three quarters of the claim, rounded down, always stay in the vault. -/
theorem keptOf_ok {claim kept : UInt64} (h : keptOf claim s = .ok kept s') : kept.toNat = claim.toNat * 3 / 4 ∧ s' = s := by
  obtain ⟨_, hkept, hs⟩ := fl_ok h
  exact ⟨hkept, hs⟩

/- A payment of `a` to Core out of the vault's spare money leaves in the vault what is owed and three quarters of the claim. If
nothing is spare, nothing is paid. -/
theorem spare_keeps {claim kept usdc owed keep a : UInt64} {s1 s1' : SvmState} (h : keptOf claim s = .ok kept s')
    (hkeep : checkedAdd64 owed kept s1 = .ok keep s1') (ha : a.toNat ≤ (minus usdc keep).toNat) :
    a.toNat = 0 ∨ owed.toNat + claim.toNat * 3 / 4 + a.toNat ≤ usdc.toNat := by
  obtain ⟨hkept, _⟩ := keptOf_ok h
  obtain ⟨hsum, _, _⟩ := checkedAdd64_ok hkeep
  rw [minus_toNat] at ha
  omega

/- When the creator or the protocol is paid `a`, three quarters of the claim stay for the holders too. -/
theorem payOwed_keeps {claim kept usdc a : UInt64} (h : keptOf claim s = .ok kept s')
    (ha : a.toNat ≤ (minus usdc kept).toNat) : a.toNat = 0 ∨ claim.toNat * 3 / 4 + a.toNat ≤ usdc.toNat := by
  obtain ⟨hkept, _⟩ := keptOf_ok h
  rw [minus_toNat] at ha
  omega

end Pad.Proofs
