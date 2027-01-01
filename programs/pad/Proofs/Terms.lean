import Proofs.Price

/-!
# The terms of a config, and the money that always stays (SPEC 6.1 and 6.2)

The checks of a config use sums and products of words, which could wrap. These theorems say that they do not: a config that is
accepted keeps the rules of SPEC 6.2 on unbounded numbers. The rules for the margins contain those of Percolator Core for a new
market. So Core takes the terms of every coin, and the limits, the fees and the spread are inside the bounds of SPEC. With the pace of
the price they also say how long a position lives that has only its maintenance margin left: a long 48 slots or more, a short 38 or more.

The last part is about the money in the vault (I7). What waits for Raydium stays there, whoever is paid: Core, a seller, the creator or the
protocol. And what goes to Core, to the creator or to the protocol leaves three quarters of the claim there.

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

/- An accepted tier keeps Core's rules: no margin is more than 100%, a new position survives one step of the price, and the maintenance
margin pays for five steps in a row and the fee of a liquidation. After one more step the margin of a side and what it lost are together
not more than 75 / 64 of the initial margin, which is what 15 / 16 of the vault's target are made of. This needs no check of its own. The
maintenance margin is between a half and three fifths of the initial one: so the band `im - mm`, in which Core asks for no more margin, is
not wider than it, and not smaller than two thirds of it. The maintenance margin is twelve steps of the price or more. Nobody gets more
than 5x, and the limits for the users' longs and shorts are at most 3% of the coins that they are a share of. -/
theorem tierOk_ok {im mm liq step maxLong maxShort : UInt64}
    (h : tierOk im mm liq step maxLong maxShort s = .ok () s') :
    let five := 5 * step.toNat + (12 * step.toNat ^ 2 + 9999) / 10 ^ 4
    1 ≤ step.toNat ∧ step.toNat ≤ 1000 ∧ mm.toNat + step.toNat ≤ im.toNat ∧ 2000 ≤ im.toNat ∧ im.toNat ≤ 10 ^ 4 ∧
    five + liq.toNat + (liq.toNat * five + 9999) / 10 ^ 4 ≤ mm.toNat ∧
    64 * (((10 ^ 4 + step.toNat) * (im.toNat + 20) + 9999) / 10 ^ 4 + step.toNat) ≤ 75 * im.toNat ∧ im.toNat ≤ 2 * mm.toNat ∧
    5 * mm.toNat ≤ 3 * im.toNat ∧ 12 * step.toNat ≤ mm.toNat ∧ liq.toNat ≤ mm.toNat ∧
    1 ≤ maxLong.toNat ∧ maxLong.toNat ≤ 300 ∧ 1 ≤ maxShort.toNat ∧ maxShort.toNat ≤ 300 ∧ s' = s := by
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
  obtain ⟨⟨⟨⟨hleast, him⟩, hmm⟩, hhalf⟩, hfifths⟩ := hc1
  obtain ⟨⟨⟨hstep, hstep'⟩, htwelve⟩, hliq⟩ := hc2
  obtain ⟨⟨⟨hlong, hlong'⟩, hshort⟩, hshort'⟩ := hc4
  rw [show (2 * mm).toNat = 2 * mm.toNat from mul_toNat (show 2 * mm.toNat < 2 ^ 64 by omega)] at hhalf
  rw [show (5 * mm).toNat = 5 * mm.toNat from mul_toNat (show 5 * mm.toNat < 2 ^ 64 by omega),
    show (3 * im).toNat = 3 * im.toNat from mul_toNat (show 3 * im.toNat < 2 ^ 64 by omega)] at hfifths
  rw [show (12 * step).toNat = 12 * step.toNat from mul_toNat (show 12 * step.toNat < 2 ^ 64 by omega)] at htwelve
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
  generalize 5 * step + (12 * (step * step) + 9999) / 10000 = w at hc3 hfive
  have hproduct : liq.toNat * five ≤ 10 ^ 4 * 6201 := Nat.mul_le_mul (by omega) (by omega)
  have e5 : (liq * w).toNat = liq.toNat * five := by rw [mul_toNat (by rw [hfive]; omega), hfive]
  have e6 := bpsUp_toNat (w := liq * w) (by omega)
  have e7 : (w + liq).toNat = five + liq.toNat := by rw [add_toNat (by omega), hfive]
  have e8 : (w + liq + (liq * w + 9999) / 10000).toNat = five + liq.toNat + (liq.toNat * five + 9999) / 10 ^ 4 := by
    rw [add_toNat (by omega), e7, e6, e5]
  rw [e8] at hc3
  /- twelve steps are at most three fifths of the initial margin, so a step is at most a twentieth of it -/
  have hafter : 64 * (((10 ^ 4 + step.toNat) * (im.toNat + 20) + 9999) / 10 ^ 4 + step.toNat) ≤ 75 * im.toNat := by
    have hmost : step.toNat * im.toNat ≤ 500 * im.toNat := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.mul_add step.toNat]
    omega
  exact ⟨hstep, hstep', by omega, hleast, him, hc3, hafter, hhalf, hfifths, htwelve, hliq, hlong, hlong', hshort, hshort', rfl⟩

/- So each slot takes at most a 48th of the maintenance margin at the mark from a position, and no call takes more than a twelfth. -/
theorem tierOk_slot {im mm liq step maxLong maxShort exit mark passed held next : UInt64} {t t' : SvmState}
    (h : tierOk im mm liq step maxLong maxShort s = .ok () s') (hnext : nextPrice exit mark step passed held t = .ok next t')
    (hheld : held ≠ 0) :
    48 * (mark.toNat * 10 ^ 4) ≤ 48 * (next.toNat * 10 ^ 4) + mark.toNat * mm.toNat * min passed.toNat 4 ∧
    48 * (next.toNat * 10 ^ 4) ≤ 48 * (mark.toNat * 10 ^ 4) + mark.toNat * mm.toNat * min passed.toNat 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htwelve, -⟩ := tierOk_ok h
  obtain ⟨hdown, hup⟩ := nextPrice_slots hnext hheld
  have hle : 12 * (mark.toNat * (step.toNat * min passed.toNat 4)) ≤ mark.toNat * mm.toNat * min passed.toNat 4 := by
    rw [Nat.mul_left_comm, Nat.mul_assoc, ← Nat.mul_assoc 12]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htwelve)
  omega

/- A long that has no more than its maintenance margin at the price `p` has lost everything when the price has fallen by `mm` bps of `p`.
That takes 48 slots or more, whatever the price does on its way and however often somebody calls. -/
theorem tierOk_long {im mm liq step maxLong maxShort p q : UInt64} {n : Nat}
    (h : tierOk im mm liq step maxLong maxShort s = .ok () s') (walk : Walk step p q n) (hp : 0 < p.toNat)
    (hgone : q.toNat * 10 ^ 4 + p.toNat * mm.toNat ≤ p.toNat * 10 ^ 4) : 48 ≤ n := by
  obtain ⟨hstep, -, -, -, -, -, -, -, -, htwelve, -⟩ := tierOk_ok h
  have hfall := walk_falls walk
  have h1 := Nat.mul_le_mul_left p.toNat htwelve
  have h2 : p.toNat * (step.toNat * 48) ≤ p.toNat * (step.toNat * n) := by
    rw [show step.toNat * 48 = 4 * (12 * step.toNat) by omega, Nat.mul_left_comm]
    omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h2 hp) hstep

/- If `N` shares of the price, one after the other, are less than 48 of them at once, fewer than `N` are too. -/
private theorem fewer {d a b n N : Nat} (ha : d ≤ a) (hn : n ≤ N) (h : d * a ^ N < b * d ^ N) :
    d * a ^ n < b * d ^ n := by
  refine Nat.lt_of_not_le fun hle => Nat.not_le.mpr h ?_
  have hpow : d ^ (N - n) ≤ a ^ (N - n) := Nat.pow_le_pow_left ha _
  calc b * d ^ N = b * d ^ n * d ^ (N - n) := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hn]
    _ ≤ d * a ^ n * a ^ (N - n) := Nat.mul_le_mul hle hpow
    _ = d * a ^ N := by rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' hn]

/- For a short the shares are of a price that rises, so they add up to more than the sum. It has lost everything when the price has risen
by `mm` bps of `p`: that takes 38 slots or more, and 44 or more if a step is at most 2%. -/
theorem tierOk_short {im mm liq step maxLong maxShort p q : UInt64} {n : Nat}
    (h : tierOk im mm liq step maxLong maxShort s = .ok () s') (walk : Walk step p q n) (hp : 0 < p.toNat)
    (hgone : p.toNat * 10 ^ 4 + p.toNat * mm.toNat ≤ q.toNat * 10 ^ 4) : 38 ≤ n ∧ (step.toNat ≤ 200 → 44 ≤ n) := by
  obtain ⟨hstep, -, -, -, him, -, -, -, hfifths, htwelve, -⟩ := tierOk_ok h
  have hmax : step.toNat < 501 := by omega
  have hneed : p.toNat * (40000 + 48 * step.toNat) ≤ 40000 * q.toNat :=
    calc p.toNat * (40000 + 48 * step.toNat) ≤ p.toNat * (4 * (10 ^ 4 + mm.toNat)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (p.toNat * 10 ^ 4 + p.toNat * mm.toNat) := by rw [Nat.mul_left_comm, Nat.mul_add p.toNat]
      _ ≤ 4 * (q.toNat * 10 ^ 4) := Nat.mul_le_mul_left _ hgone
      _ = 40000 * q.toNat := by omega
  have hrise := walk_rises walk
  have key : (40000 + 48 * step.toNat) * 40000 ^ n ≤ 40000 * (40000 + step.toNat) ^ n := by
    refine Nat.le_of_mul_le_mul_left (c := p.toNat) ?_ hp
    calc p.toNat * ((40000 + 48 * step.toNat) * 40000 ^ n) = p.toNat * (40000 + 48 * step.toNat) * 40000 ^ n :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ 40000 * q.toNat * 40000 ^ n := Nat.mul_le_mul_right _ hneed
      _ = 40000 * (q.toNat * 40000 ^ n) := Nat.mul_assoc _ _ _
      _ ≤ 40000 * (p.toNat * (40000 + step.toNat) ^ n) := Nat.mul_le_mul_left _ hrise
      _ = p.toNat * (40000 * (40000 + step.toNat) ^ n) := Nat.mul_left_comm _ _ _
  refine ⟨Nat.lt_of_not_le fun hn => ?_, fun htwo => Nat.lt_of_not_le fun hn => ?_⟩
  · have hmost : ∀ r < 501, 0 < r → 40000 * (40000 + r) ^ 37 < (40000 + 48 * r) * 40000 ^ 37 := by decide +kernel
    exact Nat.not_le.mpr (fewer (Nat.le_add_right _ _) hn (hmost _ hmax hstep)) key
  · have hmost : ∀ r < 201, 0 < r → 40000 * (40000 + r) ^ 43 < (40000 + 48 * r) * 40000 ^ 43 := by decide +kernel
    exact Nat.not_le.mpr (fewer (Nat.le_add_right _ _) hn (hmost _ (Nat.lt_succ_of_le htwo) hstep)) key

/- Accepted terms of a curve place every coin of the supply, and keep enough coins for two pools that start at the last price of the curve:
`lp` for the coin's own, and `out` for the one on Raydium. `raise` is the money that the sale brings, and `fits` the coins that fit the
price with all of it. The kept coins are at most a ninth more than that. The first price is at least 10 ^ 4, so one bps of it is one lamport
or more. -/
theorem curveOk_ok {x0 y0 sale lp out stock : UInt64} (h : curveOk x0 y0 sale lp out stock s = .ok () s') :
    let left := y0.toNat - sale.toNat
    let raise := x0.toNat * sale.toNat / left
    let fits := raise * left / (x0.toNat + raise)
    10 ^ 6 ≤ x0.toNat ∧ x0.toNat ≤ 10 ^ 15 ∧ sale.toNat < y0.toNat ∧ y0.toNat ≤ 10 ^ 16 ∧
    0 < sale.toNat ∧ 10 ^ 6 ≤ lp.toNat ∧ 10 ^ 6 ≤ out.toNat ∧ 0 < stock.toNat ∧
    sale.toNat + lp.toNat + out.toNat + stock.toNat = 10 ^ 15 ∧ 10 ^ 6 ≤ fits ∧ fits ≤ lp.toNat + out.toNat ∧
    9 * (lp.toNat + out.toNat) ≤ 10 * fits ∧ 10 ^ 4 ≤ priceAt x0.toNat y0.toNat ∧ s' = s := by
  unfold curveOk at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc1, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hc2, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hc3, rfl⟩ := require_ok h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hc4, rfl⟩ := require_ok h4
  obtain ⟨raise, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, hraise, rfl⟩ := fl_ok h5
  obtain ⟨sum, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h6
  obtain ⟨fits, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨_, hfits, rfl⟩ := fl_ok h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hc5, rfl⟩ := require_ok h8
  obtain ⟨first, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hc6, hs⟩ := require_ok k9
  have all15 : supply.toNat = 10 ^ 15 := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_toNat, lt_toNat, all15, UInt64.reduceToNat] at hc1 hc2 hc3 hc5 hc6
  obtain ⟨⟨⟨hx0, hx0'⟩, hsale⟩, hy0⟩ := hc1
  obtain ⟨⟨⟨hsale0, hsale1⟩, hstock0⟩, hstock1⟩ := hc2
  obtain ⟨⟨⟨hlp0, hlp1⟩, hout0⟩, hout1⟩ := hc3
  have h1 : (sale + lp).toNat = sale.toNat + lp.toNat := add_toNat (by omega)
  have h2 : (sale + lp + out).toNat = sale.toNat + lp.toNat + out.toNat := by rw [add_toNat (by omega), h1]
  have hall : sale.toNat + lp.toNat + out.toNat + stock.toNat = 10 ^ 15 := by
    rw [← all15, ← beq_iff_eq.mp hc4, add_toNat (by omega), h2]
  have hleft := sub_toNat (a := y0) (b := sale) (by omega)
  have hboth : (lp + out).toNat = lp.toNat + out.toNat := add_toNat (by omega)
  rw [hboth] at hc5
  have hnine : (9 * (lp + out)).toNat = 9 * (lp + out).toNat := mul_toNat (show 9 * (lp + out).toNat < 2 ^ 64 by omega)
  have hten : (10 * fits).toNat = 10 * fits.toNat := mul_toNat (show 10 * fits.toNat < 2 ^ 64 by omega)
  rw [hnine, hten, hboth] at hc5
  rw [hleft] at hraise hfits
  rw [hfits, hsum, hraise] at hc5
  obtain ⟨hfirst, rfl⟩ := price_ok h9
  rw [hfirst] at hc6
  exact ⟨hx0, hx0', hsale, hy0, hsale0, hlp0, hout0, hstock0, hall, hc5.1.1, hc5.1.2, hc5.2, hc6, hs⟩

/- Accepted fees: a spot trade costs at most 5%, but at least `minFee` of at most 0.0001 SOL, and without the creator's part at least
0.5%. The spread is at most 2%, and the shares of the fee and of the spread are never more than the whole. -/
theorem feesOk_ok {feeBps vaultBps creatorBps minFee spread spreadCreator spreadProtocol : UInt64}
    (h : feesOk feeBps vaultBps creatorBps minFee spread spreadCreator spreadProtocol s = .ok () s') :
    50 * 10 ^ 4 ≤ feeBps.toNat * (10 ^ 4 - creatorBps.toNat) ∧ feeBps.toNat ≤ 500 ∧
    vaultBps.toNat + creatorBps.toNat ≤ 10 ^ 4 ∧
    1 ≤ minFee.toNat ∧ minFee.toNat ≤ 100000 ∧ spread.toNat ≤ 200 ∧
    spreadCreator.toNat + spreadProtocol.toNat ≤ 10 ^ 4 ∧ s' = s := by
  unfold feesOk at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc1, rfl⟩ := require_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hc2, rfl⟩ := require_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hleast, rfl⟩ := require_ok h3
  obtain ⟨hc3, rfl⟩ := require_ok k3
  simp only [Bool.and_eq_true, decide_eq_true_eq, le_toNat, UInt64.reduceToNat] at hc1 hc2 hleast hc3
  rw [add_toNat (by omega)] at hc2 hc3
  have hrest : (10000 - creatorBps).toNat = 10 ^ 4 - creatorBps.toNat :=
    sub_toNat (show creatorBps.toNat ≤ 10 ^ 4 by omega)
  have hproduct : feeBps.toNat * (10 ^ 4 - creatorBps.toNat) ≤ 500 * 10 ^ 4 := Nat.mul_le_mul (by omega) (by omega)
  rw [mul_toNat (by rw [hrest]; omega), hrest] at hleast
  exact ⟨hleast, hc1.1.1.1, hc2.2, hc1.1.1.2, hc1.1.2, hc1.2, hc3.2, rfl⟩

/-! ## What always stays in the vault (I7)

`sol` is the money in the vault, `fees` the part of it that belongs to the creator and the protocol, and `aside` the part that waits for
Raydium. -/

/- Three quarters of the claim, rounded down, always stay in the vault. -/
theorem keptOf_ok {claim kept : UInt64} (h : keptOf claim s = .ok kept s') : kept.toNat = claim.toNat * 3 / 4 ∧ s' = s := by
  obtain ⟨_, hkept, hs⟩ := fl_ok h
  exact ⟨hkept, hs⟩

/- A payment of `a` to Core out of the vault's spare money leaves in the vault what is owed, what waits for Raydium and three quarters of
the claim. If nothing is spare, nothing is paid. -/
theorem spare_keeps {claim kept sol fees aside owed keep a : UInt64} {s1 s1' s2 s2' : SvmState} (h : keptOf claim s = .ok kept s')
    (howed : checkedAdd64 fees aside s1 = .ok owed s1') (hkeep : checkedAdd64 owed kept s2 = .ok keep s2')
    (ha : a.toNat ≤ (minus sol keep).toNat) :
    a.toNat = 0 ∨ fees.toNat + aside.toNat + claim.toNat * 3 / 4 + a.toNat ≤ sol.toNat := by
  obtain ⟨hkept, _⟩ := keptOf_ok h
  obtain ⟨hall, _, _⟩ := checkedAdd64_ok howed
  obtain ⟨hsum, _, _⟩ := checkedAdd64_ok hkeep
  rw [minus_toNat] at ha
  omega

/- When the creator or the protocol is paid `a`, three quarters of the claim stay for the holders, and what waits for Raydium stays too. -/
theorem payOwed_keeps {claim kept sol aside stays a : UInt64} {s1 s1' : SvmState} (h : keptOf claim s = .ok kept s')
    (hstays : checkedAdd64 kept aside s1 = .ok stays s1') (ha : a.toNat ≤ (minus sol stays).toNat) :
    a.toNat = 0 ∨ claim.toNat * 3 / 4 + aside.toNat + a.toNat ≤ sol.toNat := by
  obtain ⟨hkept, _⟩ := keptOf_ok h
  obtain ⟨hsum, _, _⟩ := checkedAdd64_ok hstays
  rw [minus_toNat] at ha
  omega

/- A seller is paid from the rest of the vault, without what waits for Raydium. -/
theorem sell_keeps {sol aside paid : UInt64} (h : paid ≤ minus sol aside) :
    paid.toNat = 0 ∨ aside.toNat + paid.toNat ≤ sol.toNat := by
  rw [le_toNat, minus_toNat] at h
  omega

end Pad.Proofs
