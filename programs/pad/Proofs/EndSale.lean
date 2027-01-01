import Proofs.Curve
import Proofs.Fund

/-!
# The end of the sale (SPEC 6.6)

The buy of the last coins calls `endSale`. It divides the money that the sale has brought. One part waits for the move to Raydium (`aside`),
with as many coins as it buys at the last price (`out`). The rest opens the coin's own pool at once, with coins that were kept for that
(`lp`). This file says what `endSale` does to the coin account:

1. What it writes, as formulas on the numbers that it finds.
2. No lamport and no coin is lost or made.
3. Both parts have the price at which the sale ended.
4. With terms that `curveOk` accepts, there is money in both parts, and at least nine tenths of the kept coins are used.
5. It cannot fail with such terms. So it never stands in the way of the last buy.
6. The holders can claim no more than the money of the coin's own pool, and the vault can pay that, what waits, and the fees that it owes.
7. All of this is about the whole buy: it runs `endSale` with these numbers before anybody pays.

`x` and `y` are the curve after the last buy: the money with the virtual one (`x0`), and the coins that are left, which were kept for the
two pools.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. What the end of the sale writes -/

/- The part of the sale's money that waits for Raydium is the part `out / (lp + out)` of it, rounded down. -/
theorem partFor_ok {x x0 lp out money : UInt64} (h : partFor x x0 lp out s = .ok money s') :
    x0.toNat ≤ x.toNat ∧ 0 < lp.toNat + out.toNat ∧
    money.toNat = (x.toNat - x0.toNat) * out.toNat / (lp.toNat + out.toNat) ∧ s' = s := by
  unfold partFor at h
  obtain ⟨real, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hreal, hle, rfl⟩ := checkedSub64_ok h1
  obtain ⟨both, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hboth, _, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨hd, hmoney, rfl⟩ := fl_ok k2
  rw [hboth] at hd hmoney
  rw [hreal] at hmoney
  exact ⟨hle, hd, hmoney, rfl⟩

/- The coins that wait with it are as many as it buys at the last price, rounded down, but no more than were kept for Raydium. -/
theorem movedWith_ok {x y money out coins : UInt64} (h : movedWith x y money out s = .ok coins s') :
    0 < x.toNat ∧ coins.toNat = min out.toNat (money.toNat * y.toNat / x.toNat) ∧ s' = s := by
  unfold movedWith at h
  obtain ⟨fits, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hx, hfits, rfl⟩ := fl_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  rw [lesser_toNat, hfits]
  exact ⟨hx, rfl, rfl⟩

/- Two steps of the program, each with the numbers of the coin that it writes. -/
theorem InCoin.add {d : UInt64} {A B : List UInt64} {s1 s2 s3 : SvmState} (h1 : InCoin d A s1 s2) (h2 : InCoin d B s2 s3) :
    InCoin d (A ++ B) s1 s3 := fun a ha hp =>
  (h2 a ha fun p hq => hp p (List.mem_append.mpr (.inr hq))).trans (h1 a ha fun p hq => hp p (List.mem_append.mpr (.inl hq)))

/- Every other number of the coin is what it was. -/
theorem InCoin.get {d o : UInt64} {places : List UInt64} (h : InCoin d places s s')
    (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62)
    (ho : (o.toNat < 2 ^ 32 && places.all fun p => o.toNat + 8 ≤ p.toNat || p.toNat + 8 ≤ o.toNat) = true := by decide +kernel) :
    num s' d o = num s d o := runs_keep (calls := []) h hd (fun _ hc => absurd hc List.not_mem_nil) ho

/- Reading the clock writes none of them. -/
theorem clock_inCoin {d slot : UInt64} (h : getClockSlot s = .ok slot s') : InCoin d [] s s' := fun a ha _ => by
  have h1 := (clock_ok h).2 a 0 ha (by decide)
  rw [UInt64.add_zero] at h1
  exact h1

/- `zeroWords` with a count that is known is a row of stores. -/
private theorem zeros_next {d off n : UInt64} (hn : n ≠ 0) (h : CPI.zeroWords d off n s = .ok () s') :
    ∃ t, storeU64 d off 0 s = .ok () t ∧ CPI.zeroWords d (off + 8) (n - 1) t = .ok () s' := by
  rw [CPI.zeroWords, dite_eq_right (mt beq_iff_eq.mp hn)] at h
  obtain ⟨_, t, h1, h2⟩ := bind_ok h
  exact ⟨t, h1, h2⟩

private theorem zeros_end {d off : UInt64} (h : CPI.zeroWords d off 0 s = .ok () s') : s' = s := by
  rw [CPI.zeroWords, dite_eq_left (by decide)] at h
  exact (pure_ok h).2

private theorem store_slot {p off v : UInt64} (h : storeU64 p off v s = .ok () s') : s'.slot = s.slot := by
  cases h
  rfl

/- All that `endSale` writes, as formulas on the numbers that it finds. `real` is the money that the sale has brought, and `money` the part
of it that waits for Raydium. -/
theorem endSale_ok {d x y : UInt64} (h : endSale d x y s = .ok () s') (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) :
    let real := x.toNat - num s d Coin.x0
    let money := real * num s d Coin.out / (num s d Coin.lp + num s d Coin.out)
    num s d Coin.x0 ≤ x.toNat ∧ 0 < x.toNat ∧ 0 < num s d Coin.lp + num s d Coin.out ∧ money ≤ real ∧
    num s' d Coin.aside = money ∧ num s' d Coin.out = min (num s d Coin.out) (money * y.toNat / x.toNat) ∧
    num s' d Coin.x = real - money ∧ num s' d Coin.y = min (num s d Coin.lp) ((real - money) * y.toNat / x.toNat) ∧
    0 < num s' d Coin.y ∧
    num s' d Coin.stock = num s d Coin.stock + (num s d Coin.out - num s' d Coin.out) + (num s d Coin.lp - num s' d Coin.y) ∧
    num s' d Coin.x0 = 0 ∧ num s' d Coin.yEnd = 0 ∧ num s' d Coin.lp = 0 ∧ num s' d Coin.ended = s.slot.toNat ∧
    num s' d Coin.status = 2 ∧ InCoin d [Coin.x, Coin.y, Coin.stock, Coin.x0, Coin.yEnd, Coin.lp, Coin.out, Coin.aside, Coin.ended,
      Coin.status] s s' := by
  intro real money
  have hd' : d.toNat < 2 ^ 63 := by omega
  unfold endSale at h
  obtain ⟨x0, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hx0, e1⟩ := load_num h1
  subst e1
  obtain ⟨lp, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hlp, e2⟩ := load_num h2
  subst e2
  obtain ⟨out, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hout, e3⟩ := load_num h3
  subst e3
  obtain ⟨part, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hle, hboth, hpart, e4⟩ := partFor_ok h4
  subst e4
  rw [← hx0, ← hlp, ← hout] at hpart
  rw [← hx0] at hle
  rw [← hlp, ← hout] at hboth
  have hpart : part.toNat = money := hpart
  obtain ⟨coins, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hx, hcoins, e5⟩ := movedWith_ok h5
  subst e5
  rw [← hout, hpart] at hcoins
  obtain ⟨there, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hthere, e6⟩ := load_num h6
  subst e6
  obtain ⟨stock, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hstock, _, e7⟩ := checkedAdd64_ok h7
  subst e7
  obtain ⟨gone, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hgone, _, e8⟩ := checkedAdd64_ok h8
  subst e8
  rw [← hx0, hpart] at hgone
  obtain ⟨c, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hgone', _, c1, c2, c3, c4, e9⟩ := openPool_ok h9
  subst e9
  have hmoney : money ≤ real := by
    have : money ≤ x.toNat - num s9 d Coin.x0 := by omega
    exact this
  have ereal : x.toNat - gone.toNat = real - money := by
    show _ = x.toNat - num s9 d Coin.x0 - money
    omega
  rw [ereal] at c1
  rw [ereal, ← hlp] at c2
  obtain ⟨_, t, g1, k10⟩ := bind_ok k9
  unfold putCurve at g1
  obtain ⟨_, t1, g2, m2⟩ := bind_ok g1
  obtain ⟨_, t2, g3, m3⟩ := bind_ok m2
  obtain ⟨w1, o1⟩ := store_ok g2 hd'
  obtain ⟨w2, o2⟩ := store_ok g3 hd'
  obtain ⟨w3, o3⟩ := store_ok m3 hd'
  obtain ⟨_, t3, g4, k11⟩ := bind_ok k10
  obtain ⟨t4, g5, m5⟩ := zeros_next (by decide) g4
  obtain ⟨t5, g6, m6⟩ := zeros_next (by decide) m5
  obtain ⟨t6, g7, m7⟩ := zeros_next (by decide) m6
  cases zeros_end m7
  obtain ⟨w4, o4⟩ := store_ok (off := Coin.x0) g5 hd'
  obtain ⟨w5, o5⟩ := store_ok (off := Coin.yEnd) g6 hd'
  obtain ⟨w6, o6⟩ := store_ok (off := Coin.lp) g7 hd'
  obtain ⟨_, t7, g8, k12⟩ := bind_ok k11
  obtain ⟨w7, o7⟩ := store_ok g8 hd'
  obtain ⟨_, t8, g9, k13⟩ := bind_ok k12
  obtain ⟨w8, o8⟩ := store_ok g9 hd'
  obtain ⟨slot, t9, g10, k14⟩ := bind_ok k13
  have o9 := clock_inCoin (d := d) g10
  obtain ⟨_, t10, g11, k15⟩ := bind_ok k14
  obtain ⟨w9, o10⟩ := store_ok g11 hd'
  obtain ⟨w10, o11⟩ := store_ok k15 hd'
  /- what every number is after the steps behind its own -/
  have r9 := (o10.inCoin (places := [Coin.ended])).add (o11.inCoin (places := [Coin.status]))
  have r8 := o9.add r9
  have r7 := (o8.inCoin (places := [Coin.aside])).add r8
  have r6 := (o7.inCoin (places := [Coin.out])).add r7
  have r5 := (o6.inCoin (places := [Coin.lp])).add r6
  have r4 := (o5.inCoin (places := [Coin.yEnd])).add r5
  have r3 := (o4.inCoin (places := [Coin.x0])).add r4
  have r2 := (o3.inCoin (places := [Coin.stock])).add r3
  have r1 := (o2.inCoin (places := [Coin.y])).add r2
  have hslot : slot = s9.slot := by
    rw [(clock_ok g10).1, store_slot g9, store_slot g8, store_slot g7, store_slot g6, store_slot g5, store_slot m3, store_slot g3,
      store_slot g2]
  have v1 := (r1.get hd (o := Coin.x)).trans w1
  have v2 := (r2.get hd (o := Coin.y)).trans w2
  have v3 := (r3.get hd (o := Coin.stock)).trans w3
  have v4 := (r4.get hd (o := Coin.x0)).trans w4
  have v5 := (r5.get hd (o := Coin.yEnd)).trans w5
  have v6 := (r6.get hd (o := Coin.lp)).trans w6
  have v7 := (r7.get hd (o := Coin.out)).trans w7
  have v8 := (r8.get hd (o := Coin.aside)).trans w8
  have v9 := (o11.get hd' (o := Coin.ended)).trans w9
  rw [hslot] at v9
  have hcoins' : coins.toNat ≤ out.toNat := by omega
  rw [sub_toNat hcoins', ← hthere, ← hout] at hstock
  refine ⟨hle, hx, hboth, hmoney, v8.trans hpart, v7.trans hcoins, v1.trans c1, v2.trans c2, by rw [v2]; exact c3, ?_, v4, v5, v6, v9, w10,
    (o1.inCoin (places := [Coin.x])).add r1⟩
  rw [v3, c4, hstock, v7, v2, ← hlp]
  omega

/-! ## 2. Nothing is lost -/

/- All of the money that the sale has brought is still there. A part of it waits for Raydium, in the same ratio as the coins that were kept
for that pool, rounded down. The rest opens the coin's own pool. -/
theorem endSale_money {d x y : UInt64} (h : endSale d x y s = .ok () s') (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) :
    num s' d Coin.aside + num s' d Coin.x = x.toNat - num s d Coin.x0 ∧
    num s' d Coin.aside = (x.toNat - num s d Coin.x0) * num s d Coin.out / (num s d Coin.lp + num s d Coin.out) := by
  obtain ⟨_, _, _, hle, ha, _, hx, _⟩ := endSale_ok h hd
  exact ⟨by omega, ha⟩

/- No coin appears and none is lost. Those that do not fit into one of the two pools at the last price belong to the vault. -/
theorem endSale_kept {d x y : UInt64} (h : endSale d x y s = .ok () s') (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) :
    kept (num s' d Coin.y) (num s' d Coin.yEnd) (num s' d Coin.lp) (num s' d Coin.out) (num s' d Coin.stock) =
      num s d Coin.lp + num s d Coin.out + num s d Coin.stock := by
  obtain ⟨_, _, _, _, _, hout, _, hy, _, hstock, _, hyEnd, hlp, _⟩ := endSale_ok h hd
  unfold kept
  omega

/-! ## 3. Both parts have the price at which the sale ended

A coin costs `x / y` at the end of the sale. That `money` buys `n` coins at this price, rounded down, is written
`n * x ≤ money * y < (n + 1) * x`. So no pool gets more coins for its money than the last buyer. -/

private theorem fits_price {n most money x y : Nat} (hx : 0 < x) (hn : n = min most (money * y / x)) :
    n * x ≤ money * y ∧ (money * y < (n + 1) * x ∨ n = most) := by
  obtain ⟨h1, h2⟩ := floor_bounds (money * y) x hx
  rcases Nat.le_total most (money * y / x) with h | h
  · rw [Nat.min_eq_left h] at hn
    exact ⟨hn ▸ Nat.le_trans (Nat.mul_le_mul_right x h) h1, .inr hn⟩
  · rw [Nat.min_eq_right h] at hn
    exact ⟨hn ▸ h1, .inl (hn ▸ h2)⟩

/- The money and the coins that wait for Raydium have the last price of the sale, and so do those that open the coin's own pool. A pool has
fewer coins only if all that were kept for it are in it. Then a coin costs more there. -/
theorem endSale_price {d x y : UInt64} (h : endSale d x y s = .ok () s') (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) :
    num s' d Coin.out * x.toNat ≤ num s' d Coin.aside * y.toNat ∧
    (num s' d Coin.aside * y.toNat < (num s' d Coin.out + 1) * x.toNat ∨ num s' d Coin.out = num s d Coin.out) ∧
    num s' d Coin.y * x.toNat ≤ num s' d Coin.x * y.toNat ∧
    (num s' d Coin.x * y.toNat < (num s' d Coin.y + 1) * x.toNat ∨ num s' d Coin.y = num s d Coin.lp) := by
  obtain ⟨_, hpos, _, _, ha, hout, hx, hy, _⟩ := endSale_ok h hd
  rw [← ha] at hout hx hy
  rw [← hx] at hy
  obtain ⟨h1, h2⟩ := fits_price hpos hout
  obtain ⟨h3, h4⟩ := fits_price hpos hy
  exact ⟨h1, h2, h3, h4⟩

private theorem share_most {real part all x y : Nat} (hall : 0 < all) (h : real * y ≤ all * x) : real * part / all * y ≤ part * x := by
  refine Nat.le_of_mul_le_mul_right ?_ hall
  calc real * part / all * y * all = real * part / all * all * y := Nat.mul_right_comm _ _ _
    _ ≤ real * part * y := Nat.mul_le_mul_right y (Nat.div_mul_le_self _ _)
    _ = part * (real * y) := by ac_rfl
    _ ≤ part * (all * x) := Nat.mul_le_mul_left part h
    _ = part * x * all := by ac_rfl

/- If all of the money buys no more coins at the last price than were kept for both pools, neither runs short: both open at the last price,
and the error is less than one lamport or one base unit of a coin. -/
theorem endSale_same_price {d x y : UInt64} (h : endSale d x y s = .ok () s') (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62)
    (hall : (x.toNat - num s d Coin.x0) * y.toNat ≤ (num s d Coin.lp + num s d Coin.out) * x.toNat) :
    num s' d Coin.aside * y.toNat < (num s' d Coin.out + 1) * x.toNat ∧
    num s' d Coin.x * y.toNat < num s' d Coin.y * x.toNat + max x.toNat y.toNat := by
  obtain ⟨_, hpos, hboth, hle, ha, hout, hx, hy, _⟩ := endSale_ok h hd
  obtain ⟨_, _, h3, h4⟩ := endSale_price h hd
  constructor
  · have hfits := share_most (part := num s d Coin.out) hboth hall
    rw [← ha] at hfits hout
    rw [Nat.min_eq_right ((Nat.div_le_iff_le_mul_add_pred hpos).mpr (by rw [Nat.mul_comm x.toNat]; omega))] at hout
    rw [hout]
    exact (floor_bounds _ _ hpos).2
  · rcases h4 with h4 | h4
    · rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    · rw [h4]
      /- the rest is the share of `lp`, rounded up -/
      have hpart := (floor_bounds ((x.toNat - num s d Coin.x0) * num s d Coin.out) _ hboth).2
      rw [← ha] at hpart hx
      have hrest : num s' d Coin.x * (num s d Coin.lp + num s d Coin.out) <
          (x.toNat - num s d Coin.x0) * num s d Coin.lp + (num s d Coin.lp + num s d Coin.out) := by
        rw [hx, Nat.sub_mul, Nat.mul_add]
        rw [Nat.add_mul, Nat.one_mul] at hpart
        omega
      generalize x.toNat - num s d Coin.x0 = real at *
      generalize num s d Coin.lp + num s d Coin.out = all at *
      rcases Nat.eq_zero_or_pos y.toNat with hy0 | hy0
      · rw [hy0]
        omega
      have h5 : num s' d Coin.x * y.toNat * all < (num s d Coin.lp * x.toNat + y.toNat) * all :=
        calc num s' d Coin.x * y.toNat * all = num s' d Coin.x * all * y.toNat := Nat.mul_right_comm _ _ _
          _ < (real * num s d Coin.lp + all) * y.toNat := Nat.mul_lt_mul_of_pos_right hrest hy0
          _ = num s d Coin.lp * (real * y.toNat) + y.toNat * all := by rw [Nat.add_mul]; congr 1 <;> ac_rfl
          _ ≤ num s d Coin.lp * (all * x.toNat) + y.toNat * all := Nat.add_le_add_right (Nat.mul_le_mul_left _ hall) _
          _ = (num s d Coin.lp * x.toNat + y.toNat) * all := by rw [Nat.add_mul]; congr 1; ac_rfl
      have h6 := Nat.lt_of_mul_lt_mul_right h5
      omega

/-! ## 4. With accepted terms the kept coins are enough -/

/- The numbers that the coin at `d` has since its launch are accepted ones: `curveOk` takes them, with `y0` coins in the first reserve and
`sale` of them for sale. -/
def Accepted (s : SvmState) (d y0 sale : UInt64) : Prop :=
  ∃ (stock : UInt64) (t t' : SvmState),
    curveOk (s.readU64 (d + Coin.x0)) y0 sale (s.readU64 (d + Coin.lp)) (s.readU64 (d + Coin.out)) stock t = .ok () t'

/- The checks say that the planned money buys at least nine tenths of the kept coins at the last price. So it is with what was really
brought (`fits_all`), and then with each part of it, in the ratio of the coins. -/
private theorem fits_all {d x y y0 sale : UInt64} (hc : Accepted s d y0 sale) (hy : y.toNat = y0.toNat - sale.toNat)
    (hx : num s d Coin.x0 * y0.toNat ≤ x.toNat * y.toNat) :
    num s d Coin.x0 ≤ x.toNat ∧ 0 < x.toNat ∧ 0 < y.toNat ∧
    9 * (num s d Coin.lp + num s d Coin.out) * x.toNat ≤ 10 * ((x.toNat - num s d Coin.x0) * y.toNat) := by
  obtain ⟨_, _, _, hc⟩ := hc
  obtain ⟨h0, _, hsale, _, _, _, _, _, _, _, _, hnine, _, _⟩ := curveOk_ok hc
  rw [← hy] at hnine
  have hy0 : 0 < y.toNat := by omega
  obtain ⟨hle, hfits⟩ := pool_fits hy0 (by rw [show y.toNat + sale.toNat = y0.toNat by omega]; exact hx)
  have hpos : 0 < x.toNat := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) h0) hle
  refine ⟨hle, hpos, hy0, ?_⟩
  have h1 := Nat.mul_le_mul_right x.toNat (Nat.le_trans hnine (Nat.mul_le_mul_left 10 hfits))
  have h2 := Nat.div_mul_le_self ((x.toNat - num s d Coin.x0) * y.toNat) x.toNat
  refine Nat.le_trans h1 ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left 10 h2

private theorem share_fits {real x y all part money : Nat} (hpos : 0 < all) (hall : 9 * all * x ≤ 10 * (real * y))
    (hmoney : real * part ≤ money * all) : 9 * part * x ≤ 10 * (money * y) := by
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 9 * part * x * all = part * (9 * all * x) := by ac_rfl
    _ ≤ part * (10 * (real * y)) := Nat.mul_le_mul_left _ hall
    _ = 10 * y * (real * part) := by ac_rfl
    _ ≤ 10 * y * (money * all) := Nat.mul_le_mul_left _ hmoney
    _ = 10 * (money * y) * all := by ac_rfl

/- The first price is at least 10 ^ 4. So a lamport never buys more than one coin. -/
private theorem first_most {x0 y0 : Nat} (hpos : 0 < y0) (h : 10 ^ 4 ≤ priceAt x0 y0) : y0 ≤ 10 ^ 6 * x0 := by
  unfold priceAt at h
  rw [ite_eq_right (Nat.ne_of_gt hpos)] at h
  have h1 : 10 ^ 4 ≤ x0 * 10 ^ 10 / y0 := by omega
  have h2 := (Nat.le_div_iff_mul_le hpos).mp h1
  omega

private theorem most_coins {d y0 sale : UInt64} (hc : Accepted s d y0 sale) : y0.toNat ≤ 10 ^ 6 * num s d Coin.x0 := by
  obtain ⟨_, _, _, hc⟩ := hc
  obtain ⟨_, _, hsale, _, _, _, _, _, _, _, _, _, hfirst, _⟩ := curveOk_ok hc
  exact first_most (by omega) hfirst

/- At most a tenth of the coins that were kept for a pool goes to the vault. For the coin's own pool this is exact. For Raydium one coin
more may go there, because the money for it is rounded down. -/
theorem endSale_enough {d x y y0 sale : UInt64} (h : endSale d x y s = .ok () s')
    (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) (hc : Accepted s d y0 sale)
    (hy : y.toNat = y0.toNat - sale.toNat) (hx : num s d Coin.x0 * y0.toNat ≤ x.toNat * y.toNat) :
    9 * num s d Coin.lp / 10 ≤ num s' d Coin.y ∧ 10 * num s d Coin.out ≤ 10 * num s' d Coin.out + num s d Coin.out + 10 ^ 7 + 9 := by
  obtain ⟨hx0, hpos, hboth, hle, ha, _, hx', hy', _⟩ := endSale_ok h hd
  obtain ⟨_, _, _, hall⟩ := fits_all hc hy hx
  obtain ⟨_, hprice, _⟩ := endSale_price h hd
  have hcoin : y.toNat ≤ 10 ^ 6 * x.toNat := by
    have h1 := most_coins hc
    clear hall hprice ha hx' hy' hle
    omega
  rw [← ha] at hx' hy' hle
  have hpart := floor_bounds ((x.toNat - num s d Coin.x0) * num s d Coin.out) _ hboth
  rw [← ha] at hpart
  generalize x.toNat - num s d Coin.x0 = real at *
  constructor
  · have hrest : real * num s d Coin.lp ≤ (real - num s' d Coin.aside) * (num s d Coin.lp + num s d Coin.out) := by
      rw [Nat.sub_mul, Nat.mul_add]
      omega
    have h1 := share_fits hboth hall hrest
    have h2 := Nat.mul_le_mul_right x.toNat (Nat.div_mul_le_self (9 * num s d Coin.lp) 10)
    rw [Nat.mul_right_comm] at h2
    rw [hy', Nat.le_min, Nat.le_div_iff_mul_le hpos]
    exact ⟨by omega, by omega⟩
  · have h1 := share_fits hboth hall (Nat.le_of_lt hpart.2)
    clear hall ha hx' hy' hle hpart
    rcases hprice with h3 | h3
    · have h4 : 9 * num s d Coin.out * x.toNat < (10 * (num s' d Coin.out + 1) + 10 ^ 7) * x.toNat := by
        have e1 := Nat.succ_mul (num s' d Coin.aside) y.toNat
        have e2 := Nat.add_mul (10 * (num s' d Coin.out + 1)) (10 ^ 7) x.toNat
        have e3 := Nat.mul_assoc 10 (num s' d Coin.out + 1) x.toNat
        rw [Nat.succ_eq_add_one] at e1
        omega
      have h5 := Nat.lt_of_mul_lt_mul_right h4
      omega
    · omega

/- There is money in both parts. In the coin's own pool there always is. What waits for Raydium is 0 only if the sale has brought so little
that the share of `out` is less than one lamport. With accepted terms 1 SOL is enough for more than that. -/
theorem endSale_parts {d x y y0 sale : UInt64} (h : endSale d x y s = .ok () s') (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62)
    (hc : Accepted s d y0 sale) :
    0 < num s' d Coin.x ∧
    (0 < num s' d Coin.aside ↔ num s d Coin.lp + num s d Coin.out ≤ (x.toNat - num s d Coin.x0) * num s d Coin.out) ∧
    (10 ^ 9 ≤ x.toNat - num s d Coin.x0 → 0 < num s' d Coin.aside) := by
  obtain ⟨_, hpos, hboth, _, ha, _, _, _, hkept, _⟩ := endSale_ok h hd
  obtain ⟨_, _, hprice, _⟩ := endSale_price h hd
  have hiff : 0 < num s' d Coin.aside ↔ num s d Coin.lp + num s d Coin.out ≤ (x.toNat - num s d Coin.x0) * num s d Coin.out := by
    rw [ha, Nat.div_pos_iff]
    exact ⟨fun h => h.2, fun h => ⟨hboth, h⟩⟩
  refine ⟨Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos hkept hpos) hprice), hiff, fun hsol => hiff.mpr ?_⟩
  obtain ⟨_, _, _, hc⟩ := hc
  obtain ⟨_, _, _, _, _, _, hout, _, hall, _⟩ := curveOk_ok hc
  have h1 : 10 ^ 9 * 10 ^ 6 ≤ (x.toNat - num s d Coin.x0) * num s d Coin.out := Nat.mul_le_mul hsol hout
  refine Nat.le_trans ?_ h1
  unfold num
  omega

/-! ## 5. The end of the sale cannot fail -/

/- There is room on the stack for the runtime's record of the clock. At the start of the program 4096 bytes are free. -/
def HasRoom (s : SvmState) : Prop := 40 < s.stackSp.toNat ∧ s.stackSp.toNat ≤ ACC_MEM_LO.toNat ∧ s.stackSp.toNat % 8 = 0

/- One step that succeeds, and then the others. -/
private theorem runs {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α} {b : β} (h1 : m s = .ok a s1)
    (h2 : ∃ t, f a s1 = .ok b t) : ∃ t, (m >>= f) s = .ok b t := by
  rw [bind_apply, h1]
  exact h2

private theorem step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α} {r : SvmStep β} (h1 : m s = .ok a s1)
    (h2 : f a s1 = r) : (m >>= f) s = r := by
  rw [bind_apply, h1]
  exact h2

private theorem clock_runs (h : HasRoom s) : ∃ slot t, getClockSlot s = .ok slot t := by
  have lo : ACC_MEM_LO.toNat = 2 ^ 34 := rfl
  obtain ⟨h1, h2, h3⟩ := h
  rw [lo] at h2
  have e : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := sub_toNat (by rw [show (40 : UInt64).toNat = 40 from rfl]; omega)
  have hne : s.stackSp - 40 ≠ 0 := by
    intro h
    rw [h, show (0 : UInt64).toNat = 0 from rfl] at e
    omega
  obtain ⟨t, h4, _⟩ := (sysGetClock_spec (s.stackSp - 40) { s with stackSp := s.stackSp - 40 }).2 hne (by rw [e, lo]; omega)
    (by rw [e]; omega)
  have h5 : stackAlloc 40 s = .ok (s.stackSp - 40) { s with stackSp := s.stackSp - 40 } := rfl
  refine ⟨t.readU64 (s.stackSp - 40), t, ?_⟩
  simp only [getClockSlot, getClock, bind_apply, h5, h4, require_apply, rawLoadU64_apply, BEq.rfl, ite_true]

private theorem add_runs {a b : UInt64} {n : Nat} (hsum : a.toNat + b.toNat ≤ n) (hn : n < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s ∧ (a + b).toNat = a.toNat + b.toNat := by
  rw [checkedAdd64_eq, ite_eq_left (by omega)]
  exact ⟨rfl, add_toNat (by omega)⟩

private theorem sub_runs {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (checkedSub64 a b : SolanaM UInt64) s = .ok (a - b) s ∧ (a - b).toNat = a.toNat - b.toNat := by
  rw [checkedSub64_eq, ite_eq_left h]
  exact ⟨rfl, sub_toNat h⟩

private theorem fl_runs {a b d : UInt64} (hd : 0 < d.toNat) (h : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ q : UInt64, fl a b d s = .ok q s ∧ q.toNat = a.toNat * b.toNat / d.toNat := by
  refine ⟨UInt64.ofNat (a.toNat * b.toNat / d.toNat), ?_, UInt64.toNat_ofNat_of_lt' h⟩
  exact (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨hd, UInt64.toNat_ofNat_of_lt' h, rfl⟩

private theorem partFor_runs {x x0 lp out : UInt64} (hle : x0.toNat ≤ x.toNat) (hpos : 0 < lp.toNat + out.toNat)
    (hall : lp.toNat + out.toNat ≤ 10 ^ 15) : ∃ money, partFor x x0 lp out s = .ok money s := by
  obtain ⟨e1, v1⟩ := sub_runs (s := s) hle
  obtain ⟨e2, v2⟩ := add_runs (s := s) hall (by decide)
  have hmost : (x.toNat - x0.toNat) * out.toNat / (lp.toNat + out.toNat) ≤ x.toNat := Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm (lp.toNat + out.toNat)]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_left _ _))
  obtain ⟨money, e3, _⟩ := fl_runs (s := s) (a := x - x0) (b := out) (d := lp + out) (by rw [v2]; exact hpos)
    (by rw [v1, v2]; exact Nat.lt_of_le_of_lt hmost x.toNat_lt)
  exact ⟨money, step e1 (step e2 e3)⟩

private theorem movedWith_runs {x y money out : UInt64} (hpos : 0 < x.toNat) (hle : money.toNat ≤ x.toNat) :
    ∃ coins, movedWith x y money out s = .ok coins s := by
  have hmost : money.toNat * y.toNat / x.toNat ≤ y.toNat := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hle)
  obtain ⟨fits, e1, _⟩ := fl_runs (s := s) (a := money) (b := y) (d := x) hpos (Nat.lt_of_le_of_lt hmost y.toNat_lt)
  exact ⟨lesser out fits, step e1 rfl⟩

private theorem zeros_runs (d off : UInt64) : ∃ t, CPI.zeroWords d off 3 s = .ok () t ∧ t.stackSp = s.stackSp := by
  refine ⟨((s.writeU64 (d + off) 0).writeU64 (d + (off + 8)) 0).writeU64 (d + (off + 8 + 8)) 0, ?_, rfl⟩
  rw [CPI.zeroWords, dite_eq_right (by decide)]
  refine step rfl ?_
  rw [CPI.zeroWords, dite_eq_right (by decide)]
  refine step rfl ?_
  rw [CPI.zeroWords, dite_eq_right (by decide)]
  refine step rfl ?_
  rw [CPI.zeroWords, dite_eq_left (by decide)]
  rfl

/- The buy of the last coins never fails because of the end of the sale: nothing overflows, and the coin's own pool opens with coins. What
is asked is that the product of the curve did not fall since the launch (I3) and that no more coins are kept than there are (I2). -/
theorem endSale_succeeds {d x y y0 sale : UInt64} (hc : Accepted s d y0 sale) (hy : y.toNat = y0.toNat - sale.toNat)
    (hx : num s d Coin.x0 * y0.toNat ≤ x.toNat * y.toNat)
    (hsupply : num s d Coin.lp + num s d Coin.out + num s d Coin.stock ≤ 10 ^ 15) (hroom : HasRoom s) :
    ∃ t, endSale d x y s = .ok () t := by
  obtain ⟨hle, hpos, _, _⟩ := fits_all hc hy hx
  obtain ⟨stock0, t0, t0', hc⟩ := hc
  obtain ⟨_, _, _, _, _, hlp, hout, _, _, _, _, _, _, _⟩ := curveOk_ok hc
  have hboth : 0 < num s d Coin.lp + num s d Coin.out := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hlp (Nat.le_add_right _ _))
  obtain ⟨money, e1⟩ := partFor_runs (s := s) hle hboth (Nat.le_trans (Nat.le_add_right _ _) hsupply)
  obtain ⟨_, _, hmoney, _⟩ := partFor_ok e1
  have hpart : money.toNat ≤ x.toNat - num s d Coin.x0 := by
    rw [hmoney]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (_ + _)]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  obtain ⟨coins, e2⟩ := movedWith_runs (s := s) (x := x) (y := y) (money := money) (out := s.readU64 (d + Coin.out)) hpos
    (Nat.le_trans hpart (Nat.sub_le _ _))
  obtain ⟨_, hcoins, _⟩ := movedWith_ok e2
  have hcoins : coins.toNat ≤ num s d Coin.out := hcoins ▸ Nat.min_le_left _ _
  have hback := sub_toNat hcoins
  obtain ⟨e3, v3⟩ := add_runs (s := s) (a := s.readU64 (d + Coin.stock)) (b := s.readU64 (d + Coin.out) - coins) (n := 10 ^ 15)
    (by rw [hback]; unfold num at hsupply hcoins; omega) (by decide)
  obtain ⟨e4, v4⟩ := add_runs (s := s) (a := s.readU64 (d + Coin.x0)) (b := money) (n := x.toNat)
    (by unfold num at hpart hle; omega) x.toNat_lt
  obtain ⟨c, e5, _⟩ := openPool_succeeds hc hy hx (gone := s.readU64 (d + Coin.x0) + money)
    (stock := s.readU64 (d + Coin.stock) + (s.readU64 (d + Coin.out) - coins)) (by rw [v4, hmoney]) (by
      rw [v3, hback]
      unfold num at hsupply hcoins
      omega) s
  unfold endSale
  refine runs rfl (runs rfl (runs rfl (runs e1 (runs e2 (runs rfl (runs e3 (runs e4 (runs e5 (runs rfl ?_)))))))))
  obtain ⟨t1, e6, hsp⟩ := zeros_runs (s := ((s.writeU64 (d + Coin.x) c.x).writeU64 (d + Coin.y) c.y).writeU64 (d + Coin.stock) c.stock)
    d Coin.x0
  refine runs e6 (runs rfl (runs rfl ?_))
  obtain ⟨slot, t2, e7⟩ := clock_runs (s := (t1.writeU64 (d + Coin.out) coins).writeU64 (d + Coin.aside) money) (by
    unfold HasRoom
    rw [show ((t1.writeU64 (d + Coin.out) coins).writeU64 (d + Coin.aside) money).stackSp = s.stackSp from hsp]
    exact hroom)
  exact runs e7 (runs rfl ⟨_, rfl⟩)

/-! ## 6. What the holders can claim (I7)

`others` are the coins of all other people: neither for sale, nor kept for a pool, nor the vault's own. The claim is what they would get
together if all of them sold now. At the end of the sale `y` coins are left, and none is for sale. -/

/- What the last buyer pays covers what the claim gains by his coins. -/
private theorem claim_after_buy {x y used out others : Nat} (hout : out ≤ y) (hprice : x * y ≤ (x + used) * (y - out))
    (hpos : 0 < y + others) : (x + used) * (others + out) / (y - out + (others + out)) ≤ x * others / (y + others) + used := by
  obtain ⟨rest, rfl⟩ : ∃ rest, y = rest + out := ⟨y - out, by omega⟩
  rw [Nat.add_sub_cancel] at hprice ⊢
  rw [show rest + (others + out) = rest + out + others by omega, ← Nat.add_mul_div_right _ _ hpos]
  refine Nat.div_le_div_right ?_
  simp only [Nat.add_mul, Nat.mul_add] at hprice ⊢
  omega

/- More coins in other hands claim more, or the same. -/
private theorem claim_grows {x y h h' : Nat} (hle : h ≤ h') (hpos : 0 < y + h) : x * h / (y + h) ≤ x * h' / (y + h') := by
  have h1 := Nat.div_mul_le_self (x * h) (y + h)
  have h2 : x * h / (y + h) ≤ x := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right x (Nat.le_add_left _ _))
  generalize x * h / (y + h) = claim at h1 h2 ⊢
  obtain ⟨more, rfl⟩ : ∃ more, h' = h + more := ⟨h' - h, by omega⟩
  have h3 := Nat.mul_le_mul_right more h2
  have e1 := Nat.mul_add claim (y + h) more
  have e2 := Nat.mul_add x h more
  rw [Nat.le_div_iff_mul_le (by omega), ← Nat.add_assoc]
  omega

/- The claim on the coin's own pool and the money that waits for Raydium are together not more than the claim was on the curve. The
condition compares `x * y` with two parts. The first is what the product would be if the vault had its own coins of the launch and no
others, and if nothing had been rounded. The second is the product of the new pool. -/
private theorem claim_after_split {x0 x y money rest y' others : Nat} (hx : x = x0 + (money + rest)) (hy : y' ≤ y) (hpos : 0 < y' + others)
    (hmost : x * y ≤ x0 * (y + others) + rest * y') :
    money + rest * others / (y' + others) ≤ x * others / (y + others) := by
  have h1 := Nat.div_mul_le_self (rest * others) (y' + others)
  have h2 : rest * others / (y' + others) ≤ rest :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right rest (Nat.le_add_left _ _))
  generalize rest * others / (y' + others) = claim at h1 h2 ⊢
  obtain ⟨left, rfl⟩ : ∃ left, rest = claim + left := ⟨rest - claim, by omega⟩
  have h3 : (claim + left) * y' ≤ left * (y + others) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left left (Nat.add_le_add_right hy others))
    rw [Nat.add_mul claim left others, Nat.mul_add] at h1
    rw [Nat.add_mul, Nat.mul_add]
    omega
  rw [Nat.le_div_iff_mul_le (by omega)]
  subst hx
  have e1 : (x0 + (money + (claim + left))) * (y + others) =
      (x0 + (money + (claim + left))) * y + (x0 + (money + (claim + left))) * others := Nat.mul_add _ _ _
  have e2 : (x0 + (money + (claim + left))) * (y + others) = x0 * (y + others) + (money + claim) * (y + others) + left * (y + others) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  omega

/- After the sale the claim is at most the money of the coin's own pool. What waits for Raydium is not a part of it. Both together are not
more than the claim was on the curve, if the product of the new pool covers two things: the coins that the vault has gained since the launch
(bought for longs, or left by buyers), at the price `x0` for `y + others` coins, and what rounding has added to the product of the curve. -/
theorem endSale_claim {d x y claim : UInt64} {t : SvmState} (h : endSale d x y s = .ok () s')
    (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) (hc : claimNow d s' = .ok claim t) :
    let others := 10 ^ 15 - (num s d Coin.lp + num s d Coin.out + num s d Coin.stock)
    claim.toNat ≤ num s' d Coin.x ∧
    (x.toNat * y.toNat ≤ num s d Coin.x0 * (y.toNat + others) + num s' d Coin.x * num s' d Coin.y →
      num s' d Coin.aside + claim.toNat ≤ x.toNat * others / (y.toNat + others)) := by
  intro others
  obtain ⟨hclaim, _⟩ := claimNow_ok hc
  have hkept := endSale_kept h hd
  have hmoney := (endSale_money h hd).1
  obtain ⟨_, _, hprice, _⟩ := endSale_price h hd
  obtain ⟨hx0, hpos, _, _, _, _, _, _, hy, _⟩ := endSale_ok h hd
  have e : 10 ^ 15 - (num s' d Coin.y - num s' d Coin.yEnd) - (num s' d Coin.lp + num s' d Coin.out) - num s' d Coin.stock = others := by
    unfold kept at hkept
    omega
  rw [e] at hclaim
  have hle : num s' d Coin.y ≤ y.toNat := by
    refine Nat.le_of_mul_le_mul_right (Nat.le_trans hprice ?_) hpos
    rw [Nat.mul_comm y.toNat]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [hclaim]
  refine ⟨Nat.div_le_of_le_mul ?_, fun hmost => claim_after_split (by omega) hle (by omega) hmost⟩
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

/-! ## 7. The whole buy of the last coins -/

/- What `buy` does to the coin at `d` when somebody offers `amount` and takes the last coins of the sale. The curve takes `b.used` and gives
`b.out`. First the fee is booked (`t1`). Then the coins that the buyer leaves with the vault (`left`, for shorts that gain by his buy) go
into its stock (`t`). At last `endSale` gets the curve with his money and without his coins (`u`). -/
structure LastBuy (d amount : UInt64) (b : Bought) (fee left x y : UInt64) (s t1 t u : SvmState) : Prop where
  bought : spotBuy (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.yEnd)) (s.readU64 (d + Coin.status)) amount s =
    .ok b s
  last : b.last = 1
  booked : takeFee d b.used s = .ok fee t1
  leaves : left.toNat < b.out.toNat ∧ num t d Coin.stock = num t1 d Coin.stock + left.toNat ∧ OnlyAt d [Coin.stock] t1 t
  curve : x.toNat = num s d Coin.x + b.used.toNat ∧ y.toNat = num s d Coin.y - b.out.toNat
  ended : endSale d x y t = .ok () u

/- Every successful buy with `b.last = 1` is such a buy. When the user pays, all that `endSale` has written is in the coin account, and
since then only the count of the trades has changed. He pays what the curve takes, and the fee. -/
theorem lastBuy_ok {accs ix prog coin : UInt64} (h : buy accs ix prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : IsData (AccountView.dataPtr coin)) :
    let d := AccountView.dataPtr coin
    ∃ b : Bought, spotBuy (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.yEnd)) (s.readU64 (d + Coin.status))
        (s.readU64 (ix + 1)) s = .ok b s ∧
      (b.last = 1 → ∃ (fee left x y pay : UInt64) (t1 t u v z : SvmState), LastBuy d (s.readU64 (ix + 1)) b fee left x y s t1 t u ∧
        OnlyAt d [Coin.seq] u v ∧ pay.toNat = b.used.toNat + fee.toNat ∧ takeSol accs pay v = .ok () z) := by
  intro d
  obtain ⟨b, left, given, fee, stock, pay, t1, t, u, v, z, _, hb, _, hgiven, hsome, _, hfee, hstock, hstore, hend, hseq, hpay, htake, _⟩ :=
    buy_moves h hcoin hd
  refine ⟨b, hb, fun hlast => ?_⟩
  rw [ite_eq_left hlast] at hend
  obtain ⟨w1, o1⟩ := store_ok hstore hd.2
  have hsum : (s.readU64 (AccountView.dataPtr coin + Coin.x)).toNat + b.used.toNat < 2 ^ 64 := by
    have h1 := spotBuy_used hb
    unfold spotBuy at hb
    obtain ⟨_, _, h2, _⟩ := bind_ok hb
    have h3 := (checkedAdd64_ok h2).2.1
    omega
  have hbooked := ((takeFee_ok hfee hd.2).2.2.2.2.2.2).get hd.2 (o := Coin.stock)
  exact ⟨fee, left, _, _, pay, t1, t, u, v, z, ⟨hb, hlast, hfee, ⟨by omega, by rw [w1, hstock, hbooked], o1⟩,
    ⟨add_toNat hsum, sub_toNat (spotBuy_out hb)⟩, hend⟩, hseq, hpay, htake⟩

/- What the end of the sale finds of the coin is what was there before the buy, but for the stock, which has the coins that stay. -/
private theorem LastBuy.same {d amount fee left x y : UInt64} {b : Bought} {t1 t u : SvmState}
    (h : LastBuy d amount b fee left x y s t1 t u) (hd : d.toNat < 2 ^ 63) :
      num t d Coin.x0 = num s d Coin.x0 ∧ num t d Coin.lp = num s d Coin.lp ∧ num t d Coin.out = num s d Coin.out ∧
      num t d Coin.stock = num s d Coin.stock + left.toNat := by
  have ofee := (takeFee_ok h.booked hd).2.2.2.2.2.2
  obtain ⟨_, hstock, o⟩ := h.leaves
  exact ⟨(o.get hd).trans (ofee.get hd), (o.get hd).trans (ofee.get hd), (o.get hd).trans (ofee.get hd),
    by rw [hstock, ofee.get hd (o := Coin.stock)]⟩

/- The coin owes at most the fee more than before. -/
private theorem LastBuy.owed {d amount fee left x y : UInt64} {b : Bought} {t1 t u : SvmState}
    (h : LastBuy d amount b fee left x y s t1 t u) (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) :
    owed u d ≤ owed s d + fee.toNat := by
  have hd' : d.toNat < 2 ^ 63 := by omega
  obtain ⟨_, hparts, h1, h2, _⟩ := takeFee_ok h.booked hd'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, o2⟩ := endSale_ok h.ended hd
  obtain ⟨_, _, o1⟩ := h.leaves
  unfold Proofs.owed
  rw [o2.get hd (o := Coin.creatorOwed), o1.get hd' (o := Coin.creatorOwed), h1, o2.get hd (o := Coin.protocolOwed),
    o1.get hd' (o := Coin.protocolOwed), h2]
  clear o2 h1 h2
  omega

/- No coin appears and none is lost: what the coin vault has to hold falls by exactly the coins that the buyer gets. -/
theorem lastBuy_coins {d amount fee left x y : UInt64} {b : Bought} {t1 t u : SvmState} (h : LastBuy d amount b fee left x y s t1 t u)
    (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) :
    kept (num u d Coin.y) (num u d Coin.yEnd) (num u d Coin.lp) (num u d Coin.out) (num u d Coin.stock) + (b.out.toNat - left.toNat) =
      kept (num s d Coin.y) (num s d Coin.yEnd) (num s d Coin.lp) (num s d Coin.out) (num s d Coin.stock) := by
  obtain ⟨_, hlp, hout, hstock⟩ := h.same (by omega)
  have hleft := h.leaves.1
  have hend : num s d Coin.y - b.out.toNat = num s d Coin.yEnd := (spotBuy_last h.bought h.last).2
  have hle : b.out.toNat ≤ num s d Coin.y := spotBuy_out h.bought
  rw [endSale_kept h.ended hd, hlp, hout, hstock]
  unfold kept
  omega

/- The vault can still pay everybody after this buy. If all that it has (`money`, with what it gets back from Core) covered the fees that it
owes and the claim before, then this and what the buyer pays cover the fees, what waits for Raydium and the new claim. `hmost` is the
condition of `endSale_claim`. -/
theorem lastBuy_covered {d amount fee left x y before after : UInt64} {b : Bought} {t1 t u v w : SvmState}
    (h : LastBuy d amount b fee left x y s t1 t u) (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62)
    (hsupply : kept (num s d Coin.y) (num s d Coin.yEnd) (num s d Coin.lp) (num s d Coin.out) (num s d Coin.stock) ≤ 10 ^ 15)
    (hmost : x.toNat * y.toNat ≤ num t d Coin.x0 * (y.toNat + (10 ^ 15 - (num t d Coin.lp + num t d Coin.out + num t d Coin.stock))) +
      num u d Coin.x * num u d Coin.y)
    (hbefore : claimNow d s = .ok before v) (hafter : claimNow d u = .ok after w) {money : Nat}
    (hmoney : owed s d + before.toNat ≤ money) :
    owed u d + num u d Coin.aside + after.toNat ≤ money + (b.used.toNat + fee.toNat) := by
  have hd' : d.toNat < 2 ^ 63 := by omega
  have h1 := (endSale_claim h.ended hd hafter).2 hmost
  clear hmost
  have hfees := h.owed hd
  obtain ⟨_, hlp, hout, hstock⟩ := h.same hd'
  rw [hlp, hout, hstock] at h1
  have hleft := h.leaves.1
  have hproduct : num s d Coin.x * num s d Coin.y ≤ (num s d Coin.x + b.used.toNat) * (num s d Coin.y - b.out.toNat) :=
    spotBuy_product h.bought
  have hend : num s d Coin.y - b.out.toNat = num s d Coin.yEnd := (spotBuy_last h.bought h.last).2
  have hle : b.out.toNat ≤ num s d Coin.y := spotBuy_out h.bought
  obtain ⟨hx, hy⟩ := h.curve
  obtain ⟨hclaim, _⟩ := claimNow_ok hbefore
  unfold kept at hsupply
  have hpos : 0 < y.toNat := by
    rw [hy, hend]
    obtain ⟨_, _, _, hlast⟩ := spotBuy_ok h.bought
    split at hlast
    · exact hlast.1
    · exact absurd (hlast.2.2.symm.trans h.last) (by decide)
  /- the claim before the buy and what the buyer pays are not less than the claim right after it -/
  generalize hothers : 10 ^ 15 - (num s d Coin.y - num s d Coin.yEnd) - (num s d Coin.lp + num s d Coin.out) - num s d Coin.stock = others
    at hclaim
  have h2 := claim_after_buy (others := others) hle hproduct (by omega)
  have h3 := claim_grows (x := x.toNat) (y := y.toNat) (h' := others + b.out.toNat)
    (h := 10 ^ 15 - (num s d Coin.lp + num s d Coin.out + (num s d Coin.stock + left.toNat))) (by omega) (by omega)
  rw [← hx, ← hy, ← hclaim] at h2
  have h4 := Nat.le_trans h1 (Nat.le_trans h3 h2)
  calc owed u d + num u d Coin.aside + after.toNat = owed u d + (num u d Coin.aside + after.toNat) := Nat.add_assoc _ _ _
    _ ≤ owed s d + fee.toNat + (before.toNat + b.used.toNat) := Nat.add_le_add hfees h4
    _ = owed s d + before.toNat + (b.used.toNat + fee.toNat) := by ac_rfl
    _ ≤ money + (b.used.toNat + fee.toNat) := Nat.add_le_add_right hmoney _

end Pad.Proofs
