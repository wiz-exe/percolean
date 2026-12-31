import Proofs.CurveFormulas

/-!
# The quote: how much the vault takes, and at what price (SPEC 7)

A trader opens or closes a position against the vault, and in the same step the vault trades the coins for it on the curve.
This file says what every success of the functions behind it means:

1. A side that `means` allows has an initial margin that is not above the vault's money in Core, and there is no larger side of
   which this is true, up to ten million dollars.
2. A new position is never larger than asked, and stays within all limits. After it the vault has the initial margin of both
   sides of the users, which is at least what I8 asks for. A fill that only reduces a position is taken at any size, because
   no side grows, and I8 never asks for more then.
3. The trader's price is never better than the mark, nor better than the average price of the coins. So the vault pays for
   its coins no more, and gets for them no less, than they are worth at that price. The curve rounds to a whole base unit
   of USDC, and less than that is all that can be missing.
4. The vault is never long and short at the same time (I6).

A quantity is in size units: one is 10 ^ 4 base units of the coin. A price is what 10 ^ 6 size units cost. So `q` size units
are worth `q * price / 10 ^ 6` base units of USDC. The fair price of a fill is its price without the spread.

`floor(a b / d)` is written `a * b / d`, and `ceil(a b / d)` is written `(a * b + d - 1) / d`.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/- Constants of the program as natural numbers. -/
private theorem ten4 : (10000 : UInt64).toNat = 10 ^ 4 := rfl
private theorem ten10 : (10000000000 : UInt64).toNat = 10 ^ 10 := rfl

/-! ## 1. What the vault's money can carry -/

/- The contracts that the vault's money can carry are worth `money / (im + 20 bps)`, but at most ten million dollars. Money
below 100,000, the smallest margin, carries nothing. A tier has an `im` of at most 10 ^ 4, so `im + 20` does not wrap. -/
theorem means_ok {money im mark carry : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) :
    carry.toNat = (if money.toNat < 100000 then 0 else
      min (money.toNat * 10 ^ 4 / (im.toNat + 20)) (10 ^ 13) * 10 ^ 6 / mark.toNat) ∧
    (100000 ≤ money.toNat → 0 < mark.toNat) ∧ s' = s := by
  unfold means at h
  split at h <;> rename_i hm <;> rw [lt_toNat, show (100000 : UInt64).toNat = 100000 from rfl] at hm
  · obtain ⟨rfl, rfl⟩ := pure_ok h
    rw [ite_eq_left hm]
    exact ⟨rfl, fun hn => by omega, rfl⟩
  · obtain ⟨all, s1, h1, k1⟩ := bind_ok h
    obtain ⟨_, hall, rfl⟩ := fl_ok h1
    obtain ⟨hmark, hcarry, rfl⟩ := fl_ok k1
    rw [ten4, show (im + 20).toNat = im.toNat + 20 from add_toNat him] at hall
    rw [lesser_toNat, hall, show (10000000000000 : UInt64).toNat = 10 ^ 13 from rfl,
      show (1000000 : UInt64).toNat = 10 ^ 6 from rfl] at hcarry
    rw [ite_eq_right hm]
    exact ⟨hcarry, fun _ => hmark, rfl⟩

/- `part` base units of 10 ^ -4 are not more than `money` before the rounding exactly if they are not after it. -/
private theorem money_covers {part money : Nat} (hm : 100000 ≤ money) :
    max 100000 ((part + 9999) / 10 ^ 4) ≤ money ↔ part ≤ money * 10 ^ 4 := by
  omega

/- The vault's money covers the initial margin of every quantity that `means` allows. -/
theorem means_keeps {money im mark carry : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) {q : Nat} (hq : q ≤ carry.toNat) : margin q mark.toNat im.toNat ≤ money.toNat := by
  obtain ⟨hcarry, _⟩ := means_ok h him
  unfold margin
  split
  · exact Nat.zero_le _
  split at hcarry
  · omega
  · rename_i hm
    have h1 := Nat.mul_le_mul_right mark.toNat hq
    rw [hcarry] at h1
    have h2 := Nat.mul_le_mul_right (im.toNat + 20) (Nat.le_trans (worth_le.mpr (Nat.le_trans h1 (Nat.div_mul_le_self _ _)))
      (Nat.min_le_left _ _))
    exact (money_covers (Nat.not_lt.mp hm)).mpr (Nat.le_trans h2 (Nat.div_mul_le_self _ _))

/- The vault does not refuse more than it must: a quantity that is worth at most ten million dollars and whose initial margin
the vault's money covers is one that `means` allows. -/
theorem means_most {money im mark carry : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) {q : Nat} (hworth : worth q mark.toNat ≤ 10 ^ 13)
    (hq : margin q mark.toNat im.toNat ≤ money.toNat) : q ≤ carry.toNat := by
  obtain ⟨hcarry, hmark, _⟩ := means_ok h him
  unfold margin at hq
  split at hq
  · omega
  have hmoney : 100000 ≤ money.toNat := Nat.le_trans (Nat.le_max_left _ _) hq
  rw [ite_eq_right (Nat.not_lt.mpr hmoney)] at hcarry
  have h1 := (money_covers hmoney).mp hq
  rw [hcarry, Nat.le_div_iff_mul_le (hmark hmoney)]
  exact worth_le.mp (Nat.le_min.mpr ⟨(Nat.le_div_iff_mul_le (by omega)).mpr h1, hworth⟩)

/- What the money can carry counts only if it is enough for the side that the order does not open. If it is not, the vault
opens nothing. -/
theorem carries_ok (carry other : UInt64) :
    (carries carry other).toNat = if carry.toNat < other.toNat then 0 else carry.toNat := by
  unfold carries
  split <;> rename_i h <;> rw [lt_toNat] at h
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]

/- The other side is no reason to refuse an order while the vault has the initial margin of that side, up to ten million
dollars. I8 says that it has it while both sides of the users have contracts. -/
theorem carries_most {money im mark carry other : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) (hworth : worth other.toNat mark.toNat ≤ 10 ^ 13)
    (hother : margin other.toNat mark.toNat im.toNat ≤ money.toNat) : carries carry other = carry := by
  unfold carries
  rw [ite_eq_right]
  rw [lt_toNat, Nat.not_lt]
  exact means_most h him hworth hother

/-! ## 2. How much of an order the vault takes

`carry` is what `carries` gives for the order. -/

/- A new long is the smallest of what is asked, what the limits leave after the open longs, and what the curve can give
without its last coin. -/
theorem longSize_ok {asked y yEnd cap carry longs q : UInt64} (h : longSize asked y yEnd cap carry longs s = .ok q s') :
    yEnd.toNat ≤ y.toNat ∧
    q.toNat = min (min asked.toNat (min cap.toNat carry.toNat - longs.toNat)) ((y.toNat - yEnd.toNat - 1) / 10 ^ 4) ∧
    s' = s := by
  unfold longSize at h
  obtain ⟨left, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hleft, hend, rfl⟩ := checkedSub64_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  refine ⟨hend, ?_, rfl⟩
  rw [lesser_toNat, lesser_toNat, minus_toNat, lesser_toNat, UInt64.toNat_div, minus_toNat, hleft, ten4,
    show (1 : UInt64).toNat = 1 from rfl]

/- A trader never gets a larger long than he asked for. With it the longs of all users are within the limit of the coin and
within what the vault's money carries, and the curve has more coins for sale than the vault must buy for it. -/
theorem longSize_limits {asked y yEnd cap carry longs q : UInt64} (h : longSize asked y yEnd cap carry longs s = .ok q s') :
    q.toNat ≤ asked.toNat ∧
    (0 < q.toNat → longs.toNat + q.toNat ≤ cap.toNat ∧ longs.toNat + q.toNat ≤ carry.toNat ∧
      q.toNat * 10 ^ 4 < y.toNat - yEnd.toNat) := by
  obtain ⟨_, hq, _⟩ := longSize_ok h
  omega

/- A new short is the smallest of what is asked and what the limits leave after the open shorts. The third limit counts the
vault's coins without those that it holds for the open longs. -/
theorem shortSize_ok {asked cap carry stock longs shorts q : UInt64}
    (h : shortSize asked cap carry stock longs shorts s = .ok q s') :
    q.toNat = min asked.toNat (min (min cap.toNat carry.toNat)
      ((stock.toNat - longs.toNat * 10 ^ 4) / 20000 + shorts.toNat / 2) - shorts.toNat) ∧ s' = s := by
  unfold shortSize at h
  obtain ⟨forLongs, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlongs, _, rfl⟩ := checkedMul64_ok h1
  obtain ⟨coins, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hcoins, _, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  refine ⟨?_, rfl⟩
  rw [lesser_toNat, minus_toNat, lesser_toNat, lesser_toNat, hcoins, UInt64.toNat_div, UInt64.toNat_div, minus_toNat,
    hlongs, ten4, show (20000 : UInt64).toNat = 20000 from rfl, show (2 : UInt64).toNat = 2 from rfl]

/- A trader never gets a larger short than he asked for. With it the shorts of all users are within the limit of the coin,
within what the vault's money carries, and within what the vault's own coins allow. -/
theorem shortSize_limits {asked cap carry stock longs shorts q : UInt64}
    (h : shortSize asked cap carry stock longs shorts s = .ok q s') :
    q.toNat ≤ asked.toNat ∧
    (0 < q.toNat → shorts.toNat + q.toNat ≤ cap.toNat ∧ shorts.toNat + q.toNat ≤ carry.toNat ∧
      shorts.toNat + q.toNat ≤ (stock.toNat - longs.toNat * 10 ^ 4) / 20000 + shorts.toNat / 2) := by
  obtain ⟨hq, _⟩ := shortSize_ok h
  omega

/- The vault keeps half of its own coins: after a new short, and after every long has closed, it still has at least half of
what it would have if nobody held a position (`stock`, less the coins for the longs, and with those of the shorts). -/
theorem shortSize_half {asked cap carry stock longs shorts q : UInt64}
    (h : shortSize asked cap carry stock longs shorts s = .ok q s') (hq : 0 < q.toNat) :
    (longs.toNat + q.toNat) * 10 ^ 4 ≤ stock.toNat ∧
    stock.toNat - longs.toNat * 10 ^ 4 + shorts.toNat * 10 ^ 4 ≤
      2 * (stock.toNat - (longs.toNat + q.toNat) * 10 ^ 4) := by
  have h3 := ((shortSize_limits h).2 hq).2.2
  omega

/- A side within `limitOf` stands for at most `bps` of the coins that the curve still has for buyers, now and in the pool. -/
theorem limitOf_share {y yEnd lp bps limit : UInt64} (h : limitOf y yEnd lp bps s = .ok limit s') {side : Nat}
    (hside : side ≤ limit.toNat) : side * 10 ^ 4 * 10 ^ 4 ≤ (y.toNat - yEnd.toNat + lp.toNat) * bps.toNat := by
  obtain ⟨_, hlimit, _⟩ := limitOf_ok h
  generalize (y.toNat - yEnd.toNat + lp.toNat) * bps.toNat = coins at hlimit ⊢
  omega

/- No new long takes the longs of all users above their share of the coins that the curve has before the fill. Later the share
can be larger, because the vault and other buyers take coins from the curve. -/
theorem longSize_share {asked y yEnd lp maxLong cap carry longs q : UInt64} {s1 s1' : SvmState}
    (hcap : limitOf y yEnd lp maxLong s1 = .ok cap s1') (h : longSize asked y yEnd cap carry longs s = .ok q s')
    (hq : 0 < q.toNat) :
    (longs.toNat + q.toNat) * 10 ^ 4 * 10 ^ 4 ≤ (y.toNat - yEnd.toNat + lp.toNat) * maxLong.toNat :=
  limitOf_share hcap ((longSize_limits h).2 hq).1

/- No new short takes the shorts of all users above their share of the coins that the curve has before the fill. -/
theorem shortSize_share {asked y yEnd lp maxShort cap carry stock longs shorts q : UInt64} {s1 s1' : SvmState}
    (hcap : limitOf y yEnd lp maxShort s1 = .ok cap s1') (h : shortSize asked cap carry stock longs shorts s = .ok q s')
    (hq : 0 < q.toNat) :
    (shorts.toNat + q.toNat) * 10 ^ 4 * 10 ^ 4 ≤ (y.toNat - yEnd.toNat + lp.toNat) * maxShort.toNat :=
  limitOf_share hcap ((shortSize_limits h).2 hq).1

/- One side grows to at most what `carries` gives, which then is not below the other side: the money covers both. -/
private theorem grown_keeps {money im mark carry other : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) {side : Nat} (hside : 0 < side) (hle : side ≤ (carries carry other).toNat) :
    margin (max side other.toNat) mark.toNat im.toNat ≤ money.toNat := by
  rw [carries_ok] at hle
  split at hle
  · omega
  · exact means_keeps h him (by omega)

/- After a new long the vault has the initial margin of both sides of the users, however little it had before: with less it
takes no order that opens something. -/
theorem longSize_keeps {money im mark carry asked y yEnd cap longs shorts q : UInt64} {s1 s1' : SvmState}
    (hcarry : means money im mark s1 = .ok carry s1') (him : im.toNat + 20 < 2 ^ 64)
    (h : longSize asked y yEnd cap (carries carry shorts) longs s = .ok q s') (hq : 0 < q.toNat) :
    margin (max (longs.toNat + q.toNat) shorts.toNat) mark.toNat im.toNat ≤ money.toNat :=
  grown_keeps hcarry him (by omega) ((longSize_limits h).2 hq).2.1

/- After a new short the vault has the initial margin of both sides too. -/
theorem shortSize_keeps {money im mark carry asked cap stock longs shorts q : UInt64} {s1 s1' : SvmState}
    (hcarry : means money im mark s1 = .ok carry s1') (him : im.toNat + 20 < 2 ^ 64)
    (h : shortSize asked cap (carries carry longs) stock longs shorts s = .ok q s') (hq : 0 < q.toNat) :
    margin (max longs.toNat (shorts.toNat + q.toNat)) mark.toNat im.toNat ≤ money.toNat := by
  rw [Nat.max_comm]
  exact grown_keeps hcarry him (by omega) ((shortSize_limits h).2 hq).2.1

/- A fill that only reduces a position keeps I8 at any size: one side gets smaller, and no side grows. If a side is empty after
it, the maintenance margin of the other one is enough. -/
theorem reduce_keeps {longs shorts q mark im mm money : Nat} (hmm : mm ≤ im) (hbefore : must longs shorts mark im mm ≤ money) :
    must (longs - q) shorts mark im mm ≤ money ∧ must longs (shorts - q) mark im mm ≤ money :=
  ⟨Nat.le_trans (must_mono hmm (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _)) hbefore,
    Nat.le_trans (must_mono hmm (Nat.le_refl _) (Nat.sub_le _ _) (Nat.le_refl _)) hbefore⟩

/-! ## 3. The price of a fill, and what the coins cost

The spread of a config is at most 200, so neither the sum nor the difference with 10 ^ 4 wraps. -/

/- A trader who buys `q` contracts pays the larger of the mark and the average price of the coins, rounded up, with the
spread on top. The vault buys the `n` coins that belong to the contracts, but never the last coin for sale. -/
theorem fillBuy_ok {x y yEnd stock q mark spread : UInt64} {f : Fill}
    (h : fillBuy x y yEnd stock q mark spread s = .ok f s') (hspread : 10 ^ 4 + spread.toNat < 2 ^ 64) :
    ∃ n : UInt64, n.toNat = min (q.toNat * 10 ^ 4) (y.toNat - yEnd.toNat - 1) ∧
      buyCoins x y stock n s = .ok f.after s ∧
      f.fair.toNat = max mark.toNat ((x.toNat * 10 ^ 10 + (y.toNat - n.toNat) - 1) / (y.toNat - n.toNat)) ∧
      f.price.toNat = (f.fair.toNat * (10 ^ 4 + spread.toNat) + 9999) / 10 ^ 4 ∧
      yEnd.toNat ≤ y.toNat ∧ q.toNat * 10 ^ 4 < 2 ^ 64 ∧ s' = s := by
  unfold fillBuy at h
  obtain ⟨want, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hwant, hfit, rfl⟩ := checkedMul64_ok h1
  rw [ten4] at hwant hfit
  obtain ⟨left, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hleft, hend, rfl⟩ := checkedSub64_ok h2
  have hn : (lesser want (minus left 1)).toNat = min (q.toNat * 10 ^ 4) (y.toNat - yEnd.toNat - 1) := by
    rw [lesser_toNat, minus_toNat, hwant, hleft, show (1 : UInt64).toNat = 1 from rfl]
  have hrest := sub_toNat (a := y) (b := lesser want (minus left 1)) (by omega)
  obtain ⟨average, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, haverage, rfl⟩ := cl_ok h3
  rw [hrest, ten10] at haverage
  obtain ⟨p, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, hp, rfl⟩ := cl_ok h4
  rw [show (10000 + spread).toNat = 10 ^ 4 + spread.toNat from add_toNat hspread, ten4] at hp
  obtain ⟨after, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, _, _, _, rfl⟩ := buyCoins_ok h5
  obtain ⟨rfl, rfl⟩ := pure_ok k5
  refine ⟨_, hn, h5, ?_, ?_, hend, hfit, rfl⟩
  · show (larger mark average).toNat = _
    rw [larger_toNat, haverage]
  · show p.toNat = ((larger mark average).toNat * _ + 9999) / _
    rw [hp]
    generalize (larger mark average).toNat * (10 ^ 4 + spread.toNat) = m
    omega

/- A trader who buys never pays less than the mark, nor less than the average price of the coins that the vault buys for
him. The spread comes on top. -/
theorem fillBuy_price {x y yEnd stock q mark spread : UInt64} {f : Fill}
    (h : fillBuy x y yEnd stock q mark spread s = .ok f s') (hspread : 10 ^ 4 + spread.toNat < 2 ^ 64) :
    mark.toNat ≤ f.fair.toNat ∧ x.toNat * 10 ^ 10 ≤ f.fair.toNat * f.after.y.toNat ∧ f.fair.toNat ≤ f.price.toNat := by
  obtain ⟨n, _, hbuy, hfair, hprice, _⟩ := fillBuy_ok h hspread
  obtain ⟨hlt, _, hy, _, _⟩ := buyCoins_ok hbuy
  refine ⟨by rw [hfair]; exact Nat.le_max_left _ _, ?_, ?_⟩
  · refine Nat.le_trans (ceil_bounds _ (y.toNat - n.toNat) (by omega)).1 ?_
    rw [hy, hfair]
    exact Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  · rw [Nat.mul_add] at hprice
    omega

/- `n` coins cost their share of `x` out of `d`, rounded up. That is less than one base unit more than `q` contracts are
worth at a price that is not below the average of the coins. -/
private theorem cost_lt {x n d q fair : Nat} (hd : 0 < d) (hn : n ≤ q * 10 ^ 4) (hfair : x * 10 ^ 10 ≤ fair * d) :
    (x * n + d - 1) / d * 10 ^ 6 < q * fair + 10 ^ 6 := by
  have h1 := (ceil_bounds (x * n) d hd).2
  have e : x * 10 ^ 4 * 10 ^ 6 = x * 10 ^ 10 := by omega
  have h2 : x * n * 10 ^ 6 ≤ q * fair * d := by
    calc x * n * 10 ^ 6 ≤ x * (q * 10 ^ 4) * 10 ^ 6 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)
      _ = q * (x * 10 ^ 10) := by rw [Nat.mul_left_comm, Nat.mul_assoc, e]
      _ ≤ q * (fair * d) := Nat.mul_le_mul_left _ hfair
      _ = q * fair * d := (Nat.mul_assoc _ _ _).symm
  generalize (x * n + d - 1) / d = cost at h1 ⊢
  refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
  rw [Nat.mul_right_comm, Nat.add_mul]
  omega

/- What the vault pays the curve for its coins is covered: at the fair price the trader's contracts are worth as much, or
less than one base unit of USDC less, because the curve rounds up. -/
theorem fillBuy_covered {x y yEnd stock q mark spread : UInt64} {f : Fill}
    (h : fillBuy x y yEnd stock q mark spread s = .ok f s') (hspread : 10 ^ 4 + spread.toNat < 2 ^ 64) :
    x.toNat ≤ f.after.x.toNat ∧ (f.after.x.toNat - x.toNat) * 10 ^ 6 < q.toNat * f.fair.toNat + 10 ^ 6 := by
  have hfair := (fillBuy_price h hspread).2.1
  obtain ⟨n, hn, hbuy, _⟩ := fillBuy_ok h hspread
  obtain ⟨hlt, hx, hy, _, _⟩ := buyCoins_ok hbuy
  rw [hy] at hfair
  rw [hx, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, cost_lt (by omega) (by omega) hfair⟩

/- The vault's trade never takes the last coin for sale (I4), no coin appears or disappears in it, and the product of the
reserves does not fall (I3). -/
theorem fillBuy_curve {x y yEnd stock q mark spread : UInt64} {f : Fill}
    (h : fillBuy x y yEnd stock q mark spread s = .ok f s') (hspread : 10 ^ 4 + spread.toNat < 2 ^ 64) :
    (yEnd.toNat < y.toNat → yEnd.toNat < f.after.y.toNat) ∧
    f.after.y.toNat + f.after.stock.toNat = y.toNat + stock.toNat ∧
    x.toNat * y.toNat ≤ f.after.x.toNat * f.after.y.toNat := by
  obtain ⟨n, hn, hbuy, _⟩ := fillBuy_ok h hspread
  obtain ⟨hlt, hx, hy, hstock, _⟩ := buyCoins_ok hbuy
  rw [hx, hy, hstock]
  exact ⟨by omega, by omega, product_after_out _ _ _ _ hlt rfl⟩

/- A trader who sells `q` contracts gets the smaller of the mark and the average price of the coins, rounded down, less the
spread. The vault sells the coins that belong to the contracts, or all it has. -/
theorem fillSell_ok {x y stock q mark spread : UInt64} {f : Fill}
    (h : fillSell x y stock q mark spread s = .ok f s') (hspread : spread.toNat ≤ 10 ^ 4) :
    ∃ n : UInt64, n.toNat = q.toNat * 10 ^ 4 ∧
      sellCoins x y stock n s = .ok f.after s ∧
      f.after.y.toNat = y.toNat + min (q.toNat * 10 ^ 4) stock.toNat ∧
      f.fair.toNat = min mark.toNat (x.toNat * 10 ^ 10 / f.after.y.toNat) ∧
      f.price.toNat = f.fair.toNat * (10 ^ 4 - spread.toNat) / 10 ^ 4 ∧
      0 < f.price.toNat ∧ q.toNat * 10 ^ 4 < 2 ^ 64 ∧ s' = s := by
  unfold fillSell at h
  obtain ⟨want, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hwant, hfit, rfl⟩ := checkedMul64_ok h1
  rw [ten4] at hwant hfit
  obtain ⟨after, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, _, hy, _, rfl⟩ := sellCoins_ok h2
  rw [hwant] at hy
  obtain ⟨average, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, haverage, rfl⟩ := fl_ok h3
  rw [ten10] at haverage
  obtain ⟨p, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, hp, rfl⟩ := fl_ok h4
  rw [show (10000 - spread).toNat = 10 ^ 4 - spread.toNat from sub_toNat hspread, ten4] at hp
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hpos, rfl⟩ := require_ok h5
  obtain ⟨rfl, rfl⟩ := pure_ok k5
  refine ⟨want, hwant, h2, hy, ?_, hp, lt_toNat.mp (of_decide_eq_true hpos), hfit, rfl⟩
  show (lesser mark average).toNat = _
  rw [lesser_toNat, haverage]

/- A trader who sells gets something, but never more than the mark, nor more than the average price of the coins that the
vault sells for him. The spread is taken off. -/
theorem fillSell_price {x y stock q mark spread : UInt64} {f : Fill}
    (h : fillSell x y stock q mark spread s = .ok f s') (hspread : spread.toNat ≤ 10 ^ 4) :
    0 < f.price.toNat ∧ f.price.toNat ≤ f.fair.toNat ∧ f.fair.toNat ≤ mark.toNat ∧
    f.fair.toNat * f.after.y.toNat ≤ x.toNat * 10 ^ 10 := by
  obtain ⟨n, _, _, _, hfair, hprice, hpos, _⟩ := fillSell_ok h hspread
  refine ⟨hpos, ?_, by rw [hfair]; exact Nat.min_le_left _ _, ?_⟩
  · rw [hprice]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.div_mul_le_self _ f.after.y.toNat)
    rw [hfair]
    exact Nat.min_le_right _ _

/- `n` coins bring their share of `x` out of `d`, rounded down. That is less than one base unit less than they are worth at a
price that is not above their average. -/
private theorem gain_gt {x n d fair : Nat} (hd : 0 < d) (hfair : fair * d ≤ x * 10 ^ 10) :
    n * fair < (x * n / d + 1) * 10 ^ 10 := by
  have h1 := (floor_bounds (x * n) d hd).2
  have h2 : n * fair * d ≤ x * n * 10 ^ 10 := by
    calc n * fair * d = n * (fair * d) := Nat.mul_assoc _ _ _
      _ ≤ n * (x * 10 ^ 10) := Nat.mul_le_mul_left _ hfair
      _ = x * n * 10 ^ 10 := by rw [← Nat.mul_assoc, Nat.mul_comm n x]
  refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
  rw [Nat.mul_right_comm (x * n / d + 1)]
  omega

/- What the vault gives for its coins is covered: they bring what they are worth at the fair price, or less than one base
unit of USDC less, because the curve rounds down. If the vault has the coins of all `q` contracts, the same is true of the
contracts. -/
theorem fillSell_covered {x y stock q mark spread : UInt64} {f : Fill}
    (h : fillSell x y stock q mark spread s = .ok f s') (hspread : spread.toNat ≤ 10 ^ 4) :
    f.after.x.toNat ≤ x.toNat ∧
    (f.after.y.toNat - y.toNat) * f.fair.toNat < (x.toNat - f.after.x.toNat + 1) * 10 ^ 10 ∧
    (q.toNat * 10 ^ 4 ≤ stock.toNat → q.toNat * f.fair.toNat < (x.toNat - f.after.x.toNat + 1) * 10 ^ 6) := by
  have hfair := (fillSell_price h hspread).2.2.2
  obtain ⟨n, hn, hsell, hafter, _⟩ := fillSell_ok h hspread
  obtain ⟨hd, hx, _, _, _⟩ := sellCoins_ok hsell
  rw [hn] at hd hx
  generalize hm : min (q.toNat * 10 ^ 4) stock.toNat = m at hd hx hafter
  rw [hafter] at hfair ⊢
  have e : x.toNat - f.after.x.toNat = x.toNat * m / (y.toNat + m) := by
    rw [hx]
    exact Nat.sub_sub_self (product_after_in _ _ _ _ rfl hd).2
  have hgain := gain_gt (n := m) hd hfair
  rw [e, Nat.add_sub_cancel_left]
  refine ⟨by rw [hx]; exact Nat.sub_le _ _, hgain, fun hq => ?_⟩
  rw [← hm, Nat.min_eq_left hq, Nat.mul_right_comm] at hgain
  rw [← hm, Nat.min_eq_left hq]
  omega

/- In the vault's trade the curve only gets more coins for sale (I4), no coin appears or disappears, and the product of the
reserves does not fall (I3). -/
theorem fillSell_curve {x y stock q mark spread : UInt64} {f : Fill}
    (h : fillSell x y stock q mark spread s = .ok f s') (hspread : spread.toNat ≤ 10 ^ 4) :
    y.toNat ≤ f.after.y.toNat ∧ f.after.y.toNat + f.after.stock.toNat = y.toNat + stock.toNat ∧
    x.toNat * y.toNat ≤ f.after.x.toNat * f.after.y.toNat := by
  obtain ⟨n, _, hsell, _⟩ := fillSell_ok h hspread
  obtain ⟨hd, hx, hy, hstock, _⟩ := sellCoins_ok hsell
  rw [hx, hy, hstock]
  exact ⟨by omega, by omega, (product_after_in _ _ _ _ rfl hd).1⟩

/-! ## 4. The two sides of the vault

`own` is the side that grows by a fill of `q` contracts, and `other` the opposite one. When a trader buys, `own` is net long
and `other` is net short. When he sells, it is the other way round.

The only sum is `own + q`. It does not wrap: `fillBuy_ok` and `fillSell_ok` say that `q` is below 2 ^ 64 / 10 ^ 4, and Core has
no position of more than 10 ^ 13 contracts. -/

/- A fill first uses up the opposite side of the vault, and only the rest is added to the other one. -/
theorem netAfter_ok {own other q : UInt64} (h : own.toNat + q.toNat < 2 ^ 64) :
    (netAfter own other q).1.toNat = own.toNat + (q.toNat - other.toNat) ∧
    (netAfter own other q).2.toNat = other.toNat - q.toNat := by
  have hc := lesser_toNat q other
  have h1 := sub_toNat (a := q) (b := lesser q other) (by omega)
  have h2 := sub_toNat (a := other) (b := lesser q other) (by omega)
  have h3 := add_toNat (a := own) (b := q - lesser q other) (by omega)
  show (own + (q - lesser q other)).toNat = _ ∧ (other - lesser q other).toNat = _
  omega

/- The vault takes exactly the trader's contracts: the difference between its two sides changes by `q`. -/
theorem netAfter_difference {own other q : UInt64} (h : own.toNat + q.toNat < 2 ^ 64) :
    ((netAfter own other q).1.toNat : Int) - (netAfter own other q).2.toNat = own.toNat - other.toNat + q.toNat := by
  have hn := netAfter_ok (other := other) h
  omega

/- The vault never holds two opposite positions: if one side was 0 before the fill, one side is 0 after it (I6). -/
theorem netAfter_one_side {own other q : UInt64} (h : own.toNat = 0 ∨ other.toNat = 0) :
    (netAfter own other q).1.toNat = 0 ∨ (netAfter own other q).2.toNat = 0 := by
  have hc := lesser_toNat q other
  have h1 := sub_toNat (a := q) (b := lesser q other) (by omega)
  have h2 := sub_toNat (a := other) (b := lesser q other) (by omega)
  have hq := q.toNat_lt
  show (own + (q - lesser q other)).toNat = 0 ∨ (other - lesser q other).toNat = 0
  rcases h with h | h
  · have h3 := add_toNat (a := own) (b := q - lesser q other) (by omega)
    omega
  · omega

end Pad.Proofs
