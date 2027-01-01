import Proofs.Price

/-!
# The quote: how much the vault takes, and at what price (SPEC 7)

A trader opens or closes a position against the vault, and in the same step the vault trades the coins for it on the curve.
This file says what every success of the functions behind it means:

1. A side that `means` allows has an initial margin that is not above the vault's money in Core, and there is no larger side of
   which this is true, up to 10,000 SOL.
2. A new position is never larger than asked, and stays within all limits. The vault's money is at least the initial margin of both
   sides of the users as they are with it, and I8 never asks for more than that. The side that it does not open has the coins of no more
   than three quarters of Core's band. A fill that only reduces a position is taken at any size, because no side grows, and I8 never
   asks for more then.
3. The fair price is never better for the trader than the average price of the coins. So the vault pays for its coins no more, and gets
   for them no less, than they are worth at that price. The curve rounds to a whole lamport, and less than that is all that can be
   missing. While the mark is on the wrong side of the exit price, the fair price is as much worse than the average.
4. It can be better than the mark, and then the vault pays the difference at once. That is never more than the band in which Core asks
   for no more margin, and never more than what the vault has to spare.
5. The vault is never long and short at the same time (I6).

A quantity is in size units: one is 10 ^ 4 base units of the coin. A price is what 10 ^ 6 size units cost. So `q` size units
are worth `q * price / 10 ^ 6` lamports. The fair price of a fill is its price without the spread. What a trader pays in the
end, also at the edge of the band, is in `Proofs.Program`.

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

/- The contracts that the vault's money can carry are worth `money / (im + 20 bps)`, but at most 10,000 SOL. Less than 0.001 SOL, the
smallest margin, carries nothing. A tier has an `im` of at most 10 ^ 4, so `im + 20` does not wrap. -/
theorem means_ok {money im mark carry : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) :
    carry.toNat = (if money.toNat < 1000000 then 0 else
      min (money.toNat * 10 ^ 4 / (im.toNat + 20)) (10 ^ 13) * 10 ^ 6 / mark.toNat) ∧
    (1000000 ≤ money.toNat → 0 < mark.toNat) ∧ s' = s := by
  unfold means at h
  split at h <;> rename_i hm <;> rw [lt_toNat, show leastMargin.toNat = 1000000 from rfl] at hm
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

/- `part`, in units of 10 ^ -4 lamports, is not more than `money` before the rounding exactly if it is not after it. -/
private theorem money_covers {part money : Nat} (hm : 1000000 ≤ money) :
    max 1000000 ((part + 9999) / 10 ^ 4) ≤ money ↔ part ≤ money * 10 ^ 4 := by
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

/- The vault does not refuse more than it must: a quantity that is worth at most 10,000 SOL and whose initial margin
the vault's money covers is one that `means` allows. -/
theorem means_most {money im mark carry : UInt64} (h : means money im mark s = .ok carry s')
    (him : im.toNat + 20 < 2 ^ 64) {q : Nat} (hworth : worth q mark.toNat ≤ 10 ^ 13)
    (hq : margin q mark.toNat im.toNat ≤ money.toNat) : q ≤ carry.toNat := by
  obtain ⟨hcarry, hmark, _⟩ := means_ok h him
  unfold margin at hq
  split at hq
  · omega
  have hmoney : 1000000 ≤ money.toNat := Nat.le_trans (Nat.le_max_left _ _) hq
  rw [ite_eq_right (Nat.not_lt.mpr hmoney)] at hcarry
  have h1 := (money_covers hmoney).mp hq
  rw [hcarry, Nat.le_div_iff_mul_le (hmark hmoney)]
  exact worth_le.mp (Nat.le_min.mpr ⟨(Nat.le_div_iff_mul_le (by omega)).mpr h1, hworth⟩)

/- The contracts whose coins are three quarters of `band` bps of the coins on the curve, rounded down. A contract has 10 ^ 4 coins. -/
def roomFor (y band : Nat) : Nat := y * (3 * band) / (4 * 10 ^ 8)

/- What the money can carry counts only if it is enough for the side that the order does not open, and if that side has no more contracts
than `roomFor` gives. Otherwise the vault opens nothing. -/
theorem carries_ok {carry other y band can : UInt64} (h : carries carry other y band s = .ok can s') (hband : band.toNat ≤ 10 ^ 4) :
    can.toNat = (if carry.toNat < other.toNat ∨ roomFor y.toNat band.toNat < other.toNat then 0 else carry.toNat) ∧ s' = s := by
  unfold carries at h
  obtain ⟨most, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hmost, rfl⟩ := fl_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  rw [show (3 * band).toNat = 3 * band.toNat from mul_toNat (show 3 * band.toNat < 2 ^ 64 by omega)] at hmost
  change most.toNat = roomFor y.toNat band.toNat at hmost
  have hc : (decide (carry < other) || decide (most < other)) = true ↔
      carry.toNat < other.toNat ∨ roomFor y.toNat band.toNat < other.toNat := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, lt_toNat, lt_toNat, hmost]
  refine ⟨?_, rfl⟩
  split <;> rename_i hn
  · rw [ite_eq_left (hc.mp hn)]
    rfl
  · rw [ite_eq_right (mt hc.mpr hn)]

/- The other side is no reason to refuse an order while it has no more contracts than `roomFor` gives, and while the vault has the initial
margin of that side, up to 10,000 SOL. I8 says that it has it while both sides of the users have contracts. -/
theorem carries_most {money im mark carry other y band can : UInt64} {s1 s1' : SvmState} (h : means money im mark s1 = .ok carry s1')
    (him : im.toNat + 20 < 2 ^ 64) (hworth : worth other.toNat mark.toNat ≤ 10 ^ 13)
    (hother : margin other.toNat mark.toNat im.toNat ≤ money.toNat) (hcan : carries carry other y band s = .ok can s')
    (hband : band.toNat ≤ 10 ^ 4) (hroom : other.toNat ≤ roomFor y.toNat band.toNat) : can.toNat = carry.toNat := by
  have hcarry := means_most h him hworth hother
  rw [(carries_ok hcan hband).1, ite_eq_right (by omega)]

/-! ## 2. How much of an order the vault takes

`carry` is what `carries` gives for the order. Where `means` or `carries` is in the theorem too, `carry` is what `means` gives, and `can` is
what `carries` makes of it. -/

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

/- A side within `limitOf` stands for at most `bps` of the coins that the limits are a share of (`coinsFor`). -/
theorem limitOf_share {x y lp mark bps limit : UInt64} (h : limitOf x y lp mark bps s = .ok limit s') {side : Nat}
    (hside : side ≤ limit.toNat) :
    side * 10 ^ 4 * 10 ^ 4 ≤ coinsFor x.toNat y.toNat lp.toNat mark.toNat * bps.toNat := by
  obtain ⟨hlimit, _⟩ := limitOf_ok h
  generalize coinsFor x.toNat y.toNat lp.toNat mark.toNat * bps.toNat = coins at hlimit ⊢
  omega

/- No new long takes the longs of all users above their share of the coins, counted on the curve before the fill and at Core's mark. Later
the share can be larger, because the vault and other buyers take coins from the curve. -/
theorem longSize_share {asked x y yEnd lp mark maxLong cap carry longs q : UInt64} {s1 s1' : SvmState}
    (hcap : limitOf x y lp mark maxLong s1 = .ok cap s1') (h : longSize asked y yEnd cap carry longs s = .ok q s')
    (hq : 0 < q.toNat) :
    (longs.toNat + q.toNat) * 10 ^ 4 * 10 ^ 4 ≤ coinsFor x.toNat y.toNat lp.toNat mark.toNat * maxLong.toNat :=
  limitOf_share hcap ((longSize_limits h).2 hq).1

/- No new short takes the shorts of all users above their share of these coins. -/
theorem shortSize_share {asked x y lp mark maxShort cap carry stock longs shorts q : UInt64} {s1 s1' : SvmState}
    (hcap : limitOf x y lp mark maxShort s1 = .ok cap s1') (h : shortSize asked cap carry stock longs shorts s = .ok q s')
    (hq : 0 < q.toNat) :
    (shorts.toNat + q.toNat) * 10 ^ 4 * 10 ^ 4 ≤ coinsFor x.toNat y.toNat lp.toNat mark.toNat * maxShort.toNat :=
  limitOf_share hcap ((shortSize_limits h).2 hq).1

/- When the pool is open, the contracts of a side that grew up to its limit are worth at the mark no more than `bps` of the pool's money,
or less than `bps` of one lamport more. -/
theorem limitOf_worth {x y mark bps limit : UInt64} (h : limitOf x y 0 mark bps s = .ok limit s') {side : Nat}
    (hside : side ≤ limit.toNat) : side * mark.toNat * 10 ^ 4 ≤ (x.toNat + 1) * bps.toNat * 10 ^ 6 := by
  have h1 := limitOf_share h hside
  have h2 := Nat.le_of_lt (coinsFor_worth x.toNat y.toNat mark.toNat).2
  rw [show (0 : UInt64).toNat = 0 from rfl] at h1
  generalize coinsFor x.toNat y.toNat 0 mark.toNat = coins at h1 h2
  refine Nat.le_of_mul_le_mul_right (c := 10 ^ 4) ?_ (by decide)
  calc side * mark.toNat * 10 ^ 4 * 10 ^ 4 = side * 10 ^ 4 * 10 ^ 4 * mark.toNat := by
        rw [Nat.mul_right_comm side, Nat.mul_right_comm (side * 10 ^ 4)]
    _ ≤ coins * bps.toNat * mark.toNat := Nat.mul_le_mul_right _ h1
    _ = coins * mark.toNat * bps.toNat := Nat.mul_right_comm _ _ _
    _ ≤ (x.toNat + 1) * 10 ^ 10 * bps.toNat := Nat.mul_le_mul_right _ h2
    _ = (x.toNat + 1) * bps.toNat * 10 ^ 6 * 10 ^ 4 := by rw [Nat.mul_right_comm, Nat.mul_assoc _ (10 ^ 6)]

/- One side grows to at most what `carries` gives, which then is not below the other side: the money covers both. -/
private theorem grown_keeps {money im mark carry other y band can : UInt64} {s1 s1' : SvmState}
    (h : means money im mark s1 = .ok carry s1') (him : im.toNat + 20 < 2 ^ 64) (hcan : carries carry other y band s = .ok can s')
    {side : Nat} (hside : 0 < side) (hle : side ≤ can.toNat) : margin (max side other.toNat) mark.toNat im.toNat ≤ money.toNat := by
  unfold carries at hcan
  obtain ⟨most, s2, _, k1⟩ := bind_ok hcan
  obtain ⟨rfl, _⟩ := pure_ok k1
  split at hle <;> rename_i hc
  · rw [show (0 : UInt64).toNat = 0 from rfl] at hle
    omega
  · rw [Bool.or_eq_true, not_or, decide_eq_true_eq, lt_toNat] at hc
    exact means_keeps h him (by omega)

/- And then the other side is within its room. -/
private theorem grown_room {carry other y band can : UInt64} (hcan : carries carry other y band s = .ok can s')
    (hband : band.toNat ≤ 10 ^ 4) {side : Nat} (hside : 0 < side) (hle : side ≤ can.toNat) :
    other.toNat ≤ roomFor y.toNat band.toNat := by
  rw [(carries_ok hcan hband).1] at hle
  split at hle <;> omega

/- The vault's money is at least the initial margin of both sides of the users as they are with a new long, also if I8 did not hold
without it: with less money the vault takes no order that opens something. -/
theorem longSize_keeps {money im mark carry can band asked y yEnd cap longs shorts q : UInt64} {s1 s1' s2 s2' : SvmState}
    (hcarry : means money im mark s1 = .ok carry s1') (him : im.toNat + 20 < 2 ^ 64)
    (hcan : carries carry shorts y band s2 = .ok can s2') (h : longSize asked y yEnd cap can longs s = .ok q s') (hq : 0 < q.toNat) :
    margin (max (longs.toNat + q.toNat) shorts.toNat) mark.toNat im.toNat ≤ money.toNat :=
  grown_keeps hcarry him hcan (by omega) ((longSize_limits h).2 hq).2.1

/- The same is true of a new short. -/
theorem shortSize_keeps {money im mark carry can band y asked cap stock longs shorts q : UInt64} {s1 s1' s2 s2' : SvmState}
    (hcarry : means money im mark s1 = .ok carry s1') (him : im.toNat + 20 < 2 ^ 64)
    (hcan : carries carry longs y band s2 = .ok can s2') (h : shortSize asked cap can stock longs shorts s = .ok q s')
    (hq : 0 < q.toNat) :
    margin (max longs.toNat (shorts.toNat + q.toNat)) mark.toNat im.toNat ≤ money.toNat := by
  rw [Nat.max_comm]
  exact grown_keeps hcarry him hcan (by omega) ((shortSize_limits h).2 hq).2.1

/- Nobody opens what nobody could close: the vault takes no long while the shorts of the users have more contracts than `roomFor` gives. -/
theorem longSize_room {carry can band asked y yEnd cap longs shorts q : UInt64} {s2 s2' : SvmState}
    (hcan : carries carry shorts y band s2 = .ok can s2') (hband : band.toNat ≤ 10 ^ 4)
    (h : longSize asked y yEnd cap can longs s = .ok q s') (hq : 0 < q.toNat) : shorts.toNat ≤ roomFor y.toNat band.toNat :=
  grown_room hcan hband (by omega) ((longSize_limits h).2 hq).2.1

/- And it takes no short while the longs have more. -/
theorem shortSize_room {carry can band y asked cap stock longs shorts q : UInt64} {s2 s2' : SvmState}
    (hcan : carries carry longs y band s2 = .ok can s2') (hband : band.toNat ≤ 10 ^ 4)
    (h : shortSize asked cap can stock longs shorts s = .ok q s') (hq : 0 < q.toNat) : longs.toNat ≤ roomFor y.toNat band.toNat :=
  grown_room hcan hband (by omega) ((shortSize_limits h).2 hq).2.1

/- A fill that only reduces a position keeps I8 at any size: one side gets smaller, and no side grows. If a side is empty after
it, the maintenance margin of the other one is enough. -/
theorem reduce_keeps {longs shorts q mark im mm money : Nat} (hmm : mm ≤ im) (hbefore : must longs shorts mark im mm ≤ money) :
    must (longs - q) shorts mark im mm ≤ money ∧ must longs (shorts - q) mark im mm ≤ money :=
  ⟨Nat.le_trans (must_mono hmm (Nat.sub_le _ _) (Nat.le_refl _) (Nat.le_refl _)) hbefore,
    Nat.le_trans (must_mono hmm (Nat.le_refl _) (Nat.sub_le _ _) (Nat.le_refl _)) hbefore⟩

/-! ## 3. What the coins of a fill cost -/

/- A trader buys `q` contracts. The vault buys the `n` coins that belong to them, but never the last coin for sale. `average` is their
average price on the curve, rounded up. -/
theorem coverBuy_ok {x y yEnd stock q : UInt64} {c : Cover} (h : coverBuy x y yEnd stock q s = .ok c s') :
    ∃ n : UInt64, n.toNat = min (q.toNat * 10 ^ 4) (y.toNat - yEnd.toNat - 1) ∧
      buyCoins x y stock n s = .ok c.after s ∧
      c.average.toNat = (x.toNat * 10 ^ 10 + (y.toNat - n.toNat) - 1) / (y.toNat - n.toNat) ∧
      yEnd.toNat ≤ y.toNat ∧ q.toNat * 10 ^ 4 < 2 ^ 64 ∧ s' = s := by
  unfold coverBuy at h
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
  obtain ⟨after, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, _, _, _, rfl⟩ := buyCoins_ok h4
  obtain ⟨rfl, rfl⟩ := pure_ok k4
  exact ⟨_, hn, h4, haverage, hend, hfit, rfl⟩

/- This average is not below the exact one, `x * 10 ^ 10 / y'`, where `y'` are the coins that stay on the curve. -/
theorem coverBuy_average {x y yEnd stock q : UInt64} {c : Cover} (h : coverBuy x y yEnd stock q s = .ok c s') :
    x.toNat * 10 ^ 10 ≤ c.average.toNat * c.after.y.toNat := by
  obtain ⟨n, _, hbuy, haverage, _⟩ := coverBuy_ok h
  obtain ⟨hlt, _, hy, _, _⟩ := buyCoins_ok hbuy
  rw [hy, haverage]
  exact (ceil_bounds _ (y.toNat - n.toNat) (by omega)).1

/- `n` coins cost their share of `x` out of `d`, rounded up. That is less than one lamport more than `q` contracts are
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

/- What the vault pays the curve for its coins is covered by every price that is not below their average: at that price the trader's
contracts are worth as much, or less than one lamport less, because the curve rounds up. -/
theorem coverBuy_covered {x y yEnd stock q : UInt64} {c : Cover} (h : coverBuy x y yEnd stock q s = .ok c s') {fair : Nat}
    (hfair : c.average.toNat ≤ fair) :
    x.toNat ≤ c.after.x.toNat ∧ (c.after.x.toNat - x.toNat) * 10 ^ 6 < q.toNat * fair + 10 ^ 6 := by
  have h1 := Nat.le_trans (coverBuy_average h) (Nat.mul_le_mul_right _ hfair)
  obtain ⟨n, hn, hbuy, _⟩ := coverBuy_ok h
  obtain ⟨hlt, hx, hy, _, _⟩ := buyCoins_ok hbuy
  rw [hy] at h1
  rw [hx, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, cost_lt (by omega) (by omega) h1⟩

/- The vault's trade never takes the last coin for sale (I4), no coin appears or disappears in it, and the product of the
reserves does not fall (I3). -/
theorem coverBuy_curve {x y yEnd stock q : UInt64} {c : Cover} (h : coverBuy x y yEnd stock q s = .ok c s') :
    (yEnd.toNat < y.toNat → yEnd.toNat < c.after.y.toNat) ∧
    c.after.y.toNat + c.after.stock.toNat = y.toNat + stock.toNat ∧
    x.toNat * y.toNat ≤ c.after.x.toNat * c.after.y.toNat := by
  obtain ⟨n, hn, hbuy, _⟩ := coverBuy_ok h
  obtain ⟨hlt, hx, hy, hstock, _⟩ := buyCoins_ok hbuy
  rw [hx, hy, hstock]
  exact ⟨by omega, by omega, product_after_out _ _ _ _ hlt rfl⟩

/- A trader sells `q` contracts. The vault sells the coins that belong to them, or all it has. `average` is their average price on the
curve, rounded down. -/
theorem coverSell_ok {x y stock q : UInt64} {c : Cover} (h : coverSell x y stock q s = .ok c s') :
    ∃ n : UInt64, n.toNat = q.toNat * 10 ^ 4 ∧
      sellCoins x y stock n s = .ok c.after s ∧
      c.after.y.toNat = y.toNat + min (q.toNat * 10 ^ 4) stock.toNat ∧
      c.average.toNat = x.toNat * 10 ^ 10 / c.after.y.toNat ∧ q.toNat * 10 ^ 4 < 2 ^ 64 ∧ s' = s := by
  unfold coverSell at h
  obtain ⟨want, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hwant, hfit, rfl⟩ := checkedMul64_ok h1
  rw [ten4] at hwant hfit
  obtain ⟨after, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, _, hy, _, rfl⟩ := sellCoins_ok h2
  rw [hwant] at hy
  obtain ⟨average, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, haverage, rfl⟩ := fl_ok h3
  rw [ten10] at haverage
  obtain ⟨rfl, rfl⟩ := pure_ok k3
  exact ⟨want, hwant, h2, hy, haverage, hfit, rfl⟩

/- This average is not above the exact one. -/
theorem coverSell_average {x y stock q : UInt64} {c : Cover} (h : coverSell x y stock q s = .ok c s') :
    c.average.toNat * c.after.y.toNat ≤ x.toNat * 10 ^ 10 := by
  obtain ⟨n, _, _, _, haverage, _⟩ := coverSell_ok h
  rw [haverage]
  exact Nat.div_mul_le_self _ _

/- `n` coins bring their share of `x` out of `d`, rounded down. That is less than one lamport less than they are worth at a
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

/- What the vault gives for its coins is covered by every price that is not above their average: they bring what they are worth at that
price, or less than one lamport less, because the curve rounds down. If the vault has the coins of all `q` contracts, the same is
true of the contracts. -/
theorem coverSell_covered {x y stock q : UInt64} {c : Cover} (h : coverSell x y stock q s = .ok c s') {fair : Nat}
    (hfair : fair ≤ c.average.toNat) :
    c.after.x.toNat ≤ x.toNat ∧
    (c.after.y.toNat - y.toNat) * fair < (x.toNat - c.after.x.toNat + 1) * 10 ^ 10 ∧
    (q.toNat * 10 ^ 4 ≤ stock.toNat → q.toNat * fair < (x.toNat - c.after.x.toNat + 1) * 10 ^ 6) := by
  have h1 := Nat.le_trans (Nat.mul_le_mul_right _ hfair) (coverSell_average h)
  obtain ⟨n, hn, hsell, hafter, _⟩ := coverSell_ok h
  obtain ⟨hd, hx, _, _, _⟩ := sellCoins_ok hsell
  rw [hn] at hd hx
  generalize hm : min (q.toNat * 10 ^ 4) stock.toNat = m at hd hx hafter
  rw [hafter] at h1 ⊢
  have e : x.toNat - c.after.x.toNat = x.toNat * m / (y.toNat + m) := by
    rw [hx]
    exact Nat.sub_sub_self (product_after_in _ _ _ _ rfl hd).2
  have hgain := gain_gt (n := m) hd h1
  rw [e, Nat.add_sub_cancel_left]
  refine ⟨by rw [hx]; exact Nat.sub_le _ _, hgain, fun hq => ?_⟩
  rw [← hm, Nat.min_eq_left hq, Nat.mul_right_comm] at hgain
  rw [← hm, Nat.min_eq_left hq]
  omega

/- In the vault's trade the curve only gets more coins for sale (I4), no coin appears or disappears, and the product of the
reserves does not fall (I3). -/
theorem coverSell_curve {x y stock q : UInt64} {c : Cover} (h : coverSell x y stock q s = .ok c s') :
    y.toNat ≤ c.after.y.toNat ∧ c.after.y.toNat + c.after.stock.toNat = y.toNat + stock.toNat ∧
    x.toNat * y.toNat ≤ c.after.x.toNat * c.after.y.toNat := by
  obtain ⟨n, _, hsell, _⟩ := coverSell_ok h
  obtain ⟨hd, hx, hy, hstock, _⟩ := sellCoins_ok hsell
  rw [hx, hy, hstock]
  exact ⟨by omega, by omega, (product_after_in _ _ _ _ rfl hd).1⟩

/- A buyer who takes more than the net shorts of the users from the vault, or all of them, pays an average that is not below the exit
price: the vault buys all the coins back that it sold for them, and maybe more. `hcoins` says that the curve has the coins for them. -/
theorem coverBuy_exit {x y yEnd stock q : UInt64} {c : Cover} (h : coverBuy x y yEnd stock q s = .ok c s') {netShort : Nat}
    (hcoins : netShort * 10 ^ 4 < y.toNat - yEnd.toNat) (hx : 0 < x.toNat) (hq : netShort ≤ q.toNat) (netLong : Nat) :
    exitAt x.toNat y.toNat netLong netShort ≤ c.average.toNat := by
  have h1 := coverBuy_average h
  obtain ⟨n, hn, hbuy, _⟩ := coverBuy_ok h
  obtain ⟨hlt, _, hy, _, _⟩ := buyCoins_ok hbuy
  have hpos : 0 < c.after.y.toNat := by omega
  have hone : 1 ≤ c.average.toNat := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.zero_mul] at h1
    omega
  have h2 : priceAt x.toNat (y.toNat + netLong * 10 ^ 4 - netShort * 10 ^ 4) ≤ priceAt x.toNat c.after.y.toNat :=
    priceAt_mono _ (by omega)
  refine Nat.le_trans h2 ?_
  have h3 : x.toNat * 10 ^ 10 / c.after.y.toNat ≤ c.average.toNat :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm c.after.y.toNat]; exact h1)
  unfold priceAt
  rw [ite_eq_right (Nat.ne_of_gt hpos)]
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.max_le.mpr ⟨hone, h3⟩)

/- A seller who takes more than the net longs of the users from the vault, or all of them, gets an average that is not above the exit
price. `hstock` says that the vault has the coins for them, and `hcap` that the exit price is not at its upper end. -/
theorem coverSell_exit {x y stock q : UInt64} {c : Cover} (h : coverSell x y stock q s = .ok c s') {netLong netShort : Nat}
    (hstock : netLong * 10 ^ 4 ≤ stock.toNat) (hq : netLong ≤ q.toNat)
    (hcap : exitAt x.toNat y.toNat netLong netShort < 10 ^ 12) :
    c.average.toNat ≤ exitAt x.toNat y.toNat netLong netShort := by
  obtain ⟨n, _, _, hy, haverage, _⟩ := coverSell_ok h
  unfold exitAt priceAt at hcap ⊢
  split at hcap
  · omega
  · rename_i h0
    have hle : x.toNat * 10 ^ 10 / c.after.y.toNat ≤ x.toNat * 10 ^ 10 / (y.toNat + netLong * 10 ^ 4 - netShort * 10 ^ 4) :=
      Nat.div_le_div_left (by omega) (by omega)
    rw [ite_eq_right h0, haverage]
    generalize x.toNat * 10 ^ 10 / (y.toNat + netLong * 10 ^ 4 - netShort * 10 ^ 4) = p at hcap hle ⊢
    exact Nat.le_min.mpr ⟨by omega, Nat.le_trans hle (Nat.le_max_right _ _)⟩

/-! ## 4. The fair price

`band` is the difference between the two margins of the tier. Core asks for no more margin than before if the price of a fill is not
further than `band` bps from the mark. Neither the sum of `band` or of four steps with 10 ^ 4 nor the difference wraps, because a tier has
an `im` of at most 10 ^ 4 and a step of at most 1000. -/

/- A buyer pays the largest of three prices: the average of the coins, the average times what the mark is above the exit price, and
the lowest price of the band. Each is rounded up. -/
theorem fairBuy_ok {average mark exit band fair : UInt64} (h : fairBuy average mark exit band s = .ok fair s')
    (hband : band.toNat ≤ 10 ^ 4) :
    0 < exit.toNat ∧
    fair.toNat = max (max average.toNat ((average.toNat * mark.toNat + exit.toNat - 1) / exit.toNat))
      ((mark.toNat * (10 ^ 4 - band.toNat) + 10 ^ 4 - 1) / 10 ^ 4) ∧ s' = s := by
  unfold fairBuy at h
  obtain ⟨late, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hexit, hlate, rfl⟩ := cl_ok h1
  obtain ⟨least, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hleast, rfl⟩ := cl_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  rw [show (10000 - band).toNat = 10 ^ 4 - band.toNat from sub_toNat hband, ten4] at hleast
  rw [larger_toNat, larger_toNat, hlate, hleast]
  exact ⟨hexit, rfl, rfl⟩

/- So nobody who buys pays less than the average of the coins that the vault buys for him. While the mark is still above the exit price he
pays as much more than the average as the mark is above the exit price. And he never pays less than the mark less the band. -/
theorem fairBuy_price {average mark exit band fair : UInt64} (h : fairBuy average mark exit band s = .ok fair s')
    (hband : band.toNat ≤ 10 ^ 4) :
    average.toNat ≤ fair.toNat ∧ average.toNat * mark.toNat ≤ fair.toNat * exit.toNat ∧
    mark.toNat * (10 ^ 4 - band.toNat) ≤ fair.toNat * 10 ^ 4 := by
  obtain ⟨hexit, hfair, _⟩ := fairBuy_ok h hband
  have h1 := (ceil_bounds (average.toNat * mark.toNat) exit.toNat hexit).1
  have h2 := (ceil_bounds (mark.toNat * (10 ^ 4 - band.toNat)) (10 ^ 4) (by decide)).1
  generalize (average.toNat * mark.toNat + exit.toNat - 1) / exit.toNat = late at h1 hfair
  generalize (mark.toNat * (10 ^ 4 - band.toNat) + 10 ^ 4 - 1) / 10 ^ 4 = least at h2 hfair
  exact ⟨by omega, Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega)), Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega))⟩

/- A seller gets the smallest of three prices: the average of the coins, the average times what the mark is below the exit price, and
the highest price of the band. Each is rounded down. -/
theorem fairSell_ok {average mark exit band fair : UInt64} (h : fairSell average mark exit band s = .ok fair s')
    (hband : band.toNat ≤ 10 ^ 4) :
    0 < exit.toNat ∧
    fair.toNat = min (min average.toNat (average.toNat * mark.toNat / exit.toNat))
      (mark.toNat * (10 ^ 4 + band.toNat) / 10 ^ 4) ∧ s' = s := by
  unfold fairSell at h
  obtain ⟨late, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hexit, hlate, rfl⟩ := fl_ok h1
  obtain ⟨most, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, hmost, rfl⟩ := fl_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  rw [show (10000 + band).toNat = 10 ^ 4 + band.toNat from add_toNat (show 10 ^ 4 + band.toNat < 2 ^ 64 by omega), ten4] at hmost
  rw [lesser_toNat, lesser_toNat, hlate, hmost]
  exact ⟨hexit, rfl, rfl⟩

/- So nobody who sells gets more than the average of the coins that the vault sells for him. While the mark is still below the exit price
he gets as much less than the average as the mark is below the exit price. And he never gets more than the mark and the band. -/
theorem fairSell_price {average mark exit band fair : UInt64} (h : fairSell average mark exit band s = .ok fair s')
    (hband : band.toNat ≤ 10 ^ 4) :
    fair.toNat ≤ average.toNat ∧ fair.toNat * exit.toNat ≤ average.toNat * mark.toNat ∧
    fair.toNat * 10 ^ 4 ≤ mark.toNat * (10 ^ 4 + band.toNat) := by
  obtain ⟨_, hfair, _⟩ := fairSell_ok h hband
  have h1 := Nat.div_mul_le_self (average.toNat * mark.toNat) exit.toNat
  have h2 := Nat.div_mul_le_self (mark.toNat * (10 ^ 4 + band.toNat)) (10 ^ 4)
  generalize average.toNat * mark.toNat / exit.toNat = late at h1 hfair
  generalize mark.toNat * (10 ^ 4 + band.toNat) / 10 ^ 4 = most at h2 hfair
  exact ⟨by omega, Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h1, Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h2⟩

/- What `q` contracts at a price inside the band cost the vault at once is never more than the maintenance margin of these contracts.
`better` is what the price is better for the trader than the mark, and a tier has a band of at most `mm` bps (`tierOk_ok`). -/
theorem band_margin {q mark better band mm : Nat} (h : better * 10 ^ 4 ≤ mark * band) (hband : band ≤ mm) :
    worth q better ≤ margin q mark mm := by
  by_cases hq : q = 0
  · rw [hq]
    unfold worth
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  have h1 : q * better * 10 ^ 4 ≤ q * mark * mm := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_left _ hband))
  have h2 : q * mark ≤ worth q mark * 10 ^ 6 := worth_le.mp (Nat.le_refl _)
  have h3 : q * better * 10 ^ 4 ≤ worth q mark * mm * 10 ^ 6 := by
    rw [Nat.mul_right_comm (worth q mark)]
    exact Nat.le_trans h1 (Nat.mul_le_mul_right mm h2)
  have h4 := Nat.mul_le_mul_left (worth q mark) (Nat.le_add_right mm 20)
  unfold margin
  rw [ite_eq_right hq]
  refine Nat.le_trans (worth_le.mpr ?_) (Nat.le_max_right _ _)
  generalize worth q mark * mm = a at h3 h4
  generalize worth q mark * (mm + 20) = b at h4 ⊢
  omega

/- The vault pays for a fair price that is better for the trader than the mark only if it has the money in Core (`spare`). If it has not,
the trader gets the mark. -/
theorem payable_ok {q better most mark spare fair : UInt64} (h : payable q better most mark spare s = .ok fair s') :
    fair.toNat = (if spare.toNat < worth q.toNat better.toNat then mark.toNat else most.toNat) ∧ s' = s := by
  unfold payable at h
  obtain ⟨cost, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hcost, rfl⟩ := value_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  refine ⟨?_, rfl⟩
  rw [← hcost]
  by_cases hc : spare < cost
  · rw [ite_eq_left hc, ite_eq_left (lt_toNat.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt lt_toNat.mpr hc)]

/- Nothing is worth nothing. -/
private theorem worth_zero (q : Nat) : worth q 0 = 0 := by
  unfold worth
  rw [Nat.mul_zero]

/- For a buyer that is only ever a higher price, and what the vault pays at once is not more than it has to spare. -/
theorem payable_buy {q least mark spare fair : UInt64} (h : payable q (minus mark least) least mark spare s = .ok fair s') :
    least.toNat ≤ fair.toNat ∧ worth q.toNat (mark.toNat - fair.toNat) ≤ spare.toNat ∧ s' = s := by
  obtain ⟨hfair, hs⟩ := payable_ok h
  rw [minus_toNat] at hfair
  split at hfair <;> rename_i hc
  · rw [hfair, Nat.sub_self, worth_zero]
    refine ⟨?_, Nat.zero_le _, hs⟩
    refine Nat.le_of_not_lt fun hn => ?_
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hn), worth_zero] at hc
    omega
  · rw [hfair]
    exact ⟨Nat.le_refl _, Nat.not_lt.mp hc, hs⟩

/- For a seller it is only ever a lower price, and the same is true of what the vault pays. -/
theorem payable_sell {q most mark spare fair : UInt64} (h : payable q (minus most mark) most mark spare s = .ok fair s') :
    fair.toNat ≤ most.toNat ∧ worth q.toNat (fair.toNat - mark.toNat) ≤ spare.toNat ∧ s' = s := by
  obtain ⟨hfair, hs⟩ := payable_ok h
  rw [minus_toNat] at hfair
  split at hfair <;> rename_i hc
  · rw [hfair, Nat.sub_self, worth_zero]
    refine ⟨?_, Nat.zero_le _, hs⟩
    refine Nat.le_of_not_lt fun hn => ?_
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hn), worth_zero] at hc
    omega
  · rw [hfair]
    exact ⟨Nat.le_refl _, Nat.not_lt.mp hc, hs⟩

/- A mark is too far off for a new position exactly if it is more than four steps, rounded down, on the wrong side of the exit price: above
it for a buyer, and below it for a seller. -/
theorem tooFar_ok {mark exit step buys far : UInt64} (h : tooFar mark exit step buys s = .ok far s')
    (hstep : step.toNat ≤ 1000) :
    (far = 0 ↔ if buys = 1 then mark.toNat ≤ exit.toNat * (10 ^ 4 + 4 * step.toNat) / 10 ^ 4
      else exit.toNat ≤ mark.toNat * (10 ^ 4 + 4 * step.toNat) / 10 ^ 4) ∧ s' = s := by
  have h4 : (4 * step).toNat = 4 * step.toNat := mul_toNat (show 4 * step.toNat < 2 ^ 64 by omega)
  have hsum : (10000 + 4 * step).toNat = 10 ^ 4 + 4 * step.toNat := by
    rw [← h4]
    exact add_toNat (show 10 ^ 4 + (4 * step).toNat < 2 ^ 64 by omega)
  have hone : ¬ (1 : UInt64) = 0 := by decide
  unfold tooFar at h
  obtain ⟨most, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, hmost, rfl⟩ := fl_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  rw [hsum, ten4] at hmost
  refine ⟨?_, rfl⟩
  by_cases hb : buys = 1
  · have hb' := beq_iff_eq.mpr hb
    rw [ite_eq_left hb'] at hmost
    rw [ite_eq_left hb', ite_eq_left hb, ← hmost]
    split <;> rename_i hc <;> rw [lt_toNat] at hc
    · exact ⟨fun hn => absurd hn hone, fun hn => absurd hc (Nat.not_lt.mpr hn)⟩
    · exact ⟨fun _ => Nat.not_lt.mp hc, fun _ => rfl⟩
  · have hb' := mt beq_iff_eq.mp hb
    rw [ite_eq_right hb'] at hmost
    rw [ite_eq_right hb', ite_eq_right hb, ← hmost]
    split <;> rename_i hc <;> rw [lt_toNat] at hc
    · exact ⟨fun hn => absurd hn hone, fun hn => absurd hc (Nat.not_lt.mpr hn)⟩
    · exact ⟨fun _ => Nat.not_lt.mp hc, fun _ => rfl⟩

/-! ## 5. The two sides of the vault

`own` is the side that grows by a fill of `q` contracts, and `other` the opposite one. When a trader buys, `own` is net long
and `other` is net short. When he sells, it is the other way round.

The only sum is `own + q`. It does not wrap: `coverBuy_ok` and `coverSell_ok` say that `q` is below 2 ^ 64 / 10 ^ 4, and Core has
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
