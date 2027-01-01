import Pad.Move
import Proofs.EndSale

/-!
# The money that waits for Raydium (SPEC 6.13 to 6.15)

After the sale `aside` lamports wait in the coin's vault, and `out` coins in its coin vault. Two instructions can take them from there:

1. `migrate` takes all that waits out of the two vaults and makes the pool on Raydium.
2. `keep` puts a part of it into the coin's own pool, but only if Raydium has taken no pool for a long time. Between two parts `migrate` can
   still take the rest.

Both are refused when `aside` is 0, and the last of them leaves `aside` and `out` at 0. Only the end of the sale writes more into them
(`endSale_ok`). It needs status 1 (`spotBuy_last`) and leaves status 2, so nothing is moved twice. That nothing else pays out of `aside` is
in `Proofs.Aside`. After the move `collect` brings the creator's fees of the pool on Raydium into the vault, where the creator and the
protocol are owed them.

Theorems about payments say what the program asks for, and what is true right before. What System, Token and Raydium do inside of a call
is outside of these proofs: that Token pays what it is asked to, that Raydium takes both amounts as they are, and that no program writes to
an account of another one.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. The move (op 14) -/

/- Two words that are zeroed are two stores. -/
private theorem zero_both {d : UInt64} (h : CPI.zeroWords d Coin.out 2 s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    num s' d Coin.out = 0 ∧ num s' d Coin.aside = 0 ∧ OnlyAt d [Coin.out, Coin.aside] s s' := by
  rw [CPI.zeroWords, dite_eq_right (by decide)] at h
  obtain ⟨_, t, h1, k1⟩ := bind_ok h
  rw [CPI.zeroWords, dite_eq_right (by decide)] at k1
  obtain ⟨_, u, h2, k2⟩ := bind_ok k1
  rw [CPI.zeroWords, dite_eq_left (by decide)] at k2
  obtain ⟨_, rfl⟩ := pure_ok k2
  obtain ⟨w1, o1⟩ := store_ok h1 hd
  obtain ⟨w2, o2⟩ := store_ok (off := Coin.aside) h2 hd
  exact ⟨(o2.get hd).trans w1, w2, o1.trans o2⟩

/- The config account is only read. -/
private theorem config_same {acc : AccountView} {prog c : UInt64} (h : configData acc prog s = .ok c s') : s' = s := by
  unfold configData at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  cases requireOwner_readOnly _ _ _ _ _ _ h1
  obtain ⟨_, _, h2, k2⟩ := bind_ok k1
  cases h2
  obtain ⟨_, _, h3, k3⟩ := bind_ok k2
  cases (require_ok h3).2
  obtain ⟨_, _, h4, k4⟩ := bind_ok k3
  cases h4
  obtain ⟨_, _, h5, k5⟩ := bind_ok k4
  cases (require_ok h5).2
  exact (pure_ok k5).2

/- And so are all accounts when `migrate` checks them. -/
private theorem moveAccounts_ok {accs prog coin d : UInt64} (h : moveAccounts accs prog s = .ok d s')
    (hcoin : account accs 1 s = .ok coin s) : d = AccountView.dataPtr coin ∧ s' = s := by
  unfold moveAccounts at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  cases hcoin.symm.trans h1
  obtain ⟨_, _, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := coinData_ok h2
  subst e2
  obtain ⟨_, _, h3, k3⟩ := bind_ok k2
  cases account_same h3
  obtain ⟨_, _, h4, k4⟩ := bind_ok k3
  cases config_same h4
  obtain ⟨_, _, h5, k5⟩ := bind_ok k4
  cases account_same h5
  obtain ⟨_, _, h6, k6⟩ := bind_ok k5
  cases stored_same h6
  obtain ⟨_, _, h7, k7⟩ := bind_ok k6
  cases account_same h7
  obtain ⟨_, _, h8, k8⟩ := bind_ok k7
  cases stored_same h8
  obtain ⟨_, _, h9, k9⟩ := bind_ok k8
  cases account_same h9
  obtain ⟨_, _, h10, k10⟩ := bind_ok k9
  cases stored_same h10
  obtain ⟨_, _, h11, k11⟩ := bind_ok k10
  cases account_same h11
  obtain ⟨_, _, h12, k12⟩ := bind_ok k11
  cases stored_same h12
  obtain ⟨_, _, h13, k13⟩ := bind_ok k12
  cases account_same h13
  obtain ⟨_, _, h14, k14⟩ := bind_ok k13
  cases stored_same h14
  obtain ⟨_, _, h15, k15⟩ := bind_ok k14
  cases account_same h15
  obtain ⟨_, _, h16, k16⟩ := bind_ok k15
  cases words_same h16
  obtain ⟨_, _, h17, k17⟩ := bind_ok k16
  cases account_same h17
  obtain ⟨_, _, h18, k18⟩ := bind_ok k17
  cases words_same h18
  obtain ⟨_, _, h19, k19⟩ := bind_ok k18
  cases account_same h19
  obtain ⟨_, _, h20, k20⟩ := bind_ok k19
  cases words_same h20
  obtain ⟨rfl, e⟩ := pure_ok k20
  exact ⟨rfl, e⟩

/- The coin's place for the key of its pool gets the key at `src`, and nothing else changes. -/
private theorem pool_key {d src : UInt64} (h : LeanSVM.pubkeyCopy (d + Coin.pool) src s = .ok () s') (hd : d.toNat < 2 ^ 62) :
    OnlyAt d [Coin.pool, Coin.pool + 8, Coin.pool + 16, Coin.pool + 24] s s' ∧
    (src.toNat < 2 ^ 63 → src.toNat + 32 ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ src.toNat → key s' (d + Coin.pool) = key s src) := by
  have hd' : d.toNat < 2 ^ 63 := by omega
  unfold LeanSVM.pubkeyCopy at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  cases h1
  obtain ⟨_, t1, h2, k2⟩ := bind_ok k1
  obtain ⟨_, _, h3, k3⟩ := bind_ok k2
  cases h3
  obtain ⟨_, t2, h4, k4⟩ := bind_ok k3
  obtain ⟨_, _, h5, k5⟩ := bind_ok k4
  cases h5
  obtain ⟨_, t3, h6, k6⟩ := bind_ok k5
  obtain ⟨_, _, h7, k7⟩ := bind_ok k6
  cases h7
  rw [UInt64.add_assoc] at h4 h6 k7
  obtain ⟨w1, o1⟩ := store_ok (off := Coin.pool) h2 hd'
  obtain ⟨w2, o2⟩ := store_ok (off := Coin.pool + 8) h4 hd'
  obtain ⟨w3, o3⟩ := store_ok (off := Coin.pool + 16) h6 hd'
  obtain ⟨w4, o4⟩ := store_ok (off := Coin.pool + 24) k7 hd'
  refine ⟨((o1.trans o2).trans o3).trans o4, fun hsrc hapart => ?_⟩
  have v1 := UInt64.toNat_inj.mp ((((o2.trans o3).trans o4).get hd' (o := Coin.pool)).trans w1)
  have v2 := UInt64.toNat_inj.mp (((o3.trans o4).get hd' (o := Coin.pool + 8)).trans w2)
  have v3 := UInt64.toNat_inj.mp ((o4.get hd' (o := Coin.pool + 16)).trans w3)
  have v4 := UInt64.toNat_inj.mp w4
  have same {places : List UInt64} {t : SvmState} (o : OnlyAt d places s t) (k : UInt64) (hk : k.toNat ≤ 24)
      (hp : (places.all fun p => p.toNat + 8 ≤ Coin.size.toNat) = true := by decide +kernel) :
      t.readU64 (src + k) = s.readU64 (src + k) := by
    have e : (src + k).toNat = src.toNat + k.toNat := add_toNat (by omega)
    rw [List.all_eq_true] at hp
    exact o (src + k) (by omega) fun p hm => by have := of_decide_eq_true (hp p hm); omega
  unfold key
  rw [UInt64.add_assoc, UInt64.add_assoc, UInt64.add_assoc, v1, v2, v3, v4, same o1 8 (by decide), same (o1.trans o2) 16 (by decide),
    same ((o1.trans o2).trans o3) 24 (by decide)]

/- The move. All of `aside` leaves the vault: `cost` goes to the mover as lamports (`t1` to `t2`), and `money` to the mover's own account
for SOL (`t3` to `t4`). All of `out` leaves the coin vault (`t4` to `t5`). Both amounts are read before any call, and the vault has all of
`aside` then. With exactly `money` and `coins` a pool is made on Raydium (`t5` to `t6`), and the mover is emptied (`t6` to `t7`). These two
steps do not pass on the vaults. In the end nothing waits any more, and the coin has the key of its pool, which is account 5. -/
theorem migrate_ok {accs prog coin : UInt64} (h : migrate accs prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    ∃ (vault sol cost money coins signer mover pool : UInt64) (t1 t2 t3 t4 t5 t6 t7 : SvmState),
      account accs 2 s = .ok vault s ∧ tokensIn vault s = .ok sol s ∧ num s d Coin.aside ≤ sol.toNat ∧
      cost.toNat + money.toNat = num s d Coin.aside ∧ 0 < money.toNat ∧ coins.toNat = num s d Coin.out ∧
      paySol accs 19 (list3 (w 2) (w 4) (Pad.s 1)) cost d t1 = .ok () t2 ∧
      transfer accs 19 (list4 (w 2) (r 12) (w 6) (Pad.s 1)) money 9 signer t3 = .ok () t4 ∧
      transfer accs 19 (list4 (w 3) (r 13) (w 7) (Pad.s 1)) coins 6 signer t4 = .ok () t5 ∧
      makePool accs money coins mover t5 = .ok () t6 ∧ clearMover accs mover t6 = .ok () t7 ∧
      num s' d Coin.out = 0 ∧ num s' d Coin.aside = 0 ∧
      InCoin d [Coin.out, Coin.aside, Coin.pool, Coin.pool + 8, Coin.pool + 16, Coin.pool + 24] t7 s' ∧
      (∃ u, InCoin d [Coin.out, Coin.aside] t7 u ∧ account accs 5 u = .ok pool u ∧
        ((AccountView.keyPtr pool).toNat < 2 ^ 63 → (AccountView.keyPtr pool).toNat + 32 ≤ d.toNat ∨
          d.toNat + Coin.size.toNat ≤ (AccountView.keyPtr pool).toNat → key s' (d + Coin.pool) = key u (AccountView.keyPtr pool))) := by
  intro d
  have hd' : (AccountView.dataPtr coin).toNat < 2 ^ 63 := by omega
  unfold migrate at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, e1⟩ := moveAccounts_ok h1 hcoin
  subst e1
  obtain ⟨all, _, h2, k2⟩ := bind_ok k1
  obtain ⟨hall, e2⟩ := load_num h2
  cases e2
  obtain ⟨coins, _, h3, k3⟩ := bind_ok k2
  obtain ⟨hcoins, e3⟩ := load_num h3
  cases e3
  obtain ⟨_, _, h4, k4⟩ := bind_ok k3
  obtain ⟨_, e4⟩ := require_ok h4
  cases e4
  obtain ⟨vault, _, h5, k5⟩ := bind_ok k4
  cases account_same h5
  obtain ⟨sol, _, h6, k6⟩ := bind_ok k5
  cases tokens_same h6
  obtain ⟨_, _, h7, k7⟩ := bind_ok k6
  obtain ⟨hsol, e7⟩ := require_ok h7
  cases e7
  /- the two addresses -/
  obtain ⟨mover, _, _, k8⟩ := bind_ok k7
  obtain ⟨_, _, _, k9⟩ := bind_ok k8
  obtain ⟨_, _, _, k10⟩ := bind_ok k9
  obtain ⟨_, _, _, k11⟩ := bind_ok k10
  obtain ⟨_, _, _, k12⟩ := bind_ok k11
  obtain ⟨_, _, _, k13⟩ := bind_ok k12
  obtain ⟨_, _, _, k14⟩ := bind_ok k13
  /- the cost -/
  obtain ⟨_, _, _, k15⟩ := bind_ok k14
  obtain ⟨cost, _, _, k16⟩ := bind_ok k15
  obtain ⟨_, t1, h17, k17⟩ := bind_ok k16
  obtain ⟨hcost, e17⟩ := require_ok h17
  subst e17
  dsimp only at k17
  /- the calls -/
  obtain ⟨_, t2, h18, k18⟩ := bind_ok k17
  obtain ⟨signer, _, _, k19⟩ := bind_ok k18
  obtain ⟨_, t3, _, k20⟩ := bind_ok k19
  obtain ⟨_, t4, h21, k21⟩ := bind_ok k20
  obtain ⟨_, t5, h22, k22⟩ := bind_ok k21
  obtain ⟨_, t6, h23, k23⟩ := bind_ok k22
  obtain ⟨_, t7, h24, k24⟩ := bind_ok k23
  /- the coin account -/
  obtain ⟨_, t8, h25, k25⟩ := bind_ok k24
  obtain ⟨hout, haside, o⟩ := zero_both h25 hd'
  obtain ⟨pool, _, h26, k26⟩ := bind_ok k25
  cases account_same h26
  obtain ⟨_, t9, h27, k27⟩ := bind_ok k26
  obtain ⟨o', hkey⟩ := pool_key h27 hd.2
  have hlt : cost.toNat < all.toNat := lt_toNat.mp (of_decide_eq_true hcost)
  have hmoney := sub_toNat (a := all) (b := cost) (Nat.le_of_lt hlt)
  have hle : all.toNat ≤ sol.toNat := le_toNat.mp (of_decide_eq_true hsol)
  have hlog : key s' (AccountView.dataPtr coin + Coin.pool) = key t9 (AccountView.dataPtr coin + Coin.pool) := by cases k27; rfl
  refine ⟨vault, sol, cost, all - cost, coins, signer, mover, pool, t1, t2, t3, t4, t5, t6, t7, h5, h6, by rw [hall]; exact hle,
    by rw [hall]; omega, by omega, hcoins.symm, h18, h21, h22, h23, h24, ?_, ?_, ?_, t8, o.inCoin, h26,
    fun h1 h2 => hlog.trans (hkey h1 h2)⟩
  · rw [log_same k27, o'.get hd', hout]
  · rw [log_same k27, o'.get hd', haside]
  · exact (o.inCoin.trans o'.inCoin).trans (log_inCoin k27)

/- It is refused when nothing waits: before the end of the sale, and after a move or `keep`. -/
theorem migrate_refused {accs prog coin : UInt64} (hcoin : account accs 1 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62)
    (h : num s (AccountView.dataPtr coin) Coin.aside = 0) : migrate accs prog s ≠ .ok () s' := by
  intro hok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩ := migrate_ok hok hcoin hd
  omega

/-! ## 2. Without a pool on Raydium (op 16) -/

/- One part of what waits, in numbers: `part` of `all` lamports with `coins` of `out` coins. -/
private theorem part_most {all out part coins y : Nat} (hall : 0 < all) (hpart : part ≤ all) (hmost : part ≤ y / 512 * all / out)
    (hout : 0 < out) (hcoins : coins = out * part / all) :
    coins ≤ out ∧ 512 * coins ≤ y ∧ coins * all ≤ out * part ∧ out * part < (coins + 1) * all ∧ (part = all → coins = out) ∧
      (part < all → coins < out) := by
  have h1 := (Nat.le_div_iff_mul_le hout).mp hmost
  have h2 : coins ≤ y / 512 := by
    rw [hcoins]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm out, Nat.mul_comm all]; exact h1)
  obtain ⟨h3, h4⟩ := floor_bounds (out * part) all hall
  rw [← hcoins] at h3 h4
  refine ⟨?_, by omega, h3, h4, fun h => by rw [hcoins, h, Nat.mul_div_cancel _ hall], fun h => ?_⟩
  · rw [hcoins]
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm all]; exact Nat.mul_le_mul_left _ hpart)
  · rw [hcoins]
    exact (Nat.div_lt_iff_lt_mul hall).mpr (Nat.mul_lt_mul_of_pos_left h hout)

/- How much money one part has. -/
theorem partOf_ok {x y all out part : UInt64} (h : partOf x y all out s = .ok part s') :
    part.toNat = min all.toNat (min (x.toNat / 512) (y.toNat / 512 * all.toNat / out.toNat)) ∧ 0 < out.toNat ∧ s' = s := by
  unfold partOf at h
  obtain ⟨most, _, h1, k1⟩ := bind_ok h
  obtain ⟨hout, hmost, rfl⟩ := fl_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  rw [UInt64.toNat_div, show (512 : UInt64).toNat = 512 from rfl] at hmost
  exact ⟨by rw [lesser_toNat, lesser_toNat, hmost, UInt64.toNat_div, show (512 : UInt64).toNat = 512 from rfl], hout, rfl⟩

/- One part. `part` lamports that waited go into the coin's own pool, with the same share of the coins that waited, rounded down. Neither is
more than a 512th of what is in the pool. Nothing is lost on the way, and the last part leaves both at 0. This is refused if nothing waits,
and until `patience` slots, 2,800,000, have passed since `ended`. That goes on, so that the next part may follow 50 slots later. No other
number of the coin changes, and no money leaves the vaults. -/
theorem keep_ok {accs prog coin : UInt64} (h : keep accs prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    ∃ part coins : Nat,
      part = min (num s d Coin.aside) (min (num s d Coin.x / 512) (num s d Coin.y / 512 * num s d Coin.aside / num s d Coin.out)) ∧
      coins = num s d Coin.out * part / num s d Coin.aside ∧ 512 * part ≤ num s d Coin.x ∧ 512 * coins ≤ num s d Coin.y ∧
      num s' d Coin.x = num s d Coin.x + part ∧ num s' d Coin.aside + part = num s d Coin.aside ∧
      num s' d Coin.y = num s d Coin.y + coins ∧ num s' d Coin.out + coins = num s d Coin.out ∧
      (num s' d Coin.aside = 0 ↔ num s' d Coin.out = 0) ∧
      0 < num s d Coin.aside ∧ 0 < num s d Coin.out ∧ num s d Coin.ended + 2800000 ≤ s.slot.toNat ∧
      num s' d Coin.ended + 2800000 = s.slot.toNat + 50 ∧
      InCoin d [Coin.x, Coin.y, Coin.out, Coin.aside, Coin.ended] s s' := by
  intro d
  have hd' : (AccountView.dataPtr coin).toNat < 2 ^ 63 := by omega
  unfold keep at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  cases hcoin.symm.trans h1
  obtain ⟨_, _, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := coinData_ok h2
  subst e2
  obtain ⟨all, _, h3, k3⟩ := bind_ok k2
  obtain ⟨hall, e3⟩ := load_num h3
  cases e3
  obtain ⟨out, _, h4, k4⟩ := bind_ok k3
  obtain ⟨hout, e4⟩ := load_num h4
  cases e4
  obtain ⟨_, _, h5, k5⟩ := bind_ok k4
  obtain ⟨hpos, e5⟩ := require_ok h5
  cases e5
  obtain ⟨slot, t1, h6, k6⟩ := bind_ok k5
  have hslot := (clock_ok h6).1
  have o1 := clock_inCoin (d := AccountView.dataPtr coin) h6
  obtain ⟨ended, _, h7, k7⟩ := bind_ok k6
  obtain ⟨hended, e7⟩ := load_num h7
  cases e7
  rw [o1.get hd] at hended
  obtain ⟨due, _, h8, k8⟩ := bind_ok k7
  obtain ⟨hdue, _, e8⟩ := checkedAdd64_ok h8
  cases e8
  obtain ⟨_, _, h9, k9⟩ := bind_ok k8
  obtain ⟨hlate, e9⟩ := require_ok h9
  cases e9
  obtain ⟨x, _, h10, k10⟩ := bind_ok k9
  obtain ⟨hx, e10⟩ := load_num h10
  cases e10
  rw [o1.get hd] at hx
  obtain ⟨y, _, h11, k11⟩ := bind_ok k10
  obtain ⟨hy, e11⟩ := load_num h11
  cases e11
  rw [o1.get hd] at hy
  obtain ⟨part, _, h12, k12⟩ := bind_ok k11
  obtain ⟨hpart, hpos', e12⟩ := partOf_ok h12
  cases e12
  obtain ⟨coins, _, h13, k13⟩ := bind_ok k12
  obtain ⟨_, hcoins, e13⟩ := fl_ok h13
  cases e13
  obtain ⟨x', _, h14, k14⟩ := bind_ok k13
  obtain ⟨hx', _, e14⟩ := checkedAdd64_ok h14
  cases e14
  obtain ⟨y', _, h15, k15⟩ := bind_ok k14
  obtain ⟨hy', _, e15⟩ := checkedAdd64_ok h15
  cases e15
  obtain ⟨_, t2, h16, k16⟩ := bind_ok k15
  obtain ⟨w1, o2⟩ := store_ok h16 hd'
  obtain ⟨_, t3, h17, k17⟩ := bind_ok k16
  obtain ⟨w2, o3⟩ := store_ok h17 hd'
  obtain ⟨_, t4, h18, k18⟩ := bind_ok k17
  obtain ⟨w3, o4⟩ := store_ok h18 hd'
  obtain ⟨_, t5, h19, k19⟩ := bind_ok k18
  obtain ⟨w4, o5⟩ := store_ok h19 hd'
  obtain ⟨_, t6, h20, k20⟩ := bind_ok k19
  obtain ⟨w5, o6⟩ := store_ok h20 hd'
  have hpos : 0 < all.toNat := lt_toNat.mp (of_decide_eq_true hpos)
  have hlate := le_toNat.mp (of_decide_eq_true hlate)
  have hwait : patience.toNat = 2800000 := rfl
  have htime := hlate
  rw [hdue, ← hended, hwait, hslot] at htime
  obtain ⟨p1, p2, _, _, p5, p6⟩ := part_most (y := y.toNat) hpos (by omega) (by omega) hpos' hcoins
  have hnext : (slot - patience + pause).toNat + 2800000 = slot.toNat + 50 := by
    have h1 := sub_toNat (a := slot) (b := patience) (by omega)
    have h2 : pause.toNat = 50 := rfl
    have h3 := slot.toNat_lt
    rw [add_toNat (by omega), h1]
    omega
  have v1 : num s' (AccountView.dataPtr coin) Coin.x = x.toNat + part.toNat := by
    rw [log_same k20, o6.get hd', o5.get hd', o4.get hd', o3.get hd', w1, hx']
  have v2 : num s' (AccountView.dataPtr coin) Coin.y = y.toNat + coins.toNat := by
    rw [log_same k20, o6.get hd', o5.get hd', o4.get hd', w2, hy']
  have v3 : num s' (AccountView.dataPtr coin) Coin.out = out.toNat - coins.toNat := by
    rw [log_same k20, o6.get hd', o5.get hd', w3, sub_toNat p1]
  have v4 : num s' (AccountView.dataPtr coin) Coin.aside = all.toNat - part.toNat := by
    rw [log_same k20, o6.get hd', w4, sub_toNat (by omega)]
  have v5 : num s' (AccountView.dataPtr coin) Coin.ended + 2800000 = slot.toNat + 50 := by
    rw [log_same k20, w5, hnext]
  refine ⟨part.toNat, coins.toNat, by rw [hall, hx, hy, hout]; exact hpart, by rw [hout, hall]; exact hcoins, by rw [hx]; omega,
    by rw [hy]; exact p2, by rw [v1, hx], by rw [v4, hall]; omega, by rw [v2, hy], by rw [v3, hout]; omega, ?_, by rw [hall]; exact hpos,
    by rw [hout]; exact hpos', htime, by rw [v5, hslot], ?_⟩
  · rw [v3, v4]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := p5 (by omega)
      omega
    · refine Classical.byContradiction fun hn => ?_
      have := p6 (by omega)
      omega
  · exact (o1.add ((((((o2.trans o3).trans o4).trans o5).trans o6)).inCoin
      (places := [Coin.x, Coin.y, Coin.out, Coin.aside, Coin.ended]))).trans (log_inCoin k20)

/- So no part is moved too early, and none when nothing waits. -/
theorem keep_refused {accs prog coin : UInt64} (hcoin : account accs 0 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62)
    (h : num s (AccountView.dataPtr coin) Coin.aside = 0 ∨
      s.slot.toNat < num s (AccountView.dataPtr coin) Coin.ended + 2800000) : keep accs prog s ≠ .ok () s' := by
  intro hok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _, h2, _⟩ := keep_ok hok hcoin hd
  omega

/- This comes to an end. A part is above 0 as long as the coin's own pool has 512 lamports and a 512th of its coins is worth a lamport of
what waits. When no more than a 512th of each side waits, all of it goes in at once. -/
theorem keep_ends {accs prog coin : UInt64} (h : keep accs prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    (512 ≤ num s d Coin.x → num s d Coin.out ≤ num s d Coin.y / 512 * num s d Coin.aside →
      num s' d Coin.aside < num s d Coin.aside) ∧
    (num s d Coin.aside ≤ num s d Coin.x / 512 → num s d Coin.out ≤ num s d Coin.y / 512 →
      num s' d Coin.aside = 0 ∧ num s' d Coin.out = 0) := by
  intro d
  obtain ⟨part, coins, hpart, _, _, _, _, haside, _, _, hboth, hall, hout, _⟩ := keep_ok h hcoin hd
  have haside : num s' d Coin.aside + part = num s d Coin.aside := haside
  have hpart : part =
      min (num s d Coin.aside) (min (num s d Coin.x / 512) (num s d Coin.y / 512 * num s d Coin.aside / num s d Coin.out)) := hpart
  have hall : 0 < num s d Coin.aside := hall
  refine ⟨fun hx hy => ?_, fun hx hy => ?_⟩
  · have h1 : 1 ≤ num s d Coin.y / 512 * num s d Coin.aside / num s d Coin.out :=
      (Nat.le_div_iff_mul_le hout).mpr (by rw [Nat.one_mul]; exact hy)
    omega
  · have h1 : num s d Coin.aside ≤ num s d Coin.y / 512 * num s d Coin.aside / num s d Coin.out :=
      (Nat.le_div_iff_mul_le hout).mpr (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hy)
    have h2 : num s' d Coin.aside = 0 := by omega
    exact ⟨h2, hboth.mp h2⟩

/- A part has less than one unit of a coin too few for the price at which `all` lamports wait with `out` coins. -/
private theorem price_mixed {x y all out part coins : Nat} (hall : 0 < all) (h1 : coins * all ≤ out * part)
    (h2 : out * part < (coins + 1) * all) :
    (x * out ≤ all * y → x * (y + coins) ≤ (x + part) * y ∧ (x + part) * out < all * (y + coins + 1)) ∧
    (all * y ≤ x * out → (x + part) * y ≤ x * (y + coins + 1) ∧ all * (y + coins) ≤ (x + part) * out) := by
  have e1 := Nat.mul_comm out part
  have e2 := Nat.mul_comm coins all
  have e3 := Nat.mul_comm (coins + 1) all
  refine ⟨fun hp => ⟨?_, ?_⟩, fun hp => ⟨?_, ?_⟩⟩
  · have h3 : x * coins ≤ part * y := by
      refine Nat.le_of_mul_le_mul_right ?_ hall
      calc x * coins * all = x * (coins * all) := Nat.mul_assoc _ _ _
        _ ≤ x * (out * part) := Nat.mul_le_mul_left _ h1
        _ = x * out * part := (Nat.mul_assoc _ _ _).symm
        _ ≤ all * y * part := Nat.mul_le_mul_right _ hp
        _ = part * y * all := by ac_rfl
    rw [Nat.mul_add, Nat.add_mul]
    omega
  · rw [Nat.add_mul, Nat.add_assoc, Nat.mul_add]
    omega
  · have h3 : part * y ≤ x * (coins + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ hall
      calc part * y * all = all * y * part := by ac_rfl
        _ ≤ x * out * part := Nat.mul_le_mul_right _ hp
        _ = x * (out * part) := Nat.mul_assoc _ _ _
        _ ≤ x * ((coins + 1) * all) := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
        _ = x * (coins + 1) * all := (Nat.mul_assoc _ _ _).symm
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_add]
    omega
  · rw [Nat.add_mul, Nat.mul_add]
    omega

/- After a part the price of the coin's own pool is between its old one and the price at which the money waits with the coins. That is the
last price of the sale (`endSale_price`). A coin costs `x / y`, and the rounding moves that by less than one unit of a coin. -/
theorem keep_price {accs prog coin : UInt64} (h : keep accs prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    (num s d Coin.x * num s d Coin.out ≤ num s d Coin.aside * num s d Coin.y →
      num s d Coin.x * num s' d Coin.y ≤ num s' d Coin.x * num s d Coin.y ∧
      num s' d Coin.x * num s d Coin.out < num s d Coin.aside * (num s' d Coin.y + 1)) ∧
    (num s d Coin.aside * num s d Coin.y ≤ num s d Coin.x * num s d Coin.out →
      num s' d Coin.x * num s d Coin.y ≤ num s d Coin.x * (num s' d Coin.y + 1) ∧
      num s d Coin.aside * num s' d Coin.y ≤ num s' d Coin.x * num s d Coin.out) := by
  intro d
  obtain ⟨part, coins, _, hcoins, _, _, hx, _, hy, _, _, hall, _⟩ := keep_ok h hcoin hd
  obtain ⟨h1, h2⟩ := floor_bounds (num s d Coin.out * part) (num s d Coin.aside) hall
  rw [show num s d Coin.out * part / num s d Coin.aside = coins from hcoins.symm] at h1 h2
  rw [show num s' d Coin.x = num s d Coin.x + part from hx, show num s' d Coin.y = num s d Coin.y + coins from hy]
  exact price_mixed hall h1 h2

/- `money` and `coins` go into a pool that had `x` and `y`, and `others` coins have the claim on it. -/
private theorem claim_mixed {x y money coins others : Nat} (hpos : 0 < y + others) :
    (x + money) * others / (y + coins + others) ≤ x * others / (y + others) + money ∧
    (x * coins ≤ money * (y + others) → x * others / (y + others) ≤ (x + money) * others / (y + coins + others)) := by
  constructor
  · refine Nat.le_trans (Nat.div_le_div_left (by omega) hpos) ?_
    rw [← Nat.add_mul_div_right _ _ hpos]
    refine Nat.div_le_div_right ?_
    rw [Nat.add_mul, Nat.mul_add]
    omega
  · intro hprice
    have h1 := Nat.div_mul_le_self (x * others) (y + others)
    generalize x * others / (y + others) = claim at h1 ⊢
    have h2 : claim * coins ≤ money * others := by
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc claim * coins * (y + others) = claim * (y + others) * coins := Nat.mul_right_comm _ _ _
        _ ≤ x * others * coins := Nat.mul_le_mul_right _ h1
        _ = x * coins * others := Nat.mul_right_comm _ _ _
        _ ≤ money * (y + others) * others := Nat.mul_le_mul_right _ hprice
        _ = money * others * (y + others) := Nat.mul_right_comm _ _ _
    rw [Nat.le_div_iff_mul_le (by omega), Nat.add_mul, show y + coins + others = y + others + coins by omega, Nat.mul_add]
    omega

/- What the vault has to hold does not grow by a part: the claim of the holders rises by no more than the money that does not wait any more.
And the claim does not fall as long as a coin costs at most `(y + others) / y` times as much in the coin's own pool as where the money
waits. Above that the coins come in so cheaply that the claim can fall. -/
theorem keep_claim {accs prog coin before after : UInt64} {t t' : SvmState} (h : keep accs prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62)
    (hbefore : claimNow (AccountView.dataPtr coin) s = .ok before t) (hafter : claimNow (AccountView.dataPtr coin) s' = .ok after t')
    (hended : num s (AccountView.dataPtr coin) Coin.yEnd = 0 ∧ num s (AccountView.dataPtr coin) Coin.lp = 0)
    (hpos : 0 < num s (AccountView.dataPtr coin) Coin.y) :
    let d := AccountView.dataPtr coin
    let others := 10 ^ 15 - (num s d Coin.y + num s d Coin.out + num s d Coin.stock)
    after.toNat + num s' d Coin.aside ≤ before.toNat + num s d Coin.aside ∧
    (num s d Coin.x * num s d Coin.out ≤ num s d Coin.aside * (num s d Coin.y + others) → before.toNat ≤ after.toNat) := by
  intro d others
  obtain ⟨part, coins, _, hcoins, _, _, hx, haside, hy, hout, _, hall, _, _, _, o⟩ := keep_ok h hcoin hd
  have h3 := (floor_bounds (num s d Coin.out * part) (num s d Coin.aside) hall).1
  rw [show num s d Coin.out * part / num s d Coin.aside = coins from hcoins.symm] at h3
  have haside : num s' d Coin.aside + part = num s d Coin.aside := haside
  have hall : 0 < num s d Coin.aside := hall
  obtain ⟨h1, _⟩ := claimNow_ok hbefore
  obtain ⟨h2, _⟩ := claimNow_ok hafter
  rw [hended.1, hended.2] at h1
  rw [o.get hd (o := Coin.yEnd), o.get hd (o := Coin.lp), o.get hd (o := Coin.stock), hended.1, hended.2, hx, hy] at h2
  have e1 : 10 ^ 15 - (num s d Coin.y - 0) - (0 + num s d Coin.out) - num s d Coin.stock = others := by omega
  have e2 : 10 ^ 15 - (num s d Coin.y + coins - 0) - (0 + num s' d Coin.out) - num s d Coin.stock = others := by
    have hout : num s' d Coin.out + coins = num s d Coin.out := hout
    omega
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨h4, h5⟩ := claim_mixed (x := num s d Coin.x) (y := num s d Coin.y) (money := part) (coins := coins) (others := others)
    (Nat.add_pos_left hpos _)
  change before.toNat = num s d Coin.x * others / (num s d Coin.y + others) at h1
  change after.toNat = (num s d Coin.x + part) * others / (num s d Coin.y + coins + others) at h2
  rw [← h1, ← h2] at h4 h5
  refine ⟨by omega, fun hprice => h5 (Nat.le_of_mul_le_mul_right ?_ hall)⟩
  calc num s d Coin.x * coins * num s d Coin.aside = num s d Coin.x * (coins * num s d Coin.aside) := Nat.mul_assoc _ _ _
    _ ≤ num s d Coin.x * (num s d Coin.out * part) := Nat.mul_le_mul_left _ h3
    _ = num s d Coin.x * num s d Coin.out * part := (Nat.mul_assoc _ _ _).symm
    _ ≤ num s d Coin.aside * (num s d Coin.y + others) * part := Nat.mul_le_mul_right _ hprice
    _ = part * (num s d Coin.y + others) * num s d Coin.aside := by ac_rfl

/-! ## 3. Fees of the pool on Raydium (op 15) -/

/- Where the record of a token account is. To look for it only reads. -/
private theorem tokenRecord_ok {acc : AccountView} {size record : UInt64} (h : tokenRecord acc size s = .ok record s') :
    record = AccountView.dataPtr acc ∧ s' = s := by
  unfold tokenRecord at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  cases words_same h1
  obtain ⟨_, _, h2, k2⟩ := bind_ok k1
  cases h2
  obtain ⟨_, _, h3, k3⟩ := bind_ok k2
  cases (require_ok h3).2
  obtain ⟨rfl, e⟩ := pure_ok k3
  exact ⟨rfl, e⟩

/- All SOL in the mover's account (`all`) goes into the coin's vault, from `u` to `v`. Right after it the creator is owed his share, rounded
down, and the protocol the rest. So together they are owed exactly what came in, and nothing else of the coin changes. -/
theorem collect_ok {accs prog coin : UInt64} (h : collect accs prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63) :
    let d := AccountView.dataPtr coin
    ∃ (source all part mover : UInt64) (u v : SvmState), account accs 3 u = .ok source u ∧ tokensIn source u = .ok all u ∧
      0 < all.toNat ∧ transfer accs 5 (list4 (w 3) (r 4) (w 1) (Pad.s 2)) all 9 mover u = .ok () v ∧
      part.toNat = all.toNat * num v d Coin.feeCreator / 10 ^ 4 ∧ part.toNat ≤ all.toNat ∧
      num s' d Coin.creatorOwed = num v d Coin.creatorOwed + part.toNat ∧
      num s' d Coin.protocolOwed = num v d Coin.protocolOwed + (all.toNat - part.toNat) ∧ owed s' d = owed v d + all.toNat ∧
      InCoin d [Coin.creatorOwed, Coin.protocolOwed] v s' := by
  intro d
  unfold collect at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  cases hcoin.symm.trans h1
  obtain ⟨_, _, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := coinData_ok h2
  subst e2
  obtain ⟨_, _, _, k3⟩ := bind_ok k2
  obtain ⟨_, _, _, k4⟩ := bind_ok k3
  obtain ⟨_, _, _, k5⟩ := bind_ok k4
  obtain ⟨_, _, _, k6⟩ := bind_ok k5
  obtain ⟨mover, _, _, k7⟩ := bind_ok k6
  obtain ⟨_, _, _, k8⟩ := bind_ok k7
  obtain ⟨_, _, _, k9⟩ := bind_ok k8
  obtain ⟨_, _, _, k10⟩ := bind_ok k9
  obtain ⟨source, u, h11, k11⟩ := bind_ok k10
  cases account_same h11
  obtain ⟨record, _, h12, k12⟩ := bind_ok k11
  obtain ⟨rfl, e12⟩ := tokenRecord_ok h12
  cases e12
  obtain ⟨all, _, h13, k13⟩ := bind_ok k12
  obtain ⟨hall, e13⟩ := load_ok h13
  cases e13
  obtain ⟨_, _, h14, k14⟩ := bind_ok k13
  obtain ⟨hpos, e14⟩ := require_ok h14
  cases e14
  obtain ⟨_, v, h15, k15⟩ := bind_ok k14
  obtain ⟨share, _, h16, k16⟩ := bind_ok k15
  obtain ⟨hshare, e16⟩ := load_num h16
  cases e16
  obtain ⟨part, _, h17, k17⟩ := bind_ok k16
  obtain ⟨_, hpart, e17⟩ := fl_ok h17
  cases e17
  rw [← hshare, show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hpart
  obtain ⟨there, _, h18, k18⟩ := bind_ok k17
  obtain ⟨hthere, e18⟩ := load_num h18
  cases e18
  obtain ⟨sum, _, h19, k19⟩ := bind_ok k18
  obtain ⟨hsum, _, e19⟩ := checkedAdd64_ok h19
  cases e19
  obtain ⟨_, t1, h20, k20⟩ := bind_ok k19
  obtain ⟨w1, o1⟩ := store_ok h20 hd
  obtain ⟨there2, _, h21, k21⟩ := bind_ok k20
  obtain ⟨hthere2, e21⟩ := load_num h21
  cases e21
  obtain ⟨rest, _, h22, k22⟩ := bind_ok k21
  obtain ⟨hrest, hle, e22⟩ := checkedSub64_ok h22
  cases e22
  obtain ⟨sum2, _, h23, k23⟩ := bind_ok k22
  obtain ⟨hsum2, _, e23⟩ := checkedAdd64_ok h23
  cases e23
  obtain ⟨_, t2, h24, k24⟩ := bind_ok k23
  obtain ⟨w2, o2⟩ := store_ok h24 hd
  have v1 : num s' (AccountView.dataPtr coin) Coin.creatorOwed = num v (AccountView.dataPtr coin) Coin.creatorOwed + part.toNat := by
    rw [log_same k24, o2.get hd, w1, hsum, hthere]
  have v2 : num s' (AccountView.dataPtr coin) Coin.protocolOwed =
      num v (AccountView.dataPtr coin) Coin.protocolOwed + (all.toNat - part.toNat) := by
    rw [log_same k24, w2, hsum2, hrest, ← hthere2, o1.get hd]
  refine ⟨source, all, part, mover, _, v, h11, ?_, lt_toNat.mp (of_decide_eq_true hpos), h15, hpart, hle, v1, v2, ?_,
    (o1.trans o2).inCoin.trans (log_inCoin k24)⟩
  · rw [hall]
    unfold tokensIn AccountView.readDataU64 AccountView.dataPtr
    rw [UInt64.add_assoc]
    rfl
  · change num s' (AccountView.dataPtr coin) Coin.creatorOwed + num s' (AccountView.dataPtr coin) Coin.protocolOwed =
      num v (AccountView.dataPtr coin) Coin.creatorOwed + num v (AccountView.dataPtr coin) Coin.protocolOwed + all.toNat
    rw [v1, v2]
    omega

end Pad.Proofs
