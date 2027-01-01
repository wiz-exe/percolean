import Pad.Quote
import Proofs.Quote
import Proofs.Vault

/-!
# A fill: what `quote` does with the numbers in the accounts (SPEC 7)

The files before this one are about the arithmetic alone. This one is about the functions of `Pad.Quote` that read the accounts,
decide and write, and in the end about `quote` itself:

1. `sizeOf`: an order that only reduces is never cut. For every other order the vault's money is at least the initial margin of both
   sides of the users as they are after it, and the side that grows is within its share of the coins that count for the limits before
   the fill. And nobody opens what nobody could close: the other side has the coins of no more than three quarters of Core's band.
2. `exitNow`, `spareAt`, `trade` and `book`: what they decide, what they write into the coin account, and that they write nothing else.
   Of what the vault earns with a fill, half goes into the fund for the market's buffer, and a quarter into `relief`. A closing beyond
   Core's band is filled at the edge of it while the curve is near, if `relief` can pay what that costs the vault.
3. `quote`: whatever Core asks for, if I3 to I6 and I8 held before a fill, they hold after it. The price is never better for the trader
   than the average price of the vault's coins, unless `relief` has paid the difference.

What Core does with the answer is outside of these proofs. It books the position at the mark, and the side for which the price is worse
than the mark pays the difference to the other one at once. `quote_keeps` counts what the vault pays, so its money in Core is enough for I8
after that too. Core also refuses a fill whose price is further from the mark than its band, unless both sides only reduce. `quote_edge`
says when a closing is inside the band. Nothing here says that Core takes every answer.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## Numbers in an account -/

/- The number at the place `off` in the data of an account. -/
def num (s : SvmState) (data off : UInt64) : Nat := (s.readU64 (data + off)).toNat

/- A load gives the number that is in the account and changes nothing. -/
theorem load_ok {p off v : UInt64} (h : loadU64 p off s = .ok v s') : v = s.readU64 (p + off) ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

/- The same with `num`. -/
theorem load_num {p off v : UInt64} (h : loadU64 p off s = .ok v s') : num s p off = v.toNat ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

/- The same for a single byte. -/
theorem load8_ok {p off : UInt64} {v : UInt8} (h : loadU8 p off s = .ok v s') : v = s.readU8 (p + off) ∧ s' = s := by
  cases h
  exact ⟨rfl, rfl⟩

/- Whatever only reads and checks leaves the state as it is. -/
private theorem ro_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : ReadOnly m) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  rw [hf a _ _ _ h2, hm _ _ _ h1]

private theorem ro_load {p off : UInt64} : ReadOnly (loadU64 p off) := fun _ _ _ h => (load_ok h).2
private theorem ro_pure {α : Type} {a : α} : ReadOnly (pure a : SolanaM α) := fun _ _ _ h => (pure_ok h).2
private theorem ro_fl {a b d : UInt64} : ReadOnly (fl a b d) := fun _ _ _ h => (fl_ok h).2.2
private theorem ro_cl {a b d : UInt64} : ReadOnly (cl a b d) := fun _ _ _ h => (cl_ok h).2.2

/- From `s` to `s'` nothing in the memory changed but the numbers at these places of the coin account at `d`. -/
def OnlyAt (d : UInt64) (places : List UInt64) (s s' : SvmState) : Prop :=
  ∀ a : UInt64, a.toNat + 8 < 2 ^ 64 → (∀ p ∈ places, a.toNat + 8 ≤ d.toNat + p.toNat ∨ d.toNat + p.toNat + 8 ≤ a.toNat) →
    s'.readU64 a = s.readU64 a

/- A store writes its number and changes nothing else. In Solana all accounts are far below the address 2 ^ 63. -/
theorem store_ok {d off v : UInt64} (h : storeU64 d off v s = .ok () s') (hd : d.toNat < 2 ^ 63)
    (hoff : off.toNat < 2 ^ 32 := by decide +kernel) : num s' d off = v.toNat ∧ OnlyAt d [off] s s' := by
  cases h
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e1 : (d + off).toNat = d.toNat + off.toNat := add_toNat (by omega)
  have e2 : (d + off + 8).toNat = d.toNat + off.toNat + 8 := by rw [add_toNat (by omega), e1, e8]
  refine ⟨by unfold num; rw [SvmState.readU64_writeU64_same], fun a ha hp => ?_⟩
  have hne := hp off (List.mem_singleton.mpr rfl)
  have e3 : (a + 8).toNat = a.toNat + 8 := add_toNat ha
  have most : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl
  refine SvmState.readU64_writeU64_disjoint _ _ _ _ ?_ ?_ ?_
  · rw [le_toNat, le_toNat, e1, e2, e3]
    omega
  · rw [le_toNat, e1, most]
    omega
  · rw [le_toNat, most]
    omega

/- The other numbers of the coin account are what they were. -/
theorem OnlyAt.get {d o : UInt64} {places : List UInt64} (h : OnlyAt d places s s') (hd : d.toNat < 2 ^ 63)
    (ho : (o.toNat < 2 ^ 32 && places.all fun p => o.toNat + 8 ≤ p.toNat || p.toNat + 8 ≤ o.toNat) = true := by
      decide +kernel) : num s' d o = num s d o := by
  rw [Bool.and_eq_true, List.all_eq_true] at ho
  have h1 := of_decide_eq_true ho.1
  have e : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
  unfold num
  rw [h (d + o) (by omega) fun p hp => ?_]
  rcases Bool.or_eq_true _ _ ▸ ho.2 p hp with h2 | h2 <;> have := of_decide_eq_true h2 <;> omega

/- The same for a list of numbers. -/
private theorem OnlyAt.gets {d : UInt64} {places fields : List UInt64} (h : OnlyAt d places s s') (hd : d.toNat < 2 ^ 63)
    (hf : (fields.all fun o => o.toNat < 2 ^ 32 && places.all fun p => o.toNat + 8 ≤ p.toNat || p.toNat + 8 ≤ o.toNat) = true := by
      decide +kernel) : ∀ o ∈ fields, num s' d o = num s d o :=
  fun o ho => h.get hd (List.all_eq_true.mp hf o ho)

/- The numbers of every other account are what they were too. -/
theorem OnlyAt.other {d m o : UInt64} {places : List UInt64} (h : OnlyAt d places s s') (hm : m.toNat + o.toNat + 8 < 2 ^ 64)
    (hd : m.toNat + o.toNat + 8 ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ m.toNat)
    (hp : (places.all fun p => p.toNat + 8 ≤ Coin.size.toNat) = true := by decide +kernel) : num s' m o = num s m o := by
  rw [List.all_eq_true] at hp
  have e : (m + o).toNat = m.toNat + o.toNat := add_toNat (by omega)
  unfold num
  rw [h (m + o) (by omega) fun p hq => ?_]
  have := of_decide_eq_true (hp p hq)
  omega

/- Two steps one after the other. -/
theorem OnlyAt.trans {d : UInt64} {A B : List UInt64} {s1 s2 s3 : SvmState} (h1 : OnlyAt d A s1 s2) (h2 : OnlyAt d B s2 s3) :
    OnlyAt d (A ++ B) s1 s3 := fun a ha hp =>
  (h2 a ha fun p hm => hp p (List.mem_append.mpr (.inr hm))).trans (h1 a ha fun p hm => hp p (List.mem_append.mpr (.inl hm)))

/- More places say less. -/
theorem OnlyAt.mono {d : UInt64} {A B : List UInt64} (h : OnlyAt d A s s')
    (hsub : (A.all fun p => B.any fun q => p == q) = true := by decide +kernel) : OnlyAt d B s s' := by
  rw [List.all_eq_true] at hsub
  intro a ha hp
  refine h a ha fun p hm => ?_
  obtain ⟨q, hq, he⟩ := List.any_eq_true.mp (hsub p hm)
  rw [beq_iff_eq.mp he]
  exact hp q hq

/-! ## 1. How much of an order the vault takes -/

/- The open longs and shorts of all users after a fill of `q` contracts. A trader who buys opens a long, or closes a short if
his order only reduces. -/
def sidesAfter (longs shorts q : Nat) (buys reduce : UInt64) : Nat × Nat :=
  if buys = 1 then if reduce = 1 then (longs, shorts - q) else (longs + q, shorts)
  else if reduce = 1 then (longs - q, shorts) else (longs, shorts + q)

private theorem sides_open {longs shorts q : Nat} {buys reduce : UInt64} (h : reduce ≠ 1) :
    sidesAfter longs shorts q buys reduce = if buys = 1 then (longs + q, shorts) else (longs, shorts + q) := by
  unfold sidesAfter
  rw [ite_eq_right h, ite_eq_right h]

private theorem sides_close {longs shorts q : Nat} {buys : UInt64} :
    sidesAfter longs shorts q buys 1 = if buys = 1 then (longs, shorts - q) else (longs - q, shorts) := rfl

/- An order that only reduces is taken whole, whatever the limits and the vault's money are. -/
theorem sizeOf_reduce {d ix buys q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys 1 s = .ok q s') :
    q = s.readU64 (ix + Request.asked) ∧ s' = s := by
  unfold sizeOf at h
  obtain ⟨asked, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  rw [ite_eq_left (by rfl)] at k1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  exact ⟨rfl, rfl⟩

/- So no order that only reduces is refused here, for whatever reason. -/
theorem sizeOf_closes (d ix buys : UInt64) (maker : AccountView) :
    sizeOf d maker ix buys 1 s = .ok (s.readU64 (ix + Request.asked)) s := rfl

private theorem ro_means {money im mark : UInt64} : ReadOnly (means money im mark) := by
  unfold means
  split
  · exact ro_pure
  · exact ro_bind ro_fl fun _ => ro_fl

/- The steps of `sizeOf` for an order that opens something. All numbers are the ones in the accounts. -/
private theorem size_parts {d ix buys reduce q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys reduce s = .ok q s')
    (hreduce : reduce ≠ 1) :
    let p := AccountView.dataPtr maker
    let asked := s.readU64 (ix + Request.asked)
    let mark := s.readU64 (ix + Request.mark)
    let x := s.readU64 (d + Coin.x)
    let y := s.readU64 (d + Coin.y)
    let lp := s.readU64 (d + Coin.lp)
    let longs := s.readU64 (d + Coin.longs)
    let shorts := s.readU64 (d + Coin.shorts)
    let band := s.readU64 (d + Coin.im) - s.readU64 (d + Coin.mm)
    ∃ money carry cap can : UInt64, money.toNat = num s p Portfolio.capital + num s p Portfolio.locked ∧
      means money (s.readU64 (d + Coin.im)) mark s = .ok carry s ∧
      (if buys = 1
        then limitOf x y lp mark (s.readU64 (d + Coin.maxLong)) s = .ok cap s ∧ carries carry shorts y band s = .ok can s ∧
          longSize asked y (s.readU64 (d + Coin.yEnd)) cap can longs s = .ok q s
        else limitOf x y lp mark (s.readU64 (d + Coin.maxShort)) s = .ok cap s ∧ carries carry longs y band s = .ok can s ∧
          shortSize asked cap can (s.readU64 (d + Coin.stock)) longs shorts s = .ok q s) ∧ s' = s := by
  unfold sizeOf at h
  obtain ⟨asked, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  rw [ite_eq_right (mt beq_iff_eq.mp hreduce)] at k1
  obtain ⟨capital, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := load_ok h2
  obtain ⟨locked, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, rfl⟩ := load_ok h3
  obtain ⟨money, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmoney, _, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨mark, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, rfl⟩ := load_ok h5
  obtain ⟨im, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, rfl⟩ := load_ok h6
  obtain ⟨carry, s7, hcarry, k7⟩ := bind_ok k6
  cases ro_means _ _ _ hcarry
  obtain ⟨y, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨rfl, rfl⟩ := load_ok h8
  obtain ⟨x, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨rfl, rfl⟩ := load_ok h9
  obtain ⟨lp, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨rfl, rfl⟩ := load_ok h10
  obtain ⟨bps, s11, h11, k11⟩ := bind_ok k10
  obtain ⟨rfl, rfl⟩ := load_ok h11
  obtain ⟨cap, s12, hcap, k12⟩ := bind_ok k11
  obtain ⟨_, rfl⟩ := limitOf_ok hcap
  obtain ⟨longs, s13, h13, k13⟩ := bind_ok k12
  obtain ⟨rfl, rfl⟩ := load_ok h13
  obtain ⟨shorts, s14, h14, k14⟩ := bind_ok k13
  obtain ⟨rfl, rfl⟩ := load_ok h14
  obtain ⟨im, s15, h15, k15⟩ := bind_ok k14
  obtain ⟨rfl, rfl⟩ := load_ok h15
  obtain ⟨mm, s16, h16, k16⟩ := bind_ok k15
  obtain ⟨rfl, rfl⟩ := load_ok h16
  obtain ⟨can, s17, hcan, k17⟩ := bind_ok k16
  cases ro_bind ro_fl (fun _ => ro_pure) _ _ _ hcan
  refine ⟨money, carry, cap, can, hmoney, hcarry, ?_⟩
  split at k17
  · rename_i hb
    rw [ite_eq_left hb] at hcap hcan
    obtain ⟨yEnd, s18, h18, k18⟩ := bind_ok k17
    obtain ⟨rfl, rfl⟩ := load_ok h18
    obtain ⟨_, _, rfl⟩ := longSize_ok k18
    rw [ite_eq_left (beq_iff_eq.mp hb)]
    exact ⟨⟨hcap, hcan, k18⟩, rfl⟩
  · rename_i hb
    rw [ite_eq_right hb] at hcap hcan
    obtain ⟨stock, s18, h18, k18⟩ := bind_ok k17
    obtain ⟨rfl, rfl⟩ := load_ok h18
    obtain ⟨_, rfl⟩ := shortSize_ok k18
    rw [ite_eq_right (mt beq_iff_eq.mpr hb)]
    exact ⟨⟨hcap, hcan, k18⟩, rfl⟩

/- Every other order is cut to what the vault can carry: its money is at least the initial margin of both sides as they are after the
fill, also if I8 did not hold before. The side that grows is within its share of the coins that count on the curve before the fill, at
Core's mark. It fits into a word. -/
theorem sizeOf_opens {d ix buys reduce q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys reduce s = .ok q s')
    (hreduce : reduce ≠ 1) (him : num s d Coin.im ≤ 10 ^ 4) :
    let money := num s (AccountView.dataPtr maker) Portfolio.capital + num s (AccountView.dataPtr maker) Portfolio.locked
    let after := sidesAfter (num s d Coin.longs) (num s d Coin.shorts) q.toNat buys reduce
    let coins := coinsFor (num s d Coin.x) (num s d Coin.y) (num s d Coin.lp) (num s ix Request.mark)
    (0 < q.toNat → margin (max after.1 after.2) (num s ix Request.mark) (num s d Coin.im) ≤ money ∧
      after.1 < 2 ^ 64 ∧ after.2 < 2 ^ 64 ∧
      if buys = 1 then after.1 * 10 ^ 4 * 10 ^ 4 ≤ coins * num s d Coin.maxLong
      else after.2 * 10 ^ 4 * 10 ^ 4 ≤ coins * num s d Coin.maxShort) ∧
    q.toNat ≤ num s ix Request.asked ∧ s' = s := by
  intro money after coins
  have him' : (s.readU64 (d + Coin.im)).toNat + 20 < 2 ^ 64 := by
    unfold num at him
    omega
  have hl : num s d Coin.longs < 2 ^ 64 := UInt64.toNat_lt _
  have hs : num s d Coin.shorts < 2 ^ 64 := UInt64.toNat_lt _
  obtain ⟨all, carry, cap, can, hall, hcarry, hc, hsame⟩ := size_parts h hreduce
  have hmoney : all.toNat = money := hall
  have hcap := cap.toNat_lt
  split at hc <;> rename_i hb
  · obtain ⟨hlimit, hcan, hsize⟩ := hc
    obtain ⟨hasked, hlimits⟩ := longSize_limits hsize
    refine ⟨fun hq => ?_, hasked, hsame⟩
    have e : after = (num s d Coin.longs + q.toNat, num s d Coin.shorts) := (sides_open hreduce).trans (ite_eq_left hb)
    rw [e, ite_eq_left hb, ← hmoney]
    exact ⟨longSize_keeps hcarry him' hcan hsize hq, Nat.lt_of_le_of_lt (hlimits hq).1 hcap, hs, longSize_share hlimit hsize hq⟩
  · obtain ⟨hlimit, hcan, hsize⟩ := hc
    obtain ⟨hasked, hlimits⟩ := shortSize_limits hsize
    refine ⟨fun hq => ?_, hasked, hsame⟩
    have e : after = (num s d Coin.longs, num s d Coin.shorts + q.toNat) := (sides_open hreduce).trans (ite_eq_right hb)
    rw [e, ite_eq_right hb, ← hmoney]
    exact ⟨shortSize_keeps hcarry him' hcan hsize hq, hl, Nat.lt_of_le_of_lt (hlimits hq).1 hcap, shortSize_share hlimit hsize hq⟩

/- Nobody opens what nobody could close. The vault takes nothing of an order that opens a position while the other side of the users has
more contracts than `roomFor` gives. -/
theorem sizeOf_room {d ix buys reduce q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys reduce s = .ok q s')
    (hreduce : reduce ≠ 1) (him : num s d Coin.im ≤ 10 ^ 4) (hmm : num s d Coin.mm ≤ num s d Coin.im) (hq : 0 < q.toNat) :
    (if buys = 1 then num s d Coin.shorts else num s d Coin.longs) ≤
      roomFor (num s d Coin.y) (num s d Coin.im - num s d Coin.mm) := by
  have hband : (s.readU64 (d + Coin.im) - s.readU64 (d + Coin.mm)).toNat = num s d Coin.im - num s d Coin.mm := sub_toNat hmm
  have hsmall : (s.readU64 (d + Coin.im) - s.readU64 (d + Coin.mm)).toNat ≤ 10 ^ 4 := by
    rw [hband]
    exact Nat.le_trans (Nat.sub_le _ _) him
  obtain ⟨_, carry, cap, can, _, _, hc, _⟩ := size_parts h hreduce
  rw [← hband]
  split at hc <;> rename_i hb
  · rw [ite_eq_left hb]
    exact longSize_room hc.2.1 hsmall hc.2.2 hq
  · rw [ite_eq_right hb]
    exact shortSize_room hc.2.1 hsmall hc.2.2 hq

/- Every fill keeps I8, whether it opens or closes: if the vault had what I8 asks for before it, it has what I8 asks for with
the new sides. After an opening fill that is true even if it had less before. -/
theorem sizeOf_keeps {d ix buys reduce q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys reduce s = .ok q s')
    (hq : 0 < q.toNat) (him : num s d Coin.im ≤ 10 ^ 4) (hmm : num s d Coin.mm ≤ num s d Coin.im) :
    let money := num s (AccountView.dataPtr maker) Portfolio.capital + num s (AccountView.dataPtr maker) Portfolio.locked
    let after := sidesAfter (num s d Coin.longs) (num s d Coin.shorts) q.toNat buys reduce
    let mark := num s ix Request.mark
    (reduce = 1 → must (num s d Coin.longs) (num s d Coin.shorts) mark (num s d Coin.im) (num s d Coin.mm) ≤ money) →
      must after.1 after.2 mark (num s d Coin.im) (num s d Coin.mm) ≤ money := by
  intro money after mark hbefore
  by_cases hr : reduce = 1
  · have hk := reduce_keeps (q := q.toNat) hmm (hbefore hr)
    subst hr
    by_cases hb : buys = 1
    · rw [show after = _ from sides_close.trans (ite_eq_left hb)]
      exact hk.2
    · rw [show after = _ from sides_close.trans (ite_eq_right hb)]
      exact hk.1
  · exact Nat.le_trans (must_le hmm) ((sizeOf_opens h hr him).1 hq).1

/-! ## 2. What a fill decides and writes -/

/- The exit price before a fill. A new position is possible only if the mark is not too far from it, and an order that only reduces is not
asked for that. -/
theorem exitNow_ok {d mark buys reduce exit : UInt64} (h : exitNow d mark buys reduce s = .ok exit s') :
    exit.toNat = exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort) ∧
    (reduce ≠ 1 → tooFar mark exit (s.readU64 (d + Coin.step)) buys s = .ok 0 s) ∧ s' = s := by
  unfold exitNow at h
  obtain ⟨x, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  obtain ⟨y, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := load_ok h2
  obtain ⟨netLong, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, rfl⟩ := load_ok h3
  obtain ⟨netShort, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨rfl, rfl⟩ := load_ok h4
  obtain ⟨e, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨he, rfl⟩ := exitPrice_ok h5
  obtain ⟨step, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, rfl⟩ := load_ok h6
  obtain ⟨far, s7, h7, k7⟩ := bind_ok k6
  cases ro_bind ro_fl (fun _ => ro_pure) _ _ _ h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hnear, rfl⟩ := require_ok h8
  obtain ⟨rfl, rfl⟩ := pure_ok k8
  refine ⟨he, fun hr => ?_, rfl⟩
  rcases Bool.or_eq_true _ _ ▸ hnear with hn | hn
  · exact absurd (beq_iff_eq.mp hn) hr
  · rw [beq_iff_eq.mp hn] at h7
    exact h7

/- An order that only reduces is never refused because the mark is too far off: whenever the exit price can be computed, it passes. -/
theorem exitNow_reduce {d mark buys exit far : UInt64}
    (hexit : exitPrice (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.netLong))
      (s.readU64 (d + Coin.netShort)) s = .ok exit s)
    (hfar : tooFar mark exit (s.readU64 (d + Coin.step)) buys s = .ok far s) : exitNow d mark buys 1 s = .ok exit s := by
  have run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} (h : m s = .ok a s) : (m >>= f) s = f a s := by
    rw [bind_apply, h]
  have load {p off : UInt64} : loadU64 p off s = .ok (s.readU64 (p + off)) s := rfl
  unfold exitNow
  rw [run load, run load, run load, run load, run hexit, run load, run hfar]
  rfl

/- What the vault has in Core above what I8 asks for with the sides that are in the coin account. -/
theorem spareAt_ok {d mark spare : UInt64} {maker : AccountView} (h : spareAt d maker mark s = .ok spare s')
    (him : num s d Coin.im ≤ 10 ^ 4) (hmm : num s d Coin.mm ≤ num s d Coin.im) :
    spare.toNat =
      num s (AccountView.dataPtr maker) Portfolio.capital + num s (AccountView.dataPtr maker) Portfolio.locked -
        must (num s d Coin.longs) (num s d Coin.shorts) mark.toNat (num s d Coin.im) (num s d Coin.mm) := by
  have hrate := rateFor_le (longs := num s d Coin.longs) (shorts := num s d Coin.shorts) hmm
  unfold spareAt at h
  obtain ⟨capital, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hcapital, rfl⟩ := load_num h1
  obtain ⟨locked, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hlocked, rfl⟩ := load_num h2
  obtain ⟨money, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hmoney, _, rfl⟩ := checkedAdd64_ok h3
  obtain ⟨longs, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hlongs, rfl⟩ := load_num h4
  obtain ⟨shorts, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hshorts, rfl⟩ := load_num h5
  obtain ⟨im, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨him', rfl⟩ := load_num h6
  obtain ⟨mm, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hmm', rfl⟩ := load_num h7
  obtain ⟨keep, s8, h8, k8⟩ := bind_ok k7
  rw [hlongs, hshorts, him', hmm'] at hrate ⊢
  rw [him'] at him
  obtain ⟨hkeep, rfl⟩ := marginOf_ok h8 (by rw [rateOf_ok]; omega)
  obtain ⟨rfl, rfl⟩ := pure_ok k8
  rw [minus_toNat, hkeep, hmoney, hcapital, hlocked, larger_toNat, rateOf_ok]
  rfl

private theorem ro_margin {q p rate : UInt64} : ReadOnly (marginOf q p rate) := by
  unfold marginOf
  split
  · exact ro_pure
  · exact ro_bind ro_cl fun _ => ro_bind ro_cl fun _ => ro_pure

private theorem ro_near {d mark exit buys reduce : UInt64} : ReadOnly (nearNow d mark exit buys reduce) := by
  unfold nearNow
  exact ro_bind ro_load fun _ => ro_bind (ro_bind ro_fl fun _ => ro_pure) fun _ => ro_pure

private theorem ro_spare {d mark : UInt64} {maker : AccountView} : ReadOnly (spareAt d maker mark) := by
  unfold spareAt
  exact ro_bind ro_load fun _ => ro_bind ro_load fun _ => ro_bind (fun _ _ _ h => (checkedAdd64_ok h).2.2) fun _ =>
    ro_bind ro_load fun _ => ro_bind ro_load fun _ => ro_bind ro_load fun _ => ro_bind ro_load fun _ =>
    ro_bind ro_margin fun _ => ro_pure

/- How much worse the price `a` is for the trader than `b`: what he pays more if he buys, and what he gets less if he sells. 0 if it is not
worse. The vault gains what the trader loses. -/
def worse (buys : UInt64) (a b : Nat) : Nat := if buys = 1 then a - b else b - a

/- What `q` contracts bring the vault at a price that is `better` for it than the fair one, rounded down. -/
def earned (q better : Nat) : Nat := q * better / 10 ^ 6

/- Of what the vault earns, half goes into the fund for the market's buffer and a quarter into `relief`, each rounded down. Nothing else in
the coin account changes. -/
theorem addFund_ok {d ours : UInt64} (h : addFund d ours s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    num s' d Coin.fund = num s d Coin.fund + ours.toNat / 2 ∧ num s' d Coin.relief = num s d Coin.relief + ours.toNat / 4 ∧
    OnlyAt d [Coin.fund, Coin.relief] s s' := by
  have half : (ours / 2).toNat = ours.toNat / 2 := UInt64.toNat_div ours 2
  have quarter : (ours / 4).toNat = ours.toNat / 4 := UInt64.toNat_div ours 4
  unfold addFund at h
  obtain ⟨there, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hthere, rfl⟩ := load_num h1
  obtain ⟨sum, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hw, o⟩ := store_ok h3 hd
  obtain ⟨there', s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hthere', rfl⟩ := load_num h4
  obtain ⟨sum', s5, h5, k5⟩ := bind_ok k4
  obtain ⟨hsum', _, rfl⟩ := checkedAdd64_ok h5
  obtain ⟨hw', o'⟩ := store_ok k5 hd
  refine ⟨?_, ?_, o.trans o'⟩
  · rw [o'.get hd (o := Coin.fund), hw, hsum, hthere, half]
  · rw [hw', hsum', ← hthere', o.get hd (o := Coin.relief), quarter]

/- What the coin account books for a fill that brings the vault `all` beyond the fair price, and that costs `relief` `cost`. The creator and
the protocol are owed their parts of `all`, each rounded down. Of the rest, which is the vault's (`ours`), half goes into the fund and a
quarter into `relief`. The two parts are never more than `all` in a config (`feesOk_ok`). -/
def Booked (d : UInt64) (all cost : Nat) (s s' : SvmState) : Prop :=
  num s' d Coin.creatorOwed = num s d Coin.creatorOwed + all * num s d Coin.spreadCreator / 10 ^ 4 ∧
  num s' d Coin.protocolOwed = num s d Coin.protocolOwed + all * num s d Coin.spreadProtocol / 10 ^ 4 ∧
  ∃ ours : Nat, num s' d Coin.fund = num s d Coin.fund + ours / 2 ∧ num s' d Coin.relief + cost = num s d Coin.relief + ours / 4 ∧
    (all = 0 → ours = 0) ∧ (num s d Coin.spreadCreator + num s d Coin.spreadProtocol ≤ 10 ^ 4 →
      ours = all - all * num s d Coin.spreadCreator / 10 ^ 4 - all * num s d Coin.spreadProtocol / 10 ^ 4)

/- What is booked from `t` to `u` is booked from `s` to `s'` too, if the steps before and after that leave these numbers alone. -/
private theorem Booked.within {d : UInt64} {all cost : Nat} {t u : SvmState} (h : Booked d all cost t u)
    (h1 : ∀ o ∈ [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief, Coin.spreadCreator, Coin.spreadProtocol],
      num t d o = num s d o)
    (h2 : ∀ o ∈ [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief], num s' d o = num u d o) : Booked d all cost s s' := by
  unfold Booked at h ⊢
  rw [h2 Coin.creatorOwed (by decide), h2 Coin.protocolOwed (by decide), h2 Coin.fund (by decide), h2 Coin.relief (by decide),
    ← h1 Coin.creatorOwed (by decide), ← h1 Coin.protocolOwed (by decide), ← h1 Coin.fund (by decide), ← h1 Coin.relief (by decide),
    ← h1 Coin.spreadCreator (by decide), ← h1 Coin.spreadProtocol (by decide)]
  exact h

/- Two parts of `all`, each rounded down, are not more than `all`. -/
private theorem two_parts {all a b : Nat} (h : a + b ≤ 10 ^ 4) : all * a / 10 ^ 4 + all * b / 10 ^ 4 ≤ all := by
  have h1 := Nat.mul_le_mul_left all h
  rw [Nat.mul_add] at h1
  generalize all * a = m at h1 ⊢
  generalize all * b = n at h1 ⊢
  omega

/- Every fill is booked like this, and nothing else in the coin account changes. -/
theorem filled_ok {d q better : UInt64} (h : filled d q better s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    Booked d (earned q.toNat better.toNat) 0 s s' ∧
    OnlyAt d [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief] s s' := by
  generalize hall : earned q.toNat better.toNat = all
  unfold filled at h
  obtain ⟨e, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, he, rfl⟩ := fl_ok h1
  obtain ⟨bps, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hbps, rfl⟩ := load_num h2
  obtain ⟨creator, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, hcreator, rfl⟩ := fl_ok h3
  obtain ⟨bps', s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hbps', rfl⟩ := load_num h4
  obtain ⟨protocol, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, hprotocol, rfl⟩ := fl_ok h5
  obtain ⟨there, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hthere, rfl⟩ := load_num h6
  obtain ⟨sum, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hsum, _, rfl⟩ := checkedAdd64_ok h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hw, o⟩ := store_ok h8 hd
  obtain ⟨there', s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hthere', rfl⟩ := load_num h9
  obtain ⟨sum', s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hsum', _, rfl⟩ := checkedAdd64_ok h10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok k10
  obtain ⟨hw', o'⟩ := store_ok h11 hd
  obtain ⟨hfund, hrelief, o2⟩ := addFund_ok k11 hd
  have he : e.toNat = all := he.trans hall
  rw [he, ← hbps, show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hcreator
  rw [he, ← hbps', show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hprotocol
  have hours : creator.toNat + protocol.toNat ≤ all → (e - creator - protocol).toNat = all - creator.toNat - protocol.toNat := by
    intro hle
    have h12 := sub_toNat (a := e) (b := creator) (by omega)
    rw [sub_toNat (by omega), h12, he]
  refine ⟨⟨?_, ?_, (e - creator - protocol).toNat, ?_, ?_, fun hz => ?_, fun hparts => ?_⟩, (o.trans o').trans o2⟩
  · rw [o2.get hd (o := Coin.creatorOwed), o'.get hd (o := Coin.creatorOwed), hw, hsum, hcreator, hthere]
  · rw [o2.get hd (o := Coin.protocolOwed), hw', hsum', hprotocol, ← hthere', o.get hd (o := Coin.protocolOwed)]
  · rw [hfund, (o.trans o').get hd (o := Coin.fund)]
  · rw [hrelief, (o.trans o').get hd (o := Coin.relief), Nat.add_zero]
  · rw [hz, Nat.zero_mul] at hcreator hprotocol
    rw [hours (by omega)]
    omega
  · have hle := two_parts (all := all) hparts
    rw [hours (by omega), hcreator, hprotocol]

/- At the edge of Core's band. `relief` pays the vault what the contracts are worth less to it there than at the fair price, rounded up, and
the rest is booked like every fill. If `relief` has not that much, nothing happens and the price stays. -/
theorem atEdge_ok {d q p edge dear better v : UInt64} (h : atEdge d q p edge dear better s = .ok v s') (hd : d.toNat < 2 ^ 63) :
    let cost := worth q.toNat dear.toNat
    num s d Coin.relief < cost ∧ v = p ∧ s' = s ∨
    cost ≤ num s d Coin.relief ∧ v = edge ∧ Booked d (earned q.toNat better.toNat) cost s s' ∧
      OnlyAt d [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief] s s' := by
  intro cost
  unfold atEdge at h
  obtain ⟨c, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := value_ok h1
  obtain ⟨relief, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hrelief, rfl⟩ := load_num h2
  have hc : c.toNat = cost := hc
  split at k2 <;> rename_i hlt <;> rw [lt_toNat, hc, ← hrelief] at hlt
  · obtain ⟨rfl, rfl⟩ := pure_ok k2
    exact .inl ⟨hlt, rfl, rfl⟩
  · have hle := Nat.not_lt.mp hlt
    obtain ⟨_, t, h3, k3⟩ := bind_ok k2
    obtain ⟨hw, o⟩ := store_ok h3 hd
    rw [sub_toNat (by omega), hc, ← hrelief] at hw
    obtain ⟨_, t', h4, k4⟩ := bind_ok k3
    obtain ⟨⟨b1, b2, ours, b3, b4, b5, b6⟩, o'⟩ := filled_ok h4 hd
    obtain ⟨rfl, rfl⟩ := pure_ok k4
    rw [o.get hd (o := Coin.spreadCreator)] at b1 b6
    rw [o.get hd (o := Coin.spreadProtocol)] at b2 b6
    rw [o.get hd (o := Coin.creatorOwed)] at b1
    rw [o.get hd (o := Coin.protocolOwed)] at b2
    rw [o.get hd (o := Coin.fund)] at b3
    exact .inr ⟨hle, rfl, ⟨b1, b2, ours, b3, by omega, b5, b6⟩, (o.trans o').mono⟩

/- The curve has not run away from the mark: the vault's exit price is at most four steps above the mark if the trader buys, and the mark at
most four steps above the exit price if he sells. -/
def Near (buys : UInt64) (step mark exit : Nat) : Prop :=
  if buys = 1 then exit ≤ mark * (10 ^ 4 + 4 * step) / 10 ^ 4 else mark ≤ exit * (10 ^ 4 + 4 * step) / 10 ^ 4

/- `relief` may pay for an order exactly if it only reduces and the curve is near. -/
theorem nearNow_ok {d mark exit buys reduce near : UInt64} (h : nearNow d mark exit buys reduce s = .ok near s')
    (hstep : num s d Coin.step ≤ 1000) :
    (near = 1 ↔ reduce = 1 ∧ Near buys (num s d Coin.step) mark.toNat exit.toNat) ∧ s' = s := by
  unfold nearNow at h
  obtain ⟨step, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hs, rfl⟩ := load_num h1
  obtain ⟨far, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hfar, rfl⟩ := tooFar_ok h2 (by rw [← hs]; exact hstep)
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  refine ⟨?_, rfl⟩
  rw [hs]
  unfold Near
  rw [← hfar]
  by_cases hr : reduce = 1 <;> by_cases hf : far = 0 <;> simp [hr, hf]

/- Whatever the step is, `relief` pays for nobody who opens a position. -/
theorem nearNow_reduce {d mark exit buys reduce near : UInt64} (h : nearNow d mark exit buys reduce s = .ok near s') (hn : near = 1) :
    reduce = 1 := by
  unfold nearNow at h
  obtain ⟨_, _, _, k1⟩ := bind_ok h
  obtain ⟨far, _, _, k2⟩ := bind_ok k1
  obtain ⟨rfl, _⟩ := pure_ok k2
  by_cases hr : reduce = 1
  · exact hr
  · simp [hr] at hn

/- The last price that Core takes for a fill: the mark and its band if the trader buys, and the mark less its band if he sells. -/
def edgeAt (buys : UInt64) (mark band : Nat) : Nat := if buys = 1 then mark + mark * band / 10 ^ 4 else mark - mark * band / 10 ^ 4

/- The vault's trade for a fill of `q` contracts. The curve and the vault's coins are what `coverBuy` and `coverSell` say. The fair price is
what `fairBuy`, `fairSell` and `payable` say, and `full` is that with the spread on top for a buyer, and less the spread for a seller, who
always gets something. The trader gets `full`, and what it is better for the vault than the fair price is booked. Only an order for which
`relief` may pay (`near`, see `nearNow_ok`) gets the edge of Core's band if it is beyond it, and `relief` pays the vault what that is worse
for it than the fair price. If `relief` has not that much, the price stays `full` and nothing is booked: Core refuses this price. Nothing
else in the coin account changes. -/
theorem trade_ok {d q mark exit spare buys near p : UInt64} (h : trade d q mark exit spare buys near s = .ok p s')
    (hd : d.toNat < 2 ^ 63) (hspread : num s d Coin.spread ≤ 10 ^ 4) :
    let x := s.readU64 (d + Coin.x)
    let y := s.readU64 (d + Coin.y)
    let stock := s.readU64 (d + Coin.stock)
    let band := s.readU64 (d + Coin.im) - s.readU64 (d + Coin.mm)
    let edge := edgeAt buys mark.toNat band.toNat
    ∃ (c : Cover) (best fair full : UInt64) (t : SvmState),
      (if buys = 1
        then coverBuy x y (s.readU64 (d + Coin.yEnd)) stock q s = .ok c s ∧ fairBuy c.average mark exit band t = .ok best t ∧
          payable q (minus mark best) best mark spare t = .ok fair t ∧
          full.toNat = (fair.toNat * (10 ^ 4 + num s d Coin.spread) + 10 ^ 4 - 1) / 10 ^ 4
        else coverSell x y stock q s = .ok c s ∧ fairSell c.average mark exit band t = .ok best t ∧
          payable q (minus best mark) best mark spare t = .ok fair t ∧
          full.toNat = fair.toNat * (10 ^ 4 - num s d Coin.spread) / 10 ^ 4 ∧ 0 < full.toNat) ∧
      num s' d Coin.x = c.after.x.toNat ∧ num s' d Coin.y = c.after.y.toNat ∧ num s' d Coin.stock = c.after.stock.toNat ∧
      (p = full ∧ (near = 1 → worse buys full.toNat edge = 0) ∧
          Booked d (earned q.toNat (worse buys p.toNat fair.toNat)) 0 s s' ∨
        near = 1 ∧ 0 < worse buys full.toNat edge ∧
          (p.toNat = edge ∧ worth q.toNat (worse buys fair.toNat p.toNat) ≤ num s d Coin.relief ∧
              Booked d (earned q.toNat (worse buys p.toNat fair.toNat)) (worth q.toNat (worse buys fair.toNat p.toNat)) s s' ∨
            p = full ∧ num s d Coin.relief < worth q.toNat (worse buys fair.toNat edge) ∧
              OnlyAt d [Coin.x, Coin.y, Coin.stock] s s')) ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock, Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief] s s' := by
  have ten4 : (10000 : UInt64).toNat = 10 ^ 4 := rfl
  intro x y stock band edge
  /- what is written before the price is chosen -/
  have put {c : Curve} {t : SvmState} (hput : putCurve d c s = .ok () t) :
      num t d Coin.x = c.x.toNat ∧ num t d Coin.y = c.y.toNat ∧ num t d Coin.stock = c.stock.toNat ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock] s t := by
    unfold putCurve at hput
    obtain ⟨_, t1, h1, k1⟩ := bind_ok hput
    obtain ⟨hx, o1⟩ := store_ok h1 hd
    obtain ⟨_, t2, h2, k2⟩ := bind_ok k1
    obtain ⟨hy, o2⟩ := store_ok h2 hd
    obtain ⟨hstock, o3⟩ := store_ok k2 hd
    exact ⟨(o3.get hd).trans ((o2.get hd).trans hx), (o3.get hd).trans hy, hstock, (o1.trans o2).trans o3⟩
  /- what is booked after that, from `t` on, is what is booked from `s` on -/
  have from_start {all cost : Nat} {t : SvmState} (o : OnlyAt d [Coin.x, Coin.y, Coin.stock] s t) (hb : Booked d all cost t s') :
      Booked d all cost s s' := hb.within (o.gets hd) fun _ _ => rfl
  have after {c : Curve} {t : SvmState} (hput : putCurve d c s = .ok () t)
      (o' : OnlyAt d [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief] t s') :
      num s' d Coin.x = c.x.toNat ∧ num s' d Coin.y = c.y.toNat ∧ num s' d Coin.stock = c.stock.toNat ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock, Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief] s s' := by
    obtain ⟨hx, hy, hstock, o⟩ := put hput
    exact ⟨(o'.get hd).trans hx, (o'.get hd).trans hy, (o'.get hd).trans hstock, o.trans o'⟩
  unfold trade at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := load_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, rfl⟩ := load_ok h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨rfl, rfl⟩ := load_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, rfl⟩ := load_ok h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, rfl⟩ := load_ok h6
  obtain ⟨far, s0, h0, k0⟩ := bind_ok k6
  obtain ⟨_, hfar, rfl⟩ := fl_ok h0
  rw [ten4] at hfar
  unfold num at hspread
  split at k0
  · rename_i hb
    have hb := beq_iff_eq.mp hb
    have w1 (a b : Nat) : worse buys a b = a - b := ite_eq_left hb
    obtain ⟨yEnd, s7, h7, k7⟩ := bind_ok k0
    obtain ⟨rfl, rfl⟩ := load_ok h7
    obtain ⟨c, s8, h8, k8⟩ := bind_ok k7
    obtain ⟨_, _, _, _, _, _, rfl⟩ := coverBuy_ok h8
    obtain ⟨_, t, hput, k9⟩ := bind_ok k8
    obtain ⟨best, t1, h10, k10⟩ := bind_ok k9
    cases ro_bind ro_cl (fun _ => ro_bind ro_cl fun _ => ro_pure) _ _ _ h10
    obtain ⟨fair, t2, h11, k11⟩ := bind_ok k10
    cases ro_bind ro_cl (fun _ => ro_pure) _ _ _ h11
    obtain ⟨full, t3, h12, k12⟩ := bind_ok k11
    obtain ⟨_, hfull, rfl⟩ := cl_ok h12
    obtain ⟨last, t4, h13, k13⟩ := bind_ok k12
    obtain ⟨hlast, _, rfl⟩ := checkedAdd64_ok h13
    rw [show (10000 + s8.readU64 (d + Coin.spread)).toNat = 10 ^ 4 + _ from add_toNat (by rw [ten4]; omega), ten4] at hfull
    have hedge : last.toNat = edge := by
      show _ = edgeAt buys _ _
      unfold edgeAt
      rw [ite_eq_left hb, hlast, hfar]
    have hpart : (if buys = 1
        then coverBuy x y (s8.readU64 (d + Coin.yEnd)) stock q s8 = .ok c s8 ∧ fairBuy c.average mark exit band t4 = .ok best t4 ∧
          payable q (minus mark best) best mark spare t4 = .ok fair t4 ∧
          full.toNat = (fair.toNat * (10 ^ 4 + num s8 d Coin.spread) + 10 ^ 4 - 1) / 10 ^ 4
        else coverSell x y stock q s8 = .ok c s8 ∧ fairSell c.average mark exit band t4 = .ok best t4 ∧
          payable q (minus best mark) best mark spare t4 = .ok fair t4 ∧
          full.toNat = fair.toNat * (10 ^ 4 - num s8 d Coin.spread) / 10 ^ 4 ∧ 0 < full.toNat) := by
      rw [ite_eq_left hb]
      exact ⟨h8, h10, h11, hfull⟩
    obtain ⟨p1, p2, p3, op⟩ := put hput
    split at k13 <;> rename_i hc <;>
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, lt_toNat, hedge] at hc
    · obtain ⟨hn, hover⟩ := hc
      have hk := atEdge_ok k13 hd
      rw [minus_toNat, minus_toNat, hedge, op.get hd (o := Coin.relief)] at hk
      have hover : 0 < worse buys full.toNat edge := by
        rw [w1]
        omega
      rcases hk with ⟨hless, rfl, rfl⟩ | ⟨hle, rfl, hbooked, o'⟩
      · refine ⟨c, best, fair, _, _, hpart, p1, p2, p3, .inr ⟨hn, hover, .inr ⟨rfl, ?_, op⟩⟩, op.mono⟩
        rw [w1]
        exact hless
      · obtain ⟨a1, a2, a3, oa⟩ := after hput o'
        refine ⟨c, best, fair, full, _, hpart, a1, a2, a3, .inr ⟨hn, hover, .inl ⟨hedge, ?_, ?_⟩⟩, oa⟩
        · rw [w1, hedge]
          exact hle
        · rw [w1, w1, hedge]
          exact from_start op hbooked
    · obtain ⟨_, t5, h14, k14⟩ := bind_ok k13
      obtain ⟨rfl, rfl⟩ := pure_ok k14
      obtain ⟨hbooked, o'⟩ := filled_ok h14 hd
      obtain ⟨a1, a2, a3, oa⟩ := after hput o'
      have hup : fair.toNat ≤ full.toNat := by
        rw [hfull, Nat.mul_add]
        omega
      rw [sub_toNat hup] at hbooked
      refine ⟨c, best, fair, full, _, hpart, a1, a2, a3, .inl ⟨rfl, fun hn => ?_, ?_⟩, oa⟩
      · rw [w1]
        have hover := not_and.mp hc hn
        omega
      · rw [w1]
        exact from_start op hbooked
  · rename_i hb
    have hb := mt beq_iff_eq.mpr hb
    have w1 (a b : Nat) : worse buys a b = b - a := ite_eq_right hb
    obtain ⟨c, s8, h8, k8⟩ := bind_ok k0
    obtain ⟨_, _, _, _, _, _, rfl⟩ := coverSell_ok h8
    obtain ⟨_, t, hput, k9⟩ := bind_ok k8
    obtain ⟨best, t1, h10, k10⟩ := bind_ok k9
    cases ro_bind ro_fl (fun _ => ro_bind ro_fl fun _ => ro_pure) _ _ _ h10
    obtain ⟨fair, t2, h11, k11⟩ := bind_ok k10
    cases ro_bind ro_cl (fun _ => ro_pure) _ _ _ h11
    obtain ⟨full, t3, h12, k12⟩ := bind_ok k11
    obtain ⟨_, hfull, rfl⟩ := fl_ok h12
    obtain ⟨_, t4, h13, k13⟩ := bind_ok k12
    obtain ⟨hpos, rfl⟩ := require_ok h13
    rw [show (10000 - s8.readU64 (d + Coin.spread)).toNat = 10 ^ 4 - _ from sub_toNat hspread, ten4] at hfull
    have hedge : (minus mark far).toNat = edge := by
      show _ = edgeAt buys _ _
      unfold edgeAt
      rw [ite_eq_right hb, minus_toNat, hfar]
    have hpart : (if buys = 1
        then coverBuy x y (s8.readU64 (d + Coin.yEnd)) stock q s8 = .ok c s8 ∧ fairBuy c.average mark exit band t4 = .ok best t4 ∧
          payable q (minus mark best) best mark spare t4 = .ok fair t4 ∧
          full.toNat = (fair.toNat * (10 ^ 4 + num s8 d Coin.spread) + 10 ^ 4 - 1) / 10 ^ 4
        else coverSell x y stock q s8 = .ok c s8 ∧ fairSell c.average mark exit band t4 = .ok best t4 ∧
          payable q (minus best mark) best mark spare t4 = .ok fair t4 ∧
          full.toNat = fair.toNat * (10 ^ 4 - num s8 d Coin.spread) / 10 ^ 4 ∧ 0 < full.toNat) := by
      rw [ite_eq_right hb]
      exact ⟨h8, h10, h11, hfull, lt_toNat.mp (of_decide_eq_true hpos)⟩
    obtain ⟨p1, p2, p3, op⟩ := put hput
    dsimp only at k13
    split at k13 <;> rename_i hc <;>
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, lt_toNat, hedge] at hc
    · obtain ⟨hn, hover⟩ := hc
      have hk := atEdge_ok k13 hd
      rw [minus_toNat (minus mark far), minus_toNat fair, hedge, op.get hd (o := Coin.relief)] at hk
      have hover : 0 < worse buys full.toNat edge := by
        rw [w1]
        omega
      rcases hk with ⟨hless, rfl, rfl⟩ | ⟨hle, rfl, hbooked, o'⟩
      · refine ⟨c, best, fair, _, _, hpart, p1, p2, p3, .inr ⟨hn, hover, .inr ⟨rfl, ?_, op⟩⟩, op.mono⟩
        rw [w1]
        exact hless
      · obtain ⟨a1, a2, a3, oa⟩ := after hput o'
        refine ⟨c, best, fair, full, _, hpart, a1, a2, a3, .inr ⟨hn, hover, .inl ⟨hedge, ?_, ?_⟩⟩, oa⟩
        · rw [w1, hedge]
          exact hle
        · rw [w1, w1, hedge]
          exact from_start op hbooked
    · obtain ⟨_, t5, h14, k14⟩ := bind_ok k13
      obtain ⟨rfl, rfl⟩ := pure_ok k14
      obtain ⟨hbooked, o'⟩ := filled_ok h14 hd
      obtain ⟨a1, a2, a3, oa⟩ := after hput o'
      have hdown : full.toNat ≤ fair.toNat := by
        rw [hfull]
        exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      rw [sub_toNat hdown] at hbooked
      refine ⟨c, best, fair, full, _, hpart, a1, a2, a3, .inl ⟨rfl, fun hn => ?_, ?_⟩, oa⟩
      · rw [w1]
        have hover := not_and.mp hc hn
        omega
      · rw [w1]
        exact from_start op hbooked

/- The open positions are all that a fill changes in the coin account besides the trade. -/
theorem book_only {d q buys reduce : UInt64} (h : book d q buys reduce s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    OnlyAt d [Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts] s s' := by
  have three {a b c off : UInt64} {s1 s2 : SvmState} (h1 : storeU64 d Coin.netLong a s = .ok () s1)
      (h2 : storeU64 d Coin.netShort b s1 = .ok () s2) (h3 : storeU64 d off c s2 = .ok () s')
      (hoff : off = Coin.longs ∨ off = Coin.shorts) : OnlyAt d [Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts] s s' := by
    have o := (store_ok h1 hd).2.trans (store_ok h2 hd).2
    rcases hoff with rfl | rfl
    · exact (o.trans (store_ok h3 hd).2).mono
    · exact (o.trans (store_ok h3 hd).2).mono
  unfold book at h
  obtain ⟨l, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := load_num h1
  obtain ⟨sh, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, rfl⟩ := load_num h2
  obtain ⟨nl, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨_, rfl⟩ := load_num h3
  obtain ⟨ns, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, rfl⟩ := load_num h4
  split at k4 <;> obtain ⟨_, s5, h5, k5⟩ := bind_ok k4 <;> obtain ⟨_, s6, h6, k6⟩ := bind_ok k5 <;> split at k6
  · exact three h5 h6 k6 (.inr rfl)
  · exact three h5 h6 k6 (.inl rfl)
  · exact three h5 h6 k6 (.inl rfl)
  · exact three h5 h6 k6 (.inr rfl)

/- The open positions after a fill of `q` contracts. The side of the users changes by `q`, the vault has taken exactly these
contracts, so the difference of the sides is still the vault's position (I5), and the vault never holds two opposite positions
(I6). Core refuses an order that reduces by more than the trader holds, so `q` is not above the side then. -/
theorem book_ok {d q buys reduce : UInt64} (h : book d q buys reduce s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    let longs := num s d Coin.longs
    let shorts := num s d Coin.shorts
    longs + num s d Coin.netShort = shorts + num s d Coin.netLong →
    num s d Coin.netLong = 0 ∨ num s d Coin.netShort = 0 →
    (if reduce = 1 then q.toNat ≤ (if buys = 1 then shorts else longs)
      else (sidesAfter longs shorts q.toNat buys reduce).1 < 2 ^ 64 ∧ (sidesAfter longs shorts q.toNat buys reduce).2 < 2 ^ 64) →
    (num s' d Coin.longs, num s' d Coin.shorts) = sidesAfter longs shorts q.toNat buys reduce ∧
    num s' d Coin.longs + num s' d Coin.netShort = num s' d Coin.shorts + num s' d Coin.netLong ∧
    (num s' d Coin.netLong = 0 ∨ num s' d Coin.netShort = 0) ∧
    OnlyAt d [Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts] s s' := by
  intro longs shorts h5 h6 hq
  /- the last of the three stores writes one side of the users -/
  have last {off v : UInt64} {s1 : SvmState} (hs : storeU64 d off v s1 = .ok () s') (hoff : off = Coin.longs ∨ off = Coin.shorts)
      (o : OnlyAt d [Coin.netLong, Coin.netShort] s s1) :
      num s' d off = v.toNat ∧ num s' d Coin.netLong = num s1 d Coin.netLong ∧
      num s' d Coin.netShort = num s1 d Coin.netShort ∧
      (off = Coin.longs → num s' d Coin.shorts = shorts) ∧ (off = Coin.shorts → num s' d Coin.longs = longs) ∧
      OnlyAt d [Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts] s s' := by
    rcases hoff with rfl | rfl
    · obtain ⟨hv, o'⟩ := store_ok hs hd
      exact ⟨hv, o'.get hd, o'.get hd, fun _ => (o'.get hd).trans (o.get hd), fun hn => absurd hn (by decide), (o.trans o').mono⟩
    · obtain ⟨hv, o'⟩ := store_ok hs hd
      exact ⟨hv, o'.get hd, o'.get hd, fun hn => absurd hn (by decide), fun _ => (o'.get hd).trans (o.get hd), (o.trans o').mono⟩
  /- the first two write the vault's own position -/
  have both {a b : UInt64} {s1 s2 : SvmState} (h1 : storeU64 d Coin.netLong a s = .ok () s1)
      (h2 : storeU64 d Coin.netShort b s1 = .ok () s2) :
      num s2 d Coin.netLong = a.toNat ∧ num s2 d Coin.netShort = b.toNat ∧ OnlyAt d [Coin.netLong, Coin.netShort] s s2 := by
    obtain ⟨ha, o1⟩ := store_ok h1 hd
    obtain ⟨hb, o2⟩ := store_ok h2 hd
    exact ⟨(o2.get hd).trans ha, hb, o1.trans o2⟩
  have hl : longs < 2 ^ 64 := UInt64.toNat_lt _
  have hs : shorts < 2 ^ 64 := UInt64.toNat_lt _
  have hall := q.toNat_lt
  unfold book at h
  obtain ⟨l, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hl', rfl⟩ := load_num h1
  obtain ⟨sh, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hs', rfl⟩ := load_num h2
  obtain ⟨nl, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hnl, rfl⟩ := load_num h3
  obtain ⟨ns, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hns, rfl⟩ := load_num h4
  have hl' : longs = l.toNat := hl'
  have hs' : shorts = sh.toNat := hs'
  rw [hnl, hns] at h5 h6
  unfold sidesAfter at hq ⊢
  split at k4 <;> rename_i hb
  · have hb := beq_iff_eq.mp hb
    obtain ⟨_, s5, h5', k5⟩ := bind_ok k4
    obtain ⟨_, s6, h6', k6⟩ := bind_ok k5
    obtain ⟨hw1, hw2, o⟩ := both h5' h6'
    split at k6 <;> rename_i hr
    · have hr := beq_iff_eq.mp hr
      rw [ite_eq_left hr, ite_eq_left hb] at hq
      rw [ite_eq_left hb, ite_eq_left hr]
      obtain ⟨hv, e1, e2, _, e3, o'⟩ := last k6 (.inr rfl) o
      obtain ⟨n1, n2⟩ := netAfter_ok (own := nl) (other := ns) (q := q) (by omega)
      have f1 := e1.trans (hw1.trans n1)
      have f2 := e2.trans (hw2.trans n2)
      have f3 := e3 rfl
      rw [minus_toNat] at hv
      exact ⟨Prod.ext f3 (by rw [hs']; exact hv), by omega, by omega, o'⟩
    · have hr := mt beq_iff_eq.mpr hr
      rw [ite_eq_right hr, ite_eq_left hb, ite_eq_right hr] at hq
      have hq : longs + q.toNat < 2 ^ 64 := hq.1
      rw [ite_eq_left hb, ite_eq_right hr]
      obtain ⟨hv, e1, e2, e3, _, o'⟩ := last k6 (.inl rfl) o
      obtain ⟨n1, n2⟩ := netAfter_ok (own := nl) (other := ns) (q := q) (by omega)
      have f1 := e1.trans (hw1.trans n1)
      have f2 := e2.trans (hw2.trans n2)
      have f3 := e3 rfl
      rw [add_toNat (by omega)] at hv
      exact ⟨Prod.ext (by rw [hl']; exact hv) f3, by omega, by omega, o'⟩
  · have hb := mt beq_iff_eq.mpr hb
    obtain ⟨_, s5, h5', k5⟩ := bind_ok k4
    obtain ⟨_, s6, h6', k6⟩ := bind_ok k5
    obtain ⟨hw1, hw2, o⟩ := both h5' h6'
    split at k6 <;> rename_i hr
    · have hr := beq_iff_eq.mp hr
      rw [ite_eq_left hr, ite_eq_right hb] at hq
      rw [ite_eq_right hb, ite_eq_left hr]
      obtain ⟨hv, e1, e2, e3, _, o'⟩ := last k6 (.inl rfl) o
      obtain ⟨n1, n2⟩ := netAfter_ok (own := ns) (other := nl) (q := q) (by omega)
      have f1 := e2.trans (hw2.trans n1)
      have f2 := e1.trans (hw1.trans n2)
      have f3 := e3 rfl
      rw [minus_toNat] at hv
      exact ⟨Prod.ext (by rw [hl']; exact hv) f3, by omega, by omega, o'⟩
    · have hr := mt beq_iff_eq.mpr hr
      rw [ite_eq_right hr, ite_eq_right hb, ite_eq_right hr] at hq
      have hq : shorts + q.toNat < 2 ^ 64 := hq.2
      rw [ite_eq_right hb, ite_eq_right hr]
      obtain ⟨hv, e1, e2, _, e3, o'⟩ := last k6 (.inr rfl) o
      obtain ⟨n1, n2⟩ := netAfter_ok (own := ns) (other := nl) (q := q) (by omega)
      have f1 := e2.trans (hw2.trans n1)
      have f2 := e1.trans (hw1.trans n2)
      have f3 := e3 rfl
      rw [add_toNat (by omega)] at hv
      exact ⟨Prod.ext f3 (by rw [hs']; exact hv), by omega, by omega, o'⟩

/-! ## 3. The whole instruction -/

private theorem ro_load8 {p off : UInt64} : ReadOnly (loadU8 p off) := fun _ _ _ h => (load8_ok h).2
private theorem ro_load16 {p off : UInt64} : ReadOnly (loadU16 p off) := fun _ _ _ h => by cases h; rfl
private theorem ro_len {acc : AccountView} : ReadOnly (AccountView.dataLen acc) := fun _ _ _ h => by cases h; rfl

private theorem ro_words {k a b c d err : UInt64} : ReadOnly (requireWords k a b c d err) := by
  unfold requireWords
  exact ro_bind ro_load fun _ => ro_bind ro_load fun _ => ro_bind ro_load fun _ => ro_bind ro_load fun _ => readOnly_require _ _

private theorem ro_flag (rows n : UInt64) : ∀ (k : Nat) (i : UInt64), n.toNat - i.toNat ≤ k → ReadOnly (flagOf rows n i) := by
  have stop {i : UInt64} (hi : ¬ i < n) : ReadOnly (flagOf rows n i) := by
    rw [flagOf, dite_eq_right hi]
    intro _ _ _ h
    cases h
  intro k
  induction k with
  | zero => exact fun i hk => stop (by rw [lt_toNat]; omega)
  | succ k ih =>
    intro i hk
    by_cases hi : i < n
    · rw [flagOf, dite_eq_left hi]
      refine ro_bind (readOnly_rawLoadU64 _) fun v => ?_
      split
      · exact ro_bind (readOnly_rawLoadU8 _) fun _ _ _ _ h => (pure_ok h).2
      · have hn := n.toNat_lt
        rw [lt_toNat] at hi
        have h1 : (i + 1).toNat = i.toNat + 1 := add_toNat (show i.toNat + 1 < _ by omega)
        exact ih _ (by omega)
    · exact stop hi

private theorem ro_caller {coin maker sysvar : AccountView} : ReadOnly (callerOk coin maker sysvar) := by
  unfold callerOk
  refine ro_bind ro_words fun _ => ro_bind ro_len fun _ => ro_bind ro_load16 fun _ => ro_bind ro_load16 fun _ =>
    ro_bind ro_load16 fun _ => ro_bind (readOnly_require _ _) fun _ => ro_bind (requireKey_readOnly _ _ _) fun _ =>
    ro_bind (requireKey_readOnly _ _ _) fun _ => ro_bind ro_words fun _ => ro_bind ro_load16 fun _ =>
    ro_bind (readOnly_require _ _) fun _ => ro_bind ro_load8 fun _ => ro_bind (readOnly_require _ _) fun _ =>
    ro_flag _ _ _ _ (Nat.le_refl _)

private theorem ro_request {d ix : UInt64} {maker : AccountView} : ReadOnly (requestOk d maker ix) := by
  unfold requestOk
  exact ro_bind ro_load8 fun _ => ro_bind (readOnly_require _ _) fun _ => ro_bind (requireKey_readOnly _ _ _) fun _ =>
    ro_bind ro_words fun _ => ro_bind ro_load fun _ => ro_bind ro_load fun _ => ro_bind (readOnly_require _ _) fun _ =>
    ro_bind ro_load8 fun _ => ro_bind (readOnly_require _ _) fun _ => ro_bind ro_load fun _ => ro_bind ro_load fun _ =>
    ro_bind ro_load8 fun _ => ro_bind ro_load fun _ => readOnly_require _ _

/- `coinData` checks the coin account and gives its data. -/
theorem coinData_ok {acc : AccountView} {prog d : UInt64} (h : coinData acc prog s = .ok d s') :
    d = AccountView.dataPtr acc ∧ s' = s := by
  unfold coinData at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := requireWritable_ok h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, rfl⟩ := requireOwner_ok h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases ro_len _ _ _ h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, rfl⟩ := require_ok h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨_, rfl⟩ := require_ok h6
  obtain ⟨hd, rfl⟩ := pure_ok k6
  exact ⟨hd.symm, rfl⟩

/- What `quote` does, in the order of the program: it reads and checks, books the positions, trades, and writes its answer. -/
private theorem quote_ok {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) :
    let d := AccountView.dataPtr coin
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let mark := s.readU64 (ix + Request.mark)
    ∃ (q exit spare near p : UInt64) (t u : SvmState), sizeOf d maker ix buys reduce s = .ok q s ∧ 0 < q.toNat ∧
      exitNow d mark buys reduce s = .ok exit s ∧ book d q buys reduce s = .ok () t ∧ spareAt d maker mark t = .ok spare t ∧
      nearNow d mark exit buys reduce t = .ok near t ∧ trade d q mark exit spare buys near t = .ok p u ∧
      num s' d Coin.answerPrice = p.toNat ∧ num s' d Coin.answerQuantity = q.toNat ∧
      OnlyAt d [Coin.seq, Coin.header, Coin.request, Coin.answerPrice, Coin.answerQuantity] u s' := by
  intro d buys mark
  have same {q : UInt64} {s1 : SvmState} (hq : sizeOf d maker ix buys reduce s = .ok q s1) : s1 = s := by
    by_cases hr : reduce = 1
    · subst hr
      exact (sizeOf_reduce hq).2
    · exact (sizeOf_opens hq hr him).2.2
  unfold quote at h
  obtain ⟨c, s1, h1, k1⟩ := bind_ok h
  rw [hcoin] at h1
  cases h1
  obtain ⟨m, s2, h2, k2⟩ := bind_ok k1
  rw [hmaker] at h2
  cases h2
  obtain ⟨d', s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, e3⟩ := coinData_ok h3
  subst e3
  obtain ⟨y, s4, h4, k4⟩ := bind_ok k3
  rw [hsysvar] at h4
  cases h4
  obtain ⟨r, s5, h5, k5⟩ := bind_ok k4
  rw [hreduce] at h5
  cases h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases ro_request _ _ _ h6
  obtain ⟨b, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hb, e7⟩ := load8_ok h7
  subst e7
  rw [hb] at k7
  obtain ⟨q, s8, h8, k8⟩ := bind_ok k7
  cases same h8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hpos, e9⟩ := require_ok h9
  subst e9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hmark, e10⟩ := load_ok h10
  subst e10
  rw [hmark] at k10
  obtain ⟨exit, s11, h11, k11⟩ := bind_ok k10
  obtain ⟨_, _, e11⟩ := exitNow_ok h11
  subst e11
  obtain ⟨_, t, h12, k12⟩ := bind_ok k11
  obtain ⟨spare, t', h13, k13⟩ := bind_ok k12
  cases ro_spare _ _ _ h13
  obtain ⟨near, t'', hnear, k13⟩ := bind_ok k13
  cases ro_near _ _ _ hnear
  obtain ⟨p, u, h14, k14⟩ := bind_ok k13
  obtain ⟨seq, t1, h15, k15⟩ := bind_ok k14
  cases ro_load _ _ _ h15
  obtain ⟨_, t2, h16, k16⟩ := bind_ok k15
  obtain ⟨_, o1⟩ := store_ok h16 hd
  obtain ⟨_, t3, h17, k17⟩ := bind_ok k16
  obtain ⟨_, o2⟩ := store_ok h17 hd
  obtain ⟨number, t4, h18, k18⟩ := bind_ok k17
  cases ro_load _ _ _ h18
  obtain ⟨_, t5, h19, k19⟩ := bind_ok k18
  obtain ⟨_, o3⟩ := store_ok h19 hd
  obtain ⟨_, t6, h20, k20⟩ := bind_ok k19
  obtain ⟨hp, o4⟩ := store_ok h20 hd
  obtain ⟨_, t7, h21, k21⟩ := bind_ok k20
  obtain ⟨hq, o5⟩ := store_ok h21 hd
  obtain ⟨_, t8, h22, k22⟩ := bind_ok k21
  cases ro_load _ _ _ h22
  obtain ⟨_, t9, h23, k23⟩ := bind_ok k22
  cases ro_load _ _ _ h23
  cases k23
  exact ⟨q, exit, spare, near, p, _, _, h8, lt_toNat.mp (of_decide_eq_true hpos), h11, h12, h13, hnear, h14,
    (o5.get hd (o := Coin.answerPrice)).trans hp, hq, (((o1.trans o2).trans o3).trans o4).trans o5⟩

/- A price that is not below `best` is not below three other prices either, with coins `y` on the curve: see `quote_price`. -/
private theorem bound_up {x y mark exit average best price least : Nat} (h1 : x * 10 ^ 10 ≤ average * y) (h2 : average ≤ best)
    (h3 : average * mark ≤ best * exit) (h4 : least ≤ best * 10 ^ 4) (hp : best ≤ price) :
    x * 10 ^ 10 ≤ price * y ∧ x * 10 ^ 10 * mark ≤ price * exit * y ∧ least ≤ price * 10 ^ 4 := by
  refine ⟨Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_trans h2 hp)), ?_, Nat.le_trans h4 (Nat.mul_le_mul_right _ hp)⟩
  calc x * 10 ^ 10 * mark ≤ average * y * mark := Nat.mul_le_mul_right _ h1
    _ = average * mark * y := Nat.mul_right_comm _ _ _
    _ ≤ best * exit * y := Nat.mul_le_mul_right _ h3
    _ ≤ price * exit * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)

/- The same for a price that is not above `best`. -/
private theorem bound_down {x y mark exit average best price most : Nat} (h1 : average * y ≤ x * 10 ^ 10) (h2 : best ≤ average)
    (h3 : best * exit ≤ average * mark) (h4 : best * 10 ^ 4 ≤ most) (hp : price ≤ best) :
    price * y ≤ x * 10 ^ 10 ∧ price * exit * y ≤ x * 10 ^ 10 * mark ∧ price * 10 ^ 4 ≤ most := by
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans hp h2)) h1, ?_, Nat.le_trans (Nat.mul_le_mul_right _ hp) h4⟩
  calc price * exit * y ≤ best * exit * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)
    _ ≤ average * mark * y := Nat.mul_le_mul_right _ h3
    _ = average * y * mark := Nat.mul_right_comm _ _ _
    _ ≤ x * 10 ^ 10 * mark := Nat.mul_le_mul_right _ h1

/- With a spread a buyer pays no less, and a seller gets no more. -/
private theorem spread_up (fair spread : Nat) : fair ≤ (fair * (10 ^ 4 + spread) + 10 ^ 4 - 1) / 10 ^ 4 := by
  rw [Nat.mul_add]
  omega
private theorem spread_down (fair spread : Nat) : fair * (10 ^ 4 - spread) / 10 ^ 4 ≤ fair :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/- Nothing is worth nothing. -/
private theorem worth_zero (q : Nat) : worth q 0 = 0 := by
  unfold worth
  rw [Nat.mul_zero]

/- What the theorems below need of a trade. The fair price is never better for the trader than three prices, see `quote_price`, and `spare`
is enough for what it is better for him than the mark. The price is not better for him than the fair one, or it is the edge. Then `relief`
has paid the difference. -/
private theorem trade_fair {d q mark exit spare buys near p : UInt64} (h : trade d q mark exit spare buys near s = .ok p s')
    (hd : d.toNat < 2 ^ 63) (hspread : num s d Coin.spread ≤ 10 ^ 4) (him : num s d Coin.im ≤ 10 ^ 4)
    (hmm : num s d Coin.mm ≤ num s d Coin.im) :
    let x := s.readU64 (d + Coin.x)
    let y := s.readU64 (d + Coin.y)
    let stock := s.readU64 (d + Coin.stock)
    let band := num s d Coin.im - num s d Coin.mm
    ∃ (c : Cover) (fair : Nat),
      (if buys = 1
        then coverBuy x y (s.readU64 (d + Coin.yEnd)) stock q s = .ok c s ∧ c.average.toNat ≤ fair ∧
          c.average.toNat * mark.toNat ≤ fair * exit.toNat ∧ mark.toNat * (10 ^ 4 - band) ≤ fair * 10 ^ 4
        else coverSell x y stock q s = .ok c s ∧ fair ≤ c.average.toNat ∧ fair * exit.toNat ≤ c.average.toNat * mark.toNat ∧
          fair * 10 ^ 4 ≤ mark.toNat * (10 ^ 4 + band) ∧ 0 < p.toNat) ∧
      num s' d Coin.x = c.after.x.toNat ∧ num s' d Coin.y = c.after.y.toNat ∧
      worth q.toNat (worse buys mark.toNat fair) ≤ spare.toNat ∧
      num s d Coin.relief - num s' d Coin.relief = worth q.toNat (worse buys fair p.toNat) ∧
      (worse buys fair p.toNat = 0 ∨ near = 1 ∧ p.toNat = edgeAt buys mark.toNat band) := by
  intro x y stock band
  have hband : (s.readU64 (d + Coin.im) - s.readU64 (d + Coin.mm)).toNat = band := sub_toNat hmm
  have hsmall : (s.readU64 (d + Coin.im) - s.readU64 (d + Coin.mm)).toNat ≤ 10 ^ 4 := by
    rw [hband]
    exact Nat.le_trans (Nat.sub_le _ _) him
  obtain ⟨c, best, fair, full, t, hc, hx, hy, _, hp, _⟩ := trade_ok h hd hspread
  rw [hband] at hp
  /- the price with the spread is never better for the trader than the fair one -/
  have hspreads : worse buys fair.toNat full.toNat = 0 := by
    unfold worse
    split at hc <;> rename_i hb
    · rw [ite_eq_left hb, hc.2.2.2]
      exact Nat.sub_eq_zero_of_le (spread_up _ _)
    · rw [ite_eq_right hb, hc.2.2.2.1]
      exact Nat.sub_eq_zero_of_le (spread_down _ _)
  refine ⟨c, fair.toNat, ?_, hx, hy, ?_, ?_, ?_⟩
  · split at hc <;> rename_i hb
    · rw [ite_eq_left hb]
      obtain ⟨hcover, hbest, hfair, _⟩ := hc
      have h1 := fairBuy_price hbest hsmall
      have h2 := (payable_buy hfair).1
      rw [hband] at h1
      exact ⟨hcover, Nat.le_trans h1.1 h2, Nat.le_trans h1.2.1 (Nat.mul_le_mul_right _ h2),
        Nat.le_trans h1.2.2 (Nat.mul_le_mul_right _ h2)⟩
    · rw [ite_eq_right hb]
      obtain ⟨hcover, hbest, hfair, _, hpos⟩ := hc
      have h1 := fairSell_price hbest hsmall
      have h2 := (payable_sell hfair).1
      rw [hband] at h1
      refine ⟨hcover, Nat.le_trans h2 h1.1, Nat.le_trans (Nat.mul_le_mul_right _ h2) h1.2.1,
        Nat.le_trans (Nat.mul_le_mul_right _ h2) h1.2.2, ?_⟩
      rcases hp with ⟨rfl, _⟩ | ⟨_, hover, ⟨he, _⟩ | ⟨rfl, _⟩⟩
      · exact hpos
      · unfold worse at hover
        rw [ite_eq_right hb] at hover
        omega
      · exact hpos
  · unfold worse
    split at hc <;> rename_i hb
    · rw [ite_eq_left hb]
      exact (payable_buy hc.2.2.1).2.1
    · rw [ite_eq_right hb]
      exact (payable_sell hc.2.2.1).2.1
  · rcases hp with ⟨rfl, _, _, _, ours, _, h4, _⟩ | ⟨_, _, ⟨_, hle, _, _, ours, _, h4, h5, _⟩ | ⟨rfl, _, o⟩⟩
    · rw [hspreads, worth_zero]
      omega
    · by_cases hz : worse buys fair.toNat p.toNat = 0
      · rw [hz, worth_zero] at h4 ⊢
        omega
      · have hn : worse buys p.toNat fair.toNat = 0 := by
          unfold worse at hz ⊢
          split <;> rename_i hb
          · rw [ite_eq_left hb] at hz
            omega
          · rw [ite_eq_right hb] at hz
            omega
        rw [h5 (by rw [hn]; unfold earned; rw [Nat.mul_zero])] at h4
        omega
    · rw [hspreads, worth_zero, o.get hd (o := Coin.relief), Nat.sub_self]
  · rcases hp with ⟨rfl, _⟩ | ⟨hn, _, ⟨he, _⟩ | ⟨rfl, _⟩⟩
    · exact .inl hspreads
    · exact .inr ⟨hn, he⟩
    · exact .inl hspreads

/- The same for the whole instruction, with the numbers in the accounts. -/
private theorem quote_fair {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im) :
    let d := AccountView.dataPtr coin
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    let exit := exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort)
    let band := num s d Coin.im - num s d Coin.mm
    ∃ (c : Cover) (x y yEnd stock q : UInt64) (fair : Nat) (t : SvmState),
      (num s d Coin.x = x.toNat ∧ num s d Coin.y = y.toNat ∧ num s d Coin.yEnd = yEnd.toNat ∧ num s d Coin.stock = stock.toNat) ∧
      (num s' d Coin.answerQuantity = q.toNat ∧ 0 < q.toNat ∧ q.toNat ≤ num s ix Request.asked) ∧
      (if buys = 1
        then coverBuy x y yEnd stock q t = .ok c t ∧ c.average.toNat ≤ fair ∧ c.average.toNat * mark ≤ fair * exit ∧
          mark * (10 ^ 4 - band) ≤ fair * 10 ^ 4
        else coverSell x y stock q t = .ok c t ∧ fair ≤ c.average.toNat ∧ fair * exit ≤ c.average.toNat * mark ∧
          fair * 10 ^ 4 ≤ mark * (10 ^ 4 + band) ∧ 0 < price) ∧
      num s' d Coin.x = c.after.x.toNat ∧ num s' d Coin.y = c.after.y.toNat ∧
      num s d Coin.relief - num s' d Coin.relief = worth q.toNat (worse buys fair price) ∧
      (worse buys fair price = 0 ∨ reduce = 1 ∧ price = edgeAt buys mark band) := by
  intro d buys price mark exit band
  obtain ⟨q, e, spare, near, p, t, u, hq, hpos, hexit, hbook, _, hnear, htrade, hp, hquantity, o⟩ :=
    quote_ok h hcoin hmaker hsysvar hreduce hd him
  have hexit : e.toNat = exit := (exitNow_ok hexit).1
  have o1 := book_only hbook hd
  have hasked : q.toNat ≤ num s ix Request.asked := by
    by_cases hr : reduce = 1
    · subst hr
      rw [(sizeOf_reduce hq).1]
      exact Nat.le_refl _
    · exact (sizeOf_opens hq hr him).2.1
  have eim := o1.get hd (o := Coin.im)
  have emm := o1.get hd (o := Coin.mm)
  obtain ⟨c, fair, hc, hx, hy, _, hleft, hcase⟩ := trade_fair htrade hd (by rw [o1.get hd (o := Coin.spread)]; exact hspread)
    (by rw [eim]; exact him) (by rw [eim, emm]; exact hmm)
  have hprice : price = p.toNat := hp
  have hmark : (s.readU64 (ix + Request.mark)).toNat = mark := rfl
  rw [eim, emm, hexit, hmark, ← hprice] at hc
  rw [o1.get hd (o := Coin.relief), ← o.get hd (o := Coin.relief), ← hprice] at hleft
  rw [eim, emm, hmark, ← hprice] at hcase
  have hcase := hcase.imp_right fun hk => And.intro (nearNow_reduce hnear hk.1) hk.2
  exact ⟨c, _, _, _, _, q, fair, t,
    ⟨(o1.get hd (o := Coin.x)).symm, (o1.get hd (o := Coin.y)).symm, (o1.get hd (o := Coin.yEnd)).symm,
      (o1.get hd (o := Coin.stock)).symm⟩, ⟨hquantity, hpos, hasked⟩, hc, (o.get hd).trans hx, (o.get hd).trans hy, hleft, hcase⟩

/- What `q` contracts are worth at a fair price is covered by what they are worth at the real price and by what `relief` paid (`left`). Here
the trader buys. -/
private theorem left_up {q fair price left : Nat} (h : left = worth q (fair - price)) : q * fair ≤ q * price + left * 10 ^ 6 :=
  calc q * fair ≤ q * (price + (fair - price)) := Nat.mul_le_mul_left _ (by omega)
    _ = q * price + q * (fair - price) := Nat.mul_add _ _ _
    _ ≤ q * price + left * 10 ^ 6 := Nat.add_le_add_left (worth_le.mp (Nat.le_of_eq h.symm)) _

/- The same if he sells. -/
private theorem left_down {q fair price left : Nat} (h : left = worth q (price - fair)) : q * price ≤ q * fair + left * 10 ^ 6 :=
  left_up h

/- If `relief` paid nothing, the price is not better for the trader than the fair one. -/
private theorem left_none {q a b left : Nat} (hq : 0 < q) (h : left = worth q (a - b)) (h0 : left = 0) : a ≤ b := by
  have h1 : q * (a - b) ≤ 0 * 10 ^ 6 := worth_le.mp (by omega)
  rw [Nat.zero_mul] at h1
  rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp h1) with h2 | h2 <;> omega

/- A price `b` inside the band is at most `band` bps of the mark `a` away from it. -/
private theorem band_gap {a b band : Nat} : (a * (10 ^ 4 - band) ≤ b * 10 ^ 4 → (a - b) * 10 ^ 4 ≤ a * band) ∧
    (b * 10 ^ 4 ≤ a * (10 ^ 4 + band) → (b - a) * 10 ^ 4 ≤ a * band) := by
  rw [Nat.mul_sub, Nat.mul_add]
  generalize a * band = c
  omega

/- The price that Core gets is never better for the trader than three other prices, unless `relief` has paid the difference. The first is
the average price of the coins that the vault buys or sells for him, `x * 10 ^ 10 / y'`, where `y'` are the coins of the curve after the
trade. The second is this average times the mark and divided by the exit price before the fill, so it counts while the mark is on the wrong
side of the exit price. The third is the mark less or plus the band `im - mm`, and for that one `relief` never pays. `left` is what left
`relief`: at the two other prices the `q` contracts are never worth more to the vault than at the real price and `left` together. The trader
never gets more contracts than he asked for, and some of them. -/
theorem quote_price {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im) :
    let d := AccountView.dataPtr coin
    let q := num s' d Coin.answerQuantity
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    let exit := exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort)
    let band := num s d Coin.im - num s d Coin.mm
    let left := num s d Coin.relief - num s' d Coin.relief
    0 < q ∧ q ≤ num s ix Request.asked ∧
    if (s.readU8 (ix + Request.buys)).toUInt64 = 1
      then mark * (10 ^ 4 - band) ≤ price * 10 ^ 4 ∧
        q * (num s d Coin.x * 10 ^ 10) ≤ (q * price + left * 10 ^ 6) * num s' d Coin.y ∧
        q * (num s d Coin.x * 10 ^ 10 * mark) ≤ (q * price + left * 10 ^ 6) * exit * num s' d Coin.y ∧
        (left = 0 → num s d Coin.x * 10 ^ 10 ≤ price * num s' d Coin.y ∧
          num s d Coin.x * 10 ^ 10 * mark ≤ price * exit * num s' d Coin.y)
      else 0 < price ∧ price * 10 ^ 4 ≤ mark * (10 ^ 4 + band) ∧
        q * price * num s' d Coin.y ≤ q * (num s d Coin.x * 10 ^ 10) + left * 10 ^ 6 * num s' d Coin.y ∧
        q * price * exit * num s' d Coin.y ≤ q * (num s d Coin.x * 10 ^ 10 * mark) + left * 10 ^ 6 * exit * num s' d Coin.y ∧
        (left = 0 → price * num s' d Coin.y ≤ num s d Coin.x * 10 ^ 10 ∧
          price * exit * num s' d Coin.y ≤ num s d Coin.x * 10 ^ 10 * mark) := by
  intro d q price mark exit band left
  obtain ⟨c, x, y, yEnd, stock, q', fair, t, ⟨hx, _, _, _⟩, ⟨hq, hpos, hasked⟩, hc, _, hy', hleft, hcase⟩ :=
    quote_fair h hcoin hmaker hsysvar hreduce hd him hspread hmm
  have hq : q = q'.toNat := hq
  rw [← hq] at hpos hasked hleft
  have hleft : left = worth q (worse _ fair price) := hleft
  refine ⟨hpos, hasked, ?_⟩
  rw [hx, hy']
  split at hc <;> rename_i hb
  · rw [ite_eq_left hb]
    obtain ⟨hcover, h1, h2, h3⟩ := hc
    rw [show worse _ fair price = fair - price from ite_eq_left hb] at hleft hcase
    have h0 := coverBuy_average hcover
    have hall := left_up hleft
    refine ⟨?_, ?_, ?_, fun hz => ?_⟩
    · rcases hcase with hn | ⟨_, he⟩
      · exact Nat.le_trans h3 (Nat.mul_le_mul_right _ (by omega))
      · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ ?_)
        rw [show price = mark + mark * band / 10 ^ 4 from he.trans (ite_eq_left hb)]
        exact Nat.le_add_right _ _
    · calc q * (x.toNat * 10 ^ 10) ≤ q * (fair * c.after.y.toNat) :=
            Nat.mul_le_mul_left _ (Nat.le_trans h0 (Nat.mul_le_mul_right _ h1))
        _ = q * fair * c.after.y.toNat := (Nat.mul_assoc _ _ _).symm
        _ ≤ (q * price + left * 10 ^ 6) * c.after.y.toNat := Nat.mul_le_mul_right _ hall
    · calc q * (x.toNat * 10 ^ 10 * mark) ≤ q * (fair * exit * c.after.y.toNat) :=
            Nat.mul_le_mul_left _ (bound_up h0 h1 h2 h3 (Nat.le_refl _)).2.1
        _ = q * fair * exit * c.after.y.toNat := by rw [Nat.mul_assoc fair, ← Nat.mul_assoc q, ← Nat.mul_assoc (q * fair)]
        _ ≤ (q * price + left * 10 ^ 6) * exit * c.after.y.toNat := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hall)
    · have hk := bound_up h0 h1 h2 h3 (left_none hpos hleft hz)
      exact ⟨hk.1, hk.2.1⟩
  · rw [ite_eq_right hb]
    obtain ⟨hcover, h1, h2, h3, hpos'⟩ := hc
    rw [show worse _ fair price = price - fair from ite_eq_right hb] at hleft hcase
    have h0 := coverSell_average hcover
    have hall := left_down hleft
    refine ⟨hpos', ?_, ?_, ?_, fun hz => ?_⟩
    · rcases hcase with hn | ⟨_, he⟩
      · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h3
      · refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        rw [show price = mark - mark * band / 10 ^ 4 from he.trans (ite_eq_right hb)]
        exact Nat.sub_le _ _
    · calc q * price * c.after.y.toNat ≤ (q * fair + left * 10 ^ 6) * c.after.y.toNat := Nat.mul_le_mul_right _ hall
        _ = q * (fair * c.after.y.toNat) + left * 10 ^ 6 * c.after.y.toNat := by rw [Nat.add_mul, Nat.mul_assoc]
        _ ≤ q * (x.toNat * 10 ^ 10) + left * 10 ^ 6 * c.after.y.toNat :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ h1) h0)) _
    · calc q * price * exit * c.after.y.toNat ≤ (q * fair + left * 10 ^ 6) * exit * c.after.y.toNat :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hall)
        _ = q * (fair * exit * c.after.y.toNat) + left * 10 ^ 6 * exit * c.after.y.toNat := by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc fair, ← Nat.mul_assoc q, ← Nat.mul_assoc (q * fair)]
        _ ≤ q * (x.toNat * 10 ^ 10 * mark) + left * 10 ^ 6 * exit * c.after.y.toNat :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound_down h0 h1 h2 h3 (Nat.le_refl _)).2.1) _
    · have hk := bound_down h0 h1 h2 h3 (left_none hpos hleft hz)
      exact ⟨hk.1, hk.2.1⟩

/- What the vault pays the curve for its coins, or gets there for them, is covered by the price for the trader and by what left `relief`
(`left`): his contracts are worth as much at this price, up to one lamport. If he sells and the vault has not the coins of all
contracts, this is so for those that it sells. -/
theorem quote_covered {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im) :
    let d := AccountView.dataPtr coin
    let q := num s' d Coin.answerQuantity
    let price := num s' d Coin.answerPrice
    let x := num s d Coin.x
    let x' := num s' d Coin.x
    let left := num s d Coin.relief - num s' d Coin.relief
    if (s.readU8 (ix + Request.buys)).toUInt64 = 1
      then x ≤ x' ∧ (x' - x) * 10 ^ 6 < q * price + (left + 1) * 10 ^ 6
      else x' ≤ x ∧ (num s' d Coin.y - num s d Coin.y) * price < (x - x' + left + 1) * 10 ^ 10 ∧
        (q * 10 ^ 4 ≤ num s d Coin.stock → q * price < (x - x' + left + 1) * 10 ^ 6) := by
  intro d q price x x' left
  obtain ⟨c, x1, y1, yEnd, stock, q', fair, t, ⟨hx, hy, _, hstock⟩, ⟨hq, hpos, _⟩, hc, hx', hy', hleft, _⟩ :=
    quote_fair h hcoin hmaker hsysvar hreduce hd him hspread hmm
  have hq : q = q'.toNat := hq
  rw [← hq] at hleft
  have hleft : left = worth q (worse _ fair price) := hleft
  rw [show x = x1.toNat from hx, show x' = c.after.x.toNat from hx', hy, hy', hstock]
  split at hc <;> rename_i hb
  · rw [ite_eq_left hb]
    rw [show worse _ fair price = fair - price from ite_eq_left hb] at hleft
    have hk := coverBuy_covered hc.1 hc.2.1
    have hall := left_up hleft
    rw [← hq] at hk
    exact ⟨hk.1, by omega⟩
  · rw [ite_eq_right hb]
    rw [show worse _ fair price = price - fair from ite_eq_right hb] at hleft
    have hk := coverSell_covered hc.1 hc.2.1
    have hall := left_down hleft
    obtain ⟨_, _, _, hafter, _⟩ := coverSell_ok hc.1
    rw [← hq] at hk hafter
    refine ⟨hk.1, ?_, fun hn => ?_⟩
    · /- the coins that it sells are no more than the contracts stand for -/
      have hn : c.after.y.toNat - y1.toNat ≤ q * 10 ^ 4 := by omega
      have h1 : (c.after.y.toNat - y1.toNat) * (price - fair) ≤ left * 10 ^ 10 := by
        calc (c.after.y.toNat - y1.toNat) * (price - fair) ≤ q * 10 ^ 4 * (price - fair) := Nat.mul_le_mul_right _ hn
          _ = q * (price - fair) * 10 ^ 4 := Nat.mul_right_comm _ _ _
          _ ≤ left * 10 ^ 6 * 10 ^ 4 := Nat.mul_le_mul_right _ (worth_le.mp (Nat.le_of_eq hleft.symm))
          _ = left * 10 ^ 10 := by omega
      have h2 : (c.after.y.toNat - y1.toNat) * price ≤
          (c.after.y.toNat - y1.toNat) * fair + (c.after.y.toNat - y1.toNat) * (price - fair) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      have h3 := hk.2.1
      omega
    · have h3 := hk.2.2 hn
      omega

/- A new position is only filled while the mark is not more than four steps of the tier on the wrong side of the exit price: above it for a
buyer, and below it for a seller. An order that only reduces is never refused for that (`exitNow_reduce`). -/
theorem quote_near {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hstep : num s (AccountView.dataPtr coin) Coin.step ≤ 1000)
    (hopens : reduce ≠ 1) :
    let d := AccountView.dataPtr coin
    let mark := num s ix Request.mark
    let exit := exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort)
    if (s.readU8 (ix + Request.buys)).toUInt64 = 1
      then mark ≤ exit * (10 ^ 4 + 4 * num s d Coin.step) / 10 ^ 4
      else exit ≤ mark * (10 ^ 4 + 4 * num s d Coin.step) / 10 ^ 4 := by
  intro d mark exit
  obtain ⟨q, e, _, _, _, _, _, _, _, hexit, _⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  obtain ⟨he, hnear, _⟩ := exitNow_ok hexit
  have he : e.toNat = exit := he
  have hk := (tooFar_ok (hnear hopens) hstep).1.mp rfl
  rw [he] at hk
  exact hk

/- Nobody opens what nobody could close. A new position is only filled while the other side of the users has no more contracts than
`roomFor` gives, which are three quarters of Core's band in the curve's coins. An order that only reduces is never refused for that
(`sizeOf_closes`). -/
theorem quote_room {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im) (hopens : reduce ≠ 1) :
    let d := AccountView.dataPtr coin
    (if (s.readU8 (ix + Request.buys)).toUInt64 = 1 then num s d Coin.shorts else num s d Coin.longs) ≤
      roomFor (num s d Coin.y) (num s d Coin.im - num s d Coin.mm) := by
  obtain ⟨_, _, _, _, _, _, _, hq, hpos, _⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  exact sizeOf_room hq hopens him hmm hpos

/- Where the money of a fill comes from and where it goes. `fair` is a price that is no better for the trader than the average price of the
vault's coins. The real price is that with the spread on top for a buyer, and less the spread for a seller. Only who closes a position
while the curve is near may get the edge of Core's band instead. If that is better for him than `fair`, `relief` loses exactly what his
contracts are worth less to the vault there, rounded up (`cost`). It has that much. If the real price is worse for him than `fair`, the
vault earns the difference, rounded down: the creator and the protocol are owed their parts of it, half of the rest goes into the fund, and
a quarter into `relief`. The last case is a closing while the curve is near whose price stays beyond the edge, because `relief` has less
than what the edge would cost the vault. Core refuses that price, and nothing is booked. -/
theorem quote_relief {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im)
    (hstep : num s (AccountView.dataPtr coin) Coin.step ≤ 1000) :
    let d := AccountView.dataPtr coin
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let q := num s' d Coin.answerQuantity
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    let exit := exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort)
    let spread := num s d Coin.spread
    let edge := edgeAt buys mark (num s d Coin.im - num s d Coin.mm)
    ∃ fair : Nat,
      let cost := worth q (worse buys fair price)
      (if buys = 1 then num s d Coin.x * 10 ^ 10 ≤ fair * num s' d Coin.y else fair * num s' d Coin.y ≤ num s d Coin.x * 10 ^ 10) ∧
      (price = (if buys = 1 then (fair * (10 ^ 4 + spread) + 10 ^ 4 - 1) / 10 ^ 4 else fair * (10 ^ 4 - spread) / 10 ^ 4) ∨
        reduce = 1 ∧ Near buys (num s d Coin.step) mark exit ∧ price = edge) ∧
      (cost = 0 ∨ reduce = 1 ∧ Near buys (num s d Coin.step) mark exit ∧ price = edge) ∧ cost ≤ num s d Coin.relief ∧
      (Booked d (earned q (worse buys price fair)) cost s s' ∨
        reduce = 1 ∧ Near buys (num s d Coin.step) mark exit ∧ 0 < worse buys price edge ∧
          num s d Coin.relief < worth q (worse buys fair edge) ∧ cost = 0 ∧
          ∀ o ∈ [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief], num s' d o = num s d o) := by
  intro d buys q price mark exit spread edge
  obtain ⟨q', e, spare, near, p, t, u, hq, hpos, hexit, hbook, _, hnear, htrade, hp, hquantity, o⟩ :=
    quote_ok h hcoin hmaker hsysvar hreduce hd him
  have hexit : e.toNat = exit := (exitNow_ok hexit).1
  have o1 := book_only hbook hd
  have est := o1.get hd (o := Coin.step)
  have hnear := (nearNow_ok hnear (by rw [est]; exact hstep)).1
  rw [est, hexit] at hnear
  have eim := o1.get hd (o := Coin.im)
  have emm := o1.get hd (o := Coin.mm)
  obtain ⟨c, best, fair, full, t', hc, _, hy, _, hcase, _⟩ :=
    trade_ok htrade hd (by rw [o1.get hd (o := Coin.spread)]; exact hspread)
  have hq : q = q'.toNat := hquantity
  have hprice : price = p.toNat := hp
  have hband : (t.readU64 (d + Coin.im) - t.readU64 (d + Coin.mm)).toNat = num s d Coin.im - num s d Coin.mm := by
    rw [sub_toNat (show num t d Coin.mm ≤ num t d Coin.im by rw [eim, emm]; exact hmm)]
    show num t d Coin.im - num t d Coin.mm = _
    rw [eim, emm]
  have hsmall : (t.readU64 (d + Coin.im) - t.readU64 (d + Coin.mm)).toNat ≤ 10 ^ 4 := by
    rw [hband]
    exact Nat.le_trans (Nat.sub_le _ _) him
  have hx : (t.readU64 (d + Coin.x)).toNat = num s d Coin.x := o1.get hd
  have hy' : num s' d Coin.y = c.after.y.toNat := (o.get hd).trans hy
  have hedge : edgeAt buys (s.readU64 (ix + Request.mark)).toNat (t.readU64 (d + Coin.im) - t.readU64 (d + Coin.mm)).toNat = edge := by
    rw [hband]
    rfl
  rw [hedge, o1.get hd (o := Coin.relief)] at hcase
  /- the spread is never better for the trader -/
  have hspreads : worse buys fair.toNat full.toNat = 0 := by
    unfold worse
    split at hc <;> rename_i hb
    · rw [ite_eq_left hb, hc.2.2.2]
      exact Nat.sub_eq_zero_of_le (spread_up _ _)
    · rw [ite_eq_right hb, hc.2.2.2.1]
      exact Nat.sub_eq_zero_of_le (spread_down _ _)
  have hfull : full.toNat = if buys = 1 then (fair.toNat * (10 ^ 4 + spread) + 10 ^ 4 - 1) / 10 ^ 4
      else fair.toNat * (10 ^ 4 - spread) / 10 ^ 4 := by
    rw [show spread = num t d Coin.spread from (o1.get hd).symm]
    split at hc <;> rename_i hb
    · rw [ite_eq_left hb, hc.2.2.2]
    · rw [ite_eq_right hb, hc.2.2.2.1]
  refine ⟨fair.toNat, ?_⟩
  rw [hq, hprice]
  intro cost
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hy', ← hx]
    split at hc <;> rename_i hb
    · rw [ite_eq_left hb]
      exact Nat.le_trans (coverBuy_average hc.1) (Nat.mul_le_mul_right _
        (Nat.le_trans (fairBuy_price hc.2.1 hsmall).1 (payable_buy hc.2.2.1).1))
    · rw [ite_eq_right hb]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (payable_sell hc.2.2.1).1 (fairSell_price hc.2.1 hsmall).1))
        (coverSell_average hc.1)
  · rcases hcase with ⟨rfl, _⟩ | ⟨hn, _, ⟨he, _⟩ | ⟨rfl, _⟩⟩
    · exact .inl hfull
    · obtain ⟨hr, hn⟩ := hnear.mp hn
      exact .inr ⟨hr, hn, he⟩
    · exact .inl hfull
  · rcases hcase with ⟨rfl, _⟩ | ⟨hn, _, ⟨he, _⟩ | ⟨rfl, _⟩⟩
    · exact .inl (by show worth _ _ = 0; rw [hspreads, worth_zero])
    · obtain ⟨hr, hn⟩ := hnear.mp hn
      exact .inr ⟨hr, hn, he⟩
    · exact .inl (by show worth _ _ = 0; rw [hspreads, worth_zero])
  · rcases hcase with ⟨rfl, _⟩ | ⟨_, _, ⟨_, hle, _⟩ | ⟨rfl, _⟩⟩
    · show worth _ _ ≤ _
      rw [hspreads, worth_zero]
      exact Nat.zero_le _
    · exact hle
    · show worth _ _ ≤ _
      rw [hspreads, worth_zero]
      exact Nat.zero_le _
  · rcases hcase with ⟨rfl, _, hb⟩ | ⟨hn, hover, ⟨_, _, hb⟩ | ⟨rfl, hless, o2⟩⟩
    · refine .inl ?_
      have hn : cost = 0 := by show worth _ _ = 0; rw [hspreads, worth_zero]
      rw [hn]
      exact hb.within (o1.gets hd) (o.gets hd)
    · exact .inl (hb.within (o1.gets hd) (o.gets hd))
    · have a1 : ∀ f ∈ [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief], num t d f = num s d f := o1.gets hd
      have a2 : ∀ f ∈ [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief], num u d f = num t d f := o2.gets hd
      have a3 : ∀ f ∈ [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief], num s' d f = num u d f := o.gets hd
      obtain ⟨hr, hn⟩ := hnear.mp hn
      exact .inr ⟨hr, hn, hover, hless, by show worth _ _ = 0; rw [hspreads, worth_zero],
        fun f hf => ((a3 f hf).trans (a2 f hf)).trans (a1 f hf)⟩

/- A price that is not beyond the edge, nor further from the mark on the other side, is inside Core's band. -/
private theorem band_inside {buys : UInt64} {mark price band : Nat} (h : worse buys price (edgeAt buys mark band) = 0)
    (hgood : worse buys mark price * 10 ^ 4 ≤ mark * band) : (price - mark + (mark - price)) * 10 ^ 4 ≤ mark * band := by
  unfold worse edgeAt at h
  unfold worse at hgood
  have hfar := Nat.div_mul_le_self (mark * band) (10 ^ 4)
  generalize mark * band / 10 ^ 4 = far at h hfar
  have near {n : Nat} (hn : n ≤ far) : n * 10 ^ 4 ≤ mark * band := Nat.le_trans (Nat.mul_le_mul_right _ hn) hfar
  by_cases hb : buys = 1
  · rw [ite_eq_left hb] at h hgood
    rw [ite_eq_left hb] at h
    rcases Nat.le_total price mark with hp | hp
    · rw [Nat.sub_eq_zero_of_le hp, Nat.zero_add]
      exact hgood
    · rw [Nat.sub_eq_zero_of_le hp, Nat.add_zero]
      exact near (by omega)
  · rw [ite_eq_right hb] at h hgood
    rw [ite_eq_right hb] at h
    rcases Nat.le_total price mark with hp | hp
    · rw [Nat.sub_eq_zero_of_le hp, Nat.zero_add]
      exact near (by omega)
    · rw [Nat.sub_eq_zero_of_le hp, Nat.add_zero]
      exact hgood

/- Who closes a position while the curve is near gets a price that Core takes: it is no further from the mark than Core's band, `im - mm`
bps of the mark. That is so for a closing at the edge of the band too. There is one exception: `relief` has less than what the contracts
are worth between the edge and this price, which has the spread in it. Then the price stays beyond the edge, and Core refuses it.
`quote_relief` has the exact condition. -/
theorem quote_edge {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im)
    (hstep : num s (AccountView.dataPtr coin) Coin.step ≤ 1000) (hcloses : reduce = 1) :
    let d := AccountView.dataPtr coin
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    let band := num s d Coin.im - num s d Coin.mm
    Near buys (num s d Coin.step) mark (exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort)) →
      (price - mark + (mark - price)) * 10 ^ 4 ≤ mark * band ∨
      num s d Coin.relief * 10 ^ 6 < num s' d Coin.answerQuantity * worse buys price (edgeAt buys mark band) := by
  intro d buys price mark band hcurve
  have hbounds := (quote_price h hcoin hmaker hsysvar hreduce hd him hspread hmm).2.2
  have hgood : worse buys mark price * 10 ^ 4 ≤ mark * band := by
    unfold worse
    split at hbounds <;> rename_i hb
    · rw [ite_eq_left hb]
      exact band_gap.1 hbounds.1
    · rw [ite_eq_right hb]
      exact band_gap.2 hbounds.2.1
  by_cases hover : worse buys price (edgeAt buys mark band) = 0
  · exact .inl (band_inside hover hgood)
  refine .inr ?_
  obtain ⟨q, e, _, near, p, t, u, _, _, hexit, hbook, _, hnear, htrade, hp, hquantity, _⟩ :=
    quote_ok h hcoin hmaker hsysvar hreduce hd him
  have o1 := book_only hbook hd
  have est := o1.get hd (o := Coin.step)
  have hnear := (nearNow_ok hnear (by rw [est]; exact hstep)).1
  rw [est, (exitNow_ok hexit).1] at hnear
  have eim := o1.get hd (o := Coin.im)
  have emm := o1.get hd (o := Coin.mm)
  obtain ⟨_, _, fair, full, _, hc, _, _, _, hcase, _⟩ :=
    trade_ok htrade hd (by rw [o1.get hd (o := Coin.spread)]; exact hspread)
  have hprice : price = p.toNat := hp
  have hband : (t.readU64 (d + Coin.im) - t.readU64 (d + Coin.mm)).toNat = band := by
    rw [sub_toNat (show num t d Coin.mm ≤ num t d Coin.im by rw [eim, emm]; exact hmm)]
    show num t d Coin.im - num t d Coin.mm = _
    rw [eim, emm]
  have hedge : edgeAt buys (s.readU64 (ix + Request.mark)).toNat (t.readU64 (d + Coin.im) - t.readU64 (d + Coin.mm)).toNat =
      edgeAt buys mark band := by
    rw [hband]
    rfl
  rw [hedge, o1.get hd (o := Coin.relief)] at hcase
  rw [hprice] at hover ⊢
  rw [hquantity]
  rcases hcase with ⟨rfl, hin, _⟩ | ⟨_, _, ⟨he, _⟩ | ⟨rfl, hless, _⟩⟩
  · exact absurd (hin (hnear.mpr ⟨hcloses, hcurve⟩)) hover
  · refine absurd ?_ hover
    rw [he]
    unfold worse
    rw [Nat.sub_self, ite_self]
  · /- the price with the spread is even further away than the fair one -/
    have h1 := Nat.lt_of_not_le (mt worth_le.mpr (Nat.not_le.mpr hless))
    refine Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ ?_)
    unfold worse
    split at hc <;> rename_i hb
    · rw [ite_eq_left hb, ite_eq_left hb, hc.2.2.2]
      exact Nat.sub_le_sub_right (spread_up _ _) _
    · rw [ite_eq_right hb, ite_eq_right hb, hc.2.2.2.1]
      exact Nat.sub_le_sub_left (spread_down _ _) _

/- A fill changes these numbers in the coin account and nothing else, neither there nor in another account. -/
theorem quote_only {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4) :
    OnlyAt (AccountView.dataPtr coin) [Coin.x, Coin.y, Coin.stock, Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts,
      Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief, Coin.seq, Coin.header, Coin.request, Coin.answerPrice,
      Coin.answerQuantity] s s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbook, _, _, htrade, _, _, o⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  have o1 := book_only hbook hd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, o2⟩ := trade_ok htrade hd (by rw [o1.get hd (o := Coin.spread)]; exact hspread)
  exact ((o1.trans o2).trans o).mono

/- In every fill the product of the curve's reserves does not fall (I3), the last coin for sale stays (I4), and no coin
appears or disappears: what the curve gives, the vault has, and the coins that are kept for the two pools stay (I1). -/
theorem quote_curve {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4) :
    let d := AccountView.dataPtr coin
    num s d Coin.x * num s d Coin.y ≤ num s' d Coin.x * num s' d Coin.y ∧
    (num s d Coin.yEnd < num s d Coin.y → num s' d Coin.yEnd < num s' d Coin.y) ∧
    num s' d Coin.y + num s' d Coin.stock = num s d Coin.y + num s d Coin.stock ∧
    num s' d Coin.yEnd = num s d Coin.yEnd ∧ num s' d Coin.lp = num s d Coin.lp ∧ num s' d Coin.out = num s d Coin.out := by
  intro d
  have hout := (quote_only h hcoin hmaker hsysvar hreduce hd him hspread).get hd (o := Coin.out)
  obtain ⟨q, e, spare, _, p, t, u, _, _, _, hbook, _, _, htrade, _, _, o⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  have o1 := book_only hbook hd
  obtain ⟨c, _, _, _, _, hc, hx, hy, hstock, _, o2⟩ :=
    trade_ok htrade hd (by rw [o1.get hd (o := Coin.spread)]; exact hspread)
  rw [o.get hd (o := Coin.x), o.get hd (o := Coin.y), o.get hd (o := Coin.stock), o.get hd (o := Coin.yEnd),
    o.get hd (o := Coin.lp), hx, hy, hstock, o2.get hd (o := Coin.yEnd), o2.get hd (o := Coin.lp), ← o1.get hd (o := Coin.x),
    ← o1.get hd (o := Coin.y), ← o1.get hd (o := Coin.stock), ← o1.get hd (o := Coin.yEnd), ← o1.get hd (o := Coin.lp)]
  split at hc
  · obtain ⟨h1, h2, h3⟩ := coverBuy_curve hc.1
    exact ⟨h3, h1, h2, rfl, rfl, hout⟩
  · obtain ⟨h1, h2, h3⟩ := coverSell_curve hc.1
    exact ⟨h3, fun hy => Nat.lt_of_lt_of_le hy h1, h2, rfl, rfl, hout⟩

/- Who pays no more than what he has above `keep` still has `keep`. -/
private theorem keep_paid {money keep paid spare : Nat} (h : keep ≤ money) (hpaid : paid ≤ spare) (hspare : spare = money - keep) :
    keep + paid ≤ money := by omega

/- What the price is better for the trader than the mark, the fair price is too. At the edge the price is worse for him than the mark. -/
private theorem no_more {buys reduce : UInt64} {mark fair price band : Nat}
    (h : worse buys fair price = 0 ∨ reduce = 1 ∧ price = edgeAt buys mark band) :
    worse buys mark price ≤ worse buys mark fair := by
  unfold worse edgeAt at *
  by_cases hb : buys = 1
  · rw [ite_eq_left hb] at h ⊢
    rw [ite_eq_left hb] at h ⊢
    omega
  · rw [ite_eq_right hb] at h ⊢
    rw [ite_eq_right hb] at h ⊢
    omega

/- Every fill keeps the vault's position and its money in order. One side of the users changes by what was filled, the difference between
their longs and shorts is still what the vault holds (I5), the vault is not on both sides (I6), and it still has in Core what I8 asks for,
now with the new sides. That is true after Core has booked the fill too: `paid` is what the vault then pays at once if the price is better
for the trader than the mark. `hcore` is Core's rule that nobody closes more than he holds, and `hapart` says that the vault's portfolio
and the coin account do not share memory: they are two accounts, because one belongs to Core and the other to this program. -/
theorem quote_keeps {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im)
    (hm : (AccountView.dataPtr maker).toNat < 2 ^ 63)
    (hapart : (AccountView.dataPtr maker).toNat + Portfolio.size.toNat ≤ (AccountView.dataPtr coin).toNat ∨
      (AccountView.dataPtr coin).toNat + Coin.size.toNat ≤ (AccountView.dataPtr maker).toNat) :
    let d := AccountView.dataPtr coin
    let m := AccountView.dataPtr maker
    let mark := num s ix Request.mark
    let price := num s' d Coin.answerPrice
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let side := if buys = 1 then num s d Coin.shorts else num s d Coin.longs
    let need := fun t => must (num t d Coin.longs) (num t d Coin.shorts) mark (num t d Coin.im) (num t d Coin.mm)
    let paid := worth (num s' d Coin.answerQuantity) (if buys = 1 then mark - price else price - mark)
    (hcore : reduce = 1 → num s ix Request.asked ≤ side) →
    num s d Coin.longs + num s d Coin.netShort = num s d Coin.shorts + num s d Coin.netLong →
    num s d Coin.netLong = 0 ∨ num s d Coin.netShort = 0 →
    need s ≤ num s m Portfolio.capital + num s m Portfolio.locked →
    (num s' d Coin.longs, num s' d Coin.shorts) =
      sidesAfter (num s d Coin.longs) (num s d Coin.shorts) (num s' d Coin.answerQuantity) buys reduce ∧
    num s' d Coin.longs + num s' d Coin.netShort = num s' d Coin.shorts + num s' d Coin.netLong ∧
    (num s' d Coin.netLong = 0 ∨ num s' d Coin.netShort = 0) ∧
    need s' + paid ≤ num s m Portfolio.capital + num s m Portfolio.locked := by
  intro d m mark price buys side need paid hcore h5 h6 h8
  obtain ⟨q, e, spare, _, p, t, u, hq, hpos, _, hbook, hspare, _, htrade, hp, hquantity, o⟩ :=
    quote_ok h hcoin hmaker hsysvar hreduce hd him
  obtain ⟨hsides, h5', h6', o1⟩ := book_ok hbook hd h5 h6 (by
    by_cases hr : reduce = 1
    · rw [ite_eq_left hr]
      have hle := hcore hr
      subst hr
      rw [(sizeOf_reduce hq).1]
      exact hle
    · rw [ite_eq_right hr]
      have hfit := (sizeOf_opens hq hr him).1 hpos
      exact ⟨hfit.2.1, hfit.2.2.1⟩)
  have hl : num t d Coin.longs = _ := congrArg Prod.fst hsides
  have hs : num t d Coin.shorts = _ := congrArg Prod.snd hsides
  have eim := o1.get hd (o := Coin.im)
  have emm := o1.get hd (o := Coin.mm)
  have espread : num t d Coin.spread ≤ 10 ^ 4 := by rw [o1.get hd (o := Coin.spread)]; exact hspread
  obtain ⟨_, _, _, _, _, _, _, _, _, _, o2⟩ := trade_ok htrade hd espread
  obtain ⟨_, fair, _, _, _, hpay, _, hcase⟩ :=
    trade_fair htrade hd espread (by rw [eim]; exact him) (by rw [eim, emm]; exact hmm)
  /- what the vault has above I8 after the positions are booked -/
  have h8' := sizeOf_keeps hq hpos him hmm fun _ => h8
  have hsp := spareAt_ok hspare (by rw [eim]; exact him) (by rw [eim, emm]; exact hmm)
  have hsize : Portfolio.size.toNat = 904 := rfl
  have hcapital : Portfolio.capital.toNat = 104 := rfl
  have hlocked : Portfolio.locked.toNat = 112 := rfl
  rw [o1.other (m := AccountView.dataPtr maker) (o := Portfolio.capital) (by omega) (by omega),
    o1.other (m := AccountView.dataPtr maker) (o := Portfolio.locked) (by omega) (by omega), hl, hs, eim, emm] at hsp
  have hneed : need s' = must (num t d Coin.longs) (num t d Coin.shorts) mark (num s d Coin.im) (num s d Coin.mm) := by
    show must (num s' d Coin.longs) (num s' d Coin.shorts) _ (num s' d Coin.im) (num s' d Coin.mm) = _
    rw [o.get hd (o := Coin.longs), o.get hd (o := Coin.shorts), o.get hd (o := Coin.im), o.get hd (o := Coin.mm),
      o2.get hd (o := Coin.longs), o2.get hd (o := Coin.shorts), o2.get hd (o := Coin.im), o2.get hd (o := Coin.mm), eim, emm]
  /- the price does not cost more than that -/
  have hpaid : paid ≤ spare.toNat := by
    show worth (num s' d Coin.answerQuantity) (if buys = 1 then mark - num s' d Coin.answerPrice
      else num s' d Coin.answerPrice - mark) ≤ _
    rw [hquantity, hp]
    exact Nat.le_trans (worth_mono (Nat.le_refl _) (no_more hcase)) hpay
  rw [o.get hd (o := Coin.longs), o.get hd (o := Coin.shorts), o.get hd (o := Coin.netLong), o.get hd (o := Coin.netShort),
    o2.get hd (o := Coin.longs), o2.get hd (o := Coin.shorts), o2.get hd (o := Coin.netLong), o2.get hd (o := Coin.netShort)]
  refine ⟨by rw [hquantity]; exact hsides, h5', h6', ?_⟩
  rw [hneed, hl, hs]
  exact keep_paid h8' hpaid hsp

/- What the vault pays at once for a fill is at most the maintenance margin of the filled contracts. `hhalf` is true for every tier that
`set_config` takes (`tierOk_ok`). -/
theorem quote_cost {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im)
    (hhalf : num s (AccountView.dataPtr coin) Coin.im ≤ 2 * num s (AccountView.dataPtr coin) Coin.mm) :
    let d := AccountView.dataPtr coin
    let q := num s' d Coin.answerQuantity
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    worth q (if (s.readU8 (ix + Request.buys)).toUInt64 = 1 then mark - price else price - mark) ≤ margin q mark (num s d Coin.mm) := by
  intro d q price mark
  have hprice := (quote_price h hcoin hmaker hsysvar hreduce hd him hspread hmm).2.2
  refine band_margin (band := num s d Coin.im - num s d Coin.mm) ?_ (Nat.sub_le_iff_le_add.mpr (by rw [← Nat.two_mul]; exact hhalf))
  split at hprice <;> rename_i hb
  · rw [ite_eq_left hb]
    exact band_gap.1 hprice.1
  · rw [ite_eq_right hb]
    exact band_gap.2 hprice.2.1

/- The vault pays at once only for a fill that makes its own position smaller. If it pays a buyer, he takes less from it than the net shorts
of the users, and if it pays a seller, he takes less than their net longs. `hcoins` and `hstock` say that the curve and the vault have the
coins, and `hcap` that the price is not at its upper end. -/
theorem quote_pays {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im) :
    let d := AccountView.dataPtr coin
    let q := num s' d Coin.answerQuantity
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    if (s.readU8 (ix + Request.buys)).toUInt64 = 1
      then 0 < num s d Coin.x → (hcoins : num s d Coin.netShort * 10 ^ 4 < num s d Coin.y - num s d Coin.yEnd) →
        price < mark → q < num s d Coin.netShort
      else (hstock : num s d Coin.netLong * 10 ^ 4 ≤ num s d Coin.stock) →
        (hcap : exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort) < 10 ^ 12) →
        mark < price → q < num s d Coin.netLong := by
  intro d q price mark
  obtain ⟨c, x, y, yEnd, stock, q', fair, t, ⟨hx, hy, hyEnd, hstock⟩, ⟨hq, _, _⟩, hc, _, _, _, hcase⟩ :=
    quote_fair h hcoin hmaker hsysvar hreduce hd him hspread hmm
  have hrange := priceAt_range (num s d Coin.x) (num s d Coin.y + num s d Coin.netLong * 10 ^ 4 - num s d Coin.netShort * 10 ^ 4)
  have hrange : 0 < exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort) := hrange.1
  have hq : q = q'.toNat := hq
  rw [hx, hy] at hrange
  rw [hq, hx, hy, hyEnd, hstock]
  rw [hx, hy] at hc
  /- at the edge the price is not better for the trader than the mark -/
  have hfair := no_more hcase
  split at hc <;> rename_i hb
  · rw [ite_eq_left hb]
    intro hx0 hcoins hlt
    obtain ⟨hcover, h1, h2, _⟩ := hc
    rw [show worse _ mark price = mark - price from ite_eq_left hb, show worse _ mark fair = mark - fair from ite_eq_left hb] at hfair
    refine Nat.lt_of_not_le fun hn => ?_
    have h3 := coverBuy_exit hcover hcoins hx0 hn (num s d Coin.netLong)
    have h4 : mark ≤ fair := Nat.le_of_mul_le_mul_right (Nat.le_trans
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h3) h2) hrange
    omega
  · rw [ite_eq_right hb]
    intro hcoins hcap hlt
    obtain ⟨hcover, h1, h2, _⟩ := hc
    rw [show worse _ mark price = price - mark from ite_eq_right hb, show worse _ mark fair = fair - mark from ite_eq_right hb] at hfair
    refine Nat.lt_of_not_le fun hn => ?_
    have h3 := coverSell_exit hcover hcoins hn hcap
    have h4 : fair ≤ mark := Nat.le_of_mul_le_mul_right (Nat.le_trans h2
      (by rw [Nat.mul_comm mark]; exact Nat.mul_le_mul_right _ h3)) hrange
    omega

/- The vault's position after a closing that adds to it or turns it round. Plain numbers: `side` is the one that closes `q` contracts, and
`own` and `other` are the vault's position in the direction that grows and in the other one. -/
private theorem closed_held {side facing own other q own' other' : Nat} (h : side + own = facing + other) (hq : q ≤ side)
    (ho : other < q) (h' : side - q + own' = facing + other') (hone : other' = 0 ∨ own' = 0) : own' + other' = own + (q - other) := by
  omega

/- No fill waits for the vault's money. What the vault has in Core after it has paid is enough for the maintenance margin of its new
position. Only if the fill adds to that position or turns it round, Core asks for the initial margin. Then the vault pays nothing at once,
and it has that margin too. -/
theorem quote_fits {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im)
    (hm : (AccountView.dataPtr maker).toNat < 2 ^ 63)
    (hapart : (AccountView.dataPtr maker).toNat + Portfolio.size.toNat ≤ (AccountView.dataPtr coin).toNat ∨
      (AccountView.dataPtr coin).toNat + Coin.size.toNat ≤ (AccountView.dataPtr maker).toNat) :
    let d := AccountView.dataPtr coin
    let m := AccountView.dataPtr maker
    let mark := num s ix Request.mark
    let price := num s' d Coin.answerPrice
    let q := num s' d Coin.answerQuantity
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let side := if buys = 1 then num s d Coin.shorts else num s d Coin.longs
    let money := num s m Portfolio.capital + num s m Portfolio.locked
    let paid := worth q (if buys = 1 then mark - price else price - mark)
    let held := num s' d Coin.netLong + num s' d Coin.netShort
    (hcore : reduce = 1 → num s ix Request.asked ≤ side) →
    num s d Coin.longs + num s d Coin.netShort = num s d Coin.shorts + num s d Coin.netLong →
    num s d Coin.netLong = 0 ∨ num s d Coin.netShort = 0 →
    must (num s d Coin.longs) (num s d Coin.shorts) mark (num s d Coin.im) (num s d Coin.mm) ≤ money →
    coreMargin held mark (num s d Coin.mm) ≤ money - paid ∧
    ((if buys = 1
        then num s d Coin.netShort < q ∧ 0 < num s d Coin.x ∧ num s d Coin.netShort * 10 ^ 4 < num s d Coin.y - num s d Coin.yEnd
        else num s d Coin.netLong < q ∧ num s d Coin.netLong * 10 ^ 4 ≤ num s d Coin.stock ∧
          exitAt (num s d Coin.x) (num s d Coin.y) (num s d Coin.netLong) (num s d Coin.netShort) < 10 ^ 12) →
      paid = 0 ∧ coreMargin held mark (num s d Coin.im) ≤ money) := by
  intro d m mark price q buys side money paid held hcore h5 h6 h8
  obtain ⟨hsides, h5', h6', hkeep⟩ :=
    quote_keeps h hcoin hmaker hsysvar hreduce hd him hspread hmm hm hapart hcore h5 h6 h8
  have hpays := quote_pays h hcoin hmaker hsysvar hreduce hd him hspread hmm
  have o := quote_only h hcoin hmaker hsysvar hreduce hd him hspread
  obtain ⟨q', _, _, _, _, _, _, hsize, hpos, _, _, _, _, _, _, hquantity, _⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  have hquantity : q = q'.toNat := hquantity
  have hsides : (num s' d Coin.longs, num s' d Coin.shorts) =
      sidesAfter (num s d Coin.longs) (num s d Coin.shorts) q buys reduce := hsides
  have h5' : num s' d Coin.longs + num s' d Coin.netShort = num s' d Coin.shorts + num s' d Coin.netLong := h5'
  have h6' : num s' d Coin.netLong = 0 ∨ num s' d Coin.netShort = 0 := h6'
  have hkeep : must (num s' d Coin.longs) (num s' d Coin.shorts) mark (num s' d Coin.im) (num s' d Coin.mm) + paid ≤ money := hkeep
  rw [o.get hd (o := Coin.im), o.get hd (o := Coin.mm)] at hkeep
  have hheld : held ≤ max (num s' d Coin.longs) (num s' d Coin.shorts) := by
    show num s' d Coin.netLong + num s' d Coin.netShort ≤ _
    omega
  refine ⟨Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right (must_core hheld hmm) _) hkeep), fun hadds => ?_⟩
  /- Nothing is paid, because the price is not better than the mark. -/
  have hnone : paid = 0 := by
    have hz : ∀ n : Nat, n = 0 → worth q n = 0 := fun n hn => by rw [hn]; unfold worth; rw [Nat.mul_zero]
    refine hz _ ?_
    by_cases hb : buys = 1
    · rw [ite_eq_left hb] at hadds hpays ⊢
      have hn : ¬ price < mark := fun hlt => Nat.lt_asymm hadds.1 (hpays hadds.2.1 hadds.2.2 hlt)
      omega
    · rw [ite_eq_right hb] at hadds hpays ⊢
      have hn : ¬ mark < price := fun hlt => Nat.lt_asymm hadds.1 (hpays hadds.2.1 hadds.2.2 hlt)
      omega
  refine ⟨hnone, ?_⟩
  by_cases hr : reduce = 1
  · have hle := hcore hr
    subst hr
    have hasked : q = num s ix Request.asked := by rw [hquantity, (sizeOf_reduce hsize).1]; rfl
    have hfits := closing_fits (q := q) h5 h8
    rw [← hasked] at hle
    by_cases hb : buys = 1
    · rw [sides_close, ite_eq_left hb] at hsides
      have h1 : num s' d Coin.longs = num s d Coin.longs := congrArg Prod.fst hsides
      have h2 : num s' d Coin.shorts = num s d Coin.shorts - q := congrArg Prod.snd hsides
      rw [ite_eq_left hb] at hadds
      have hle : q ≤ num s d Coin.shorts := by rw [show side = num s d Coin.shorts from ite_eq_left hb] at hle; exact hle
      rw [h1, h2] at h5'
      rw [show held = num s d Coin.netLong + (q - num s d Coin.netShort) from
        closed_held h5.symm hle hadds.1 h5'.symm h6'.symm]
      exact hfits.2 hle hadds.1
    · rw [sides_close, ite_eq_right hb] at hsides
      have h1 : num s' d Coin.longs = num s d Coin.longs - q := congrArg Prod.fst hsides
      have h2 : num s' d Coin.shorts = num s d Coin.shorts := congrArg Prod.snd hsides
      rw [ite_eq_right hb] at hadds
      have hle : q ≤ num s d Coin.longs := by rw [show side = num s d Coin.longs from ite_eq_right hb] at hle; exact hle
      rw [h1, h2] at h5'
      rw [show held = num s d Coin.netShort + (q - num s d Coin.netLong) from
        (Nat.add_comm _ _).trans (closed_held h5 hle hadds.1 h5' h6')]
      exact hfits.1 hle hadds.1
  · have hopens := ((sizeOf_opens hsize hr him).1 hpos).1
    rw [← hquantity, show sidesAfter (num s (AccountView.dataPtr coin) Coin.longs) (num s (AccountView.dataPtr coin) Coin.shorts) q
      (s.readU8 (ix + Request.buys)).toUInt64 reduce = _ from hsides.symm] at hopens
    exact Nat.le_trans (margin_core hheld) hopens

end Pad.Proofs
