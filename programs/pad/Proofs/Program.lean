import Pad.Quote
import Proofs.Quote

/-!
# A fill: what `quote` does with the numbers in the accounts (SPEC 7)

The files before this one are about the arithmetic alone. This one is about the functions of `Pad.Quote` that read the accounts,
decide and write, and in the end about `quote` itself:

1. `sizeOf`: an order that only reduces is never cut. After every other order the vault has the initial margin of both sides of
   the users, and the side that grows is within its share of the coins that the curve had before.
2. `trade` and `book`: what they write into the coin account, and that they write nothing else.
3. `quote`: whatever Core asks for, if I3 to I6 and I8 held before a fill, they hold after it.

What Core does with the answer is outside of these proofs. It books the position at the price that `quote` gives, which is never
worse for the vault than the mark, so the vault's money in Core does not get less by a fill.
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

/- Whoever is in can always get out: an order that only reduces is taken whole, whatever the limits and the vault's money
are. -/
theorem sizeOf_reduce {d ix buys q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys 1 s = .ok q s') :
    q = s.readU64 (ix + Request.asked) ∧ s' = s := by
  unfold sizeOf at h
  obtain ⟨asked, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  rw [ite_eq_left (by rfl)] at k1
  obtain ⟨rfl, rfl⟩ := pure_ok k1
  exact ⟨rfl, rfl⟩

/- Every other order is cut to what the vault can carry: after it the vault has the initial margin of both sides, however
little it had before, and the side that grows is within its share of the coins that the curve had. The new side fits into a
word. -/
theorem sizeOf_opens {d ix buys reduce q : UInt64} {maker : AccountView} (h : sizeOf d maker ix buys reduce s = .ok q s')
    (hreduce : reduce ≠ 1) (him : num s d Coin.im ≤ 10 ^ 4) :
    let money := num s (AccountView.dataPtr maker) Portfolio.capital + num s (AccountView.dataPtr maker) Portfolio.locked
    let after := sidesAfter (num s d Coin.longs) (num s d Coin.shorts) q.toNat buys reduce
    let coins := num s d Coin.y - num s d Coin.yEnd + num s d Coin.lp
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
  unfold sizeOf at h
  obtain ⟨asked, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  rw [ite_eq_right (mt beq_iff_eq.mp hreduce)] at k1
  obtain ⟨capital, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := load_ok h2
  obtain ⟨locked, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, rfl⟩ := load_ok h3
  obtain ⟨all, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hall, _, rfl⟩ := checkedAdd64_ok h4
  obtain ⟨im, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, rfl⟩ := load_ok h5
  obtain ⟨price, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, rfl⟩ := load_ok h6
  obtain ⟨carry, s7, hcarry, k7⟩ := bind_ok k6
  obtain ⟨_, _, rfl⟩ := means_ok hcarry him'
  obtain ⟨y, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨rfl, rfl⟩ := load_ok h8
  obtain ⟨yEnd, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨rfl, rfl⟩ := load_ok h9
  obtain ⟨lp, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨rfl, rfl⟩ := load_ok h10
  obtain ⟨bps, s11, h11, k11⟩ := bind_ok k10
  obtain ⟨rfl, rfl⟩ := load_ok h11
  obtain ⟨cap, s12, hcap, k12⟩ := bind_ok k11
  obtain ⟨_, _, rfl⟩ := limitOf_ok hcap
  obtain ⟨longs, s13, h13, k13⟩ := bind_ok k12
  obtain ⟨rfl, rfl⟩ := load_ok h13
  obtain ⟨shorts, s14, h14, k14⟩ := bind_ok k13
  obtain ⟨rfl, rfl⟩ := load_ok h14
  have hmoney : all.toNat = money := hall
  have hc := cap.toNat_lt
  split at k14
  · rename_i hb
    rw [ite_eq_left hb] at hcap
    have hb := beq_iff_eq.mp hb
    obtain ⟨_, _, hsame⟩ := longSize_ok k14
    obtain ⟨hasked, hlimits⟩ := longSize_limits k14
    refine ⟨fun hq => ?_, hasked, hsame⟩
    have e : after = (num s14 d Coin.longs + q.toNat, num s14 d Coin.shorts) := (sides_open hreduce).trans (ite_eq_left hb)
    rw [e, ite_eq_left hb, ← hmoney]
    exact ⟨longSize_keeps hcarry him' k14 hq, Nat.lt_of_le_of_lt (hlimits hq).1 hc, hs, longSize_share hcap k14 hq⟩
  · rename_i hb
    rw [ite_eq_right hb] at hcap
    have hb := mt beq_iff_eq.mpr hb
    obtain ⟨stock, s15, h15, k15⟩ := bind_ok k14
    obtain ⟨rfl, rfl⟩ := load_ok h15
    obtain ⟨_, hsame⟩ := shortSize_ok k15
    obtain ⟨hasked, hlimits⟩ := shortSize_limits k15
    refine ⟨fun hq => ?_, hasked, hsame⟩
    have e : after = (num s15 d Coin.longs, num s15 d Coin.shorts + q.toNat) := (sides_open hreduce).trans (ite_eq_right hb)
    rw [e, ite_eq_right hb, ← hmoney]
    exact ⟨shortSize_keeps hcarry him' k15 hq, hl, Nat.lt_of_le_of_lt (hlimits hq).1 hc, shortSize_share hcap k15 hq⟩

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

/-! ## 2. What a fill writes -/

/- What a trader pays for `q` contracts beyond the fair price, or gets less than it: the spread, rounded down. -/
def earned (q price fair : Nat) : Nat := q * (price - fair + (fair - price)) / 10 ^ 6

/- The creator and the protocol are owed their parts of the spread, each rounded down. The rest is the vault's. -/
theorem filled_ok {d q price fair p : UInt64} (h : filled d q price fair s = .ok p s') (hd : d.toNat < 2 ^ 63) :
    let all := earned q.toNat price.toNat fair.toNat
    p = price ∧ num s' d Coin.creatorOwed = num s d Coin.creatorOwed + all * num s d Coin.spreadCreator / 10 ^ 4 ∧
    num s' d Coin.protocolOwed = num s d Coin.protocolOwed + all * num s d Coin.spreadProtocol / 10 ^ 4 ∧
    OnlyAt d [Coin.creatorOwed, Coin.protocolOwed] s s' := by
  intro all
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
  obtain ⟨hw, honly⟩ := store_ok h8 hd
  obtain ⟨there', s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hthere', rfl⟩ := load_num h9
  obtain ⟨sum', s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hsum', _, rfl⟩ := checkedAdd64_ok h10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok k10
  obtain ⟨hw', honly'⟩ := store_ok h11 hd
  obtain ⟨rfl, rfl⟩ := pure_ok k11
  have hgap : (if fair ≤ price then price - fair else fair - price).toNat =
      price.toNat - fair.toNat + (fair.toNat - price.toNat) := by
    split <;> rename_i hc <;> rw [le_toNat] at hc
    · rw [sub_toNat hc]
      omega
    · rw [sub_toNat (by omega)]
      omega
  rw [hgap, show (1000000 : UInt64).toNat = 10 ^ 6 from rfl] at he
  have he : e.toNat = all := he
  rw [he, show (10000 : UInt64).toNat = 10 ^ 4 from rfl] at hcreator hprotocol
  refine ⟨rfl, ?_, ?_, honly.trans honly'⟩
  · rw [honly'.get hd (o := Coin.creatorOwed), hw, hsum, hcreator, hbps, hthere]
  · rw [hw', hsum', hprotocol, hbps', ← hthere', honly.get hd (o := Coin.protocolOwed)]

/- The vault's trade for a fill of `q` contracts: the curve and the vault's coins are what `fillBuy` and `fillSell` say, the
creator and the protocol are owed their parts of the spread, and nothing else in the coin account changes. -/
theorem trade_ok {d q mark buys p : UInt64} (h : trade d q mark buys s = .ok p s') (hd : d.toNat < 2 ^ 63)
    (hspread : num s d Coin.spread ≤ 10 ^ 4) :
    ∃ f : Fill, (if buys = 1
        then fillBuy (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.yEnd)) (s.readU64 (d + Coin.stock))
          q mark (s.readU64 (d + Coin.spread)) s = .ok f s
        else fillSell (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.stock))
          q mark (s.readU64 (d + Coin.spread)) s = .ok f s) ∧
      p = f.price ∧ num s' d Coin.x = f.after.x.toNat ∧ num s' d Coin.y = f.after.y.toNat ∧
      num s' d Coin.stock = f.after.stock.toNat ∧
      num s' d Coin.creatorOwed =
        num s d Coin.creatorOwed + earned q.toNat f.price.toNat f.fair.toNat * num s d Coin.spreadCreator / 10 ^ 4 ∧
      num s' d Coin.protocolOwed =
        num s d Coin.protocolOwed + earned q.toNat f.price.toNat f.fair.toNat * num s d Coin.spreadProtocol / 10 ^ 4 ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock, Coin.creatorOwed, Coin.protocolOwed] s s' := by
  have done {f : Fill} {s1 : SvmState} (h : (putCurve d f.after >>= fun _ => filled d q f.price f.fair) s = .ok p s1) :
      p = f.price ∧ num s1 d Coin.x = f.after.x.toNat ∧ num s1 d Coin.y = f.after.y.toNat ∧
      num s1 d Coin.stock = f.after.stock.toNat ∧
      num s1 d Coin.creatorOwed =
        num s d Coin.creatorOwed + earned q.toNat f.price.toNat f.fair.toNat * num s d Coin.spreadCreator / 10 ^ 4 ∧
      num s1 d Coin.protocolOwed =
        num s d Coin.protocolOwed + earned q.toNat f.price.toNat f.fair.toNat * num s d Coin.spreadProtocol / 10 ^ 4 ∧
      OnlyAt d [Coin.x, Coin.y, Coin.stock, Coin.creatorOwed, Coin.protocolOwed] s s1 := by
    obtain ⟨_, t, hput, k⟩ := bind_ok h
    unfold putCurve at hput
    obtain ⟨_, t1, h1, k1⟩ := bind_ok hput
    obtain ⟨hx, o1⟩ := store_ok h1 hd
    obtain ⟨_, t2, h2, k2⟩ := bind_ok k1
    obtain ⟨hy, o2⟩ := store_ok h2 hd
    obtain ⟨hstock, o3⟩ := store_ok k2 hd
    have o := (o1.trans o2).trans o3
    obtain ⟨hp, hc, hq, o4⟩ := filled_ok k hd
    refine ⟨hp, ?_, ?_, ?_, ?_, ?_, o.trans o4⟩
    · rw [o4.get hd (o := Coin.x), o3.get hd (o := Coin.x), o2.get hd (o := Coin.x), hx]
    · rw [o4.get hd (o := Coin.y), o3.get hd (o := Coin.y), hy]
    · rw [o4.get hd (o := Coin.stock), hstock]
    · rw [hc, o.get hd (o := Coin.creatorOwed), o.get hd (o := Coin.spreadCreator)]
    · rw [hq, o.get hd (o := Coin.protocolOwed), o.get hd (o := Coin.spreadProtocol)]
  unfold trade at h
  obtain ⟨x, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := load_ok h1
  obtain ⟨y, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := load_ok h2
  obtain ⟨stock, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, rfl⟩ := load_ok h3
  obtain ⟨spread, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨rfl, rfl⟩ := load_ok h4
  unfold num at hspread
  split at k4
  · rename_i hb
    obtain ⟨yEnd, s5, h5, k5⟩ := bind_ok k4
    obtain ⟨rfl, rfl⟩ := load_ok h5
    obtain ⟨f, s6, h6, k6⟩ := bind_ok k5
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := fillBuy_ok h6 (by omega)
    exact ⟨f, by rw [ite_eq_left (beq_iff_eq.mp hb)]; exact h6, done k6⟩
  · rename_i hb
    obtain ⟨f, s6, h6, k6⟩ := bind_ok k4
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := fillSell_ok h6 hspread
    exact ⟨f, by rw [ite_eq_right (mt beq_iff_eq.mpr hb)]; exact h6, done k6⟩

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

/- Whatever only reads and checks leaves the state as it is. -/
private theorem ro_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : ReadOnly m) (hf : ∀ a, ReadOnly (f a)) :
    ReadOnly (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  rw [hf a _ _ _ h2, hm _ _ _ h1]

private theorem ro_load {p off : UInt64} : ReadOnly (loadU64 p off) := fun _ _ _ h => (load_ok h).2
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

private theorem coinData_ok {acc : AccountView} {prog d : UInt64} (h : coinData acc prog s = .ok d s') :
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

/- What `quote` does, in the order of the program: it reads and checks, trades, books the positions, and writes its answer. -/
private theorem quote_ok {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) :
    let d := AccountView.dataPtr coin
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    ∃ (q p : UInt64) (t u : SvmState), sizeOf d maker ix buys reduce s = .ok q s ∧ 0 < q.toNat ∧
      trade d q (s.readU64 (ix + Request.mark)) buys s = .ok p t ∧ book d q buys reduce t = .ok () u ∧
      num s' d Coin.answerPrice = p.toNat ∧ num s' d Coin.answerQuantity = q.toNat ∧
      OnlyAt d [Coin.seq, Coin.header, Coin.request, Coin.answerPrice, Coin.answerQuantity] u s' := by
  intro d buys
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
  obtain ⟨mark, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hmark, e10⟩ := load_ok h10
  subst e10
  rw [hmark] at k10
  obtain ⟨p, t, h11, k11⟩ := bind_ok k10
  obtain ⟨_, u, h12, k12⟩ := bind_ok k11
  obtain ⟨seq, t1, h13, k13⟩ := bind_ok k12
  cases ro_load _ _ _ h13
  obtain ⟨_, t2, h14, k14⟩ := bind_ok k13
  obtain ⟨_, o1⟩ := store_ok h14 hd
  obtain ⟨_, t3, h15, k15⟩ := bind_ok k14
  obtain ⟨_, o2⟩ := store_ok h15 hd
  obtain ⟨number, t4, h16, k16⟩ := bind_ok k15
  cases ro_load _ _ _ h16
  obtain ⟨_, t5, h17, k17⟩ := bind_ok k16
  obtain ⟨_, o3⟩ := store_ok h17 hd
  obtain ⟨_, t6, h18, k18⟩ := bind_ok k17
  obtain ⟨hp, o4⟩ := store_ok h18 hd
  obtain ⟨_, t7, h19, k19⟩ := bind_ok k18
  obtain ⟨hq, o5⟩ := store_ok h19 hd
  obtain ⟨_, t8, h20, k20⟩ := bind_ok k19
  cases ro_load _ _ _ h20
  obtain ⟨_, t9, h21, k21⟩ := bind_ok k20
  cases ro_load _ _ _ h21
  cases k21
  exact ⟨q, p, t, u, h8, lt_toNat.mp (of_decide_eq_true hpos), h11, h12, (o5.get hd (o := Coin.answerPrice)).trans hp, hq,
    (((o1.trans o2).trans o3).trans o4).trans o5⟩

/- The price that Core gets is never better for the trader than the mark, nor than the average price of the coins that the
vault buys or sells for him, and he never gets more contracts than he asked for. That average is `x * 10 ^ 10 / y'`, where `y'`
are the coins of the curve after the trade. -/
theorem quote_price {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4) :
    let d := AccountView.dataPtr coin
    let price := num s' d Coin.answerPrice
    let mark := num s ix Request.mark
    0 < num s' d Coin.answerQuantity ∧ num s' d Coin.answerQuantity ≤ num s ix Request.asked ∧
    if (s.readU8 (ix + Request.buys)).toUInt64 = 1
      then mark ≤ price ∧ num s d Coin.x * 10 ^ 10 ≤ price * num s' d Coin.y
      else 0 < price ∧ price ≤ mark ∧ price * num s' d Coin.y ≤ num s d Coin.x * 10 ^ 10 := by
  intro d price mark
  obtain ⟨q, p, t, u, hq, hpos, htrade, hbook, hp, hquantity, o⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  obtain ⟨f, hf, rfl, _, hy, _, _, _, o1⟩ := trade_ok htrade hd hspread
  have hasked : q.toNat ≤ num s ix Request.asked := by
    by_cases hr : reduce = 1
    · subst hr
      rw [(sizeOf_reduce hq).1]
      exact Nat.le_refl _
    · exact (sizeOf_opens hq hr him).2.1
  have hy' : num s' d Coin.y = f.after.y.toNat := by
    rw [o.get hd (o := Coin.y), ← hy]
    exact (book_only hbook hd).get hd
  have hprice : price = f.price.toNat := hp
  rw [hquantity, hy', hprice]
  refine ⟨hpos, hasked, ?_⟩
  split at hf
  · rename_i hb
    rw [ite_eq_left hb]
    obtain ⟨h1, h2, h3⟩ := fillBuy_price hf (Nat.lt_of_le_of_lt (Nat.add_le_add_left hspread _) (by decide))
    exact ⟨Nat.le_trans h1 h3, Nat.le_trans h2 (Nat.mul_le_mul_right _ h3)⟩
  · rename_i hb
    rw [ite_eq_right hb]
    obtain ⟨h1, h2, h3, h4⟩ := fillSell_price hf hspread
    exact ⟨h1, Nat.le_trans h2 h3, Nat.le_trans (Nat.mul_le_mul_right _ h2) h4⟩

/- In every fill the product of the curve's reserves does not fall (I3), the last coin for sale stays (I4), and no coin
appears or disappears: what the curve gives, the vault has. -/
theorem quote_curve {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4) :
    let d := AccountView.dataPtr coin
    num s d Coin.x * num s d Coin.y ≤ num s' d Coin.x * num s' d Coin.y ∧
    (num s d Coin.yEnd < num s d Coin.y → num s' d Coin.yEnd < num s' d Coin.y) ∧
    num s' d Coin.y + num s' d Coin.stock = num s d Coin.y + num s d Coin.stock ∧
    num s' d Coin.yEnd = num s d Coin.yEnd ∧ num s' d Coin.lp = num s d Coin.lp := by
  intro d
  obtain ⟨q, p, t, u, hq, hpos, htrade, hbook, hp, hquantity, o⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  obtain ⟨f, hf, _, hx, hy, hstock, _, _, o1⟩ := trade_ok htrade hd hspread
  have o2 := book_only hbook hd
  rw [o.get hd (o := Coin.x), o.get hd (o := Coin.y), o.get hd (o := Coin.stock), o.get hd (o := Coin.yEnd),
    o.get hd (o := Coin.lp), o2.get hd (o := Coin.x), o2.get hd (o := Coin.y), o2.get hd (o := Coin.stock),
    o2.get hd (o := Coin.yEnd), o2.get hd (o := Coin.lp), hx, hy, hstock, o1.get hd (o := Coin.yEnd), o1.get hd (o := Coin.lp)]
  split at hf
  · obtain ⟨h1, h2, h3⟩ := fillBuy_curve hf (Nat.lt_of_le_of_lt (Nat.add_le_add_left hspread _) (by decide))
    exact ⟨h3, h1, h2, rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := fillSell_curve hf hspread
    exact ⟨h3, fun hy => Nat.lt_of_lt_of_le hy h1, h2, rfl, rfl⟩

/- Every fill keeps the vault's position and its money in order. The difference between the longs and the shorts of the users
is still what the vault holds (I5), the vault is not on both sides (I6), and it still has in Core what I8 asks for, now with
the new sides. `hcore` is Core's rule that nobody closes more than he holds. -/
theorem quote_keeps {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im) :
    let d := AccountView.dataPtr coin
    let m := AccountView.dataPtr maker
    let side := if (s.readU8 (ix + Request.buys)).toUInt64 = 1 then num s d Coin.shorts else num s d Coin.longs
    let need := fun t =>
      must (num t d Coin.longs) (num t d Coin.shorts) (num s ix Request.mark) (num t d Coin.im) (num t d Coin.mm)
    (hcore : reduce = 1 → num s ix Request.asked ≤ side) →
    num s d Coin.longs + num s d Coin.netShort = num s d Coin.shorts + num s d Coin.netLong →
    num s d Coin.netLong = 0 ∨ num s d Coin.netShort = 0 →
    need s ≤ num s m Portfolio.capital + num s m Portfolio.locked →
    num s' d Coin.longs + num s' d Coin.netShort = num s' d Coin.shorts + num s' d Coin.netLong ∧
    (num s' d Coin.netLong = 0 ∨ num s' d Coin.netShort = 0) ∧
    need s' ≤ num s m Portfolio.capital + num s m Portfolio.locked := by
  intro d m side need hcore h5 h6 h8
  obtain ⟨q, p, t, u, hq, hpos, htrade, hbook, hp, hquantity, o⟩ := quote_ok h hcoin hmaker hsysvar hreduce hd him
  obtain ⟨f, hf, _, _, _, _, _, _, o1⟩ := trade_ok htrade hd hspread
  have e1 := o1.get hd (o := Coin.longs)
  have e2 := o1.get hd (o := Coin.shorts)
  have e3 := o1.get hd (o := Coin.netLong)
  have e4 := o1.get hd (o := Coin.netShort)
  obtain ⟨hsides, h5', h6', o2⟩ := book_ok hbook hd (by rw [e1, e2, e3, e4]; exact h5) (by rw [e3, e4]; exact h6) (by
    rw [e1, e2]
    by_cases hr : reduce = 1
    · rw [ite_eq_left hr]
      have hle := hcore hr
      subst hr
      rw [(sizeOf_reduce hq).1]
      exact hle
    · rw [ite_eq_right hr]
      have hfit := (sizeOf_opens hq hr him).1 hpos
      exact ⟨hfit.2.1, hfit.2.2.1⟩)
  rw [e1, e2] at hsides
  have hl : num u d Coin.longs = _ := congrArg Prod.fst hsides
  have hs : num u d Coin.shorts = _ := congrArg Prod.snd hsides
  have h8' := sizeOf_keeps hq hpos him hmm fun _ => h8
  rw [o.get hd (o := Coin.longs), o.get hd (o := Coin.shorts), o.get hd (o := Coin.netLong), o.get hd (o := Coin.netShort)]
  refine ⟨h5', h6', ?_⟩
  show must (num s' d Coin.longs) (num s' d Coin.shorts) _ (num s' d Coin.im) (num s' d Coin.mm) ≤ _
  rw [o.get hd (o := Coin.longs), o.get hd (o := Coin.shorts), o.get hd (o := Coin.im), o.get hd (o := Coin.mm),
    o2.get hd (o := Coin.im), o2.get hd (o := Coin.mm), o1.get hd (o := Coin.im), o1.get hd (o := Coin.mm), hl, hs]
  exact h8'

end Pad.Proofs
