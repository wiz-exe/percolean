import Proofs.Curve
import Proofs.Sale
import Proofs.Tend

/-!
# The fund and `relief`: only fees pay for others (SPEC 4 and 6.9)

Two numbers in the coin account say how much of the vault's money may go to other people without a position or a coin in return. `fund` is
all that can go into the market's buffer, and the buffer pays what broke positions cannot pay. `relief` pays what a closing at the edge of
Core's band costs the vault. This file says where both come from:

1. Over the life of a coin no more goes into the buffer than what comes back from there, 0.01 SOL, and half of what the vault earned with
   fees and spreads. And `relief` pays no more than a quarter of that. So nobody gets more than these 0.01 SOL of the curve's money in one
   of these ways, and a quarter of the earnings or more stays with the vault for good.
2. The launch: the 0.01 SOL are there, and `relief` is not written. In a new account it is 0.
3. A fee and a fill: a half and a quarter of the vault's part, each rounded down. A closing at the edge takes its cost out of `relief`. In a
   whole buy or sell nothing but the fee moves the two numbers. `buy_moves` also says how many coins the buyer gets and how many stay
   with the vault, and `buy_coins` that none gets lost.
4. One call of `tend`: the fund has exactly what it had, less what went into the buffer, with what came back on top, until the last step
   cuts it. The theorem names the calls to other programs, and no other account changes without them. So nothing else goes into the buffer.

`launch_fund` is the start of such a life, and `buy_moves`, `sell_moves`, `quote_moves` and `tend_moves` are its steps. No other instruction
writes one of these two numbers. That can be read in the program, and there is no theorem for it. Other programs cannot write them either,
because the runtime lets a program write only to its own accounts. That rule is outside of these proofs, and `Untouched` names it where it
is needed.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/-! ## 1. A whole life -/

/- What a part of an instruction does to the two numbers of the coin at `d`: the vault earns `ours` in it, `into` goes from the fund into
the market's buffer, `back` comes back from there, and `relief` pays `paid`. Both numbers may also get smaller without a payment. -/
structure Moves (d : UInt64) (ours into back paid : Nat) (s s' : SvmState) : Prop where
  fund : num s' d Coin.fund + into ≤ num s d Coin.fund + ours / 2 + back
  relief : num s' d Coin.relief + paid ≤ num s d Coin.relief + ours / 4

/- The life of a coin: the launch, and then any number of such parts in any order. The first four numbers are the sums over all of them, and
the last two are what the fund and `relief` have after them. Each part starts with what the one before it left there. It may find the coin
at another address `d` and in another memory, as every instruction does. -/
inductive Life : (ours into back paid fund relief : Nat) → Prop
  | launch : Life 0 0 0 0 (10 ^ 7) 0
  | next {ours into back paid ours' into' back' paid' : Nat} {d : UInt64} {s s' : SvmState}
      (before : Life ours into back paid (num s d Coin.fund) (num s d Coin.relief)) (h : Moves d ours' into' back' paid' s s') :
      Life (ours + ours') (into + into') (back + back') (paid + paid') (num s' d Coin.fund) (num s' d Coin.relief)

/- What went into the market's buffer and has not come back is at most 0.01 SOL and half of what the vault earned, and what `relief` paid is
at most a quarter of that. What is left in both numbers counts too. So both together are never more than 0.01 SOL and three quarters of
the earnings. -/
theorem life_ok {ours into back paid fund relief : Nat} (h : Life ours into back paid fund relief) :
    into + fund ≤ back + 10 ^ 7 + ours / 2 ∧ paid + relief ≤ ours / 4 ∧ into + paid ≤ back + 10 ^ 7 + 3 * ours / 4 := by
  have h1 : into + fund ≤ back + 10 ^ 7 + ours / 2 ∧ paid + relief ≤ ours / 4 := by
    induction h with
    | launch => omega
    | next before h ih =>
      have h1 := h.fund
      have h2 := h.relief
      omega
  omega

/-! ## 2. The launch -/

/- `f` changes nothing at the place `p` of the memory. -/
private def Leaves {α : Type} (p : UInt64) (f : SolanaM α) : Prop := ∀ s a s', f s = .ok a s' → s'.readU64 p = s.readU64 p

private theorem leaves_bind {α β : Type} {p : UInt64} {f : SolanaM α} {g : α → SolanaM β} (hf : Leaves p f)
    (hg : ∀ a, Leaves p (g a)) : Leaves p (f >>= g) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  exact (hg a _ _ _ h2).trans (hf _ _ _ h1)

private theorem leaves_read {α : Type} {p : UInt64} {f : SolanaM α} (h : ReadOnly f) : Leaves p f := fun _ _ _ hf => by
  rw [h _ _ _ hf]

/- A word that is stored at least 8 bytes away from `p`. -/
private theorem leaves_word {p a v : UInt64} (ha : a.toNat < 2 ^ 63) (hp : p.toNat + 8 < 2 ^ 64)
    (h : p.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ p.toNat) : Leaves p (rawStoreU64 a v) := by
  intro s _ s' hs
  refine (store_ok (d := a) (off := 0) (v := v) (by rw [storeU64, UInt64.add_zero]; exact hs) ha).2 p hp fun q hq => ?_
  rw [List.mem_singleton.mp hq, show (0 : UInt64).toNat = 0 from rfl]
  omega

/- The same for a key, which is four words. -/
private theorem leaves_key {p dst src : UInt64} (hd : dst.toNat + 32 < 2 ^ 63) (hp : p.toNat + 8 < 2 ^ 64)
    (h : p.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 32 ≤ p.toNat) : Leaves p (pubkeyCopy dst src) := by
  have at_ (k : UInt64) (hk : k.toNat ≤ 24) : (dst + k).toNat = dst.toNat + k.toNat := add_toNat (by omega)
  have p8 := at_ 8 (by decide)
  have p16 := at_ 16 (by decide)
  have p24 := at_ 24 (by decide)
  rw [show (8 : UInt64).toNat = 8 from rfl] at p8
  rw [show (16 : UInt64).toNat = 16 from rfl] at p16
  rw [show (24 : UInt64).toNat = 24 from rfl] at p24
  have read (q : UInt64) : Leaves p (rawLoadU64 q) := leaves_read (readOnly_rawLoadU64 q)
  unfold pubkeyCopy
  exact leaves_bind (read _) fun _ => leaves_bind (leaves_word (by omega) hp (by omega)) fun _ =>
    leaves_bind (read _) fun _ => leaves_bind (leaves_word (by omega) hp (by omega)) fun _ =>
    leaves_bind (read _) fun _ => leaves_bind (leaves_word (by omega) hp (by omega)) fun _ =>
    leaves_bind (read _) fun _ => leaves_word (by omega) hp (by omega)

/- And for `k` words. -/
private theorem leaves_words {p : UInt64} (hp : p.toNat + 8 < 2 ^ 64) : ∀ (k : Nat) (dst src n : UInt64), n.toNat = k →
    dst.toNat + 8 * k < 2 ^ 63 → p.toNat + 8 ≤ dst.toNat ∨ dst.toNat + 8 * k ≤ p.toNat → Leaves p (copyWords dst src n) := by
  intro k
  induction k with
  | zero =>
    intro dst src n hn _ _
    rw [copyWords, dite_eq_left (UInt64.toNat_inj.mp hn)]
    exact leaves_read fun _ _ _ h => (pure_ok h).2
  | succ k ih =>
    intro dst src n hn hd h
    have hne : n ≠ 0 := fun hz => by rw [hz] at hn; cases hn
    have h1 : (n - 1).toNat = k := by rw [sub_toNat (by rw [hn]; exact Nat.le_add_left _ _), hn]; rfl
    have h2 : (dst + 8).toNat = dst.toNat + 8 := add_toNat (show dst.toNat + 8 < _ by omega)
    rw [copyWords, dite_eq_right hne]
    exact leaves_bind (leaves_read (readOnly_rawLoadU64 _)) fun _ => leaves_bind (leaves_word (by omega) hp (by omega)) fun _ =>
      ih _ _ _ h1 (by omega) (by omega)

/- The place `o` of the data of a coin at `d` stays when other places of the same data are written: one word, a key, or `n` words. -/
private theorem leaves_coin {d o off v : UInt64} (hd : d.toNat < 2 ^ 62)
    (h : (o.toNat < 752 && off.toNat < 752 && (o.toNat + 8 ≤ off.toNat || off.toNat + 8 ≤ o.toNat)) = true := by decide +kernel) :
    Leaves (d + o) (storeU64 d off v) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h1 : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
  have h2 : (d + off).toNat = d.toNat + off.toNat := add_toNat (by omega)
  exact leaves_word (by omega) (by omega) (by omega)

private theorem leaves_coin_key {d o off src : UInt64} (hd : d.toNat < 2 ^ 62)
    (h : (o.toNat < 752 && off.toNat < 752 && (o.toNat + 8 ≤ off.toNat || off.toNat + 32 ≤ o.toNat)) = true := by decide +kernel) :
    Leaves (d + o) (pubkeyCopy (d + off) src) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h1 : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
  have h2 : (d + off).toNat = d.toNat + off.toNat := add_toNat (by omega)
  exact leaves_key (by omega) (by omega) (by omega)

private theorem leaves_coin_words {d o off src n : UInt64} (hd : d.toNat < 2 ^ 62)
    (h : (o.toNat < 752 && off.toNat + 8 * n.toNat < 752 && (o.toNat + 8 ≤ off.toNat || off.toNat + 8 * n.toNat ≤ o.toNat)) = true := by
      decide +kernel) : Leaves (d + o) (copyWords (d + off) src n) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have h1 : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
  have h2 : (d + off).toNat = d.toNat + off.toNat := add_toNat (by omega)
  exact leaves_words (by omega) n.toNat _ _ n rfl (by omega) (by omega)

/- It stays too when the config at `c` is written, which is another account. -/
private theorem leaves_config {c d o off v : UInt64} (hd : d.toNat < 2 ^ 62) (hc : c.toNat < 2 ^ 62)
    (hapart : c.toNat + Config.size.toNat ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ c.toNat)
    (h : (o.toNat + 8 ≤ Coin.size.toNat && off.toNat + 8 ≤ Config.size.toNat) = true := by decide +kernel) :
    Leaves (d + o) (storeU64 c off v) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e1 : Coin.size.toNat = 752 := rfl
  have e2 : Config.size.toNat = 544 := rfl
  have h1 : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
  have h2 : (c + off).toNat = c.toNat + off.toNat := add_toNat (by omega)
  exact leaves_word (by omega) (by omega) (by omega)

private theorem leaves_config_key {c d o off src : UInt64} (hd : d.toNat < 2 ^ 62) (hc : c.toNat < 2 ^ 62)
    (hapart : c.toNat + Config.size.toNat ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ c.toNat)
    (h : (o.toNat + 8 ≤ Coin.size.toNat && off.toNat + 32 ≤ Config.size.toNat) = true := by decide +kernel) :
    Leaves (d + o) (pubkeyCopy (c + off) src) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e1 : Coin.size.toNat = 752 := rfl
  have e2 : Config.size.toNat = 544 := rfl
  have h1 : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
  have h2 : (c + off).toNat = c.toNat + off.toNat := add_toNat (by omega)
  exact leaves_key (by omega) (by omega) (by omega)

/- `fillCoin` gives the fund of the new coin its first 0.01 SOL, and it does not write `relief`. In a new account that is 0. The data of the
config and of the coin do not overlap. -/
theorem fillCoin_fund {accs c d tier bump handBump : UInt64} (h : fillCoin accs c d tier bump handBump s = .ok () s')
    (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) (hc : c.toNat < 2 ^ 62)
    (hapart : c.toNat + Config.size.toNat ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ c.toNat) :
    num s' d Coin.fund = 10 ^ 7 ∧ num s' d Coin.relief = num s d Coin.relief := by
  have hd1 := hd.2
  have hdata : IsData d := ⟨hd.1, by omega⟩
  have clock (o : UInt64) (ho : o.toNat < 2 ^ 32) : Leaves (d + o) getClockSlot := fun _ _ _ h => (clock_ok h).2 d o hdata ho
  have load {p off q : UInt64} : Leaves q (loadU64 p off) := leaves_read fun _ _ _ h => (load_ok h).2
  have acc {i q : UInt64} : Leaves q (account accs i) := leaves_read fun _ _ _ h => by cases h; rfl
  have add {a b q : UInt64} : Leaves q (checkedAdd64 a b) := leaves_read fun _ _ _ h => (checkedAdd64_ok h).2.2
  have log {a b c d e q : UInt64} : Leaves q (sysLog64 a b c d e) := fun _ _ _ h => by cases h; rfl
  have hrelief : Leaves (d + Coin.relief) (fillCoin accs c d tier bump handBump) := by
    unfold fillCoin
    exact leaves_bind (leaves_coin hd1) fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind acc fun _ => leaves_bind (leaves_coin_key hd1) fun _ =>
      leaves_bind acc fun _ => leaves_bind (leaves_coin_key hd1) fun _ =>
      leaves_bind acc fun _ => leaves_bind (leaves_coin_key hd1) fun _ =>
      leaves_bind acc fun _ => leaves_bind (leaves_coin_key hd1) fun _ =>
      leaves_bind (leaves_coin_key hd1) fun _ => leaves_bind load fun _ => leaves_bind load fun _ =>
      leaves_bind (leaves_coin hd1) fun _ => leaves_bind (leaves_coin hd1) fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind load fun _ => leaves_bind (leaves_coin hd1) fun _ => leaves_bind load fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind load fun _ => leaves_bind (leaves_coin hd1) fun _ => leaves_bind load fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind (leaves_coin_words hd1) fun _ => leaves_bind (leaves_coin_words hd1) fun _ =>
      leaves_bind (clock _ (by decide)) fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind load fun _ => leaves_bind add fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind (leaves_coin hd1) fun _ => leaves_bind (leaves_coin hd1) fun _ => leaves_bind (leaves_coin hd1) fun _ =>
      leaves_bind (leaves_config hd1 hc hapart) fun _ => leaves_bind acc fun _ => leaves_bind (leaves_config_key hd1 hc hapart) fun _ => log
  refine ⟨?_, congrArg UInt64.toNat (hrelief _ _ _ h)⟩
  unfold fillCoin at h
  iterate 34 obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, t, h1, k1⟩ := bind_ok h
  have rest := leaves_bind (leaves_config (o := Coin.fund) hd1 hc hapart) (fun _ => leaves_bind acc fun _ =>
    leaves_bind (leaves_config_key hd1 hc hapart) fun _ => log) _ _ _ k1
  exact (congrArg UInt64.toNat rest).trans (store_ok h1 hdata.2).1

private theorem config_data {acc prog c : UInt64} (h : configData acc prog s = .ok c s') : c = AccountView.dataPtr acc := by
  unfold configData at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  exact (pure_ok h).1.symm

/- The whole launch ends with that, on the data of the config at place 1 and of the new coin account at place 3. `t` is the state in which
the program starts to fill the new account. So the life of a coin starts there. -/
theorem launch_fund {accs ix prog : UInt64} (h : launch accs ix prog s = .ok () s') :
    ∃ (config coin tier bump handBump : UInt64) (t : SvmState), account accs 1 s = .ok config s ∧ account accs 3 t = .ok coin t ∧
      let c := AccountView.dataPtr config
      let d := AccountView.dataPtr coin
      fillCoin accs c d tier bump handBump t = .ok () s' ∧
      (ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62 → c.toNat < 2 ^ 62 →
        c.toNat + Config.size.toNat ≤ d.toNat ∨ d.toNat + Coin.size.toNat ≤ c.toNat →
        num s' d Coin.fund = 10 ^ 7 ∧ num s' d Coin.relief = num t d Coin.relief) := by
  unfold launch at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  have e1 : s1 = s := by cases h1; rfl
  subst e1
  obtain ⟨config, s2, h2, k2⟩ := bind_ok k1
  have e2 : s2 = s1 := by cases h2; rfl
  subst e2
  obtain ⟨_, _, _, k⟩ := bind_ok k2
  obtain ⟨_, _, _, k⟩ := bind_ok k
  obtain ⟨_, _, _, k⟩ := bind_ok k
  obtain ⟨_, _, _, k⟩ := bind_ok k
  obtain ⟨_, _, h3, k⟩ := bind_ok k
  cases config_data h3
  iterate 24 obtain ⟨_, _, _, k⟩ := bind_ok k
  obtain ⟨_, t, _, k3⟩ := bind_ok k
  obtain ⟨coin, t1, h4, k4⟩ := bind_ok k3
  have e4 : t1 = t := by cases h4; rfl
  subst e4
  obtain ⟨_, t2, h5, k5⟩ := bind_ok k4
  cases (load_ok h5).2
  exact ⟨config, coin, _, _, _, t1, h2, h4, k5, fun hd hc hapart => fillCoin_fund k5 hd hc hapart⟩

/-! ## 3. Fees and fills -/

/- A call of another program: the states before and after it, what it pays from the coin's vault into the market's buffer (`into`), and what
it takes out of there (`back`). -/
structure Call where
  before : SvmState
  after : SvmState
  into : Nat
  back : Nat

/- The other program changed neither of the two numbers of the coin at `d`. The runtime makes sure of that. What this program itself writes
for a call is on the stack. -/
def Untouched (d : UInt64) (c : Call) : Prop :=
  num c.after d Coin.fund = num c.before d Coin.fund ∧ num c.after d Coin.relief = num c.before d Coin.relief

/- From `s` to `t` nothing in the accounts changed but these numbers of the coin at `d`. -/
def InCoin (d : UInt64) (places : List UInt64) (s t : SvmState) : Prop :=
  ∀ a : UInt64, IsData a → (∀ p ∈ places, a.toNat + 8 ≤ d.toNat + p.toNat ∨ d.toNat + p.toNat + 8 ≤ a.toNat) →
    t.readU64 a = s.readU64 a

/- From `s` to `t` these calls are made, in this order. Before them, between them and after them only these numbers of the coin change. So
every other change in an account comes from one of these calls. -/
def Runs (d : UInt64) (places : List UInt64) : List Call → SvmState → SvmState → Prop
  | [], s, t => InCoin d places s t
  | c :: calls, s, t => InCoin d places s c.before ∧ Runs d places calls c.after t

/- The numbers that a sale writes, those that a buy writes, those that the last buy of the coin's sale writes, and those that `tend`
writes. -/
def traded : List UInt64 := [Coin.x, Coin.y, Coin.seq, Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief]
def bought : List UInt64 := Coin.stock :: traded
def soldOut : List UInt64 :=
  [Coin.stock, Coin.x0, Coin.yEnd, Coin.lp, Coin.out, Coin.aside, Coin.ended, Coin.status] ++ traded
def tended : List UInt64 :=
  [Coin.x, Coin.y, Coin.stock, Coin.netLong, Coin.netShort, Coin.longs, Coin.shorts, Coin.mark, Coin.fund, Coin.relief]

/- Any other number of the coin stays, if the other programs do not change it. The runtime makes sure of that. -/
theorem runs_keep {d o : UInt64} {places : List UInt64} {calls : List Call} {s t : SvmState} (h : Runs d places calls s t)
    (hd : ACC_MEM_LO.toNat + 40 ≤ d.toNat ∧ d.toNat < 2 ^ 62) (hc : ∀ c ∈ calls, num c.after d o = num c.before d o)
    (ho : (o.toNat < 2 ^ 32 && places.all fun p => o.toNat + 8 ≤ p.toNat || p.toNat + 8 ≤ o.toNat) = true := by decide +kernel) :
    num t d o = num s d o := by
  rw [Bool.and_eq_true, List.all_eq_true] at ho
  have one {s t : SvmState} (h : InCoin d places s t) : num t d o = num s d o := by
    have h1 := of_decide_eq_true ho.1
    have e : (d + o).toNat = d.toNat + o.toNat := add_toNat (by omega)
    unfold num
    rw [h (d + o) ⟨by omega, by omega⟩ fun p hp => ?_]
    rcases Bool.or_eq_true _ _ ▸ ho.2 p hp with h2 | h2 <;> have := of_decide_eq_true h2 <;> omega
  induction calls generalizing s with
  | nil => exact one h
  | cons c calls ih =>
    exact (ih h.2 fun c hm => hc c (List.mem_cons_of_mem _ hm)).trans ((hc c List.mem_cons_self).trans (one h.1))

/- Nothing changed at all. -/
theorem InCoin.refl {d : UInt64} {places : List UInt64} {s : SvmState} : InCoin d places s s := fun _ _ _ => rfl

/- Two steps one after the other. -/
theorem InCoin.trans {d : UInt64} {places : List UInt64} {s t u : SvmState} (h1 : InCoin d places s t)
    (h2 : InCoin d places t u) : InCoin d places s u := fun a ha hp => (h2 a ha hp).trans (h1 a ha hp)

/- Steps that write some of these numbers. -/
theorem OnlyAt.inCoin {d : UInt64} {some places : List UInt64} (h : OnlyAt d some s s')
    (hsub : (some.all fun p => places.any fun q => p == q) = true := by decide +kernel) : InCoin d places s s' := fun a ha hp => by
  unfold IsData at ha
  exact h.mono hsub a (by omega) hp

/- Two parts of an instruction one after the other, with the calls of both. -/
theorem Runs.append {d : UInt64} {places : List UInt64} {b : List Call} {t u : SvmState} (h2 : Runs d places b t u) :
    ∀ {a : List Call} {s : SvmState}, Runs d places a s t → Runs d places (a ++ b) s u
  | [], _, h1 => by
    cases b with
    | nil => exact InCoin.trans h1 h2
    | cons c b => exact ⟨InCoin.trans h1 h2.1, h2.2⟩
  | _ :: _, _, h1 => ⟨h1.1, Runs.append h2 h1.2⟩

/- The same if the second part makes no call. -/
theorem Runs.after {d : UInt64} {places : List UInt64} {calls : List Call} {s t u : SvmState} (h1 : Runs d places calls s t)
    (h2 : InCoin d places t u) : Runs d places calls s u := by
  have h := Runs.append (b := []) h2 h1
  rw [List.append_nil] at h
  exact h

/- To compare a key with four words only reads. -/
theorem words_same {k a b c d err : UInt64} (h : requireWords k a b c d err s = .ok () s') : s' = s := by
  unfold requireWords at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (load_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (load_ok h2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (load_ok h4).2
  exact (require_ok k4).2

/- To compare a key with a stored one only reads. -/
theorem stored_same {place : UInt64} {acc : AccountView} (h : requireStored place acc s = .ok () s') : s' = s :=
  requireKey_readOnly _ _ _ _ _ _ h

/- The checks of the accounts of a spot trade only read, and give the data of the coin. -/
theorem spot_same {accs prog coin d : UInt64} (h : spotAccounts accs prog s = .ok d s') (hcoin : account accs 1 s = .ok coin s) :
    d = AccountView.dataPtr coin ∧ s' = s := by
  unfold spotAccounts at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  rw [hcoin] at h1
  cases h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := coinData_ok h2
  subst e2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (requireSigner_ok h4).2
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases stored_same h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  cases h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases stored_same h8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  cases h9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9
  cases words_same h10
  obtain ⟨hd, e⟩ := pure_ok k10
  exact ⟨hd.symm, e⟩

/- To find an account in the list only reads. -/
theorem account_same {accs i : UInt64} {acc : AccountView} (h : account accs i s = .ok acc s') : s' = s := by
  cases h
  rfl

/- To look at the money in a token account only reads. -/
theorem tokens_same {acc : AccountView} {n : UInt64} (h : tokensIn acc s = .ok n s') : s' = s := by
  cases h
  rfl

/- A message for the log changes no number in an account. -/
theorem log_same {a b c e f : UInt64} (h : sysLog64 a b c e f s = .ok () s') (d o : UInt64) : num s' d o = num s d o := by
  cases h
  rfl

/- So it is a step that writes none of the numbers of a coin, whichever these are. -/
theorem log_inCoin {a b c e f d : UInt64} {places : List UInt64} (h : sysLog64 a b c e f s = .ok () s') :
    InCoin d places s s' := by
  cases h
  exact fun _ _ _ => rfl

/- The fee of a spot trade. The creator is owed his part of it, rounded down. The vault has its part (`ours`), rounded down, and the
protocol is owed the rest. Half of the vault's part goes into the fund, and a quarter into `relief`. Nothing else in the coin account
changes. -/
theorem takeFee_ok {d sum fee : UInt64} (h : takeFee d sum s = .ok fee s') (hd : d.toNat < 2 ^ 63) :
    let ours := fee.toNat * num s d Coin.feeVault / 10 ^ 4
    let creator := fee.toNat * num s d Coin.feeCreator / 10 ^ 4
    fee.toNat = max (sum.toNat * num s d Coin.feeBps / 10 ^ 4) (num s d Coin.minFee) ∧ ours + creator ≤ fee.toNat ∧
    num s' d Coin.creatorOwed = num s d Coin.creatorOwed + creator ∧
    num s' d Coin.protocolOwed = num s d Coin.protocolOwed + (fee.toNat - ours - creator) ∧
    num s' d Coin.fund = num s d Coin.fund + ours / 2 ∧ num s' d Coin.relief = num s d Coin.relief + ours / 4 ∧
    OnlyAt d [Coin.creatorOwed, Coin.protocolOwed, Coin.fund, Coin.relief] s s' := by
  unfold takeFee at h
  obtain ⟨feeBps, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hfee, rfl⟩ := load_num h1
  obtain ⟨vaultBps, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hvault, rfl⟩ := load_num h2
  obtain ⟨creatorBps, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨hcreator, rfl⟩ := load_num h3
  obtain ⟨minFee, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨hmin, rfl⟩ := load_num h4
  obtain ⟨f, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨f1, f2, f3, f4, rfl⟩ := feeOf_ok h5
  obtain ⟨there, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨hthere, rfl⟩ := load_num h6
  obtain ⟨sum1, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨hsum1, _, rfl⟩ := checkedAdd64_ok h7
  obtain ⟨_, t1, h8, k8⟩ := bind_ok k7
  obtain ⟨w1, o1⟩ := store_ok h8 hd
  obtain ⟨there2, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hthere2, rfl⟩ := load_num h9
  obtain ⟨sum2, s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hsum2, _, rfl⟩ := checkedAdd64_ok h10
  obtain ⟨_, t2, h11, k11⟩ := bind_ok k10
  obtain ⟨w2, o2⟩ := store_ok h11 hd
  obtain ⟨_, t3, h12, k12⟩ := bind_ok k11
  obtain ⟨w3, w4, o3⟩ := addFund_ok h12 hd
  obtain ⟨rfl, rfl⟩ := pure_ok k12
  rw [hfee, hvault, hcreator, hmin]
  intro ours creator
  have f2 : f.toCreator.toNat = creator := f2
  have f3 : ours + f.toCreator.toNat ≤ f.fee.toNat := f3
  have f4 : f.toProtocol.toNat = f.fee.toNat - ours - f.toCreator.toNat := f4
  /- what is left after the other two parts is the vault's -/
  have hours : (f.fee - f.toCreator - f.toProtocol).toNat = ours := by
    have h13 := sub_toNat (a := f.fee) (b := f.toCreator) (by omega)
    rw [sub_toNat (by omega), h13]
    omega
  rw [hours] at w3 w4
  have o := o1.trans o2
  refine ⟨f1, by omega, ?_, ?_, ?_, ?_, o.trans o3⟩
  · rw [o3.get hd (o := Coin.creatorOwed), o2.get hd (o := Coin.creatorOwed), w1, hsum1, hthere, f2]
  · rw [o3.get hd (o := Coin.protocolOwed), w2, hsum2, ← hthere2, o1.get hd (o := Coin.protocolOwed), f4, f2]
  · rw [w3, o.get hd (o := Coin.fund)]
  · rw [w4, o.get hd (o := Coin.relief)]

/- So a fee moves the two numbers like this. -/
theorem takeFee_moves {d sum fee : UInt64} (h : takeFee d sum s = .ok fee s') (hd : d.toNat < 2 ^ 63) :
    Moves d (fee.toNat * num s d Coin.feeVault / 10 ^ 4) 0 0 0 s s' := by
  obtain ⟨_, _, _, _, h1, h2, _⟩ := takeFee_ok h hd
  exact ⟨Nat.le_of_eq h1, Nat.le_of_eq h2⟩

/- The fee of a spot trade, other writes of the program that leave the two numbers alone (`own`), the two payments, and the end (`last`). -/
private theorem spot_moves {d sum fee : UInt64} {t1 t2 t3 t4 : SvmState} (h : takeFee d sum s = .ok fee t1) (hd : d.toNat < 2 ^ 63)
    (own : num t2 d Coin.fund = num t1 d Coin.fund ∧ num t2 d Coin.relief = num t1 d Coin.relief)
    (h1 : Untouched d ⟨t2, t3, 0, 0⟩) (h2 : Untouched d ⟨t3, t4, 0, 0⟩)
    (last : num s' d Coin.fund = num t4 d Coin.fund ∧ num s' d Coin.relief = num t4 d Coin.relief) :
    Moves d (fee.toNat * num s d Coin.feeVault / 10 ^ 4) 0 0 0 s s' := by
  obtain ⟨f1, r1⟩ := takeFee_moves h hd
  exact ⟨Nat.le_trans (Nat.le_of_eq (((last.1.trans h2.1).trans h1.1).trans own.1)) f1,
    Nat.le_trans (Nat.le_of_eq (((last.2.trans h2.2).trans h1.2).trans own.2)) r1⟩

/- Two steps make one. -/
private theorem bind_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {t u : SvmState} {r : SvmStep β}
    (h1 : m t = .ok a u) (h2 : f a u = r) : (m >>= f) t = r := by
  rw [bind_apply, h1]
  exact h2

/- Counting a trade is such a write. -/
theorem count_same {d : UInt64} (h : countTrade d s = .ok () s') (hd : d.toNat < 2 ^ 63) : OnlyAt d [Coin.seq] s s' := by
  unfold countTrade at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (load_ok h1).2
  exact (store_ok k1 hd).2

/- What goes to Raydium is computed without a write. -/
private theorem partFor_same {x x0 lp out money : UInt64} (h : partFor x x0 lp out s = .ok money s') : s' = s := by
  unfold partFor at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (checkedSub64_ok h1).2.2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (checkedAdd64_ok h2).2.2
  exact (fl_ok k2).2.2

private theorem movedWith_same {x y money out coins : UInt64} (h : movedWith x y money out s = .ok coins s') : s' = s := by
  unfold movedWith at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (fl_ok h1).2.2
  exact (pure_ok k1).2

/- The end of the sale writes other numbers of the coin account. -/
private theorem endSale_keeps {d x y : UInt64} (h : endSale d x y s = .ok () s') (hd : IsData d) :
    InCoin d soldOut s s' ∧ num s' d Coin.fund = num s d Coin.fund ∧ num s' d Coin.relief = num s d Coin.relief := by
  unfold endSale at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (load_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (load_ok h2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases partFor_same h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases movedWith_same h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases (load_ok h6).2
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  cases (checkedAdd64_ok h7).2.2
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases (checkedAdd64_ok h8).2.2
  obtain ⟨c, s9, h9, k9⟩ := bind_ok k8
  obtain ⟨_, _, _, _, _, _, e9⟩ := openPool_ok h9
  cases e9
  obtain ⟨_, t1, h10, k10⟩ := bind_ok k9
  unfold putCurve at h10
  obtain ⟨_, t2, h11, k11⟩ := bind_ok h10
  obtain ⟨_, t3, h12, k12⟩ := bind_ok k11
  have o1 := ((store_ok h11 hd.2).2.trans (store_ok h12 hd.2).2).trans (store_ok k12 hd.2).2
  obtain ⟨_, t4, h13, k13⟩ := bind_ok k10
  rw [CPI.zeroWords, dite_eq_right (by decide)] at h13
  obtain ⟨_, t5, h14, k14⟩ := bind_ok h13
  rw [CPI.zeroWords, dite_eq_right (by decide)] at k14
  obtain ⟨_, t6, h15, k15⟩ := bind_ok k14
  rw [CPI.zeroWords, dite_eq_right (by decide)] at k15
  obtain ⟨_, t7, h16, k16⟩ := bind_ok k15
  rw [CPI.zeroWords, dite_eq_left (by decide)] at k16
  cases (pure_ok k16).2
  have o2 := ((store_ok h14 hd.2 (off := Coin.x0)).2.trans (store_ok h15 hd.2 (off := Coin.yEnd)).2).trans
    (store_ok h16 hd.2 (off := Coin.lp)).2
  obtain ⟨_, t8, h17, k17⟩ := bind_ok k13
  obtain ⟨_, t9, h18, k18⟩ := bind_ok k17
  have o3 := (o1.trans o2).trans ((store_ok h17 hd.2).2.trans (store_ok h18 hd.2).2)
  obtain ⟨_, t10, h19, k19⟩ := bind_ok k18
  have same := (clock_ok h19).2
  have hin : InCoin d soldOut t9 t10 := fun a ha _ => by
    have h0 := same a 0 ha (by decide)
    rwa [UInt64.add_zero] at h0
  have keep (o : UInt64) (ho : o.toNat < 2 ^ 32) : num t10 d o = num t9 d o := congrArg UInt64.toNat (same d o hd ho)
  obtain ⟨_, t11, h20, k20⟩ := bind_ok k19
  have o4 := (store_ok h20 hd.2).2.trans (store_ok k20 hd.2).2
  have get (o : UInt64) (ho : o.toNat < 2 ^ 32) (h3 : num t9 d o = num s d o) (h4 : num s' d o = num t10 d o) :
      num s' d o = num s d o := h4.trans ((keep o ho).trans h3)
  exact ⟨(o3.inCoin.trans hin).trans o4.inCoin, get _ (by decide) (o3.get hd.2) (o4.get hd.2),
    get _ (by decide) (o3.get hd.2) (o4.get hd.2)⟩

/- A whole buy. The curve takes `b.used` of the user's money (`spotBuy`), and the fee is a part of that on top. Of the coins that leave the
curve the user gets `given`, and the vault keeps `left`. That is what `keptOn` says, but the last buy of the sale never leaves all coins
there, so the sale can end. The coin account has the fee first (`t`), then the coins of the vault
(`g`), and then the new curve, or all that the end of the sale writes (`c`). Then the user pays, from `u` to `v`, and the coin's vault gives
him his coins, from `v` to `z`. After that nothing is written. The fee moves the two numbers, and nothing else does. Only the last buy of
the sale writes what waits for Raydium. -/
theorem buy_moves {accs ix prog coin : UInt64} (h : buy accs ix prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : IsData (AccountView.dataPtr coin)) :
    let d := AccountView.dataPtr coin
    let x := s.readU64 (d + Coin.x)
    let y := s.readU64 (d + Coin.y)
    ∃ (b : Bought) (left given fee stock pay : UInt64) (t g c u v z : SvmState),
      spotBuy x y (s.readU64 (d + Coin.yEnd)) (s.readU64 (d + Coin.status)) (s.readU64 (ix + 1)) s = .ok b s ∧
      (∃ all : UInt64, keptOn x y (x + b.used) (y - b.out) (s.readU64 (d + Coin.netShort)) (s.readU64 (d + Coin.mark)) s = .ok all s ∧
        left.toNat = if b.last = 1 then min all.toNat (b.out.toNat - 1) else all.toNat) ∧
      given.toNat + left.toNat = b.out.toNat ∧ 0 < given.toNat ∧ (s.readU64 (ix + 9)).toNat ≤ given.toNat ∧
      takeFee d b.used s = .ok fee t ∧ stock.toNat = num s d Coin.stock + left.toNat ∧ storeU64 d Coin.stock stock t = .ok () g ∧
      (if b.last = 1 then endSale d (x + b.used) (y - b.out) g = .ok () c
        else OnlyAt d [Coin.x, Coin.y] g c ∧ num c d Coin.x = num s d Coin.x + b.used.toNat ∧
          num c d Coin.y + b.out.toNat = num s d Coin.y) ∧
      OnlyAt d [Coin.seq] c u ∧ pay.toNat = b.used.toNat + fee.toNat ∧ takeSol accs pay u = .ok () v ∧
      (do
        let coin ← stackAlloc 64
        putCoin coin d
        transfer accs 6 (list4 (w 4) (r 5) (w 2) (Pad.s 1)) given 6 coin) v = .ok () z ∧ (∀ o, num s' d o = num z d o) ∧
      Runs d (if b.last = 1 then soldOut else bought) [⟨u, v, 0, 0⟩, ⟨v, z, 0, 0⟩] s s' ∧
      (Untouched d ⟨u, v, 0, 0⟩ → Untouched d ⟨v, z, 0, 0⟩ →
        Moves d (fee.toNat * num s d Coin.feeVault / 10 ^ 4) 0 0 0 s s') := by
  intro d x y
  unfold buy at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, e1⟩ := spot_same h1 hcoin
  subst e1
  obtain ⟨_, _, g0, k1⟩ := bind_ok k1
  cases g0
  obtain ⟨_, _, g0, k1⟩ := bind_ok k1
  cases words_same g0
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := load_ok h2
  cases e2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨rfl, e3⟩ := load_ok h3
  cases e3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (require_ok h4).2
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, e5⟩ := load_ok h5
  cases e5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, e6⟩ := load_ok h6
  cases e6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  obtain ⟨rfl, e7⟩ := load_ok h7
  cases e7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨rfl, e8⟩ := load_ok h8
  cases e8
  obtain ⟨b, s9, h9, k9⟩ := bind_ok k8
  cases (spotBuy_ok h9).2.2.1
  obtain ⟨x', s10, h10, k10⟩ := bind_ok k9
  obtain ⟨hx', hfits, e10⟩ := checkedAdd64_ok h10
  cases e10
  obtain ⟨y', s11, h11, k11⟩ := bind_ok k10
  obtain ⟨hy', hle, e11⟩ := checkedSub64_ok h11
  cases e11
  have ex : x' = x + b.used := UInt64.toNat_inj.mp (hx'.trans (add_toNat hfits).symm)
  have ey : y' = y - b.out := UInt64.toNat_inj.mp (hy'.trans (sub_toNat hle).symm)
  obtain ⟨_, s12, h12, k12⟩ := bind_ok k11
  obtain ⟨rfl, e12⟩ := load_ok h12
  cases e12
  obtain ⟨_, s13, h13, k13⟩ := bind_ok k12
  obtain ⟨rfl, e13⟩ := load_ok h13
  cases e13
  obtain ⟨all, s14, h14, k14⟩ := bind_ok k13
  cases (keptOn_ok h14).2
  generalize hkept : (if (b.last == 1) = true then lesser all (b.out - 1) else all) = left at k14
  obtain ⟨_, s15, h15, k15⟩ := bind_ok k14
  obtain ⟨hless, e15⟩ := require_ok h15
  cases e15
  have hless := lt_toNat.mp (of_decide_eq_true hless)
  have hleft : left.toNat = if b.last = 1 then min all.toNat (b.out.toNat - 1) else all.toNat := by
    have h1 : (b.out - 1).toNat = b.out.toNat - 1 := sub_toNat (show 1 ≤ b.out.toNat by omega)
    rw [← hkept]
    by_cases hlast : b.last = 1
    · rw [ite_eq_left (beq_iff_eq.mpr hlast), ite_eq_left hlast, lesser_toNat, h1]
    · rw [ite_eq_right (mt beq_iff_eq.mp hlast), ite_eq_right hlast]
  have hgiven := sub_toNat (a := b.out) (b := left) (by omega)
  obtain ⟨_, s16, h16, k16⟩ := bind_ok k15
  obtain ⟨hleast, e16⟩ := require_ok h16
  cases e16
  have hleast := le_toNat.mp (of_decide_eq_true hleast)
  obtain ⟨fee, t1, hfee, k17⟩ := bind_ok k16
  have ofee := (takeFee_ok hfee hd.2).2.2.2.2.2.2
  obtain ⟨old, s18, h18, k18⟩ := bind_ok k17
  obtain ⟨hold, e18⟩ := load_num h18
  cases e18
  obtain ⟨stock, s19, h19, k19⟩ := bind_ok k18
  obtain ⟨hstock, _, e19⟩ := checkedAdd64_ok h19
  cases e19
  rw [← hold, ofee.get hd.2 (o := Coin.stock)] at hstock
  obtain ⟨_, t2, h20, k20⟩ := bind_ok k19
  have ostock := (store_ok h20 hd.2).2
  subst ex ey
  /- after the curve has its new numbers -/
  have rest (places : List UInt64) (t3 : SvmState)
      (own : num t3 d Coin.fund = num t2 d Coin.fund ∧ num t3 d Coin.relief = num t2 d Coin.relief)
      (hin : InCoin d places s1 t3) (hseq : ∀ {t t' : SvmState}, OnlyAt d [Coin.seq] t t' → InCoin d places t t') (hk : (do
        countTrade d
        takeSol accs (← checkedAdd64 b.used fee)
        let coin ← stackAlloc 64
        putCoin coin d
        transfer accs 6 (list4 (w 4) (r 5) (w 2) (Pad.s 1)) (b.out - left) 6 coin
        sysLog64 (102 + 2 * b.last) b.used (b.out - left) (← loadU64 d Coin.x) (← loadU64 d Coin.y)
        if left != 0 then sysLog64 112 0 left 0 0) t3 = .ok () s') :
      ∃ (pay : UInt64) (u v z : SvmState), OnlyAt d [Coin.seq] t3 u ∧ pay.toNat = b.used.toNat + fee.toNat ∧
        takeSol accs pay u = .ok () v ∧
        (do
          let coin ← stackAlloc 64
          putCoin coin d
          transfer accs 6 (list4 (w 4) (r 5) (w 2) (Pad.s 1)) (b.out - left) 6 coin) v = .ok () z ∧ (∀ o, num s' d o = num z d o) ∧
        Runs d places [⟨u, v, 0, 0⟩, ⟨v, z, 0, 0⟩] s1 s' ∧
        (Untouched d ⟨u, v, 0, 0⟩ → Untouched d ⟨v, z, 0, 0⟩ →
          Moves d (fee.toNat * num s1 d Coin.feeVault / 10 ^ 4) 0 0 0 s1 s') := by
    obtain ⟨_, t4, g1, m1⟩ := bind_ok hk
    have o := count_same g1 hd.2
    obtain ⟨_, u1, g2, m2⟩ := bind_ok m1
    obtain ⟨hpay, _, e2⟩ := checkedAdd64_ok g2
    cases e2
    obtain ⟨_, t5, g3, m3⟩ := bind_ok m2
    obtain ⟨_, u2, g4, m4⟩ := bind_ok m3
    obtain ⟨_, u3, g5, m5⟩ := bind_ok m4
    obtain ⟨_, t6, g6, m6⟩ := bind_ok m5
    obtain ⟨_, u4, g7, m7⟩ := bind_ok m6
    cases (load_ok g7).2
    obtain ⟨_, u5, g8, m8⟩ := bind_ok m7
    cases (load_ok g8).2
    obtain ⟨_, t7, g9, m9⟩ := bind_ok m8
    have last : (∀ o, num s' d o = num t6 d o) ∧ InCoin d places t6 s' := by
      split at m9
      · exact ⟨fun o => (log_same m9 _ _).trans (log_same g9 _ _), (log_inCoin g9).trans (log_inCoin m9)⟩
      · cases (pure_ok m9).2
        exact ⟨fun o => log_same g9 _ _, log_inCoin g9⟩
    have own' : num t4 d Coin.fund = num t1 d Coin.fund ∧ num t4 d Coin.relief = num t1 d Coin.relief :=
      ⟨(o.get hd.2).trans (own.1.trans (ostock.get hd.2)), (o.get hd.2).trans (own.2.trans (ostock.get hd.2))⟩
    exact ⟨_, t4, t5, t6, o, hpay, g3, bind_run g4 (bind_run g5 g6), last.1, ⟨hin.trans (hseq o), InCoin.refl, last.2⟩,
      fun c1 c2 => spot_moves hfee hd.2 own' c1 c2 ⟨last.1 _, last.1 _⟩⟩
  dsimp only at k20
  split at k20
  · /- the last coin of the sale -/
    rename_i hlast
    have hlast := beq_iff_eq.mp hlast
    obtain ⟨_, t3, g1, m1⟩ := bind_ok k20
    obtain ⟨hin, own⟩ := endSale_keeps g1 hd
    obtain ⟨pay, u, v, z, hrest⟩ := rest soldOut t3 own ((ofee.trans ostock).inCoin.trans hin) (fun o => o.inCoin) m1
    refine ⟨b, left, _, fee, stock, pay, t1, t2, t3, u, v, z, h9, ⟨all, h14, hleft⟩, by omega, by omega, hleast, hfee, hstock, h20, ?_⟩
    rw [ite_eq_left hlast, ite_eq_left hlast]
    exact ⟨g1, hrest⟩
  · rename_i hlast
    have hlast := mt beq_iff_eq.mpr hlast
    obtain ⟨_, u1, g1, m1⟩ := bind_ok k20
    obtain ⟨_, t3, g2, m2⟩ := bind_ok m1
    obtain ⟨hx, o1⟩ := store_ok g1 hd.2
    obtain ⟨hy, o2⟩ := store_ok g2 hd.2
    have o := o1.trans o2
    obtain ⟨pay, u, v, z, hrest⟩ := rest bought t3 ⟨o.get hd.2, o.get hd.2⟩ ((ofee.trans ostock).trans o).inCoin (fun o => o.inCoin) m2
    refine ⟨b, left, _, fee, stock, pay, t1, t2, t3, u, v, z, h9, ⟨all, h14, hleft⟩, by omega, by omega, hleast, hfee, hstock, h20, ?_⟩
    rw [ite_eq_right hlast, ite_eq_right hlast]
    exact ⟨⟨o, (o2.get hd.2).trans (hx.trans hx'), (congrArg (· + b.out.toNat) (hy.trans hy')).trans (Nat.sub_add_cancel hle)⟩, hrest⟩

/- Every buy but the last one of the sale takes exactly the buyer's coins out of what has to be in the coin vault (I1). The numbers of the
coin say so when he pays (`u`), and nothing is written after he has his coins (`z`). `lastBuy_coins` says the same of the last one. -/
theorem buy_coins {accs ix prog coin : UInt64} (h : buy accs ix prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : IsData (AccountView.dataPtr coin)) :
    let d := AccountView.dataPtr coin
    let held (t : SvmState) := kept (num t d Coin.y) (num t d Coin.yEnd) (num t d Coin.lp) (num t d Coin.out) (num t d Coin.stock)
    ∃ (b : Bought) (given : UInt64) (u v z : SvmState),
      spotBuy (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.yEnd)) (s.readU64 (d + Coin.status))
        (s.readU64 (ix + 1)) s = .ok b s ∧
      (do
        let coin ← stackAlloc 64
        putCoin coin d
        transfer accs 6 (list4 (w 4) (r 5) (w 2) (Pad.s 1)) given 6 coin) v = .ok () z ∧ (∀ o, num s' d o = num z d o) ∧
      (b.last ≠ 1 → s.readU64 (d + Coin.status) = 1 ∨ s.readU64 (d + Coin.yEnd) = 0 → held u + given.toNat = held s) := by
  intro d held
  obtain ⟨b, left, given, fee, stock, pay, t, g, c, u, v, z, hb, _, hall, _, _, hfee, hstock, hstore, hend, hseq, _, _, hgive, hsame, _⟩ :=
    buy_moves h hcoin hd
  refine ⟨b, given, u, v, z, hb, hgive, hsame, fun hlast hopen => ?_⟩
  rw [ite_eq_right hlast] at hend
  obtain ⟨ocurve, _, hy⟩ := hend
  obtain ⟨w1, ostock⟩ := store_ok hstore hd.2
  have o := (((takeFee_ok hfee hd.2).2.2.2.2.2.2.trans ostock).trans ocurve).trans hseq
  have e1 : num u d Coin.y = num s d Coin.y - b.out.toNat := (hseq.get hd.2).trans (Nat.eq_sub_of_add_eq hy)
  have e2 : num u d Coin.stock = num s d Coin.stock + left.toNat := by rw [hseq.get hd.2, ocurve.get hd.2, w1, hstock]
  show kept _ _ _ _ _ + _ = kept _ _ _ _ _
  rw [e1, e2, o.get hd.2 (o := Coin.yEnd), o.get hd.2 (o := Coin.lp), o.get hd.2 (o := Coin.out)]
  exact spotBuy_kept hb hopen hall

/- A whole sell. The curve pays `gross` for the coins (`spotSell`). The user gives them, from `u` to `v`, and the coin's vault pays him the
rest of `gross` after the fee and what he owes for the longs (`extraOf`), from `v` to `z`. The fee moves the two numbers, and nothing else
does. The vault can pay without what waits for Raydium: when the fee is booked (`t`), it has `sol`. -/
theorem sell_moves {accs ix prog coin : UInt64} (h : sell accs ix prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63) :
    let d := AccountView.dataPtr coin
    let x := s.readU64 (d + Coin.x)
    let y := s.readU64 (d + Coin.y)
    let amount := s.readU64 (ix + 1)
    ∃ (gross fee extra paid vault sol : UInt64) (t u v z : SvmState), spotSell x y amount s = .ok gross s ∧
      takeFee d gross s = .ok fee t ∧
      extraOf x y (x - gross) (y + amount) (t.readU64 (d + Coin.netLong)) (t.readU64 (d + Coin.mark)) t = .ok extra t ∧
      paid.toNat + fee.toNat + extra.toNat = gross.toNat ∧ account accs 3 t = .ok vault t ∧ tokensIn vault t = .ok sol t ∧
      num s d Coin.aside + paid.toNat ≤ sol.toNat ∧ transfer accs 6 (list4 (w 2) (r 5) (w 4) (Pad.s 0)) amount 6 0 u = .ok () v ∧
      paySol accs 6 (list3 (w 3) (w 0) (Pad.s 1)) paid d v = .ok () z ∧ Runs d traded [⟨u, v, 0, 0⟩, ⟨v, z, 0, 0⟩] s s' ∧
      (Untouched d ⟨u, v, 0, 0⟩ → Untouched d ⟨v, z, 0, 0⟩ →
        Moves d (fee.toNat * num s d Coin.feeVault / 10 ^ 4) 0 0 0 s s') := by
  intro d x y amount
  unfold sell at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, e1⟩ := spot_same h1 hcoin
  subst e1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := load_ok h2
  cases e2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (require_ok h4).2
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨rfl, e5⟩ := load_ok h5
  cases e5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  obtain ⟨rfl, e6⟩ := load_ok h6
  cases e6
  obtain ⟨gross, s7, h7, k7⟩ := bind_ok k6
  cases (spotSell_ok h7).2.2
  obtain ⟨x', s8, h8, k8⟩ := bind_ok k7
  obtain ⟨hx', hle, e8⟩ := checkedSub64_ok h8
  cases e8
  obtain ⟨y', s9, h9, k9⟩ := bind_ok k8
  obtain ⟨hy', hfits, e9⟩ := checkedAdd64_ok h9
  cases e9
  have hx' : x' = x - gross := UInt64.toNat_inj.mp (hx'.trans (sub_toNat hle).symm)
  have hy' : y' = y + amount := UInt64.toNat_inj.mp (hy'.trans (add_toNat hfits).symm)
  obtain ⟨fee, t1, hfee, k10⟩ := bind_ok k9
  obtain ⟨_, u1, g1, m1⟩ := bind_ok k10
  obtain ⟨rfl, f1⟩ := load_ok g1
  cases f1
  obtain ⟨_, u2, g2, m2⟩ := bind_ok m1
  obtain ⟨rfl, f2⟩ := load_ok g2
  cases f2
  obtain ⟨extra, u3, g3, m3⟩ := bind_ok m2
  cases (extraOf_ok g3).2
  obtain ⟨costs, u4, g4, m4⟩ := bind_ok m3
  obtain ⟨hcosts, _, f4⟩ := checkedAdd64_ok g4
  cases f4
  obtain ⟨_, u5, g5, m5⟩ := bind_ok m4
  obtain ⟨hless, f5⟩ := require_ok g5
  cases f5
  have hless := lt_toNat.mp (of_decide_eq_true hless)
  have hpaid := sub_toNat (a := gross) (b := costs) (by omega)
  obtain ⟨_, u6, g6, m6⟩ := bind_ok m5
  cases (require_ok g6).2
  obtain ⟨vault, u7, g7, m7⟩ := bind_ok m6
  cases account_same g7
  obtain ⟨sol, u8, g8, m8⟩ := bind_ok m7
  cases tokens_same g8
  obtain ⟨aside, u0, g0, m0⟩ := bind_ok m8
  obtain ⟨haside, f0⟩ := load_num g0
  cases f0
  obtain ⟨_, u9, g9, m9⟩ := bind_ok m0
  obtain ⟨hfree, f9⟩ := require_ok g9
  cases f9
  have ofee := (takeFee_ok hfee hd).2.2.2.2.2.2
  have hkeeps := sell_keeps (of_decide_eq_true hfree)
  rw [← haside, ofee.get hd (o := Coin.aside)] at hkeeps
  obtain ⟨_, v1, g10, m10⟩ := bind_ok m9
  obtain ⟨_, v2, g11, m11⟩ := bind_ok m10
  obtain ⟨_, t2, g12, m12⟩ := bind_ok m11
  have o := ((store_ok g10 hd).2.trans (store_ok g11 hd).2).trans (count_same g12 hd)
  obtain ⟨_, t3, g13, m13⟩ := bind_ok m12
  obtain ⟨_, t4, g14, m14⟩ := bind_ok m13
  obtain ⟨_, t5, g15, m15⟩ := bind_ok m14
  have last : num s' d Coin.fund = num t4 d Coin.fund ∧ num s' d Coin.relief = num t4 d Coin.relief := by
    split at m15
    · exact ⟨(log_same m15 _ _).trans (log_same g15 _ _), (log_same m15 _ _).trans (log_same g15 _ _)⟩
    · cases (pure_ok m15).2
      exact ⟨log_same g15 _ _, log_same g15 _ _⟩
  have lasts : InCoin d traded t4 s' := by
    split at m15
    · exact (log_inCoin g15).trans (log_inCoin m15)
    · cases (pure_ok m15).2
      exact log_inCoin g15
  subst hx' hy'
  exact ⟨gross, fee, extra, _, vault, sol, _, t2, t3, t4, h7, hfee, g3, by omega, g7, g8, hkeeps.resolve_left (by omega), g13, g14,
    ⟨(ofee.trans o).inCoin, InCoin.refl, lasts⟩,
    fun c1 c2 => spot_moves hfee hd ⟨o.get hd, o.get hd⟩ c1 c2 last⟩

/- A fill moves them like this. `fair` is a price that is no better for the trader than the average price of the vault's coins. The vault
earns no more than what the real price is better for it, and `relief` pays what it is worse, rounded up. `quote_relief` says more. -/
theorem quote_moves {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4)
    (hmm : num s (AccountView.dataPtr coin) Coin.mm ≤ num s (AccountView.dataPtr coin) Coin.im)
    (hstep : num s (AccountView.dataPtr coin) Coin.step ≤ 1000)
    (hparts : num s (AccountView.dataPtr coin) Coin.spreadCreator + num s (AccountView.dataPtr coin) Coin.spreadProtocol ≤ 10 ^ 4) :
    let d := AccountView.dataPtr coin
    let buys := (s.readU8 (ix + Request.buys)).toUInt64
    let q := num s' d Coin.answerQuantity
    let price := num s' d Coin.answerPrice
    ∃ fair ours : Nat,
      (if buys = 1 then num s d Coin.x * 10 ^ 10 ≤ fair * num s' d Coin.y else fair * num s' d Coin.y ≤ num s d Coin.x * 10 ^ 10) ∧
      ours ≤ earned q (worse buys price fair) ∧ Moves d ours 0 0 (worth q (worse buys fair price)) s s' := by
  intro d buys q price
  obtain ⟨fair, hfair, _, _, _, hcase⟩ := quote_relief h hcoin hmaker hsysvar hreduce hd him hspread hmm hstep
  rcases hcase with ⟨_, _, ours, h1, h2, _, h3⟩ | ⟨_, _, _, _, hcost, hsame⟩
  · refine ⟨fair, ours, hfair, ?_, ⟨Nat.le_of_eq h1, Nat.le_of_eq h2⟩⟩
    rw [h3 hparts]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  · refine ⟨fair, 0, hfair, Nat.zero_le _, ⟨?_, ?_⟩⟩
    · exact Nat.le_of_eq (hsame Coin.fund (by decide))
    · rw [hcost]
      exact Nat.le_of_eq (hsame Coin.relief (by decide))

/-! ## 4. One call of `tend` -/

/- All calls that `tend` makes, each together with the data that is written for it. Core's op 24 pays into the buffer of the market, which
is at place 1, and its op 25 takes out of it. The others take what Core has left over, pay into the vault's portfolio and out of it,
settle the vault's position, and give Core a price. That last one is the part of `setPrice` that ends with the call. Only `fills` and `pays`
take money out of the coin's vault, and what has to stay there stays (`Spares`). Before the first of them the program only wrote the fund,
from `t0` to `t`. -/
inductive Makes (accs d : UInt64) : Call → Prop
  | fills {a : UInt64} {t0 t t' : SvmState} (h : moveMoney accs d 1 24 a t = .ok () t') (hkeeps : Spares accs d a t0)
      (hsame : OnlyAt d [Coin.fund] t0 t) : Makes accs d ⟨t, t', a.toNat, 0⟩
  | drains {a : UInt64} {t t' : SvmState} (h : moveMoney accs d 1 25 a t = .ok () t') : Makes accs d ⟨t, t', 0, a.toNat⟩
  | rewards {t t' : SvmState} (h : moveMoney accs d 1 21 0 t = .ok () t') : Makes accs d ⟨t, t', 0, 0⟩
  | pays {a : UInt64} {t t' : SvmState} (h : moveMoney accs d 2 6 a t = .ok () t') (hkeeps : Spares accs d a t) :
      Makes accs d ⟨t, t', 0, 0⟩
  | takes {a place : UInt64} {t t' : SvmState} (h : takeOut accs d a place t = .ok () t') : Makes accs d ⟨t, t', 0, 0⟩
  | settles {t t' : SvmState} (h : refresh accs t = .ok () t' ∨ clearUnits accs t = .ok () t') : Makes accs d ⟨t, t', 0, 0⟩
  | prices {new : UInt64} {t t' : SvmState} (h : (do
      let data ← room
      opWith data 4 new
      let signer ← stackAlloc 64
      putCoin signer d
      call accs (shape 9 2 9 1) (list2 (w 1) (Pad.s 0)) data signer) t = .ok () t') : Makes accs d ⟨t, t', 0, 0⟩

/- What all these calls together pay into the market's buffer, and what they take out of it. -/
def paidIn (calls : List Call) : Nat := (calls.map Call.into).sum
def paidBack (calls : List Call) : Nat := (calls.map Call.back).sum

/- From `s` to `t` these calls are made. If none of them touches the two numbers, the fund has what it had, less what went into the buffer,
with what came back on top, and `relief` is the same. -/
private def Part (accs d : UInt64) (calls : List Call) (s t : SvmState) : Prop :=
  Runs d tended calls s t ∧ (∀ c ∈ calls, Makes accs d c) ∧ ((∀ c ∈ calls, Untouched d c) →
    num t d Coin.fund + paidIn calls = num s d Coin.fund + paidBack calls ∧ num t d Coin.relief = num s d Coin.relief)

private theorem Part.own {accs d : UInt64} {s t : SvmState} (hin : InCoin d tended s t)
    (h : num t d Coin.fund = num s d Coin.fund ∧ num t d Coin.relief = num s d Coin.relief) : Part accs d [] s t :=
  ⟨hin, fun _ hc => absurd hc List.not_mem_nil, fun _ => ⟨congrArg (· + 0) h.1, h.2⟩⟩

private theorem Part.same {accs d : UInt64} {s : SvmState} : Part accs d [] s s := .own .refl ⟨rfl, rfl⟩

private theorem Part.trans {accs d : UInt64} {a b : List Call} {s t u : SvmState} (h1 : Part accs d a s t) (h2 : Part accs d b t u) :
    Part accs d (a ++ b) s u := by
  refine ⟨Runs.append h2.1 h1.1, fun c hc => (List.mem_append.mp hc).elim (h1.2.1 c) (h2.2.1 c), fun hk => ?_⟩
  obtain ⟨f1, r1⟩ := h1.2.2 fun c hc => hk c (List.mem_append.mpr (.inl hc))
  obtain ⟨f2, r2⟩ := h2.2.2 fun c hc => hk c (List.mem_append.mpr (.inr hc))
  refine ⟨?_, r2.trans r1⟩
  unfold paidIn paidBack at *
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
  omega

/- A call that moves nothing into the buffer or out of it. -/
private theorem Part.call {accs d : UInt64} {s t : SvmState} (h : Makes accs d ⟨s, t, 0, 0⟩) : Part accs d [⟨s, t, 0, 0⟩] s t := by
  refine ⟨⟨InCoin.refl, InCoin.refl⟩, fun c hc => List.mem_singleton.mp hc ▸ h, fun hk => ?_⟩
  obtain ⟨h1, h2⟩ := hk _ (List.mem_singleton.mpr rfl)
  exact ⟨congrArg (· + 0) h1, h2⟩

/- Step 1 writes other numbers of the coin account only. -/
private theorem sync_keeps {d m p : UInt64} (h : sync d m p s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    InCoin d tended s s' ∧ num s' d Coin.fund = num s d Coin.fund ∧ num s' d Coin.relief = num s d Coin.relief := by
  unfold sync at h
  obtain ⟨⟨short, long⟩, s1, h1, k1⟩ := bind_ok h
  obtain ⟨_, e1⟩ := position_ok h1
  subst e1
  obtain ⟨_, s0, h0, k0⟩ := bind_ok k1
  cases (isLive_ok h0).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k0
  cases (load_ok h2).2
  obtain ⟨_, t1, g1, k3⟩ := bind_ok k2
  obtain ⟨_, _, _, _, o1⟩ := releaseCoins_ok g1 hd
  obtain ⟨_, t0, g0, k3⟩ := bind_ok k3
  cases (load_ok g0).2
  obtain ⟨_, u, gu, k3⟩ := bind_ok k3
  obtain ⟨_, _, _, _, _, _, _, _, ou⟩ := takeBack_ok gu hd
  obtain ⟨_, t2, g2, k4⟩ := bind_ok k3
  obtain ⟨_, t3, g3, k5⟩ := bind_ok k4
  have o := ((o1.trans ou).trans (store_ok g2 hd).2).trans (store_ok g3 hd).2
  split at k5
  · rw [CPI.zeroWords, dite_eq_right (by decide)] at k5
    obtain ⟨_, t4, g4, k6⟩ := bind_ok k5
    rw [CPI.zeroWords, dite_eq_right (by decide)] at k6
    obtain ⟨_, t5, g5, k7⟩ := bind_ok k6
    rw [CPI.zeroWords, dite_eq_left (by decide)] at k7
    obtain ⟨_, rfl⟩ := pure_ok k7
    have o' := (o.trans (store_ok g4 hd (off := Coin.longs)).2).trans (store_ok g5 hd (off := Coin.shorts)).2
    exact ⟨o'.inCoin, o'.get hd, o'.get hd⟩
  · obtain ⟨_, t4, g4, k6⟩ := bind_ok k5
    cases (load_ok g4).2
    obtain ⟨_, t5, g5, k7⟩ := bind_ok k6
    obtain ⟨_, t6, g6, k8⟩ := bind_ok k7
    cases (load_ok g6).2
    have o' := (o.trans (store_ok g5 hd).2).trans (store_ok k8 hd).2
    exact ⟨o'.inCoin, o'.get hd, o'.get hd⟩

/- Step 2 changes nothing in an account. -/
private theorem aim_keeps {d m back : UInt64} {v : UInt64 × UInt64} (h : aim d m back s = .ok v s') (hd : IsData d) :
    InCoin d tended s s' ∧ num s' d Coin.fund = num s d Coin.fund ∧ num s' d Coin.relief = num s d Coin.relief := by
  unfold aim at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases (load_ok h1).2
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases (load_ok h2).2
  obtain ⟨_, t, h3, k3⟩ := bind_ok k2
  have same := (clock_ok h3).2
  have hin : InCoin d tended s t := fun a ha _ => by
    have h0 := same a 0 ha (by decide)
    rwa [UInt64.add_zero] at h0
  have ht : InCoin d tended s t ∧ num t d Coin.fund = num s d Coin.fund ∧ num t d Coin.relief = num s d Coin.relief :=
    ⟨hin, congrArg UInt64.toNat (same d _ hd (by decide)), congrArg UInt64.toNat (same d _ hd (by decide))⟩
  split at k3
  · cases (pure_ok k3).2
    exact ht
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases (load_ok h4).2
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases (load_ok h5).2
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases (load_ok h6).2
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  cases (load_ok h7).2
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases (exitPrice_ok h8).2
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  cases (load_ok h9).2
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9
  cases (inUse_ok h10).2
  obtain ⟨_, s11, h11, k11⟩ := bind_ok k10
  cases (nextPrice_ok h11).2
  cases (pure_ok k11).2
  exact ht

/- Steps 5 and 6. Core gets the price, and then the coin account remembers it. That is another number there. -/
private theorem setPrice_part {accs d m p next : UInt64} (h : setPrice accs d m p next s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    ∃ calls : List Call, Part accs d calls s s' ∧ paidIn calls = 0 := by
  obtain ⟨new, hnew, _⟩ := setPrice_ok h hd
  unfold setPrice at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  cases h1.symm.trans hnew
  obtain ⟨data, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  obtain ⟨signer, s4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨_, t, h6, k6⟩ := bind_ok k5
  have hcall : Makes accs d ⟨s, t, 0, 0⟩ := .prices (new := new) (by simp only [bind_apply, h2, h3, h4, h5, h6])
  obtain ⟨_, t1, h7, k7⟩ := bind_ok k6
  have o := (store_ok h7 hd).2
  obtain ⟨_, t2, h8, k8⟩ := bind_ok k7
  cases (load_ok h8).2
  obtain ⟨_, t3, h9, k9⟩ := bind_ok k8
  cases (load_ok h9).2
  obtain ⟨_, t4, h10, k10⟩ := bind_ok k9
  cases (price_range h10).2.2
  exact ⟨_, (Part.call hcall).trans (.own (o.inCoin.trans (log_inCoin k10))
    ⟨(log_same k10 _ _).trans (o.get hd), (log_same k10 _ _).trans (o.get hd)⟩), rfl⟩

/- Steps 2 to 6. Only step 3 pays into the buffer, and no more than the fund has. -/
private theorem keepUp_part {accs d m p back went : UInt64} (h : keepUp accs d m p back s = .ok went s') (hd : IsData d) :
    ∃ calls : List Call, Part accs d calls s s' ∧ paidIn calls ≤ num s d Coin.fund := by
  unfold keepUp at h
  obtain ⟨live, s1, h1, k1⟩ := bind_ok h
  cases (isLive_ok h1).2
  split at k1
  · cases (pure_ok k1).2
    exact ⟨[], .same, Nat.zero_le _⟩
  obtain ⟨⟨next, new⟩, t, h2, k2⟩ := bind_ok k1
  have a1 : Part accs d [] s t := .own (aim_keeps h2 hd).1 (aim_keeps h2 hd).2
  have hfund := (aim_keeps h2 hd).2.1
  obtain ⟨_, t1, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨w, t2, h4, k4⟩ := bind_ok k3
  /- step 3 -/
  unfold fundBoth at h4
  obtain ⟨_, t3, h5, k5⟩ := bind_ok h4
  have a2 : ∃ calls : List Call, Part accs d calls t t3 ∧ paidIn calls ≤ num s d Coin.fund := by
    rcases fundBuffer_pays h5 hd.2 with rfl | ⟨a, u, hcall, hless, o, hkeeps⟩
    · exact ⟨[], .same, Nat.zero_le _⟩
    · refine ⟨[⟨u, t3, a.toNat, 0⟩],
        ⟨⟨o.inCoin, InCoin.refl⟩, fun c hc => List.mem_singleton.mp hc ▸ .fills hcall hkeeps o, fun hk => ?_⟩, ?_⟩
      · obtain ⟨g1, g2⟩ := hk _ (List.mem_singleton.mpr rfl)
        have g1 : num t3 d Coin.fund = num u d Coin.fund := g1
        have hin : paidIn [⟨u, t3, a.toNat, 0⟩] = a.toNat := Nat.add_zero _
        have hout : paidBack [⟨u, t3, a.toNat, 0⟩] = 0 := rfl
        exact ⟨by omega, g2.trans (o.get hd.2)⟩
      · have hin : paidIn [⟨u, t3, a.toNat, 0⟩] = a.toNat := Nat.add_zero _
        omega
  obtain ⟨c2, a2, hmost⟩ := a2
  /- step 4 -/
  have a3 : ∃ calls : List Call, Part accs d calls t3 t2 ∧ paidIn calls = 0 := by
    split at k5
    · cases (pure_ok k5).2
      exact ⟨[], .same, rfl⟩
    · obtain ⟨_, _, _, _, ⟨_, rfl, _⟩ | ⟨_, _, _, claim, hcall, _, hclaim, _, _, hkeeps⟩⟩ := fundMaker_ok k5
      · exact ⟨[], .same, rfl⟩
      · exact ⟨_, .call (.pays hcall ⟨claim, hclaim, hkeeps⟩), rfl⟩
  obtain ⟨c3, a3, h0⟩ := a3
  /- steps 5 and 6 -/
  have a4 : ∃ calls : List Call, Part accs d calls t2 s' ∧ paidIn calls = 0 := by
    split at k4
    · obtain ⟨_, t4, h6, k6⟩ := bind_ok k4
      cases (pure_ok k6).2
      exact setPrice_part h6 hd.2
    · cases (pure_ok k4).2
      exact ⟨[], .same, rfl⟩
  obtain ⟨c4, a4, h0'⟩ := a4
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, ?_⟩
  have hsum : paidIn ([] ++ c2 ++ c3 ++ c4) = paidIn c2 + paidIn c3 + paidIn c4 := by
    unfold paidIn
    simp only [List.nil_append, List.map_append, List.sum_append]
  omega

/- Step 7. -/
private theorem settle_part {accs d m p : UInt64} (h : settle accs m p s = .ok () s') :
    ∃ calls : List Call, Part accs d calls s s' ∧ paidIn calls = 0 := by
  unfold settle at h
  obtain ⟨_, t, h1, k1⟩ := bind_ok h
  have a1 : Part accs d [⟨s, t, 0, 0⟩] s t := .call (.settles (.inl h1))
  obtain ⟨_, t2, h2, k2⟩ := bind_ok k1
  cases (load8_ok h2).2
  obtain ⟨_, t3, h3, k3⟩ := bind_ok k2
  cases (load_ok h3).2
  obtain ⟨⟨short, long⟩, t4, h4, k4⟩ := bind_ok k3
  obtain ⟨_, e4⟩ := position_ok h4
  subst e4
  dsimp only at k4
  split at k4
  · exact ⟨_, a1.trans (.call (.settles (.inr k4))), rfl⟩
  · cases (pure_ok k4).2
    exact ⟨_, a1, rfl⟩

/- Step 9 takes money out of the buffer, and the fund gets exactly this much. -/
private theorem emptyPots_part {accs d m back : UInt64} (h : emptyPots accs d m back s = .ok () s') (hd : d.toNat < 2 ^ 63) :
    ∃ calls : List Call, Part accs d calls s s' ∧ paidIn calls = 0 := by
  obtain ⟨a, t, _, h1, h2⟩ := emptyPots_ok h hd
  have a1 : ∃ calls : List Call, Part accs d calls s t ∧ paidIn calls = 0 := by
    rcases h1 with ⟨rfl, _⟩ | ⟨_, _, u, hcall, hmore, o⟩
    · exact ⟨[], .same, rfl⟩
    · refine ⟨[⟨s, u, 0, a.toNat⟩],
        ⟨⟨InCoin.refl, o.inCoin⟩, fun c hc => List.mem_singleton.mp hc ▸ .drains hcall, fun hk => ?_⟩, rfl⟩
      obtain ⟨g1, g2⟩ := hk _ (List.mem_singleton.mpr rfl)
      have g1 : num u d Coin.fund = num s d Coin.fund := g1
      have hin : paidIn [⟨s, u, 0, a.toNat⟩] = 0 := rfl
      have hout : paidBack [⟨s, u, 0, a.toNat⟩] = a.toNat := Nat.add_zero _
      exact ⟨by omega, (o.get hd).trans g2⟩
  obtain ⟨c1, a1, h0⟩ := a1
  rcases h2 with rfl | hcall
  · exact ⟨c1, a1, h0⟩
  · refine ⟨_, a1.trans (.call (.rewards hcall)), ?_⟩
    unfold paidIn at h0 ⊢
    rw [List.map_append, List.sum_append, h0]
    rfl

/- Step 8 takes money out of the vault's portfolio. -/
private theorem bringBack_part {accs d m p back : UInt64} (h : bringBack accs d m p back s = .ok () s') :
    ∃ calls : List Call, Part accs d calls s s' ∧ paidIn calls = 0 := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, hcall⟩⟩ := bringBack_ok h
  · exact ⟨[], .same, rfl⟩
  · exact ⟨_, .call (.takes hcall), rfl⟩

/- From some state on `f` ends with step 10, and pays nothing into the buffer before that. -/
private def Ends (accs d m : UInt64) (s' : SvmState) (f : SolanaM Unit) : Prop := ∀ t, f t = .ok () s' →
  ∃ (calls : List Call) (u : SvmState), Part accs d calls t u ∧ paidIn calls = 0 ∧ trimFund d m u = .ok () s'

private theorem Ends.after {accs d m : UInt64} {f : SolanaM Unit} {g : Unit → SolanaM Unit}
    (hf : ∀ {t u : SvmState}, f t = .ok () u → ∃ calls : List Call, Part accs d calls t u ∧ paidIn calls = 0)
    (hg : Ends accs d m s' (g ())) : Ends accs d m s' (f >>= g) := by
  intro t h
  obtain ⟨_, u, h1, h2⟩ := bind_ok h
  obtain ⟨c1, a1, e1⟩ := hf h1
  obtain ⟨c2, v, a2, e2, hv⟩ := hg u h2
  refine ⟨_, v, a1.trans a2, ?_, hv⟩
  unfold paidIn at e1 e2 ⊢
  rw [List.map_append, List.sum_append, e1, e2]

/- The same if `f` runs under a condition only. -/
private theorem Ends.maybe {accs d m : UInt64} {f : SolanaM Unit} {g : Unit → SolanaM Unit} {c : Prop} [Decidable c]
    (hf : ∀ {t u : SvmState}, f t = .ok () u → ∃ calls : List Call, Part accs d calls t u ∧ paidIn calls = 0)
    (hg : Ends accs d m s' (g ())) : Ends accs d m s' (if c then f >>= g else g ()) := by
  split
  · exact .after hf hg
  · exact hg

/- To look for the data of a record only reads. -/
private theorem record_same {acc core : AccountView} {size m : UInt64} {magic : UInt32}
    (h : recordOf acc core size magic s = .ok m s') : s' = s := by
  unfold recordOf at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  rw [pubkeyEq_eq] at h1
  cases h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases h2
  split at k2
  · exact (pure_ok k2).2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases h3
  exact (pure_ok k3).2

/- One call of `tend`. `calls` are its calls to other programs in their order, and every change in another account comes from them (`Runs`).
What they pay into the market's buffer is together no more than the fund has. Before the last step (`trimFund`) the fund has exactly what it
had, less what went into the buffer, with what came back on top, and `relief` is the same. `m` is the data of the market, or 0 if there is
none. -/
theorem tend_fund {accs ix prog coin : UInt64} (h : tend accs ix prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : IsData (AccountView.dataPtr coin)) :
    let d := AccountView.dataPtr coin
    ∃ (market core m : UInt64) (calls : List Call) (t : SvmState), account accs 1 s = .ok market s ∧ account accs 9 s = .ok core s ∧
      recordOf market core Market.size Market.magicValue s = .ok m s ∧ Runs d tended calls s t ∧ (∀ c ∈ calls, Makes accs d c) ∧
      paidIn calls ≤ num s d Coin.fund ∧ trimFund d m t = .ok () s' ∧
      ((∀ c ∈ calls, Untouched d c) → num t d Coin.fund + paidIn calls = num s d Coin.fund + paidBack calls ∧
        num t d Coin.relief = num s d Coin.relief) := by
  intro d
  unfold tend at h
  obtain ⟨c, s1, h1, k1⟩ := bind_ok h
  rw [hcoin] at h1
  cases h1
  obtain ⟨d', s2, h2, k2⟩ := bind_ok k1
  obtain ⟨rfl, e2⟩ := coinData_ok h2
  subst e2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases stored_same h4
  obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
  cases h5
  obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
  cases stored_same h6
  obtain ⟨_, s7, h7, k7⟩ := bind_ok k6
  cases h7
  obtain ⟨_, s8, h8, k8⟩ := bind_ok k7
  cases stored_same h8
  obtain ⟨_, s9, h9, k9⟩ := bind_ok k8
  cases h9
  obtain ⟨_, s10, h10, k10⟩ := bind_ok k9
  cases words_same h10
  obtain ⟨b, s11, h11, k11⟩ := bind_ok k10
  cases (load8_ok h11).2
  obtain ⟨_, s12, h12, k12⟩ := bind_ok k11
  cases (require_ok h12).2
  obtain ⟨market, s13, h13, k13⟩ := bind_ok k12
  have e13 : s13 = s2 := by cases h13; rfl
  subst e13
  obtain ⟨core, s14, h14, k14⟩ := bind_ok k13
  have e14 : s14 = s13 := by cases h14; rfl
  subst e14
  obtain ⟨m, s15, h15, k15⟩ := bind_ok k14
  cases record_same h15
  obtain ⟨maker, s16, h16, k16⟩ := bind_ok k15
  cases h16
  obtain ⟨_, s17, h17, k17⟩ := bind_ok k16
  cases h17
  obtain ⟨p, s18, h18, k18⟩ := bind_ok k17
  cases record_same h18
  obtain ⟨_, t1, h19, k19⟩ := bind_ok k18
  have a1 : Part accs d [] s14 t1 := .own (sync_keeps h19 hd.2).1 (sync_keeps h19 hd.2).2
  obtain ⟨went, t2, h20, k20⟩ := bind_ok k19
  obtain ⟨c2, a2, (hmost : paidIn c2 ≤ num t1 d Coin.fund)⟩ := keepUp_part h20 hd
  have step10 : Ends accs d m s' (trimFund d m) := fun t ht => ⟨[], t, .same, rfl, ht⟩
  have step9 := Ends.maybe (c := (m != 0) = true) (f := emptyPots accs d m b.toUInt64) (g := fun _ => trimFund d m)
    (emptyPots_part · hd.2) step10
  have step8 := Ends.maybe (c := (went == 0) = true) (f := bringBack accs d m p b.toUInt64) (g := fun _ => _) bringBack_part step9
  have rest : ∃ (calls : List Call) (u : SvmState), Part accs d calls t2 u ∧ paidIn calls = 0 ∧ trimFund d m u = .ok () s' := by
    dsimp only at k20
    by_cases hp : (p != 0) = true
    · rw [ite_eq_left hp] at k20
      obtain ⟨_, t3, h21, k21⟩ := bind_ok k20
      cases (hasPlace_ok h21).2
      exact Ends.maybe (f := settle accs m p) (g := fun _ => _) settle_part step8 _ k21
    · rw [ite_eq_right hp] at k20
      exact step9 _ k20
  obtain ⟨c3, t, a3, h0, hlast⟩ := rest
  have all := (a1.trans a2).trans a3
  refine ⟨market, core, m, _, t, h13, h14, h15, all.1, all.2.1, ?_, hlast, all.2.2⟩
  have hsum : paidIn ([] ++ c2 ++ c3) = paidIn c2 + paidIn c3 := by
    unfold paidIn
    rw [List.nil_append, List.map_append, List.sum_append]
  have hsame : num t1 d Coin.fund = num s14 d Coin.fund := (sync_keeps h19 hd.2).2.1
  omega

/- So one call of `tend` moves the two numbers like this, and after it the fund has no more than `insured`, and `relief` no more than a
thousandth of `x`. -/
theorem tend_moves {accs ix prog coin : UInt64} (h : tend accs ix prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : IsData (AccountView.dataPtr coin)) :
    let d := AccountView.dataPtr coin
    num s' d Coin.fund ≤ insured (num s' d Coin.x) (num s' d Coin.im) ∧ num s' d Coin.relief ≤ num s' d Coin.x / 1000 ∧
    ∃ calls : List Call, Runs d tended calls s s' ∧ (∀ c ∈ calls, Makes accs d c) ∧ paidIn calls ≤ num s d Coin.fund ∧
      ((∀ c ∈ calls, Untouched d c) → Moves d 0 (paidIn calls) (paidBack calls) 0 s s') := by
  intro d
  obtain ⟨_, _, m, calls, t, _, _, _, hruns, hcalls, hmost, hlast, hsum⟩ := tend_fund h hcoin hd
  obtain ⟨h3, h4, o⟩ := trimFund_ok hlast hd.2
  rw [o.get hd.2 (o := Coin.x), o.get hd.2 (o := Coin.im)]
  refine ⟨Nat.le_trans (Nat.le_of_eq h3) (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)),
    Nat.le_trans (Nat.le_of_eq h4) (Nat.min_le_right _ _), calls, Runs.after hruns o.inCoin, hcalls, hmost, fun hk => ?_⟩
  obtain ⟨h1, h2⟩ := hsum hk
  refine ⟨?_, ?_⟩
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq h3) (Nat.min_le_left _ _)) _) (Nat.le_of_eq h1)
  · exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq h4) (Nat.min_le_left _ _)) (Nat.le_of_eq h2)

end Pad.Proofs
