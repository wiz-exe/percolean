import Proofs.Fund

/-!
# What waits for Raydium stays in the vault (SPEC 6.6 to 6.9 and 6.11)

When the sale ends, most of its money waits in the coin's vault for the pool on Raydium. The coin account says how much (`aside`). Until the
move the vault goes on paying: sellers, the creator and the protocol, and Core through `tend`. This file says of each of these payments that
the vault has both, what it pays and what waits. If it does not, because too much of its money is in Core, nobody is paid. So once the
money that waits is there, it stays.

1. Sales and purchases: a seller gets money from the rest of the vault only. A buyer pays in.
2. The creator and the protocol: three quarters of what all holders of the coin could ask for stay too.
3. Core: what `tend` pays into the vault's portfolio and into the market's buffer leaves all that and the fees that are owed. A fill moves
   no money of this vault.

And none of them writes the number. Only the last buy of the sale does, and the two instructions that end the waiting. That other programs
leave it alone too is a rule of the runtime, and `Unwritten` names it where it is needed.
-/
set_option autoImplicit false

namespace Pad.Proofs
open LeanSVM Kit

variable {s s' : SvmState}

/- The programs that are called do not change what waits for Raydium in the coin at `d`. -/
def Unwritten (d : UInt64) (calls : List Call) : Prop := ∀ c ∈ calls, num c.after d Coin.aside = num c.before d Coin.aside

/-! ## 1. Sales and purchases -/

/- A seller gets `paid` in the last of the two calls. When the program looks at the vault (`t`), the curve's numbers are not yet written and
no money has moved. The vault has `sol` then, which is enough for him and for what waits. -/
theorem sell_aside {accs ix prog coin : UInt64} (h : sell accs ix prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    ∃ (paid vault sol : UInt64) (t u v z : SvmState), account accs 3 t = .ok vault t ∧ tokensIn vault t = .ok sol t ∧
      num s d Coin.aside + paid.toNat ≤ sol.toNat ∧ paySol accs 6 (list3 (w 3) (w 0) (Pad.s 1)) paid d v = .ok () z ∧
      Runs d traded [⟨u, v, 0, 0⟩, ⟨v, z, 0, 0⟩] s s' ∧
      (Unwritten d [⟨u, v, 0, 0⟩, ⟨v, z, 0, 0⟩] → num s' d Coin.aside = num s d Coin.aside) := by
  intro d
  obtain ⟨_, _, _, paid, vault, sol, t, u, v, z, _, _, _, _, h1, h2, h3, _, h4, hruns, _⟩ := sell_moves h hcoin (by omega)
  exact ⟨paid, vault, sol, t, u, v, z, h1, h2, h3, h4, hruns, runs_keep hruns hd⟩

/- A buy takes nothing out of the vault, and only the one that ends the sale writes what waits. -/
theorem buy_aside {accs ix prog coin : UInt64} (h : buy accs ix prog s = .ok () s') (hcoin : account accs 1 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    ∃ (b : Bought) (calls : List Call),
      spotBuy (s.readU64 (d + Coin.x)) (s.readU64 (d + Coin.y)) (s.readU64 (d + Coin.yEnd)) (s.readU64 (d + Coin.status))
        (s.readU64 (ix + 1)) s = .ok b s ∧ Runs d (if b.last = 1 then soldOut else bought) calls s s' ∧
      (b.last ≠ 1 → Unwritten d calls → num s' d Coin.aside = num s d Coin.aside) := by
  intro d
  obtain ⟨b, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, hruns, _⟩ := buy_moves h hcoin ⟨hd.1, by omega⟩
  refine ⟨b, _, h1, hruns, fun hlast => ?_⟩
  rw [ite_eq_right hlast] at hruns
  exact runs_keep hruns hd

/-! ## 2. The creator and the protocol -/

/- The coin pays `a` of what it owes at `place`: all of it, or as much as the vault can spare. `sol` is what the vault has before. What
waits for Raydium stays there, and three quarters of the claim. The number at `place` falls by exactly `a`, and no other number
changes. -/
theorem payOwed_ok {accs d place event : UInt64} (h : payOwed accs d place event s = .ok () s') (hd : d.toNat < 2 ^ 63)
    (hplace : place.toNat < 2 ^ 32) :
    ∃ (vault sol claim a : UInt64) (u v : SvmState), account accs 2 s = .ok vault s ∧ tokensIn vault s = .ok sol s ∧
      claimNow d s = .ok claim s ∧ a.toNat = min (num s d place) (sol.toNat - (claim.toNat * 3 / 4 + num s d Coin.aside)) ∧
      0 < a.toNat ∧ num s d Coin.aside + claim.toNat * 3 / 4 + a.toNat ≤ sol.toNat ∧ num u d place + a.toNat = num s d place ∧
      paySol accs 3 (list3 (w 2) (w 0) (Pad.s 1)) a d u = .ok () v ∧ Runs d [place] [⟨u, v, 0, 0⟩] s s' := by
  unfold payOwed at h
  obtain ⟨vault, s1, h1, k1⟩ := bind_ok h
  cases account_same h1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  cases requireKey_readOnly _ _ _ _ _ _ h2
  obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
  cases h3
  obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
  cases words_same h4
  obtain ⟨owes, s5, h5, k5⟩ := bind_ok k4
  obtain ⟨howes, e5⟩ := load_num h5
  cases e5
  obtain ⟨claim, s6, h6, k6⟩ := bind_ok k5
  cases (claimNow_ok h6).2
  obtain ⟨kept, s7, h7, k7⟩ := bind_ok k6
  cases (keptOf_ok h7).2
  obtain ⟨aside, s8, h8, k8⟩ := bind_ok k7
  obtain ⟨haside, e8⟩ := load_num h8
  cases e8
  obtain ⟨stays, s9, h9, k9⟩ := bind_ok k8
  cases (checkedAdd64_ok h9).2.2
  obtain ⟨sol, s10, h10, k10⟩ := bind_ok k9
  cases tokens_same h10
  have ha := lesser_toNat owes (minus sol stays)
  generalize lesser owes (minus sol stays) = a at ha k10
  dsimp only at k10
  obtain ⟨_, s11, h11, k11⟩ := bind_ok k10
  obtain ⟨hpos, e11⟩ := require_ok h11
  cases e11
  have hpos : 0 < a.toNat := lt_toNat.mp (of_decide_eq_true hpos)
  obtain ⟨_, u, h12, k12⟩ := bind_ok k11
  obtain ⟨hleft, o⟩ := store_ok h12 hd hplace
  obtain ⟨_, v, h13, k13⟩ := bind_ok k12
  have hkeeps := payOwed_keeps h7 h9 (a := a) (sol := sol) (by omega)
  rw [minus_toNat, (checkedAdd64_ok h9).1, (keptOf_ok h7).1] at ha
  rw [sub_toNat (by omega)] at hleft
  rw [howes, haside]
  exact ⟨vault, sol, claim, a, u, v, h1, h10, h6, ha, hpos, by omega, by omega, h13, o.inCoin (by simp), log_inCoin k13⟩

/- Both claims as whole instructions. -/
theorem claims_aside {accs prog coin : UInt64} (h : claimCreator accs prog s = .ok () s' ∨ claimProtocol accs prog s = .ok () s')
    (hcoin : account accs 1 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    ∃ (vault sol claim a : UInt64) (u v : SvmState), account accs 2 s = .ok vault s ∧ tokensIn vault s = .ok sol s ∧
      claimNow d s = .ok claim s ∧ num s d Coin.aside + claim.toNat * 3 / 4 + a.toNat ≤ sol.toNat ∧
      paySol accs 3 (list3 (w 2) (w 0) (Pad.s 1)) a d u = .ok () v ∧
      Runs d [Coin.creatorOwed, Coin.protocolOwed] [⟨u, v, 0, 0⟩] s s' ∧
      (Unwritten d [⟨u, v, 0, 0⟩] → num s' d Coin.aside = num s d Coin.aside) := by
  intro d
  have hpays : ∃ place event : UInt64, (place = Coin.creatorOwed ∨ place = Coin.protocolOwed) ∧
      payOwed accs d place event s = .ok () s' := by
    rcases h with h | h
    · unfold claimCreator at h
      obtain ⟨_, s1, h1, k1⟩ := bind_ok h
      cases h1
      obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
      cases hcoin.symm.trans h2
      obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
      obtain ⟨rfl, e3⟩ := coinData_ok h3
      cases e3
      obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
      cases (requireSigner_ok h4).2
      obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
      cases requireKey_readOnly _ _ _ _ _ _ h5
      exact ⟨_, _, .inl rfl, k5⟩
    · unfold claimProtocol at h
      obtain ⟨_, s1, h1, k1⟩ := bind_ok h
      cases h1
      obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
      have e2 : s2 = s := by
        unfold configData at h2
        obtain ⟨_, t1, g1, m1⟩ := bind_ok h2
        cases requireOwner_readOnly _ _ _ _ _ _ g1
        obtain ⟨_, t2, g2, m2⟩ := bind_ok m1
        cases g2
        obtain ⟨_, t3, g3, m3⟩ := bind_ok m2
        cases (require_ok g3).2
        obtain ⟨_, t4, g4, m4⟩ := bind_ok m3
        cases g4
        obtain ⟨_, t5, g5, m5⟩ := bind_ok m4
        cases (require_ok g5).2
        exact (pure_ok m5).2
      subst e2
      obtain ⟨_, s3, h3, k3⟩ := bind_ok k2
      cases hcoin.symm.trans h3
      obtain ⟨_, s4, h4, k4⟩ := bind_ok k3
      obtain ⟨rfl, e4⟩ := coinData_ok h4
      cases e4
      obtain ⟨_, s5, h5, k5⟩ := bind_ok k4
      cases h5
      obtain ⟨_, s6, h6, k6⟩ := bind_ok k5
      cases requireKey_readOnly _ _ _ _ _ _ h6
      exact ⟨_, _, .inr rfl, k6⟩
  obtain ⟨place, event, hplace, hpays⟩ := hpays
  have hin : place ∈ [Coin.creatorOwed, Coin.protocolOwed] := by
    rcases hplace with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨vault, sol, claim, a, u, v, h1, h2, h3, _, _, h4, _, h5, hruns⟩ :=
    payOwed_ok hpays (Nat.lt_trans hd.2 (by decide)) (by rcases hplace with rfl | rfl <;> decide)
  have more {t t' : SvmState} (h : InCoin d [place] t t') : InCoin d [Coin.creatorOwed, Coin.protocolOwed] t t' :=
    fun p hp hapart => h p hp fun q hq => List.mem_singleton.mp hq ▸ hapart place hin
  have hruns : Runs d [Coin.creatorOwed, Coin.protocolOwed] [⟨u, v, 0, 0⟩] s s' := ⟨more hruns.1, more hruns.2⟩
  exact ⟨vault, sol, claim, a, u, v, h1, h2, h3, h4, h5, hruns, runs_keep hruns hd⟩

/-! ## 3. Core -/

/- One call of `tend`. `Makes` names every call to another program. Two of them take money out of the vault, and for both it says `Spares`:
what waits for Raydium stays, with the fees that are owed and three quarters of the claim. -/
theorem tend_aside {accs ix prog coin : UInt64} (h : tend accs ix prog s = .ok () s') (hcoin : account accs 0 s = .ok coin s)
    (hd : ACC_MEM_LO.toNat + 40 ≤ (AccountView.dataPtr coin).toNat ∧ (AccountView.dataPtr coin).toNat < 2 ^ 62) :
    let d := AccountView.dataPtr coin
    ∃ calls : List Call, Runs d tended calls s s' ∧ (∀ c ∈ calls, Makes accs d c) ∧
      (Unwritten d calls → num s' d Coin.aside = num s d Coin.aside) := by
  intro d
  obtain ⟨_, _, calls, hruns, hcalls, _⟩ := tend_moves h hcoin ⟨hd.1, by omega⟩
  exact ⟨calls, hruns, hcalls, runs_keep hruns hd⟩

/- A fill calls no other program and writes other numbers only. -/
theorem quote_aside {accs ix prog coin maker sysvar reduce : UInt64} (h : quote accs ix prog s = .ok () s')
    (hcoin : account accs 0 s = .ok coin s) (hmaker : account accs 1 s = .ok maker s) (hsysvar : account accs 2 s = .ok sysvar s)
    (hreduce : callerOk coin maker sysvar s = .ok reduce s) (hd : (AccountView.dataPtr coin).toNat < 2 ^ 63)
    (him : num s (AccountView.dataPtr coin) Coin.im ≤ 10 ^ 4) (hspread : num s (AccountView.dataPtr coin) Coin.spread ≤ 10 ^ 4) :
    num s' (AccountView.dataPtr coin) Coin.aside = num s (AccountView.dataPtr coin) Coin.aside :=
  (quote_only h hcoin hmaker hsysvar hreduce hd him hspread).get hd

end Pad.Proofs
