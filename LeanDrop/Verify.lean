import LeanDrop.Math
import LeanDrop.Program

/-!
# The program's counts, verified

`LeanDrop.Program` decides whether a drop may open with `openStep`, and works out which NFT a claim
mints and the counts it then writes with `claimStep`. These theorems are about those functions
themselves, as lean-svm runs them (its `SolanaM` over its machine state `SvmState`), not about a copy
of them: they take the definitions the program is compiled from and step through them.

* `openStep_ok`: a drop that opens mints at least one NFT, and selling all of them is an amount of
  lamports that fits in 64 bits.
* `claimStep_ok`: a claim that succeeds is exactly `Math.claim` on the same numbers read as unbounded
  ones, so nothing wrapped, and everything `LeanDrop.Math` proves of any sequence of claims is true of
  what the program writes.
* `claimStep_succeeds`: on a drop that is sound, opened as above and not sold out, a claim's
  arithmetic always goes through. The count of SOL collected can never be what stops a sale.
* `claimStep_sold_out`: on a drop that has minted its cap, it never does.
* `receiptStep_ok`: on a drop that limits what one wallet may claim, a claim that passes the limit's
  check is exactly `Math.attempt` on the wallet's count: the count was below the limit and the new one
  is one more, with nothing wrapped. `receiptStep_at_limit`: a wallet that has reached the limit is
  refused, with `errWalletLimit`. `receiptStep_succeeds`: one that has not is not.

The step from one function to the whole instruction is by reading: `claim` in `LeanDrop.Program`
reads the four counts from the drop's account, calls `claimStep`, and writes back the two results.
-/

namespace LeanDrop.Verify

open LeanSVM

/-! ## Stepping through `SolanaM` -/

theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩
  | err c s1 => rw [hm] at h; cases h

theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · simp only [hc, ite_true, SolanaM.pure] at h
    cases h; exact ⟨hc, rfl⟩
  · simp only [hc] at h
    cases h

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState} (h : (pure a : SolanaM α) s = .ok b s') :
    a = b ∧ s' = s := by
  simp only [Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

/-- A checked sum that succeeds did not overflow. -/
theorem checkedAdd64_ok {a b r : UInt64} {s s' : SvmState} (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ s' = s := by
  unfold checkedAdd64 at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := require_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  refine ⟨?_, rfl⟩
  have hge : (a + b).toNat ≥ a.toNat := by
    simp only [ge_iff_le, decide_eq_true_eq] at hc
    exact UInt64.le_iff_toNat_le.mp hc
  have hsum : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := UInt64.toNat_add a b
  have := a.toNat_lt
  have := b.toNat_lt
  omega

/-- A checked sum of numbers whose sum fits succeeds. -/
theorem checkedAdd64_succeeds (a b : UInt64) (s : SvmState) (h : a.toNat + b.toNat < 18446744073709551616) :
    ∃ r, checkedAdd64 a b s = .ok r s ∧ r.toNat = a.toNat + b.toNat := by
  have hsum : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
  have hge : decide (a + b ≥ a) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))
  refine ⟨a + b, ?_, hsum⟩
  unfold checkedAdd64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, hge, ite_true, SolanaM.pure, Pure.pure]

/-! ## Opening -/

theorem openStep_ok (cap price : UInt64) (s s' : SvmState) (h : openStep cap price s = .ok () s') :
    0 < cap.toNat ∧ price.toNat * cap.toNat < 18446744073709551616 ∧ s' = s := by
  unfold openStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hcap, rfl⟩ := require_ok h1
  obtain ⟨hfit, rfl⟩ := require_ok k1
  simp only [gt_iff_lt, decide_eq_true_eq] at hcap
  have hcapN : 0 < cap.toNat := UInt64.lt_iff_toNat_lt.mp hcap
  refine ⟨hcapN, ?_, rfl⟩
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
  rcases hfit with hz | hle
  · subst hz; simp
  · have hle' := UInt64.le_iff_toNat_le.mp hle
    rw [UInt64.toNat_div] at hle'
    have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 18446744073709551615 := rfl
    rw [hmax] at hle'
    by_cases hp : price.toNat = 0
    · rw [hp]; simp
    · have hpos : 0 < price.toNat := Nat.pos_of_ne_zero hp
      have := (Nat.le_div_iff_mul_le hpos).mp hle'
      rw [Nat.mul_comm]
      omega

/-! ## Claims -/

/-- A drop as the program holds it, read as unbounded numbers. -/
def asDrop (cap price minted collected : UInt64) : Math.Drop :=
  ⟨cap.toNat, price.toNat, minted.toNat, collected.toNat⟩

theorem claimStep_ok (minted cap price collected : UInt64) (s s' : SvmState) (number newCollected : UInt64)
    (h : claimStep minted cap price collected s = .ok (number, newCollected) s') :
    Math.claim (asDrop cap price minted collected) =
      some (number.toNat, asDrop cap price number newCollected) ∧
    number.toNat = minted.toNat + 1 ∧ number.toNat ≤ cap.toNat ∧
    newCollected.toNat = collected.toNat + price.toNat ∧ s' = s := by
  unfold claimStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlt, rfl⟩ := require_ok h1
  obtain ⟨nc, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hnc, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨hpure, rfl⟩ := pure_ok k2
  simp only [Prod.mk.injEq] at hpure
  obtain ⟨hnum, rfl⟩ := hpure
  simp only [decide_eq_true_eq] at hlt
  have hltN : minted.toNat < cap.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hcapN := cap.toNat_lt
  have hnumN : number.toNat = minted.toNat + 1 := by
    rw [← hnum, UInt64.toNat_add]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, hnumN, by omega, hnc, rfl⟩
  unfold Math.claim asDrop
  simp only [hltN, ite_true, hnumN, hnc]

theorem claimStep_succeeds (minted cap price collected : UInt64) (s : SvmState)
    (hsound : Math.Sound (asDrop cap price minted collected))
    (hfit : price.toNat * cap.toNat < 18446744073709551616)
    (hlt : minted.toNat < cap.toNat) :
    ∃ number newCollected, claimStep minted cap price collected s = .ok (number, newCollected) s := by
  have hroom := Math.collected_fits (asDrop cap price minted collected) hsound hlt
  simp only [asDrop] at hroom
  obtain ⟨nc, hadd, _⟩ := checkedAdd64_succeeds collected price s (by omega)
  have hltU : decide (minted < cap) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hlt)
  refine ⟨minted + 1, nc, ?_⟩
  unfold claimStep
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, hltU, ite_true, SolanaM.pure, hadd, Pure.pure]

theorem claimStep_sold_out (minted cap price collected : UInt64) (s : SvmState)
    (h : cap.toNat ≤ minted.toNat) :
    claimStep minted cap price collected s = .err errSoldOut s := by
  have hltU : decide (minted < cap) = false :=
    decide_eq_false (fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega)
  unfold claimStep
  simp [Bind.bind, SolanaM.bind, SolanaM.require, hltU, SolanaM.fail]

/-! ## One wallet's count -/

/-- The check of the limit per wallet, when it passes, is the model's `attempt`: the wallet's count was
below the limit, and the count after is one more, as unbounded numbers, and within the limit. -/
theorem receiptStep_ok (count limit : UInt64) (s s' : SvmState) (newCount : UInt64)
    (h : receiptStep count limit s = .ok newCount s') :
    Math.attempt limit.toNat count.toNat = some newCount.toNat ∧
    newCount.toNat = count.toNat + 1 ∧ newCount.toNat ≤ limit.toNat ∧ s' = s := by
  unfold receiptStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlt, rfl⟩ := require_ok h1
  obtain ⟨hnew, rfl⟩ := pure_ok k1
  simp only [decide_eq_true_eq] at hlt
  have hltN : count.toNat < limit.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have hlimN := limit.toNat_lt
  have hnewN : newCount.toNat = count.toNat + 1 := by
    rw [← hnew, UInt64.toNat_add]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, hnewN, by omega, rfl⟩
  unfold Math.attempt
  simp only [hltN, ite_true, hnewN]

/-- A wallet that has claimed as many as the drop allows one wallet is refused, and nothing changes. -/
theorem receiptStep_at_limit (count limit : UInt64) (s : SvmState)
    (h : limit.toNat ≤ count.toNat) :
    receiptStep count limit s = .err errWalletLimit s := by
  have hltU : decide (count < limit) = false :=
    decide_eq_false (fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega)
  unfold receiptStep
  simp [Bind.bind, SolanaM.bind, SolanaM.require, hltU, SolanaM.fail]

/-- A wallet that has claimed fewer is not refused by this check. -/
theorem receiptStep_succeeds (count limit : UInt64) (s : SvmState)
    (h : count.toNat < limit.toNat) :
    ∃ newCount, receiptStep count limit s = .ok newCount s := by
  have hltU : decide (count < limit) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h)
  refine ⟨count + 1, ?_⟩
  unfold receiptStep
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, hltU, ite_true, SolanaM.pure, Pure.pure]

end LeanDrop.Verify
