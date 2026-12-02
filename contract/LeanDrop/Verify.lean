import LeanDrop.Math
import LeanDrop.Program

/-!
# The program's counts, verified

`LeanDrop.Program` decides whether a drop may open with `openStep` and `openWindow`, works out which
NFT a claim mints and the counts it then writes with `claimStep`, decides whether the time is one
at which a drop can be claimed from with `windowStep`, and decides whether a drop is over, so that its
collection may be handed back, with `handBackStep`. These theorems are about those functions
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
* `openWindow_ok`: a drop that opens with a stop starts before it stops. `openWindow_opens`: so there
  is some time at which it is open, in the model's sense (`Math.Open`).
* `windowStep_ok`: a claim that passes the check of the time was made while the drop was open: at or
  after its start, if it has one, and before its stop, if it has one. `windowStep_not_started`: a
  claim before the start is refused, with `errNotStarted`. `windowStep_stopped`: one at or after the
  stop, with `errStopped`. `windowStep_succeeds`: and one while the drop is open is not refused, so
  the check passes exactly when `Math.Open` holds (`windowStep_succeeds_iff`).
* `handBackStep_ok`: a handing back that passes its check was of a drop that is over: sold out, or
  with a stop and at or past it. That is `Math.Over`. `handBackStep_not_over`: of a drop that is not,
  it is refused, with `errNotOver`. `handBackStep_succeeds`: of one that is, it is not refused, so the
  check passes exactly when `Math.Over` holds (`handBackStep_succeeds_iff`).
* `splitStep_ok`: the treasuries a drop opens with are a split of the model's (`Math.Split`): one to
  four, each with a share of at least one percent, the shares adding up to 100. `splitStep_succeeds`:
  every such split is accepted. `shareOf_toNat`: what the program works out as a treasury's share of
  the price is the share rounded down, exactly, with nothing wrapped (`Math.cut`); `shareOf_le`: it is
  no more than the price. `split_amounts`: and what a claim leaves the first treasury is `Math.rest`,
  so that the four add up to the price (`Math.split_adds_up`).
* `over_mints_no_more`: on a drop that passed that check, a claim at that time or any later one is
  refused: by `claimStep`, for the drop being sold out, or by `windowStep`, for the time. So no claim
  passes both (`over_no_claim_passes`): a drop whose collection can be handed back mints no more.

The step from one function to the whole instruction is by reading: `claim` in `LeanDrop.Program`
reads the four counts from the drop's account, calls `claimStep`, and writes back the two results.
(`LeanDrop.VerifyWrites` takes that step, and `LeanDrop.VerifyWindow` the one from `windowStep` to
the time Solana's clock gives.)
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
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨_, rfl⟩ := require_ok h2
  obtain ⟨hfit, rfl⟩ := require_ok k2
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

/-- A drop that opens mints no more NFTs than Metaplex Core can count in a collection: at most
4,294,967,295, the largest number 32 bits hold. -/
theorem openStep_fits_core (cap price : UInt64) (s s' : SvmState) (h : openStep cap price s = .ok () s') :
    cap.toNat ≤ 4294967295 := by
  unfold openStep at h
  obtain ⟨_, s1, _, k1⟩ := bind_ok h
  obtain ⟨_, s2, h2, _⟩ := bind_ok k1
  obtain ⟨hmax, _⟩ := require_ok h2
  simp only [decide_eq_true_eq] at hmax
  exact UInt64.le_iff_toNat_le.mp hmax

/-- And it refuses one that would mint more. -/
theorem openStep_too_many (cap price : UInt64) (s : SvmState) (h : 4294967295 < cap.toNat) :
    openStep cap price s = .err Err.invalidArgument s := by
  have hpos : decide (cap > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by simp; omega))
  have hmax : decide (cap ≤ maxCap) = false :=
    decide_eq_false (fun hle => by
      have := UInt64.le_iff_toNat_le.mp hle
      have h32 : (maxCap : UInt64).toNat = 4294967295 := rfl
      omega)
  unfold openStep
  simp [Bind.bind, SolanaM.bind, SolanaM.require, hpos, hmax, SolanaM.pure, SolanaM.fail]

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

/-! ## The price, split -/

/-- **A share of the price, as the program works it out, is the share of it rounded down, exactly.**
`shareOf price share` is `price / 100 * share + price % 100 * share / 100` in 64 bits; for a share of
at most 100 percent nothing in it wraps, and it is `price * share / 100` as natural numbers
(`Math.cut`). -/
theorem shareOf_toNat (price share : UInt64) (h : share.toNat ≤ 100) :
    (shareOf price share).toNat = Math.cut price.toNat share.toNat := by
  unfold shareOf Math.cut
  have hp := price.toNat_lt
  have e100 : (100 : UInt64).toNat = 100 := rfl
  have hq : (price / 100).toNat = price.toNat / 100 := by rw [UInt64.toNat_div, e100]
  have hr : (price % 100).toNat = price.toNat % 100 := by rw [UInt64.toNat_mod, e100]
  -- the two products, as natural numbers
  have hQ : (price / 100 * share).toNat = price.toNat / 100 * share.toNat := by
    rw [UInt64.toNat_mul, hq]
    apply Nat.mod_eq_of_lt
    have : price.toNat / 100 * share.toNat ≤ price.toNat / 100 * 100 := Nat.mul_le_mul_left _ h
    omega
  have hR : (price % 100 * share).toNat = price.toNat % 100 * share.toNat := by
    rw [UInt64.toNat_mul, hr]
    apply Nat.mod_eq_of_lt
    have : price.toNat % 100 * share.toNat ≤ 99 * 100 :=
      Nat.mul_le_mul (by omega) h
    omega
  have hR' : (price % 100 * share / 100).toNat = price.toNat % 100 * share.toNat / 100 := by
    rw [UInt64.toNat_div, hR, e100]
  -- `price * share` is `100 * (price / 100) * share + price % 100 * share`
  have hsplit : price.toNat * share.toNat
      = 100 * (price.toNat / 100 * share.toNat) + price.toNat % 100 * share.toNat := by
    conv => lhs; rw [← Nat.div_add_mod price.toNat 100]
    rw [Nat.add_mul, Nat.mul_assoc]
  have hb1 : price.toNat / 100 * share.toNat ≤ price.toNat / 100 * 100 := Nat.mul_le_mul_left _ h
  have hb2 : price.toNat % 100 * share.toNat ≤ 99 * 100 := Nat.mul_le_mul (by omega) h
  have hb3 : price.toNat * share.toNat ≤ price.toNat * 100 := Nat.mul_le_mul_left _ h
  rw [UInt64.toNat_add, hQ, hR']
  rw [hsplit] at hb3 ⊢
  omega

/-- And so a share of at most 100 percent is no more than the price. -/
theorem shareOf_le (price share : UInt64) (h : share.toNat ≤ 100) :
    (shareOf price share).toNat ≤ price.toNat := by
  rw [shareOf_toNat price share h]
  unfold Math.cut
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100]; exact Nat.mul_le_mul_left _ h)

/-- **A split an opening accepts is one of `Math.Split`.** The program's check (`splitStep`) of a count
and four shares, each a byte as an opening reads them: if it passes, they are a split of the model's,
read as unbounded numbers: nothing wrapped in the sum of the shares, each below 256. -/
theorem splitStep_ok (count s1 s2 s3 s4 : UInt64) (s s' : SvmState)
    (h1 : s1.toNat < 256) (h2 : s2.toNat < 256) (h3 : s3.toNat < 256)
    (h4 : s4.toNat < 256) (h : splitStep count s1 s2 s3 s4 s = .ok () s') :
    Math.Split count.toNat s1.toNat s2.toNat s3.toNat s4.toNat ∧ s' = s := by
  unfold splitStep at h
  obtain ⟨_, s1', k1, hA⟩ := bind_ok h
  clear h
  obtain ⟨hcount, rfl⟩ := require_ok k1
  obtain ⟨_, s2', k2, hB⟩ := bind_ok hA
  clear hA
  obtain ⟨hshares, rfl⟩ := require_ok k2
  obtain ⟨hsum, rfl⟩ := require_ok hB
  refine ⟨?_, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcount hshares hsum
  have l : ∀ a b : UInt64, a ≤ b ↔ a.toNat ≤ b.toNat := fun a b => UInt64.le_iff_toNat_le
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have hsumN : s1.toNat + s2.toNat + s3.toNat + s4.toNat = 100 := by
    have := congrArg UInt64.toNat hsum
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add] at this
    have e100 : (100 : UInt64).toNat = 100 := rfl
    rw [e100] at this
    omega
  simp only [decide_eq_decide] at hshares
  obtain ⟨⟨⟨ha, hb⟩, hc'⟩, hd⟩ := hshares
  rw [ge_iff_le, ge_iff_le, l, l, e1, e2] at hb
  rw [ge_iff_le, ge_iff_le, l, l, e1, e3] at hc'
  rw [ge_iff_le, ge_iff_le, l, l, e1, e4] at hd
  rw [ge_iff_le, l, e1] at ha
  obtain ⟨hlo, hhi⟩ := hcount
  rw [ge_iff_le, l, e1] at hlo
  rw [l] at hhi
  exact ⟨hlo, hhi, ha, hb, hc', hd, hsumN⟩

/-- And it accepts every split of the model's. -/
theorem splitStep_succeeds (count s1 s2 s3 s4 : UInt64) (s : SvmState)
    (h : Math.Split count.toNat s1.toNat s2.toNat s3.toNat s4.toNat) :
    splitStep count s1 s2 s3 s4 s = .ok () s := by
  obtain ⟨hlo, hhi, ha, hb, hc, hd, hsum⟩ := h
  have l : ∀ a b : UInt64, a ≤ b ↔ a.toNat ≤ b.toNat := fun a b => UInt64.le_iff_toNat_le
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have c1 : (count >= 1 && count <= maxTreasuries) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, l, e1]
    exact ⟨hlo, hhi⟩
  have c2 : (s1 >= 1 && (s2 >= 1) == (count >= 2) && (s3 >= 1) == (count >= 3) &&
      (s4 >= 1) == (count >= 4)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, l, e1, e2, e3, e4, beq_iff_eq,
      decide_eq_decide]
    exact ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  have c3 : (s1 + s2 + s3 + s4 == 100) = true := by
    simp only [beq_iff_eq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]
    have e100 : (100 : UInt64).toNat = 100 := rfl
    rw [e100]
    omega
  unfold splitStep
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, c1, c2, c3, ite_true, SolanaM.pure]

/-- **What a claim pays each treasury, as the program works it out, is the model's.** Of the price and
three shares of a split (`Math.Split`), the program's `shareOf` for each of the second, third and
fourth is `Math.cut`, and what it leaves the first, `price - a2 - a3 - a4` in 64 bits, is `Math.rest`:
nothing wraps. With `Math.split_adds_up` the four add up to the price. -/
theorem split_amounts {count s1 s2 s3 s4 : UInt64} (price : UInt64)
    (h : Math.Split count.toNat s1.toNat s2.toNat s3.toNat s4.toNat) :
    (shareOf price s2).toNat = Math.cut price.toNat s2.toNat ∧
    (shareOf price s3).toNat = Math.cut price.toNat s3.toNat ∧
    (shareOf price s4).toNat = Math.cut price.toNat s4.toNat ∧
    (price - shareOf price s2 - shareOf price s3 - shareOf price s4).toNat
      = Math.rest price.toNat s2.toNat s3.toNat s4.toNat := by
  have hle := Math.cuts_le h price.toNat
  obtain ⟨-, -, -, -, -, -, hsum⟩ := h
  have e2 := shareOf_toNat price s2 (by omega)
  have e3 := shareOf_toNat price s3 (by omega)
  have e4 := shareOf_toNat price s4 (by omega)
  refine ⟨e2, e3, e4, ?_⟩
  unfold Math.rest
  rw [UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, e2, e3, e4]
  · rw [UInt64.le_iff_toNat_le, e2]; omega
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, e2, e3]
    · omega
    · rw [UInt64.le_iff_toNat_le, e2]; omega
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, UInt64.toNat_sub_of_le, e2, e3, e4]
    · omega
    · rw [UInt64.le_iff_toNat_le, e2]; omega
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, e2, e3]
      · omega
      · rw [UInt64.le_iff_toNat_le, e2]; omega

/-! ## A time to start and a time to stop -/

theorem toNat_eq_zero_iff (x : UInt64) : x.toNat = 0 ↔ x = 0 :=
  ⟨fun h => UInt64.toNat_inj.mp h, fun h => by rw [h]; rfl⟩

/-- The times a drop opens with: if it stops at all, it starts before it stops. -/
theorem openWindow_ok (start stop : UInt64) (s s' : SvmState)
    (h : openWindow start stop s = .ok () s') :
    (stop = 0 ∨ start.toNat < stop.toNat) ∧ s' = s := by
  unfold openWindow at h
  obtain ⟨hc, rfl⟩ := require_ok h
  refine ⟨?_, rfl⟩
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with hz | hlt
  · exact Or.inl hz
  · exact Or.inr (UInt64.lt_iff_toNat_lt.mp hlt)

/-- So a drop that opens is open at some time, in the model's sense: it is not dead on arrival. -/
theorem openWindow_opens (start stop : UInt64) (s s' : SvmState)
    (h : openWindow start stop s = .ok () s') : ∃ now, Math.Open start.toNat stop.toNat now := by
  obtain ⟨hw, -⟩ := openWindow_ok start stop s s' h
  exact Math.open_at_some_time (hw.imp (fun hz => (toNat_eq_zero_iff stop).mpr hz) id)

/-- Times like that are not refused. -/
theorem openWindow_succeeds (start stop : UInt64) (s : SvmState)
    (h : stop = 0 ∨ start.toNat < stop.toNat) : openWindow start stop s = .ok () s := by
  have hc : (stop == 0 || decide (start < stop)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact h.imp id UInt64.lt_iff_toNat_lt.mpr
  unfold openWindow
  simp only [SolanaM.require, hc, ite_true, SolanaM.pure]

/-- A drop that would stop at or before its start is refused, and nothing changes. -/
theorem openWindow_refused (start stop : UInt64) (s : SvmState) (h0 : stop ≠ 0)
    (h : stop.toNat ≤ start.toNat) : openWindow start stop s = .err Err.invalidArgument s := by
  have hc : (stop == 0 || decide (start < stop)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨h0, fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega⟩
  unfold openWindow
  simp [SolanaM.require, hc, SolanaM.fail]

/-- The check of the time, when it passes, is the model's `Open`: the drop has started, if it has a
start, and has not stopped, if it has a stop. Nothing changes. -/
theorem windowStep_ok (start stop now : UInt64) (s s' : SvmState)
    (h : windowStep start stop now s = .ok () s') :
    Math.Open start.toNat stop.toNat now.toNat ∧
    (start = 0 ∨ start.toNat ≤ now.toNat) ∧ (stop = 0 ∨ now.toNat < stop.toNat) ∧ s' = s := by
  unfold windowStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hstart, rfl⟩ := require_ok h1
  obtain ⟨hstop, rfl⟩ := require_ok k1
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hstart hstop
  have h1 : start = 0 ∨ start.toNat ≤ now.toNat := hstart.imp id UInt64.le_iff_toNat_le.mp
  have h2 : stop = 0 ∨ now.toNat < stop.toNat := hstop.imp id UInt64.lt_iff_toNat_lt.mp
  exact ⟨⟨h1.imp (toNat_eq_zero_iff start).mpr id, h2.imp (toNat_eq_zero_iff stop).mpr id⟩, h1, h2, rfl⟩

/-- A claim before the drop's start is refused, with `errNotStarted`, and nothing changes. (A time
before the start says that there is a start: no time is before 0.) -/
theorem windowStep_not_started (start stop now : UInt64) (s : SvmState)
    (h : now.toNat < start.toNat) : windowStep start stop now s = .err errNotStarted s := by
  have h0 : start ≠ 0 := fun hz => by rw [hz] at h; exact Nat.not_lt_zero _ h
  have hc : (start == 0 || decide (now ≥ start)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, ge_iff_le]
    exact ⟨h0, fun hle => by have := UInt64.le_iff_toNat_le.mp hle; omega⟩
  unfold windowStep
  simp [Bind.bind, SolanaM.bind, SolanaM.require, hc, SolanaM.fail]

/-- A claim at or after the drop's stop, on a drop that has started, is refused, with `errStopped`,
and nothing changes. -/
theorem windowStep_stopped (start stop now : UInt64) (s : SvmState)
    (hstart : start = 0 ∨ start.toNat ≤ now.toNat) (h0 : stop ≠ 0) (h : stop.toNat ≤ now.toNat) :
    windowStep start stop now s = .err errStopped s := by
  have hc1 : (start == 0 || decide (now ≥ start)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le]
    exact hstart.imp id UInt64.le_iff_toNat_le.mpr
  have hc2 : (stop == 0 || decide (now < stop)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨h0, fun hlt => by have := UInt64.lt_iff_toNat_lt.mp hlt; omega⟩
  unfold windowStep
  simp [Bind.bind, SolanaM.bind, SolanaM.require, hc1, hc2, SolanaM.fail, SolanaM.pure]

/-- A claim while the drop is open is not refused by this check: the converse of `windowStep_ok`. -/
theorem windowStep_succeeds (start stop now : UInt64) (s : SvmState)
    (hstart : start = 0 ∨ start.toNat ≤ now.toNat) (hstop : stop = 0 ∨ now.toNat < stop.toNat) :
    windowStep start stop now s = .ok () s := by
  have hc1 : (start == 0 || decide (now ≥ start)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le]
    exact hstart.imp id UInt64.le_iff_toNat_le.mpr
  have hc2 : (stop == 0 || decide (now < stop)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact hstop.imp id UInt64.lt_iff_toNat_lt.mpr
  unfold windowStep
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, hc1, hc2, ite_true, SolanaM.pure]

/-- And so the check passes exactly when the drop is open, in the model's sense. -/
theorem windowStep_succeeds_iff (start stop now : UInt64) (s : SvmState) :
    windowStep start stop now s = .ok () s ↔ Math.Open start.toNat stop.toNat now.toNat := by
  constructor
  · intro h; exact (windowStep_ok start stop now s s h).1
  · rintro ⟨h1, h2⟩
    exact windowStep_succeeds start stop now s (h1.imp (toNat_eq_zero_iff start).mp id)
      (h2.imp (toNat_eq_zero_iff stop).mp id)

/-! ## Phases -/

/-- **The phases a drop opens with** (`phaseStep`): one to three, each starting after the one before,
and the drop's stop, if it has one, after the last one's start (`Math.lastStart`). -/
theorem phaseStep_ok (count start s2 s3 stop : UInt64) (s s' : SvmState)
    (h : phaseStep count start s2 s3 stop s = .ok () s') :
    1 ≤ count.toNat ∧ count.toNat ≤ 3 ∧ (2 ≤ count.toNat → start.toNat < s2.toNat) ∧
      (3 ≤ count.toNat → s2.toNat < s3.toNat) ∧
      (stop.toNat = 0 ∨
        Math.lastStart count.toNat start.toNat s2.toNat s3.toNat < stop.toNat) ∧ s' = s := by
  unfold phaseStep at h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := require_ok h1
  obtain ⟨_, s2', h2, k2⟩ := bind_ok k1
  obtain ⟨h2c, rfl⟩ := require_ok h2
  obtain ⟨_, s3', h3, k3⟩ := bind_ok k2
  obtain ⟨h3c, rfl⟩ := require_ok h3
  obtain ⟨h4c, rfl⟩ := require_ok k3
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le,
    gt_iff_lt, maxPhases] at hc h2c h3c h4c
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have hc1 := UInt64.le_iff_toNat_le.mp hc.1
  have hc3 := UInt64.le_iff_toNat_le.mp hc.2
  rw [e1] at hc1
  rw [e3] at hc3
  refine ⟨hc1, hc3, fun h2 => ?_, fun h3 => ?_, ?_, rfl⟩
  · rcases h2c with h | h
    · have := UInt64.lt_iff_toNat_lt.mp h; rw [e2] at this; omega
    · exact UInt64.lt_iff_toNat_lt.mp h
  · rcases h3c with h | h
    · have := UInt64.lt_iff_toNat_lt.mp h; rw [e3] at this; omega
    · exact UInt64.lt_iff_toNat_lt.mp h
  · rcases h4c with h | h
    · left; rw [h]; rfl
    · right
      have hl := UInt64.lt_iff_toNat_lt.mp h
      unfold Math.lastStart
      by_cases a3 : (3 : UInt64) ≤ count
      · have : 3 ≤ count.toNat := by have := UInt64.le_iff_toNat_le.mp a3; rw [e3] at this; exact this
        simp only [a3, ite_true] at hl
        simp only [this, ite_true]; exact hl
      · have : ¬ 3 ≤ count.toNat := fun h' => a3 (UInt64.le_iff_toNat_le.mpr (by rw [e3]; exact h'))
        simp only [a3, ite_false] at hl
        simp only [this, ite_false]
        by_cases a2 : (2 : UInt64) ≤ count
        · have : 2 ≤ count.toNat := by
            have := UInt64.le_iff_toNat_le.mp a2; rw [e2] at this; exact this
          simp only [a2, ite_true] at hl
          simp only [this, ite_true]; exact hl
        · have : ¬ 2 ≤ count.toNat := fun h' =>
            a2 (UInt64.le_iff_toNat_le.mpr (by rw [e2]; exact h'))
          simp only [a2, ite_false] at hl
          simp only [this, ite_false]; exact hl

/-- **The phase a claim is in is the model's** (`Math.phaseOf`): the last that has started. -/
theorem phaseAt_eq (count start s2 s3 now : UInt64) :
    (phaseAt count start s2 s3 now).toNat
      = Math.phaseOf count.toNat start.toNat s2.toNat s3.toNat now.toNat := by
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have i3 : (3 ≤ count ↔ 3 ≤ count.toNat) := by rw [UInt64.le_iff_toNat_le, e3]
  have i2 : (2 ≤ count ↔ 2 ≤ count.toNat) := by rw [UInt64.le_iff_toNat_le, e2]
  have t3 : (s3 ≤ now ↔ s3.toNat ≤ now.toNat) := UInt64.le_iff_toNat_le
  have t2 : (s2 ≤ now ↔ s2.toNat ≤ now.toNat) := UInt64.le_iff_toNat_le
  unfold phaseAt Math.phaseOf
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  by_cases a : 3 ≤ count ∧ s3 ≤ now
  · have b : 3 ≤ count.toNat ∧ s3.toNat ≤ now.toNat := ⟨i3.mp a.1, t3.mp a.2⟩
    simp only [a, b, and_self, ite_true]; rfl
  · have b : ¬ (3 ≤ count.toNat ∧ s3.toNat ≤ now.toNat) := fun h => a ⟨i3.mpr h.1, t3.mpr h.2⟩
    rw [if_neg a, if_neg b]
    by_cases c : 2 ≤ count ∧ s2 ≤ now
    · have d : 2 ≤ count.toNat ∧ s2.toNat ≤ now.toNat := ⟨i2.mp c.1, t2.mp c.2⟩
      rw [if_pos c, if_pos d]; rfl
    · have d : ¬ (2 ≤ count.toNat ∧ s2.toNat ≤ now.toNat) := fun h => c ⟨i2.mpr h.1, t2.mpr h.2⟩
      rw [if_neg c, if_neg d]; rfl

/-! ## A drop that is over -/

/-- The check a handing back makes, when it passes, is the model's `Over`: the drop is sold out, or it
has a stop and the time is at or past it. Nothing changes. -/
theorem handBackStep_ok (minted cap stop now : UInt64) (s s' : SvmState)
    (h : handBackStep minted cap stop now s = .ok () s') :
    Math.Over minted.toNat cap.toNat stop.toNat now.toNat ∧
    (minted = cap ∨ (stop ≠ 0 ∧ stop.toNat ≤ now.toNat)) ∧ s' = s := by
  unfold handBackStep at h
  obtain ⟨hc, rfl⟩ := require_ok h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    ge_iff_le] at hc
  have h1 : minted = cap ∨ (stop ≠ 0 ∧ stop.toNat ≤ now.toNat) :=
    hc.imp id fun h => ⟨h.1, UInt64.le_iff_toNat_le.mp h.2⟩
  exact ⟨h1.imp (congrArg UInt64.toNat) fun h => ⟨fun hz => h.1 ((toNat_eq_zero_iff stop).mp hz), h.2⟩,
    h1, rfl⟩

/-- A handing back of a drop that is over is not refused by this check: the converse of
`handBackStep_ok`. -/
theorem handBackStep_succeeds (minted cap stop now : UInt64) (s : SvmState)
    (h : minted = cap ∨ (stop ≠ 0 ∧ stop.toNat ≤ now.toNat)) :
    handBackStep minted cap stop now s = .ok () s := by
  have hc : (minted == cap || (stop != 0 && decide (now ≥ stop))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
      ge_iff_le]
    exact h.imp id fun h => ⟨h.1, UInt64.le_iff_toNat_le.mpr h.2⟩
  unfold handBackStep
  simp only [SolanaM.require, hc, ite_true, SolanaM.pure]

/-- A handing back of a drop that is not over (not sold out, and with no stop or before it) is
refused, with `errNotOver`, and nothing changes. -/
theorem handBackStep_not_over (minted cap stop now : UInt64) (s : SvmState)
    (hm : minted ≠ cap) (hs : stop = 0 ∨ now.toNat < stop.toNat) :
    handBackStep minted cap stop now s = .err errNotOver s := by
  have hc : (minted == cap || (stop != 0 && decide (now ≥ stop))) = false := by
    rw [Bool.or_eq_false_iff]
    refine ⟨beq_eq_false_iff_ne.mpr hm, ?_⟩
    rcases hs with hz | hlt
    · subst hz; rfl
    · rw [Bool.and_eq_false_iff]
      exact Or.inr (decide_eq_false fun hle => by have := UInt64.le_iff_toNat_le.mp hle; omega)
  unfold handBackStep
  simp [SolanaM.require, hc, SolanaM.fail]

/-- And so the check passes exactly when the drop is over, in the model's sense. -/
theorem handBackStep_succeeds_iff (minted cap stop now : UInt64) (s : SvmState) :
    handBackStep minted cap stop now s = .ok () s ↔
      Math.Over minted.toNat cap.toNat stop.toNat now.toNat := by
  constructor
  · intro h; exact (handBackStep_ok minted cap stop now s s h).1
  · intro h
    exact handBackStep_succeeds minted cap stop now s
      (h.imp UInt64.toNat_inj.mp fun h => ⟨fun hz => h.1 ((toNat_eq_zero_iff stop).mpr hz), h.2⟩)

/-- **A drop that is over mints no more.** Take a drop that passed the check of a handing back at time
`now`, with `minted` of `cap` minted and stopping at `stop`. A claim on it at that time or at any
`later` one, with those same counts, is refused, whatever the drop's start, its price and what it has
collected: by `claimStep` with `errSoldOut`, the drop being sold out; or by `windowStep`, the time
being at or past the stop, with `errStopped` or, on a drop that has not started either, with
`errNotStarted`. -/
theorem over_mints_no_more (minted cap stop now : UInt64) (s s' : SvmState)
    (h : handBackStep minted cap stop now s = .ok () s')
    (later : UInt64) (hl : now.toNat ≤ later.toNat) (price collected start : UInt64) (t : SvmState) :
    claimStep minted cap price collected t = .err errSoldOut t ∨
    windowStep start stop later t = .err errNotStarted t ∨
    windowStep start stop later t = .err errStopped t := by
  obtain ⟨-, hover, -⟩ := handBackStep_ok minted cap stop now s s' h
  rcases hover with hm | ⟨h0, hs⟩
  · exact Or.inl (claimStep_sold_out minted cap price collected t (by rw [hm]; exact Nat.le_refl _))
  · by_cases hstart : start = 0 ∨ start.toNat ≤ later.toNat
    · exact Or.inr (Or.inr (windowStep_stopped start stop later t hstart h0 (by omega)))
    · exact Or.inr (Or.inl (windowStep_not_started start stop later t (by omega)))

/-- So on a drop that is over no claim passes both checks, at that time or later, from whatever states
they are run in: the drop mints no more, and whoever takes its collection then takes nothing from the
drop. -/
theorem over_no_claim_passes (minted cap stop now : UInt64) (s s' : SvmState)
    (h : handBackStep minted cap stop now s = .ok () s')
    (later : UInt64) (hl : now.toNat ≤ later.toNat) (price collected start : UInt64)
    (r : UInt64 × UInt64) (t1 t1' t2 t2' : SvmState) :
    ¬ (claimStep minted cap price collected t1 = .ok r t1' ∧
        windowStep start stop later t2 = .ok () t2') := by
  rintro ⟨hclaim, hwin⟩
  obtain ⟨-, hover, -⟩ := handBackStep_ok minted cap stop now s s' h
  rcases hover with hm | ⟨h0, hs⟩
  · rw [claimStep_sold_out minted cap price collected t1 (by rw [hm]; exact Nat.le_refl _)] at hclaim
    cases hclaim
  · obtain ⟨-, -, hstop, -⟩ := windowStep_ok start stop later t2 t2' hwin
    rcases hstop with hz | hlt
    · exact h0 hz
    · omega

end LeanDrop.Verify
