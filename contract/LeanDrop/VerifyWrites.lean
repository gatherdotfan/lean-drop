import LeanDrop.VerifyReceipts
import LeanDrop.VerifyWindow
import LeanDrop.VerifyAllowlist
import LeanDrop.Bytes
import LeanDrop.VerifyPictures

/-!
# What the instructions write, verified

`LeanDrop.Verify` is about the arithmetic of a claim and of an opening, `LeanDrop.VerifyChecks` about
the checks an instruction begins with, `LeanDrop.VerifyWindow` about the time,
`LeanDrop.VerifyAllowlist` about the allowlist, and `LeanDrop.VerifyReceipts` about the limit per
wallet. This file joins them to the instructions themselves, as lean-svm runs them: what `claim` and
`openDrop` leave in the drop's account, and what `claim` leaves in the buyer's receipt.

`claim_ok`: a claim that goes through passed its checks, read the drop's four counts from its account,
ran `claimStep` on them, and left in the account's `minted` and `collected` exactly `claimStep`'s two
results. `claim_is_the_model's` puts that together with `LeanDrop.Verify.claimStep_ok`: the counts
before and after are one step of `LeanDrop.Math.claim`.

`claim_was_in_the_window`: a claim that goes through was made while the drop was open: at the time
lean-svm's clock gives in the state the claim began in, the drop had started, if it has a start, and
had not stopped, if it has a stop. That is `LeanDrop.Math.Open`.

`claim_was_allowed`: a claim that goes through on a drop whose root is not zeros carried a proof by
which the leaf of its buyer, the first account, which signed, climbs to that root
(`LeanDrop.VerifyAllowlist.climb`).

`claim_counts_the_wallet`: on a drop with no limit per wallet a claim that goes through had eight
accounts and one for each of the drop's treasuries past the first. On a drop with one it had nine and
one for each of those; the ninth was the buyer's receipt for that drop, at the
address derived from the two; the count in it was below the limit; and the claim left in it that count
and one more. That is one step of `LeanDrop.Math.attempt`.

`openDrop_ok` and `openDrop_opens`: an opening that goes through passed its checks and left the drop as
`LeanDrop.Math.opened` of the cap and price it was given, which is sound, with the limit per wallet,
the start and the stop it was given; and those two leave some time at which the drop is open.
`openDrop_run` is the opening step by step, from which those are read: besides the above, the check
of the authority's address said yes, and then the check of the collection's; and what the opening
found of the collection in the state its call to Metaplex Core left (`LeanDrop.VerifyCollection` says
what those amount to).

`openDrop_records_treasury_and_creator`: an opening is given the treasury's address and the creator's
in its data, not as accounts, and an opening that goes through leaves the 32 bytes of each in the
drop's account, at `offTreasury` and `offCreator`. They are the bytes at `ixTreasury` and `ixCreator`
of the instruction's data as it is when they are copied, which is after the call to Metaplex Core
(`LeanDrop.VerifyAllowlist.pubkeyCopy_run` is the copy). What this assumes is that the drop's 560
bytes and the first 112 of the instruction's data do not wrap around `2^64` and do not overlap. What
it does not say is that the instruction's data is then what it was when the opening began: that the
calls an opening makes leave it alone is true of Solana, which gives no callee the instruction's data
to write. It is proven of lean-svm's machine, where the data lies after the accounts, in
`LeanDrop.VerifyText.openDrop_keeps_its_data`.

`openDrop_records_root`: the same of the root of the allowlist, which an opening is given after those
two: the drop's 32 bytes at `offRoot` are left holding the 32 bytes at `ixRoot` of the instruction's
data, of which this takes the first 144.

`openDrop_records_the_split`: and the same of the other three treasuries, the shares and the count of
treasuries, 101 bytes an opening is given after the root: the drop's bytes 352 to 453 are left holding
the instruction's data's bytes 144 to 245, of which this takes the first 245.

`openDrop_records_collection`: and the same of the collection, which is an account an opening is
given: the drop's 32 bytes at `offCollection` are left holding the address of the collection account,
as that address is in the state the call to Metaplex Core left. (That it is then the address the
opening checked before its calls, the program's own for the seeds "coll", the drop's address and a
bump, is `LeanDrop.VerifyAddress.openDrop_records_its_own_collection`.)

`openDrop_lengths`: an opening that goes through leaves in the drop's account, as the lengths of its
two prefixes, the two lengths it checked, which are no more than 32 and 128
(`LeanDrop.VerifyNames.Lengths`). That is where the invariant every claim's minting relies on begins;
`LeanDrop.VerifyFrame.claim_keeps_lengths` and `LeanDrop.VerifyHandBack.handBack_keeps_lengths` are
that it is kept.

What these do not say is that the rest of the drop's account (its cap, its price, its prefixes, its
start and its stop) is the same after a claim's calls to the system program and Metaplex Core as
before them. That is `LeanDrop.VerifyFrame`.

The one assumption about the drop is that the first 48 bytes of its account's data do not run off the
end of the 64-bit address space, as no account's can; for an opening, the first 288, which is as far
as the start and the stop. About the time: that there are 40 bytes of stack for the clock. About the
allowlist: that the drop's root, the buyer's address and the instruction's data are not in the 160
bytes of stack that the clock and the check of the proof take between them (`AllowSetting`). About
the receipt: that what a claim reads after it has asked the time and checked its allowlist (the limit,
the receipt, and the addresses hashed to check it) is not in the 272 bytes of stack that the clock,
the proof and that check take between them (`WalletSetting`), and that the receipt's data is above the
drop's two counts and does not run off the end either, as it is in an instruction's input, where the
receipt comes after the drop.
-/

namespace LeanDrop.VerifyWrites

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist
open LeanDrop.VerifyNames (Lengths)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

theorem claimStep_same {minted cap price collected : UInt64} {s s' : SvmState} {r : UInt64 × UInt64}
    (h : claimStep minted cap price collected s = .ok r s') : s = s' := by
  obtain ⟨number, newCollected⟩ := r
  exact (claimStep_ok _ _ _ _ _ _ _ _ h).2.2.2.2.symm

/-- `claimStep` reads nothing: what it gives in one state it gives in any. -/
theorem claimStep_at {m cap price col : UInt64} {r : UInt64 × UInt64} {s s' : SvmState}
    (t : SvmState) (h : claimStep m cap price col s = .ok r s') :
    claimStep m cap price col t = .ok r t := by
  unfold claimStep at h ⊢
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlt, rfl⟩ := require_ok h1
  obtain ⟨v, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hv, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  obtain ⟨v', h', hv'⟩ := checkedAdd64_succeeds col price t (by have := v.toNat_lt; omega)
  have hvv : v' = v := UInt64.toNat_inj.mp (by rw [hv', hv])
  subst hvv
  exact VerifyNames.ok_bind (require_true _ _ hlt) (VerifyNames.ok_bind h' rfl)

/-! ## Reading back what was written -/

/-- Writing one 8-byte field of an account leaves another, which does not overlap it, as it was. -/
theorem read_other_field (s : SvmState) (d i j v : UInt64)
    (hd : d.toNat + 48 < 18446744073709551616)
    (hi : i.toNat + 8 ≤ 48) (hj : j.toNat + 8 ≤ 48)
    (hij : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (s.writeU64 (d + i) v).readU64 (d + j) = s.readU64 (d + j) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 18446744073709551607 := rfl
  have hdi : (d + i).toNat = d.toNat + i.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hdj : (d + j).toNat = d.toNat + j.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  apply Bytes.readU64_writeU64_disjoint
  · rcases hij with h | h
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, hdi, hdj, h8]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, hdi, hdj, h8]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · apply UInt64.le_iff_toNat_le.mpr; rw [hdi, hmax]; omega
  · apply UInt64.le_iff_toNat_le.mpr; rw [hdj, hmax]; omega

/-- A step taken only on a condition, and what follows it: either the step was not taken, and nothing
changed before what follows, or it was. -/
theorem when_ok {β : Type} {c : Bool} {m : SolanaM Unit} {k : SolanaM β} {s s' : SvmState} {b : β}
    (h : (if c = true then (m >>= fun _ => k) else k) s = .ok b s') :
    ∃ s1, ((c = false ∧ s = s1) ∨ (c = true ∧ m s = .ok () s1)) ∧ k s1 = .ok b s' := by
  cases c
  · exact ⟨s, Or.inl ⟨rfl, rfl⟩, by simpa using h⟩
  · obtain ⟨_, s1, h1, h2⟩ := bind_ok (m := m) (f := fun _ => k) (by simpa using h)
    exact ⟨s1, Or.inr ⟨rfl, h1⟩, h2⟩

/-- The same, of a step of five actions. -/
theorem when5_ok {β : Type} {c : Bool} {m1 m2 m3 m4 m5 : SolanaM Unit} {k : SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (if c = true then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
      m5 >>= fun _ => k) else k) s = .ok b s') :
    ∃ s1, (if c = true then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ => m5)
      else pure ()) s = .ok () s1 ∧ k s1 = .ok b s' := by
  cases c
  · exact ⟨s, rfl, by simpa using h⟩
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨_, a1, w1, h⟩ := bind_ok h
    obtain ⟨_, a2, w2, h⟩ := bind_ok h
    obtain ⟨_, a3, w3, h⟩ := bind_ok h
    obtain ⟨_, a4, w4, h⟩ := bind_ok h
    obtain ⟨_, a5, w5, h⟩ := bind_ok h
    refine ⟨a5, ?_, h⟩
    exact VerifyNames.ok_bind w1 (VerifyNames.ok_bind w2 (VerifyNames.ok_bind w3
      (VerifyNames.ok_bind w4 w5)))

/-- The same with six steps. -/
theorem when6_ok {β : Type} {c : Bool} {m1 m2 m3 m4 m5 m6 : SolanaM Unit} {k : SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (if c = true then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
      m5 >>= fun _ => m6 >>= fun _ => k) else k) s = .ok b s') :
    ∃ s1, (if c = true then (m1 >>= fun _ => m2 >>= fun _ => m3 >>= fun _ => m4 >>= fun _ =>
      m5 >>= fun _ => m6) else pure ()) s = .ok () s1 ∧ k s1 = .ok b s' := by
  cases c
  · exact ⟨s, rfl, by simpa using h⟩
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨_, a1, w1, h⟩ := bind_ok h
    obtain ⟨_, a2, w2, h⟩ := bind_ok h
    obtain ⟨_, a3, w3, h⟩ := bind_ok h
    obtain ⟨_, a4, w4, h⟩ := bind_ok h
    obtain ⟨_, a5, w5, h⟩ := bind_ok h
    obtain ⟨_, a6, w6, h⟩ := bind_ok h
    refine ⟨a6, ?_, h⟩
    exact VerifyNames.ok_bind w1 (VerifyNames.ok_bind w2 (VerifyNames.ok_bind w3
      (VerifyNames.ok_bind w4 (VerifyNames.ok_bind w5 w6))))

/-! ## A claim of several NFTs

A claim mints one NFT for each new asset it names, up to five (`maxPerClaim`). Its first new asset is
its sixth account (`ClaimAccounts.asset`), and the others come after all its other accounts: after the
receipt, if the drop has a limit per wallet, and after the drop's other treasuries. The program finds
them all before it mints anything (`skipEntries` to the last treasury's entry, then `extraAssets`), and
after the first NFT mints each of the others with `mintOneMore`. Here is what those functions do. -/

/-- The entry `k` entries on from `acc`, each the one that follows the one before. -/
def Skips (s : SvmState) : AccountView → Nat → AccountView → Prop
  | a, 0, r => r = a
  | a, k + 1, r => ∃ e : AccountView, Follows s a e ∧ Skips s e k r

/-- **`skipEntries` only reads**, and goes `k` entries on. -/
theorem skipEntries_ok : ∀ (k : Nat) (acc r : AccountView) (j : UInt64) (s s' : SvmState),
    j.toNat = k → skipEntries acc j s = .ok r s' → s' = s ∧ Skips s acc k r := by
  intro k
  induction k with
  | zero =>
    intro acc r j s s' hj h
    have hj0 : j = 0 := UInt64.toNat_inj.mp (by rw [hj]; rfl)
    subst hj0
    unfold skipEntries at h
    simp only [dite_true] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro acc r j s s' hj h
    have hj0 : ¬ j = 0 := fun h0 => by rw [h0] at hj; cases hj
    unfold skipEntries at h
    rw [dif_neg hj0] at h
    obtain ⟨e, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hf⟩ := nextCursor_ok h1
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hj' : (j - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1n]; omega)), h1n]
      omega
    obtain ⟨rfl, hs⟩ := ih e r (j - 1) s s' hj' h
    exact ⟨rfl, e, hf, hs⟩

/-- The entry after `prev`, which `nextAsset` passes: a full entry, which signed. -/
theorem nextAsset_ok {prev a : AccountView} {s s' : SvmState} (h : nextAsset prev s = .ok a s') :
    s = s' ∧ Follows s prev a ∧ Full s a ∧ Signed s a := by
  unfold nextAsset at h
  obtain ⟨a', s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hf, hfull⟩ := nextDistinct_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isSigner_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb, rfl⟩ := require_ok' h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨rfl, hf, hfull, by simpa [Signed] using hb⟩

/-- After the entry `prev`, the entries that follow are the accounts `xs`, one each and in order, each
a full entry that signed: new assets. -/
def AssetsFrom (s : SvmState) : AccountView → List AccountView → Prop
  | _, [] => True
  | prev, a :: rest => Follows s prev a ∧ Full s a ∧ Signed s a ∧ AssetsFrom s a rest

/-- The new assets past the first that a claim found (`Extras`), when it has `more` of them: the first
`more` of the four, in order. -/
def extraList (ex : Extras) (more : UInt64) : List AccountView :=
  if more ≥ 4 then [ex.a2, ex.a3, ex.a4, ex.a5]
  else if more ≥ 3 then [ex.a2, ex.a3, ex.a4]
  else if more ≥ 2 then [ex.a2, ex.a3]
  else if more ≥ 1 then [ex.a2]
  else []

theorem ge_lower {more : UInt64} {j k : UInt64} (hjk : j.toNat ≤ k.toNat) (h : ¬ more ≥ j) :
    ¬ more ≥ k := fun hk =>
  h (UInt64.le_iff_toNat_le.mpr (Nat.le_trans hjk (UInt64.le_iff_toNat_le.mp hk)))

theorem extraList_length (ex : Extras) (more : UInt64) :
    (extraList ex more).length = min more.toNat 4 := by
  unfold extraList
  have g : ∀ k : UInt64, k.toNat < 5 → (more ≥ k ↔ k.toNat ≤ more.toNat) := fun k _ => by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]
  have g4 := g 4 (by decide)
  have g3 := g 3 (by decide)
  have g2 := g 2 (by decide)
  have g1 := g 1 (by decide)
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [e4] at g4
  rw [e3] at g3
  rw [e2] at g2
  rw [e1] at g1
  by_cases c4 : more ≥ 4
  · have := g4.mp c4
    simp only [c4, ↓reduceIte, List.length_cons, List.length_nil]; omega
  · have k4 := mt g4.mpr c4
    by_cases c3 : more ≥ 3
    · have := g3.mp c3
      simp only [c4, c3, ↓reduceIte, List.length_cons, List.length_nil]; omega
    · have k3 := mt g3.mpr c3
      by_cases c2 : more ≥ 2
      · have := g2.mp c2
        simp only [c4, c3, c2, ↓reduceIte, List.length_cons, List.length_nil]; omega
      · have k2 := mt g2.mpr c2
        by_cases c1 : more ≥ 1
        · have := g1.mp c1
          simp only [c4, c3, c2, c1, ↓reduceIte, List.length_cons, List.length_nil]; omega
        · have k1 := mt g1.mpr c1
          simp only [c4, c3, c2, c1, ↓reduceIte, List.length_nil]; omega

/-- **`extraAssets` only reads**, and the new assets it returns are the entries after `prev`, as many
as `more` asks for, up to four, each a full entry that signed. -/
theorem extraAssets_ok {c : ClaimAccounts} {prev : AccountView} {more : UInt64} {ex : Extras}
    {s s' : SvmState} (h : extraAssets c prev more s = .ok ex s') :
    s = s' ∧ AssetsFrom s prev (extraList ex more) := by
  unfold extraAssets at h
  by_cases c1 : more ≥ 1
  · rw [if_pos c1] at h
    obtain ⟨a2, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, f2, u2, g2⟩ := nextAsset_ok h1
    by_cases c2 : more ≥ 2
    · rw [if_pos c2] at h
      obtain ⟨a3, s1, h1, h⟩ := bind_ok h
      obtain ⟨rfl, f3, u3, g3⟩ := nextAsset_ok h1
      by_cases c3 : more ≥ 3
      · rw [if_pos c3] at h
        obtain ⟨a4, s1, h1, h⟩ := bind_ok h
        obtain ⟨rfl, f4, u4, g4⟩ := nextAsset_ok h1
        by_cases c4 : more ≥ 4
        · rw [if_pos c4] at h
          obtain ⟨a5, s1, h1, h⟩ := bind_ok h
          obtain ⟨rfl, f5, u5, g5⟩ := nextAsset_ok h1
          obtain ⟨rfl, rfl⟩ := pure_ok' h
          refine ⟨rfl, ?_⟩
          simp only [extraList, c4, ↓reduceIte]
          exact ⟨f2, u2, g2, f3, u3, g3, f4, u4, g4, f5, u5, g5, trivial⟩
        · rw [if_neg c4] at h
          obtain ⟨rfl, rfl⟩ := pure_ok' h
          refine ⟨rfl, ?_⟩
          simp only [extraList, c4, c3, ↓reduceIte]
          exact ⟨f2, u2, g2, f3, u3, g3, f4, u4, g4, trivial⟩
      · rw [if_neg c3] at h
        obtain ⟨rfl, rfl⟩ := pure_ok' h
        have c4 : ¬ more ≥ 4 := ge_lower (by decide) c3
        refine ⟨rfl, ?_⟩
        simp only [extraList, c4, c3, c2, ↓reduceIte]
        exact ⟨f2, u2, g2, f3, u3, g3, trivial⟩
    · rw [if_neg c2] at h
      obtain ⟨rfl, rfl⟩ := pure_ok' h
      have c3 : ¬ more ≥ 3 := ge_lower (by decide) c2
      have c4 : ¬ more ≥ 4 := ge_lower (by decide) c2
      refine ⟨rfl, ?_⟩
      simp only [extraList, c4, c3, c2, c1, ↓reduceIte]
      exact ⟨f2, u2, g2, trivial⟩
  · rw [if_neg c1] at h
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    have c2 : ¬ more ≥ 2 := ge_lower (by decide) c1
    have c3 : ¬ more ≥ 3 := ge_lower (by decide) c1
    have c4 : ¬ more ≥ 4 := ge_lower (by decide) c1
    refine ⟨rfl, ?_⟩
    simp only [extraList, c4, c3, c2, c1, ↓reduceIte]
    trivial

/-- What a claim does after its first NFT: one more for each of its other new assets
(`mintOneMore`), as many as `more` says, up to four. -/
def claimTail (c : ClaimAccounts) (sp : Splits) (pp : Pictures) (ex : Extras) (receiptData : Ptr)
    (price cap limit more : UInt64) : SolanaM Unit := do
  if more ≥ 1 then
    mintOneMore c sp pp ex.a2 receiptData price cap limit
    if more ≥ 2 then
      mintOneMore c sp pp ex.a3 receiptData price cap limit
      if more ≥ 3 then
        mintOneMore c sp pp ex.a4 receiptData price cap limit
        if more ≥ 4 then
          mintOneMore c sp pp ex.a5 receiptData price cap limit

/-- `mintOneMore`, at each of the new assets `as` in turn, from `s` to `s'`: each going through, from
the state the one before left. -/
inductive Mints (c : ClaimAccounts) (sp : Splits) (pp : Pictures) (receiptData : Ptr)
    (price cap limit : UInt64) :
    List AccountView → SvmState → SvmState → Prop
  /-- no more NFTs -/
  | nil (s : SvmState) : Mints c sp pp receiptData price cap limit [] s s
  /-- one more, at the new asset `a`, and then the others -/
  | cons {a : AccountView} {as : List AccountView} {s t u : SvmState} :
      mintOneMore c sp pp a receiptData price cap limit s = .ok () t →
      Mints c sp pp receiptData price cap limit as t u →
      Mints c sp pp receiptData price cap limit (a :: as) s u

/-- **What a claim does after its first NFT is one `mintOneMore` at each of its other new assets**, in
order: those `extraList` gives. -/
theorem claimTail_mints {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {ex : Extras}
    {receiptData : Ptr}
    {price cap limit more : UInt64} {s s' : SvmState}
    (h : claimTail c sp pp ex receiptData price cap limit more s = .ok () s') :
    Mints c sp pp receiptData price cap limit (extraList ex more) s s' := by
  unfold claimTail at h
  by_cases c1 : more ≥ 1
  · rw [if_pos c1] at h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    by_cases c2 : more ≥ 2
    · rw [if_pos c2] at h
      obtain ⟨_, s3, h3, h⟩ := bind_ok h
      by_cases c3 : more ≥ 3
      · rw [if_pos c3] at h
        obtain ⟨_, s4, h4, h⟩ := bind_ok h
        by_cases c4 : more ≥ 4
        · rw [if_pos c4] at h
          simp only [extraList, c4, ↓reduceIte]
          exact .cons h2 (.cons h3 (.cons h4 (.cons h (.nil _))))
        · rw [if_neg c4] at h
          obtain ⟨-, rfl⟩ := pure_ok h
          simp only [extraList, c4, c3, ↓reduceIte]
          exact .cons h2 (.cons h3 (.cons h4 (.nil _)))
      · rw [if_neg c3] at h
        obtain ⟨-, rfl⟩ := pure_ok h
        have c4 : ¬ more ≥ 4 := ge_lower (by decide) c3
        simp only [extraList, c4, c3, c2, ↓reduceIte]
        exact .cons h2 (.cons h3 (.nil _))
    · rw [if_neg c2] at h
      obtain ⟨-, rfl⟩ := pure_ok h
      have c3 : ¬ more ≥ 3 := ge_lower (by decide) c2
      have c4 : ¬ more ≥ 4 := ge_lower (by decide) c2
      simp only [extraList, c4, c3, c2, c1, ↓reduceIte]
      exact .cons h2 (.nil _)
  · rw [if_neg c1] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    have c2 : ¬ more ≥ 2 := ge_lower (by decide) c1
    have c3 : ¬ more ≥ 3 := ge_lower (by decide) c1
    have c4 : ¬ more ≥ 4 := ge_lower (by decide) c1
    simp only [extraList, c4, c3, c2, c1, ↓reduceIte]
    exact .nil _

/-- **One more NFT, step by step.** `mintOneMore` read the drop's two counts and ran `claimStep` on them
with the cap and price it was given; on a drop with a limit per wallet it read the count at
`receiptData`, which was below the limit, and wrote one more there; then it paid and minted, as for
the first NFT but at the new asset `a` (`payAndMint`), from `t` to `u`, and wrote the two counts. -/
theorem mintOneMore_run {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {a : AccountView}
    {receiptData : Ptr}
    {price cap limit : UInt64} {s s' : SvmState}
    (h : mintOneMore c sp pp a receiptData price cap limit s = .ok () s') :
    ∃ (number newCollected : UInt64) (t u : SvmState),
      claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted)) cap price
        (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
      ((limit = 0 ∧ t = s) ∨
        (limit ≠ 0 ∧ (s.readU64 receiptData).toNat < limit.toNat ∧
          (s.readU64 receiptData + 1).toNat = (s.readU64 receiptData).toNat + 1 ∧
          t = s.writeU64 receiptData (s.readU64 receiptData + 1))) ∧
      payAndMint { c with asset := a } sp pp number price t = .ok () u ∧
      s' = (u.writeU64 (AccountView.dataPtr c.drop + offMinted) number).writeU64
        (AccountView.dataPtr c.drop + offCollected) newCollected := by
  unfold mintOneMore at h
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collected, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨⟨number, newCollected⟩, s1, h1, h⟩ := bind_ok h
  obtain rfl := claimStep_same h1
  simp only at h
  have e0 : receiptData + 0 = receiptData := UInt64.add_zero _
  by_cases hl : limit = 0
  · have hl' : (limit != 0) = false := by simp [hl]
    rw [hl'] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, u, hpm, h⟩ := bind_ok h
    obtain ⟨_, u1, hm, h⟩ := bind_ok h
    rw [storeU64_ok hm] at h
    rw [storeU64_ok h]
    exact ⟨number, newCollected, s, u, h1, Or.inl ⟨hl, rfl⟩, hpm, rfl⟩
  · have hl' : (limit != 0) = true := by simp [hl]
    rw [hl'] at h
    simp only [↓reduceIte] at h
    obtain ⟨count, s2, h2, k2⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU64_ok h2
    obtain ⟨newCount, s3, h3, k3⟩ := bind_ok k2
    obtain ⟨-, hnew, -, hs3⟩ := receiptStep_ok _ _ _ _ _ h3
    have hs3' := hs3.symm
    subst hs3'
    obtain ⟨_, t, ht, k4⟩ := bind_ok k3
    obtain ⟨_, u, hpm, k5⟩ := bind_ok k4
    obtain ⟨_, u1, hm, k6⟩ := bind_ok k5
    rw [storeU64_ok hm] at k6
    rw [storeU64_ok k6]
    rw [storeU64_ok ht, e0] at hpm
    rw [e0] at hnew h3
    have h2 := h3
    have hlt : (s.readU64 receiptData).toNat < limit.toNat := by
      unfold receiptStep at h2
      obtain ⟨_, s3, h3, -⟩ := bind_ok h2
      obtain ⟨hlt, -⟩ := require_ok h3
      exact UInt64.lt_iff_toNat_lt.mp (by simpa using hlt)
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hadd : (s.readU64 receiptData + 1).toNat = (s.readU64 receiptData).toNat + 1 := by
      have := limit.toNat_lt
      rw [UInt64.toNat_add, h1n]; exact Nat.mod_eq_of_lt (by omega)
    have hnc : newCount = s.readU64 receiptData + 1 := UInt64.toNat_inj.mp (by rw [hnew, hadd])
    subst hnc
    exact ⟨number, newCollected, s.writeU64 receiptData (s.readU64 receiptData + 1), u, h1,
      Or.inr ⟨hl, hlt, hadd, rfl⟩, hpm, rfl⟩

/-- The last of some `mintOneMore`s wrote, as the drop's two counts, `claimStep`'s two results on the
counts it read, with the cap and price it was given. -/
theorem Mints.last {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {receiptData : Ptr}
    {price cap limit : UInt64}
    {as : List AccountView} {s s' : SvmState} (h : Mints c sp pp receiptData price cap limit as s s')
    (hne : as ≠ []) (hd : (AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616) :
    ∃ (m col : UInt64) (t : SvmState), claimStep m cap price col t =
      .ok (s'.readU64 (AccountView.dataPtr c.drop + offMinted),
        s'.readU64 (AccountView.dataPtr c.drop + offCollected)) t := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons a as s t u hm hrest ih =>
    cases as with
    | cons b bs => exact ih (List.cons_ne_nil _ _)
    | nil =>
      cases hrest
      obtain ⟨number, newCollected, -, -, hstep, -, -, rfl⟩ := mintOneMore_run hm
      refine ⟨s.readU64 (AccountView.dataPtr c.drop + offMinted),
        s.readU64 (AccountView.dataPtr c.drop + offCollected), s, ?_⟩
      rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        Bytes.readU64_writeU64_same, Bytes.readU64_writeU64_same]
      exact hstep

/-- How many accounts a claim of one NFT has, as the drop in the state `s` says: eight, or nine on a
drop with a limit per wallet (the receipt), three more on a drop of pictures (its pictures account and
the two sysvars), and one for each of its treasuries past the first. A claim
of more has one more for each NFT past its first. This is the program's own `fixed` (`LeanDrop.claim`),
of the drop as it is in `s`. -/
def fixedOf (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  (if ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = true then 8 else 9) +
    (if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
      else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3 else 1) +
    ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1)

/-- The entry the drop's other treasuries' entries follow, as a claim's checks find it: `fixedEntry`
(Core's, or on a drop of pictures the Instructions sysvar's) on a drop with no limit per wallet, and on
a drop with one the buyer's receipt, a full entry after that one, of a receipt's 8 bytes (`LeanDrop.VerifyChecks.SplitChecked`). -/
def LastFixed (s : SvmState) (c : ClaimAccounts) (last : AccountView) : Prop :=
  ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧ last = fixedEntry s c) ∨
    ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
      Follows s (fixedEntry s c) last ∧ Full s last ∧
      s.readU64 (last + ABI.accDataLenOffset) = receiptSize)

/-- After all of a claim's other accounts, the entries `xs`: one after another from the last of the
drop's treasuries' entries (as many entries after `LastFixed`'s as the drop has treasuries past the
first), each a full entry that signed. These are where a claim's new assets past its first are. -/
def ExtrasFrom (s : SvmState) (c : ClaimAccounts) (xs : List AccountView) : Prop :=
  ∃ last prev : AccountView, LastFixed s c last ∧
    Skips s last ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat prev ∧
    AssetsFrom s prev xs

/-- **A claim's new assets past its first, as its checks find them**: as many as its accounts are
past those of a claim of one NFT (`fixedOf`), up to four, each a full entry that signed, after all its
other accounts (`ExtrasFrom`). A claim of `k` NFTs mints them at its sixth account and at these, in
order. -/
structure ExtrasChecked (s : SvmState) (c : ClaimAccounts) (n : UInt64) (xs : List AccountView) :
    Prop where
  found : ExtrasFrom s c xs
  count : xs.length = (n - fixedOf s c).toNat
  few : xs.length ≤ 4

/-! ## A claim -/

/-- **What a claim does after it has found its price and checked the time**: the check of the
phase's allowlist, the rule per wallet, the other treasuries, the other new assets, and then the
payments and the NFTs. The program's `claim`, from its `allowRule` on (`claim_front`). -/
def claimRest (c : ClaimAccounts) (pp : Pictures) (cards n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (cap price rootOff number newCollected : UInt64) : SolanaM Unit := do
  let d := AccountView.dataPtr c.drop
  let prev := if cards != 0 then pp.pics else if pp.count == 0 then c.coreProg else pp.ixs
  let extra : UInt64 := if cards != 0 then 1 else if pp.count == 0 then 0 else 3
  allowRule d (AccountView.keyPtr c.buyer) ixPtr ixLen rootOff
  let limit := (← loadU32 d offLimit).toUInt64
  let treasuries := (← loadU8 d offTreasuries).toUInt64
  let (receiptData, newCount, last) ← walletRule c prev n progId limit (extra + (treasuries - 1))
  let sp ← splitAccounts c last treasuries
  let fixed := (if limit == 0 then 8 else 9) + extra + (treasuries - 1)
  let more := n - fixed
  let lastTreasury ← skipEntries last (treasuries - 1)
  let ex ← extraAssets c lastTreasury more
  payAndMint c sp pp number price
  if receiptData != 0 then
    storeU64 receiptData 0 newCount
  storeU64 d offMinted number
  storeU64 d offCollected newCollected
  if more >= 1 then
    mintOneMore c sp pp ex.a2 receiptData price cap limit
    if more >= 2 then
      mintOneMore c sp pp ex.a3 receiptData price cap limit
      if more >= 3 then
        mintOneMore c sp pp ex.a4 receiptData price cap limit
        if more >= 4 then
          mintOneMore c sp pp ex.a5 receiptData price cap limit

/-- An `if` with no `else`, as a step: it ran its body, or nothing. -/
theorem whenP_ok {β : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {k : SolanaM β}
    {s s' : SvmState} {b : β}
    (h : (if c then (m >>= fun _ => k) else k) s = .ok b s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ k s1 = .ok b s' := by
  by_cases hc : c
  · rw [if_pos hc] at h ⊢
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    exact ⟨s1, h1, h⟩
  · rw [if_neg hc] at h ⊢
    exact ⟨s, rfl, h⟩

/-- **A claim, to the point where it has found its price and checked the time.** A claim that goes
through checked its accounts; applied the drop's rule on pictures (`pictureRule`: nothing on a drop
with none); found its price and its allowlist's root (`priceRule`: the drop's own on a drop of one
phase, its phase's on a drop of more), from the state the rule on pictures left, `s1`; ran
`claimStep` on its counts there at that price; asked the time, on a drop of one phase (`timeRule`);
and then did the rest (`claimRest`). -/
theorem claim_front {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (c : ClaimAccounts) (s0 : SvmState), claimAccounts a0 progId s = .ok c s0 ∧
      ∃ (pp : Pictures) (s1 : SvmState),
        claimPictures c n (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 progId s0
          = .ok pp s1 ∧
      ∃ (price rootOff : UInt64) (sF : SvmState) (number newCollected : UInt64) (sT : SvmState),
        priceRule (AccountView.dataPtr c.drop) (phasesOf s1 (AccountView.dataPtr c.drop)) s1
          = .ok (price, rootOff) sF ∧
        claimStep (s1.readU64 (AccountView.dataPtr c.drop + offMinted))
          (s1.readU64 (AccountView.dataPtr c.drop + offCap)) price
          (s1.readU64 (AccountView.dataPtr c.drop + offCollected)) sF = .ok (number, newCollected) sF ∧
        timeRule (AccountView.dataPtr c.drop) (phasesOf s1 (AccountView.dataPtr c.drop)) sF = .ok () sT ∧
        claimRest c pp (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 n progId ixPtr
          ixLen (s1.readU64 (AccountView.dataPtr c.drop + offCap)) price
          rootOff number newCollected sT = .ok () s' := by
  unfold claim at h
  obtain ⟨c, s0, h0, h⟩ := bind_ok h
  obtain ⟨kc, sx, hx, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok hx
  obtain ⟨pp, s0', hpr, h⟩ := bind_ok h
  refine ⟨c, s0, h0, pp, s0', hpr, ?_⟩
  clear hpr h0
  generalize (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = K at h ⊢
  generalize s0' = s0 at h ⊢
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨cap, s2, h2, h⟩ := bind_ok h
  obtain ⟨collected, s3, h3, h⟩ := bind_ok h
  obtain ⟨ph, s4, h4, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨rfl, rfl⟩ := loadU64_ok h3
  obtain ⟨hph, rfl⟩ := loadU8_ok h4
  obtain ⟨pr, sF, hF, h⟩ : ∃ (pr : UInt64 × UInt64) (sF : SvmState),
      priceRule c.drop.dataPtr ph.toUInt64 s0 = .ok pr sF ∧
      (claimStep (s0.readU64 (c.drop.dataPtr + offMinted)) (s0.readU64 (c.drop.dataPtr + offCap)) pr.1
          (s0.readU64 (c.drop.dataPtr + offCollected)) >>= fun x =>
        (if ph.toUInt64 ≤ 1 then (windowRule c.drop.dataPtr >>= fun _ =>
          claimRest c pp K n progId ixPtr ixLen (s0.readU64 (c.drop.dataPtr + offCap)) pr.1 pr.2 x.1 x.2)
          else claimRest c pp K n progId ixPtr ixLen (s0.readU64 (c.drop.dataPtr + offCap)) pr.1 pr.2
            x.1 x.2)) sF = .ok () s' := by
    unfold priceRule
    by_cases hp : ph.toUInt64 ≤ 1
    · rw [if_pos hp] at h ⊢
      obtain ⟨p, s2, h2, h⟩ := bind_ok h
      obtain ⟨hpv, hs2⟩ := loadU64_ok h2
      subst hs2
      subst hpv
      exact ⟨_, _, rfl, h⟩
    · rw [if_neg hp] at h ⊢
      obtain ⟨pr, s2, h2, h⟩ := bind_ok h
      exact ⟨pr, s2, h2, h⟩
  obtain ⟨⟨number, nc⟩, s3, h3, hk⟩ := bind_ok h
  have hs3 := claimStep_same h3
  subst s3
  obtain ⟨sT, hT, hrest⟩ := whenP_ok hk
  subst hph
  exact ⟨pr.1, pr.2, sF, number, nc, sT, hF, h3, hT, hrest⟩


/-- And the other way: a claim whose accounts, rule on pictures, price, counts, time and the rest go
through, each from the state the one before left, goes through. -/
theorem claim_of_parts {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s0 s1 sF sT s' : SvmState} {c : ClaimAccounts} {pp : Pictures}
    {price rootOff number newCollected : UInt64}
    (h0 : claimAccounts a0 progId s = .ok c s0)
    (hP : claimPictures c n (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 progId s0
      = .ok pp s1)
    (hF : priceRule (AccountView.dataPtr c.drop) (phasesOf s1 (AccountView.dataPtr c.drop)) s1
      = .ok (price, rootOff) sF)
    (h1 : claimStep (s1.readU64 (AccountView.dataPtr c.drop + offMinted))
      (s1.readU64 (AccountView.dataPtr c.drop + offCap)) price
      (s1.readU64 (AccountView.dataPtr c.drop + offCollected)) sF = .ok (number, newCollected) sF)
    (hT : timeRule (AccountView.dataPtr c.drop) (phasesOf s1 (AccountView.dataPtr c.drop)) sF
      = .ok () sT)
    (hR : claimRest c pp (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 n progId ixPtr
      ixLen (s1.readU64 (AccountView.dataPtr c.drop + offCap)) price
      rootOff number newCollected sT = .ok () s') :
    claim a0 n progId ixPtr ixLen s = .ok () s' := by
  unfold claim
  refine VerifyNames.ok_bind h0 ?_
  refine VerifyNames.ok_bind (show loadU8 (AccountView.dataPtr c.drop) offCards s0
    = .ok (s0.readU8 (AccountView.dataPtr c.drop + offCards)) s0 from rfl) ?_
  refine VerifyNames.ok_bind hP ?_
  clear hP h0
  generalize (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = K at hR ⊢
  generalize s1 = s0 at hF h1 hT hR ⊢
  refine VerifyNames.ok_bind (show loadU64 (AccountView.dataPtr c.drop) offMinted s0
    = .ok (s0.readU64 (AccountView.dataPtr c.drop + offMinted)) s0 from rfl) ?_
  refine VerifyNames.ok_bind (show loadU64 (AccountView.dataPtr c.drop) offCap s0
    = .ok (s0.readU64 (AccountView.dataPtr c.drop + offCap)) s0 from rfl) ?_
  refine VerifyNames.ok_bind (show loadU64 (AccountView.dataPtr c.drop) offCollected s0
    = .ok (s0.readU64 (AccountView.dataPtr c.drop + offCollected)) s0 from rfl) ?_
  refine VerifyNames.ok_bind (show loadU8 (AccountView.dataPtr c.drop) offPhases s0
    = .ok (s0.readU8 (AccountView.dataPtr c.drop + offPhases)) s0 from rfl) ?_
  unfold priceRule phasesOf at hF
  unfold timeRule phasesOf at hT
  dsimp only
  by_cases hp : (s0.readU8 (AccountView.dataPtr c.drop + offPhases)).toUInt64 ≤ 1
  · rw [if_pos hp] at hF hT ⊢
    obtain ⟨p, t, hl, hF⟩ := bind_ok hF
    obtain ⟨rfl, rfl⟩ := loadU64_ok hl
    obtain ⟨he, rfl⟩ := pure_ok' hF
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine VerifyNames.ok_bind (show loadU64 (AccountView.dataPtr c.drop) offPrice s0
      = .ok (s0.readU64 (AccountView.dataPtr c.drop + offPrice)) s0 from rfl) ?_
    refine VerifyNames.ok_bind (show (pure (s0.readU64 (AccountView.dataPtr c.drop + offPrice), offRoot)
      : SolanaM (UInt64 × UInt64)) s0 = .ok _ s0 from rfl) ?_
    dsimp only
    refine VerifyNames.ok_bind h1 ?_
    dsimp only
    rw [if_pos hp]
    exact VerifyNames.ok_bind hT hR
  · rw [if_neg hp] at hF hT ⊢
    obtain ⟨-, rfl⟩ := pure_ok' hT
    refine VerifyNames.ok_bind hF ?_
    dsimp only
    refine VerifyNames.ok_bind h1 ?_
    dsimp only
    rw [if_neg hp]
    exact hR

/-- The drop the claim is on has no pictures: its byte `offPictures` is 0. -/
def NoPictures (s : SvmState) (c : ClaimAccounts) : Prop :=
  (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0

/-- **What a claim's rule on pictures leaves, as a claim reads it** (`claimPictures`: the rule on
pictures, or on a drop of packs the rule on its designs). On a machine with room on the stack for the
check of the pictures account's address, it changes only 88 bytes of stack, and on a drop with no
pictures nothing; so what the claim reads of the drop after it, its counts and, at the time of the
state the claim began in, its phase's price and root, is as the claim began with, when the drop's
data is off those 88 bytes. -/
theorem pictureRule_reads {c : ClaimAccounts} {n cards : UInt64} {progId : Ptr} {pp : Pictures}
    {s s1 : SvmState} (h : claimPictures c n cards progId s = .ok pp s1) (hsp : 88 ≤ s.stackSp.toNat)
    (hoff : OffStackOf s 88 (AccountView.dataPtr c.drop) 560) :
    VerifyPictures.TookC s s1 88 ∧
    (∀ o : UInt64, o.toNat + 8 ≤ 560 →
      s1.readU64 (AccountView.dataPtr c.drop + o) = s.readU64 (AccountView.dataPtr c.drop + o)) ∧
    (∀ o : UInt64, o.toNat + 4 ≤ 560 →
      s1.readU32 (AccountView.dataPtr c.drop + o) = s.readU32 (AccountView.dataPtr c.drop + o)) ∧
    (∀ o : UInt64, o.toNat + 1 ≤ 560 →
      s1.readU8 (AccountView.dataPtr c.drop + o) = s.readU8 (AccountView.dataPtr c.drop + o)) ∧
    priceNow s1 (AccountView.dataPtr c.drop) = priceNow s (AccountView.dataPtr c.drop) ∧
    rootNow s1 (AccountView.dataPtr c.drop) = rootNow s (AccountView.dataPtr c.drop) ∧
    phasesOf s1 (AccountView.dataPtr c.drop) = phasesOf s (AccountView.dataPtr c.drop) := by
  obtain ⟨T, -⟩ := VerifyPictures.claimPictures_frame h hsp
  obtain ⟨e1, e2, e3⟩ := VerifyPictures.priceNow_of_took T hoff (Nat.le_refl _)
  exact ⟨T, fun o ho => T.took.readU64 (hoff.part o 8 ho) (Nat.le_refl _),
    fun o ho => T.took.readU32 (hoff.part o 4 ho) (Nat.le_refl _),
    fun o ho => T.took.readU8 (hoff.part o 1 ho) (Nat.le_refl _), e1, e2, e3⟩

/-- **Where the rest of a claim's accounts begin, after its rule on pictures**: the entry its
receipt, or else its other treasuries, follow is `fixedEntry` (Core's; on a drop of pictures the
Instructions sysvar's; on a drop of packs its pictures account's), and the accounts more a claim on a
drop of pictures or of packs has are counted as `fixedOf` counts them. -/
theorem pictureRule_prev {c : ClaimAccounts} {n : UInt64} {progId : Ptr} {pp : Pictures}
    {s s1 : SvmState}
    (h : claimPictures c n (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 progId s
      = .ok pp s1) :
    (if (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 != 0 then pp.pics
      else if pp.count == 0 then c.coreProg else pp.ixs) = fixedEntry s c ∧
    (if (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 != 0 then (1 : UInt64)
      else if pp.count == 0 then 0 else 3) =
      (if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
        else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3
        else 1) := by
  unfold fixedEntry
  rcases VerifyPictures.claimPictures_run h with ⟨hk, hr⟩ | ⟨hk, hr⟩
  · have hk' : ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 != 0) = false := by
      simpa using hk
    have hk2 : ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true := by
      simpa using hk
    rw [hk', hk2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases VerifyPictures.pictureRule_run hr with ⟨h0, rfl, -⟩ | P
    · rw [if_pos h0]
      simp [h0]
    · have h0 := P.some
      have hc : (pp.count == 0) = false := by rw [P.count_eq]; simpa using h0
      have hc' : ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = false := by
        simpa using h0
      rw [if_neg h0, if_pos hk, hc, hc']
      simp only [Bool.false_eq_true, ↓reduceIte, and_true]
      rw [P.ixs.1.eq_nextOf, P.slotHashes.1.eq_nextOf, P.pics.1.eq_nextOf]
  · have P := VerifyPictures.packRule_run hr
    have h0 := P.some
    have hk' : ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 != 0) = true := by
      simpa using hk
    have hk2 : ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = false := by
      simpa using hk
    have hc' : ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = false := by
      simpa using h0
    rw [hk', hk2, hc', if_neg h0, if_neg hk]
    simp only [↓reduceIte, Bool.false_eq_true, and_true]
    rw [P.pics.1.eq_nextOf]

/-- A claim that goes through passed every check; it ran `claimStep` on the four counts in the drop's
account; and it left in the account's `minted` and `collected` either that function's two results,
which is what a claim of one NFT does, or, for a claim of several, `claimStep`'s two results on the
counts the drop held when the claim minted its last NFT, with the cap and the price it read when it
began. (That those counts are the ones the NFTs before it left, so that a claim of `k` NFTs counts `k`
more, is `LeanDrop.VerifyFrame.claim_counts`: it needs to know where the accounts are, which this does
not.) -/
theorem claim_ok (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (c : ClaimAccounts) (price number newCollected : UInt64),
      ClaimChecked s a0 progId c ∧
      (128 ≤ s.stackSp.toNat → OffStackOf s 128 (AccountView.dataPtr c.drop) 560 →
        price = priceNow s (AccountView.dataPtr c.drop) ∧
        claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
                  (s.readU64 (AccountView.dataPtr c.drop + offCap)) price
                  (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s
          = .ok (number, newCollected) s ∧
        ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 →
          (s'.readU64 (AccountView.dataPtr c.drop + offMinted) = number ∧
            s'.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected) ∨
          ∃ (m col : UInt64) (t : SvmState),
            claimStep m (s.readU64 (AccountView.dataPtr c.drop + offCap)) price col t =
            .ok (s'.readU64 (AccountView.dataPtr c.drop + offMinted),
              s'.readU64 (AccountView.dataPtr c.drop + offCollected)) t)) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, h1, hwin, h⟩ :=
    claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  unfold claimRest at h
  replace h1 := claimStep_at s1 h1
  obtain ⟨_, sa, _, h⟩ := bind_ok h                           -- the allowlist
  obtain ⟨limit, s2, _, h⟩ := bind_ok h                       -- the limit per wallet
  obtain ⟨count, s2, _, h⟩ := bind_ok h                       -- how many treasuries
  obtain ⟨⟨receiptData, newCount, last⟩, s3, _, h⟩ := bind_ok h -- the wallet's rule
  simp only at h
  obtain ⟨sp, s3, _, h⟩ := bind_ok h                          -- the other treasuries
  obtain ⟨lastT, s3, _, h⟩ := bind_ok h                       -- to the last of them
  obtain ⟨ex, s3, _, h⟩ := bind_ok h                          -- the other new assets
  obtain ⟨_, s4, _, h⟩ := bind_ok h                           -- the payment and the mint
  obtain ⟨s5, _, h⟩ := when_ok h                              -- the wallet's count
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  obtain ⟨_, s7, h7, htail⟩ := bind_ok h
  have e6 := storeU64_ok h6
  have e7 := storeU64_ok h7
  subst e6; subst e7
  have hm := claimTail_mints htail
  refine ⟨c, price, number, newCollected, hc, fun hsp hoff => ?_⟩
  obtain ⟨T, r64, -, -, ep, -, -⟩ := pictureRule_reads hpr (by omega) (hoff.mono (by omega) (Nat.le_refl _))
  have hsp1 := T.took.sp_ge
  have hprice : price = priceNow s (AccountView.dataPtr c.drop) :=
    (((priceRule_timeRule_ok hF hwin (by omega)).2.2
      (OffStackOf.after (n := 88) (m := 40) hoff T.took)).1).trans ep
  rw [r64 offMinted (by decide), r64 offCap (by decide), r64 offCollected (by decide)] at h1
  replace h1 := claimStep_at s h1
  rw [r64 offCap (by decide)] at hm
  refine ⟨hprice, h1, fun hd => ?_⟩
  generalize extraList ex _ = as at hm
  cases as with
  | nil =>
    cases hm
    left
    refine ⟨?_, ?_⟩
    · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
      exact Bytes.readU64_writeU64_same _ _ _
    · exact Bytes.readU64_writeU64_same _ _ _
  | cons a as =>
    exact Or.inr (hm.last (List.cons_ne_nil _ _) hd)

/-- So the last NFT of a claim that goes through is one step of the model: the counts in the drop's
account after it are `LeanDrop.Math.claim`'s, from the counts the drop held before that NFT. For a
claim of one NFT those are the counts it began with: it mints number `minted + 1`, at most the cap,
and the account counts one more minted and the price more collected (the first case). For a claim of
several, the last NFT is one step from whatever the drop held before it (the second); that a claim of
`k` NFTs is `k` steps from the counts it began with is `LeanDrop.VerifyFrame.claim_is_k_steps`, which
needs to know where the accounts are. -/
theorem claim_is_the_model's (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 →
        128 ≤ s.stackSp.toNat → OffStackOf s 128 (AccountView.dataPtr c.drop) 560 →
        let d := AccountView.dataPtr c.drop
        let cap := s.readU64 (d + offCap)
        let price := priceNow s d
        (Math.claim (asDrop cap price (s.readU64 (d + offMinted)) (s.readU64 (d + offCollected))) =
          some ((s'.readU64 (d + offMinted)).toNat,
                asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offMinted)).toNat = (s.readU64 (d + offMinted)).toNat + 1 ∧
        (s'.readU64 (d + offMinted)).toNat ≤ cap.toNat ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + price.toNat) ∨
        ∃ m col : UInt64,
          Math.claim (asDrop cap price m col) =
            some ((s'.readU64 (d + offMinted)).toNat,
                  asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
          (s'.readU64 (d + offMinted)).toNat = m.toNat + 1 ∧
          (s'.readU64 (d + offMinted)).toNat ≤ cap.toNat ∧
          (s'.readU64 (d + offCollected)).toNat = col.toNat + price.toNat) := by
  obtain ⟨c, price, number, newCollected, hc, hk⟩ := claim_ok a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun hd hsp hoff => ?_⟩
  obtain ⟨hp, hstep, hw⟩ := hk hsp hoff
  subst hp
  simp only
  rcases hw hd with ⟨hm, hcol⟩ | ⟨m, col, t, hlast⟩
  · obtain ⟨hmodel, hnum, hcap, hnc, _⟩ := claimStep_ok _ _ _ _ _ _ _ _ hstep
    rw [hm, hcol]
    exact Or.inl ⟨hmodel, hnum, hcap, hnc⟩
  · obtain ⟨hmodel, hnum, hcap, hnc, _⟩ := claimStep_ok _ _ _ _ _ _ _ _ hlast
    exact Or.inr ⟨m, col, hmodel, hnum, hcap, hnc⟩

/-! ## A claim, and the time -/

/-- **A claim was made while the drop was open.** A claim that goes through at a state `s` passed its
checks and found the drop open at the time of `s`: with `start` and `stop` the two times in the drop's
account in `s`, and the time `s.unixTimestamp`, which is what lean-svm's clock says in `s`,
`LeanDrop.Math.Open` holds of them as unbounded numbers. That is: the time was at or after the start,
if the drop has one, and before the stop, if it has one. So no claim goes through before a drop's
start, and none at or after its stop.

What is assumed: there are 128 bytes of stack, 88 for the check of a drop of pictures' account and
40 for the clock, and the drop's data is not among the first 88 of them. Everything a claim does
before it checks the time only reads but for that check of an address, which writes only its own
stack, and the two times are read before the clock is written. -/
theorem claim_was_in_the_window (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (128 ≤ s.stackSp.toNat → OffStackOf s 88 (AccountView.dataPtr c.drop) 560 →
        let start := s.readU64 (AccountView.dataPtr c.drop + offStart)
        let stop := s.readU64 (AccountView.dataPtr c.drop + offStop)
        Math.Open start.toNat stop.toNat s.unixTimestamp.toNat ∧
        (start = 0 ∨ start.toNat ≤ s.unixTimestamp.toNat) ∧
        (stop = 0 ∨ s.unixTimestamp.toNat < stop.toNat)) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, h1, hwin, h⟩ :=
    claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  refine ⟨c, hc, fun hsp hoff => ?_⟩
  obtain ⟨T, r64, -, -, -, -, -⟩ := pictureRule_reads hpr (by omega) hoff
  have hsp1 := T.took.sp_ge
  obtain ⟨-, hopen, -⟩ := priceRule_timeRule_ok hF hwin (by omega)
  rw [r64 offStart (by decide), r64 offStop (by decide), T.clock.time] at hopen
  simp only
  exact ⟨hopen, hopen.1.imp (toNat_eq_zero_iff _).mp id, hopen.2.imp (toNat_eq_zero_iff _).mp id⟩

/-! ## A claim, and the allowlist -/

/-- What is assumed of the machine a claim runs on, for the check of a drop of pictures' account, then
of the time and, after it, of the proof. Between them the three take 248 bytes of stack, 88 for the
address, 40 for the clock and 120 for the hashing.
There is room for them, and what the check of the proof reads is in none of them (`OffStackOf`): the
drop's root, the buyer's address, and the instruction's data, which is where the proof is. Solana
puts the stack at `0x200000000` and everything an instruction is given at `0x400000000`. -/
structure AllowSetting (s : SvmState) (c : ClaimAccounts) (ixPtr : Ptr) (ixLen : UInt64) : Prop where
  room : 248 ≤ s.stackSp.toNat
  drop : OffStackOf s 248 (AccountView.dataPtr c.drop) 560
  buyer : OffStackOf s 248 (AccountView.keyPtr c.buyer) 32
  data : OffStackOf s 248 ixPtr ixLen.toNat

/-- **A claim was allowed.** A claim that goes through at a state `s` passed its checks, so its buyer
is the instruction's first account and signed (`ClaimChecked`). And if the drop has an allowlist,
which is a root that is not zeros in the 32 bytes at `offRoot` of its account in `s`, then the claim
carried a proof for that buyer: its data is 5 bytes and `k` hashes of 32 bytes, `k` at most 32, and
going up from the leaf of the buyer's address, by the 32-bit number at `ixPtr + 1` and those hashes,
gives the drop's root. That is `LeanDrop.VerifyAllowlist.climb` from `leaf` of the buyer's address,
all read in `s`. So no claim goes through on such a drop without a proof that leads from its buyer
to the root.

`AllowSetting` is what this assumes of where things are: that the root, the buyer's address and the
instruction's data are not in the stack that the clock and the hashing take.

What this does not say is that the buyer is one of the wallets the list was made from: that no proof
leads to the root from any other is the collision resistance of SHA-256
(`LeanDrop.VerifyAllowlist.climb_to_root`). -/
theorem claim_was_allowed (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (AllowSetting s c ixPtr ixLen →
        let root := s.readBytes (AccountView.dataPtr c.drop +
          rootNow s (AccountView.dataPtr c.drop)) 32
        root ≠ List.replicate 32 0 →
        ∃ k : Nat, k ≤ 32 ∧ ixLen.toNat = 5 + 32 * k ∧
          climb (leaf (s.readBytes (AccountView.keyPtr c.buyer) 32)) (s.readU32 (ixPtr + 1)).toNat
            (chunks s (ixPtr + 5) k) = root) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, h1, hwin, h⟩ :=
    claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  unfold claimRest at h
  obtain ⟨_, sa, hallow, -⟩ := bind_ok h
  refine ⟨c, hc, fun hs => ?_⟩
  intro root hne
  -- the pictures and the time were checked first: what the check of the proof reads, it reads as it
  -- was before
  have hroom := hs.room
  obtain ⟨P, -, -, -, -, er, -⟩ :=
    pictureRule_reads hpr (by omega) (hs.drop.mono (by omega) (Nat.le_refl _))
  have hsp1 := P.took.sp_ge
  obtain ⟨T, -, hpr2⟩ := priceRule_timeRule_ok hF hwin (by omega)
  obtain ⟨-, rfl⟩ := hpr2 (OffStackOf.after (n := 88) (m := 40)
    (hs.drop.mono (by omega) (Nat.le_refl _)) P.took)
  rw [er] at hallow
  have hsroot : OffStackOf s 248 (AccountView.dataPtr c.drop + rootNow s (AccountView.dataPtr c.drop))
      32 := hs.drop.part _ 32 (rootNow_le s _)
  have T : Took s sw 128 := P.took.trans (took_of_clock T)
  have hsp := T.sp_ge
  have hroot := T.readBytes hsroot (by omega)
  have hbuyer := T.readBytes hs.buyer (by omega)
  obtain ⟨hzero, -⟩ := allowRule_ok hallow (by omega) (OffStackOf.after hsroot T)
    (OffStackOf.after hs.buyer T) (OffStackOf.after hs.data T)
  rw [hroot, hbuyer] at hzero
  rcases hzero with ⟨h0, -⟩ | ⟨k, hk, hlen, -, hclimb⟩
  · exact absurd h0 hne
  · have hpath : sw.readU32 (ixPtr + 1) = s.readU32 (ixPtr + 1) :=
      T.readU32 (hs.data.part 1 4 (by rw [hlen]; show 1 + 4 ≤ 5 + 32 * k; omega)) (by omega)
    have hdata := hs.data
    have hproof : chunks sw (ixPtr + 5) k = chunks s (ixPtr + 5) k := by
      obtain ⟨d1, d2⟩ := hdata
      have e5 : (ixPtr + 5).toNat = (ixPtr.toNat + 5) % 2 ^ 64 := by
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
      have hilt := ixPtr.toNat_lt
      exact chunks_congr k (ixPtr + 5) (by omega) fun x h1 h2 => T.frame x (by omega)
    rw [hpath, hproof] at hclimb
    exact ⟨k, hk, hlen, hclimb⟩

/-! ## A claim, and the wallet's count -/

/-- What is assumed of the machine a claim runs on, for the check of a drop of pictures' account, then
of the time and of the proof and, after them, the check of a receipt's address. Between them the four
take 360 bytes of stack, 88 for the pictures account's address, 40 for the clock, 120 for the proof
and 112 for the hash. There is room for them, and what a claim reads once the stack is written is in
none of them (`OffStackOf`): the drop's data; the addresses that are hashed and compared, which are
the buyer's, the drop's and the program's; the entry the receipt follows (`fixedEntry`: Core's, or on
a drop of pictures the Instructions sysvar's), by which the one after it is found; and that one,
which is the receipt when there is one, as far as a claim reads it: its 88 bytes and the 8 of its
data. Solana puts the stack at `0x200000000` and everything an instruction is given at
`0x400000000`. -/
structure WalletSetting (s : SvmState) (c : ClaimAccounts) (progId : Ptr) : Prop where
  room : 360 ≤ s.stackSp.toNat
  data : OffStackOf s 360 (AccountView.dataPtr c.drop) 560
  buyer : OffStackOf s 360 (AccountView.keyPtr c.buyer) 32
  drop : OffStackOf s 360 (AccountView.keyPtr c.drop) 16
  program : OffStackOf s 360 progId 32
  fixed : OffStackOf s 360 (fixedEntry s c) 88
  receipt : ∀ receipt, Follows s (fixedEntry s c) receipt → OffStackOf s 360 receipt 96

/-- Once no more than 248 bytes of stack have been taken (the address of a drop of pictures' account,
the clock and the proof's hashes), things are where the check of a receipt's address needs them. -/
theorem WalletSetting.after {s t : SvmState} {c : ClaimAccounts} {progId : Ptr}
    (hs : WalletSetting s c progId) (T : Took s t 248) :
    ReceiptSetting t c (fixedEntry s c) progId := by
  have h1 := hs.room
  have h2 := T.sp_ge
  refine ⟨by omega, OffStackOf.after hs.buyer T, OffStackOf.after hs.drop T,
    OffStackOf.after hs.program T, fun receipt hf => ?_⟩
  exact OffStackOf.after ((hs.receipt receipt ((T.follows hs.fixed (by omega)).mp hf)).part
    ABI.accKeyOffset 32 (by decide)) T

/-- **A claim counts the wallet, of a claim of one NFT.** What `claim_counts_the_wallet` says, with
what it says of the count a claim leaves in the receipt said of a claim of one NFT (nine accounts and
one for each treasury past the first), which needs nothing of where the accounts are: after it the
receipt holds the count and one more, one step of `LeanDrop.Math.attempt`. A claim of more calls
Metaplex Core between its writes to the receipt, and what it leaves there is
`claim_counts_the_wallet`'s, which takes where the accounts are
(`LeanDrop.VerifyFrame.claim_adds_k_to_the_receipt`).

`WalletSetting` is what this assumes of where things are: that what a claim reads after it has asked
the time and checked its allowlist is not in the stack that the clock, the proof and the check of the
address take. The last part assumes
that the receipt's data is above the drop's two counts, as it is in an instruction's input, and does
not run off the end of the address space. -/
theorem claim_counts_the_wallet_of_one (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (WalletSetting s c progId →
        let limit := (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        let extra : UInt64 :=
          if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
          else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3 else 1
        let others := extra + ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1)
        (limit = 0 ∧ (8 + others ≤ n ∧ n ≤ 8 + others + 4)) ∨
        (∃ receipt count : UInt64, limit ≠ 0 ∧ (9 + others ≤ n ∧ n ≤ 9 + others + 4) ∧
          Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
          ReceiptChecked s receipt c.buyer c.drop progId count ∧
          count.toNat < limit.toNat ∧
          (n = 9 + others →
            (AccountView.dataPtr c.drop).toNat + 48 ≤ (AccountView.dataPtr receipt).toNat →
            (AccountView.dataPtr receipt).toNat + 8 ≤ 2 ^ 64 →
            (s'.readU64 (AccountView.dataPtr receipt)).toNat = count.toNat + 1 ∧
            Math.attempt limit.toNat count.toNat
              = some (s'.readU64 (AccountView.dataPtr receipt)).toNat))) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, h1, hwin, h⟩ :=
    claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  obtain ⟨hprev, hextra⟩ := pictureRule_prev hpr
  unfold claimRest at h
  obtain ⟨_, sa, hallow, h⟩ := bind_ok h
  obtain ⟨limit, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h2
  obtain ⟨count, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h2
  obtain ⟨⟨receiptData, newCount, last⟩, s3, hrule, h⟩ := bind_ok h
  simp only at h
  obtain ⟨sp, s3a, _, h⟩ := bind_ok h
  obtain ⟨lastT, s3b, _, h⟩ := bind_ok h
  obtain ⟨ex, s3c, _, h⟩ := bind_ok h
  obtain ⟨_, s4, _, h⟩ := bind_ok h
  obtain ⟨s5, hrec, h⟩ := when_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  obtain ⟨_, s7, h7, htail⟩ := bind_ok h
  have hm := claimTail_mints htail
  rw [hprev, hextra] at hrule
  rw [hextra] at hm
  refine ⟨c, hc, fun hs => ?_⟩
  simp only
  -- the pictures, the time and the allowlist were checked first: what is read after them is read as
  -- it was before
  have hroom := hs.room
  obtain ⟨P, -, -, -, -, -, -⟩ :=
    pictureRule_reads hpr (by omega) (hs.data.mono (by omega) (Nat.le_refl _))
  have hsp1 := P.took.sp_ge
  obtain ⟨W, -, -⟩ := priceRule_timeRule_ok hF hwin (by omega)
  have hsw := W.sp_ge
  have T : Took s sa 248 :=
    (P.took.trans (took_of_clock W)).trans (allowRule_frame hallow (by omega))
  rw [T.readU32 (hs.data.part offLimit 4 (by decide)) (by omega),
    T.readU8 (hs.data.part offTreasuries 1 (by decide)) (by omega)] at hrule hm
  rcases walletRule_ok hrule (hs.after T) with ⟨hl, hn, -, -⟩ |
    ⟨receipt, count, hl, hn, hfol, hfull, hchecked, hlt, hr, hadd, -⟩
  · exact Or.inl ⟨hl, hn⟩
  · replace hfol := (T.follows hs.fixed (by omega)).mp hfol
    have hoff := hs.receipt receipt hfol
    replace hfull : Full s receipt :=
      (T.mem hoff (by omega) receipt (Nat.le_refl _) (by omega)).symm.trans hfull
    replace hchecked := ReceiptChecked.before T hoff hs.buyer hs.drop hs.program (by omega)
      hchecked
    refine Or.inr ⟨receipt, count, hl, hn, hfol, hfull, hchecked, hlt, fun hone habove hnw => ?_⟩
    -- a claim of one NFT: nothing after its first
    have hl' : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = false := by
      simpa using hl
    rw [hl', hone] at hm
    simp only [Bool.false_eq_true, ↓reduceIte, UInt64.add_assoc, UInt64.sub_self] at hm
    have e0 : extraList ex 0 = [] := by simp [extraList]
    rw [e0] at hm
    cases hm
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, -⟩ := hr
    have hne : (AccountView.dataPtr receipt != 0) = true := by
      rw [bne_iff_ne]
      intro h0
      rw [h0] at habove
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    rcases hrec with ⟨hf, -⟩ | ⟨-, hst⟩
    · rw [hne] at hf; cases hf
    · have e0 : AccountView.dataPtr receipt + 0 = AccountView.dataPtr receipt := UInt64.add_zero _
      have hlt' := (AccountView.dataPtr receipt).toNat_lt
      have r5 : s5.readU64 (AccountView.dataPtr receipt) = count + 1 := by
        have := storeU64_read hst (by rw [e0]; exact hnw)
        rwa [e0] at this
      have T6 : Touch s5 s6 ((AccountView.dataPtr c.drop).toNat + 32)
          ((AccountView.dataPtr c.drop).toNat + 40) :=
        storeU64_touch h6 (by show _ ≤ (AccountView.dataPtr c.drop + 32).toNat; aw)
          (by show (AccountView.dataPtr c.drop + 32).toNat + 8 ≤ _; aw) (by omega)
      have T7 : Touch s6 s' ((AccountView.dataPtr c.drop).toNat + 40)
          ((AccountView.dataPtr c.drop).toNat + 48) :=
        storeU64_touch h7 (by show _ ≤ (AccountView.dataPtr c.drop + 40).toNat; aw)
          (by show (AccountView.dataPtr c.drop + 40).toNat + 8 ≤ _; aw) (by omega)
      have r7 : s'.readU64 (AccountView.dataPtr receipt) = count + 1 :=
        ((T7.readU64 hnw (by omega)).trans (T6.readU64 hnw (by omega))).trans r5
      rw [r7, hadd]
      refine ⟨rfl, ?_⟩
      unfold Math.attempt
      rw [ite_eq_left hlt]

/-! ## Copying bytes -/

theorem memcpyLoop_touch (dst src len : UInt64) (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∀ (i : Nat) (st : SvmState), i ≤ len.toNat →
      Touch st (sysMemcpy.loop dst src len i st) dst.toNat (dst.toNat + len.toNat) := by
  intro i
  induction i with
  | zero =>
    intro st _
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro st hi
    simp only [sysMemcpy.loop]
    have T := ih (st.writeU8 (dst + (len.toNat - (n + 1)).toUInt64)
      (st.readU8 (src + (len.toNat - (n + 1)).toUInt64))) (by omega)
    have hoff : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
      VerifyNames.toNat_add_ofNat _ _ (by omega)
    refine ⟨T.sp, T.handler, fun x hx => ?_⟩
    rw [T.frame x hx, VerifyNames.mem_writeU8, ite_eq_right]
    rintro rfl
    omega

/-- `memcpy` writes only the `len` bytes at `dst`, whatever it copies there. -/
theorem memcpy_touch {dst src len : UInt64} {s s' : SvmState} {u : Unit}
    (h : memcpy dst src len s = .ok u s') (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    Touch s s' dst.toNat (dst.toNat + len.toNat) := by
  simp only [memcpy, sysMemcpy] at h
  cases h
  exact memcpyLoop_touch dst src len hd len.toNat s (Nat.le_refl _)

/-! ## An opening -/

/-- On a drop of pictures, the first 64 bytes of its pictures account's data, which an opening writes,
do not run off the end of the address space and are not in the drop's 560. -/
def PicsApart (o : OpenArgs) : Prop :=
  o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
    ((AccountView.dataPtr o.pics).toNat + 64 ≤ (AccountView.dataPtr o.drop).toNat ∨
      (AccountView.dataPtr o.drop).toNat + 560 ≤ (AccountView.dataPtr o.pics).toNat))

/-- And are not in the `k` bytes at `lo`. -/
def PicsApartFrom (o : OpenArgs) (lo k : Nat) : Prop :=
  o.count = 0 ∨ (AccountView.dataPtr o.pics).toNat + 64 ≤ lo ∨
    lo + k ≤ (AccountView.dataPtr o.pics).toNat

/-- The header an opening writes to a drop of pictures' account is in its first 64 bytes. -/
theorem picsHeader_touch {p payer : Ptr} {count : UInt64} {s s' : SvmState} {u : Unit}
    (h : (storeU64 p 0 picsMagic >>= fun _ => pubkeyCopy (p + picLoader) payer >>= fun _ =>
        storeU64 p picSum 0 >>= fun _ => storeU8 p picCount count.toUInt8 >>= fun _ =>
        storeU8 p picLoaded 0 >>= fun _ => storeU64 p picOpened 0) s = .ok u s')
    (hp : p.toNat + 64 ≤ 2 ^ 64) : Touch s s' p.toNat (p.toNat + 64) := by
  obtain ⟨_, a1, w1, h⟩ := bind_ok h
  obtain ⟨_, a2, w2, h⟩ := bind_ok h
  obtain ⟨_, a3, w3, h⟩ := bind_ok h
  obtain ⟨_, a4, w4, h⟩ := bind_ok h
  obtain ⟨_, a5, w5, h⟩ := bind_ok h
  have e8 : (p + picLoader).toNat = p.toNat + 8 := by show (p + 8).toNat = _; aw
  obtain ⟨C, -⟩ := pubkeyCopy_run w2 (by omega)
  rw [e8] at C
  exact (((((storeU64_touch w1 (by show _ ≤ (p + 0).toNat; aw) (by show (p + 0).toNat + 8 ≤ _; aw)
    hp).trans (C.mono (by omega) (by omega))).trans
    (storeU64_touch w3 (by show _ ≤ (p + 40).toNat; aw) (by show (p + 40).toNat + 8 ≤ _; aw) hp)).trans
    (storeU8_touch w4 (by show _ ≤ (p + 48).toNat; aw) (by show (p + 48).toNat + 1 ≤ _; aw))).trans
    (storeU8_touch w5 (by show _ ≤ (p + 49).toNat; aw) (by show (p + 49).toNat + 1 ≤ _; aw))).trans
    (storeU64_touch h (by show _ ≤ (p + 56).toNat; aw) (by show (p + 56).toNat + 8 ≤ _; aw) hp)


/-- The opening's record of the cards per pack writes the drop's byte 554 only. -/
theorem cardsStore_frame {d : Ptr} {v : UInt8} {s s' : SvmState} {u : Unit}
    (h : storeU8 d offCards v s = .ok u s') (x : UInt64) (hx : x.toNat ≠ d.toNat + 554)
    (hd : d.toNat + 560 ≤ 2 ^ 64) : s'.mem x = s.mem x := by
  rw [VerifyNames.storeU8_ok h, VerifyNames.mem_writeU8, if_neg]
  intro he
  apply hx
  rw [he]
  show (d + 554).toNat = _
  aw

set_option maxHeartbeats 4000000 in
/-- An opening, step by step. It passed its checks (`OpenChecked`); `isDropAuthority` said yes of the
authority account's address, the drop's and the bump given; then, in the state `s1` that check left,
`isDropAddress` said yes of the collection account's address, for the seeds "coll" (`tagColl`), the
drop's address and the collection's bump given; it had Metaplex Core create the collection
(`coreCreateCollectionSigned`, from some state `t0` to a state `t`); in `t`, the state that call left,
it found the collection to be an account of Core's, with at least 33 bytes of data of which the first
says it is a collection and the next 32 are the authority account's address, and, when no royalty
creators were asked for, `Plain`; and then it wrote the drop's account.

The last two parts are about the two addresses an opening is given in its data, the treasury's and
the creator's, and about the root of the allowlist, which it is given after them. The drop's account
is left holding, at `offTreasury` and at `offCreator`, the 32 bytes that were at `ixTreasury` and at
`ixCreator` of the instruction's data in `t`, the state the call to Core left, which is the state they
are copied from. That assumes that the drop's 560 bytes and the 112 bytes the data begins with do not
wrap around `2^64` and do not overlap. And it is left holding, at `offRoot`, the 32 bytes that were at
`ixRoot` of the data in `t`; that assumes the same of the 144 bytes the data begins with.

Before those, the two lengths: the drop's account is left holding, at `offNameLen` and at `offUriLen`,
the lengths of the two prefixes that the opening checked (`o.nameLen` and `o.uriLen`, each as the one
byte it is).

And last, the collection: the drop's account is left holding, at `offCollection`, the 32 bytes of the
collection account's address as they are in `t`; and those 32 bytes are, in the state the opening ends
in, as they are in `t`. That assumes that the drop's 560 bytes and those 32 do not wrap around `2^64`
and do not overlap. And the other treasuries, their shares and the count of them: the drop's 101 bytes
at `offTreasury2` are left holding the 101 bytes at `ixTreasury2` of the data in `t`; that assumes the
same of the 245 bytes the data begins with. -/
theorem openDrop_run (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 s1 s2 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      (88 ≤ s.stackSp.toNat → VerifyPictures.TookC s s0 88) ∧ (o.count = 0 → s0 = s) ∧
      isDropAuthority (AccountView.keyPtr o.authority) (AccountView.keyPtr o.drop) progId
        (s0.readU8 (ixPtr + 1)) s0 = .ok true s1 ∧
      isDropAddress tagColl (AccountView.keyPtr o.collection) (AccountView.keyPtr o.drop) progId
        (s0.readU8 (ixPtr + ixCollBump)) s1 = .ok true s2 ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      IsCore t (AccountView.ownerPtr o.collection) ∧
      (33 : UInt64) ≤ t.readU64 (o.collection + ABI.accDataLenOffset) ∧
      t.readU8 (AccountView.dataPtr o.collection) = coreKeyCollection ∧
      SameKey t (AccountView.dataPtr o.collection + 1) (AccountView.keyPtr o.authority) ∧
      (o.creators = 0 → Plain t o.collection) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        s'.readU64 (AccountView.dataPtr o.drop + offMagic) = magic ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCap) = o.cap ∧
        s'.readU64 (AccountView.dataPtr o.drop + offPrice) = o.price ∧
        s'.readU64 (AccountView.dataPtr o.drop + offMinted) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCollected) = 0 ∧
        s'.readU32 (AccountView.dataPtr o.drop + offLimit) = o.limit.toUInt32 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStart) = o.start ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStop) = o.stop) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        s'.readU8 (AccountView.dataPtr o.drop + offNameLen) = o.nameLen.toUInt8 ∧
        s'.readU8 (AccountView.dataPtr o.drop + offUriLen) = o.uriLen.toUInt8) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 112 ≤ 2 ^ 64 →
        (ixPtr.toNat + 112 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury) 32
          = t.readBytes (ixPtr + ixTreasury) 32 ∧
        s'.readBytes (AccountView.dataPtr o.drop + offCreator) 32
          = t.readBytes (ixPtr + ixCreator) 32) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 144 ≤ 2 ^ 64 →
        (ixPtr.toNat + 144 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offRoot) 32
          = t.readBytes (ixPtr + ixRoot) 32) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        (AccountView.keyPtr o.collection).toNat + 32 ≤ 2 ^ 64 →
        ((AccountView.keyPtr o.collection).toNat + 32 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ (AccountView.keyPtr o.collection).toNat) →
        PicsApartFrom o (AccountView.keyPtr o.collection).toNat 32 →
        s'.readBytes (AccountView.dataPtr o.drop + offCollection) 32
          = t.readBytes (AccountView.keyPtr o.collection) 32 ∧
        s'.readBytes (AccountView.keyPtr o.collection) 32
          = t.readBytes (AccountView.keyPtr o.collection) 32) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 245 ≤ 2 ^ 64 →
        (ixPtr.toNat + 245 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury2) 101
          = t.readBytes (ixPtr + ixTreasury2) 101) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 345 ≤ 2 ^ 64 →
        (ixPtr.toNat + 345 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offPhase2) 97
          = t.readBytes (ixPtr + ixPhase2) 97) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        s'.readU8 (AccountView.dataPtr o.drop + offPictures) = o.count.toUInt8) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → o.count ≠ 0 → PicsApart o →
        s'.readU64 (AccountView.dataPtr o.pics + 0) = picsMagic ∧
        s'.readU64 (AccountView.dataPtr o.pics + picSum) = 0 ∧
        s'.readU8 (AccountView.dataPtr o.pics + picCount) = o.count.toUInt8 ∧
        s'.readU8 (AccountView.dataPtr o.pics + picLoaded) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.pics + picOpened) = 0 ∧
        ((AccountView.keyPtr o.payer).toNat + 32 ≤ 2 ^ 64 →
          ((AccountView.keyPtr o.payer).toNat + 32 ≤ (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ (AccountView.keyPtr o.payer).toNat) →
          PicsApartFrom o (AccountView.keyPtr o.payer).toNat 32 →
          s'.readBytes (AccountView.dataPtr o.pics + picLoader) 32
            = t.readBytes (AccountView.keyPtr o.payer) 32)) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 347 ≤ 2 ^ 64 →
        (ixPtr.toNat + 347 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        PicsApartFrom o ixPtr.toNat 347 →
        s'.readU8 (AccountView.dataPtr o.drop + offCards) = t.readU8 (ixPtr + ixCards)) := by
  unfold openDrop at h
  obtain ⟨o, s0, h1, h⟩ := bind_ok h
  have hT0 : 88 ≤ s.stackSp.toNat → VerifyPictures.TookC s s0 88 := fun hsp =>
    (VerifyPictures.openChecks_took h1 hsp).1
  obtain ⟨hk0, ho⟩ := openChecks_ok _ _ _ _ _ _ _ _ h1
  have hs00 : o.count = 0 → s0 = s := fun h0 => by
    rcases hk0 with ⟨-, -, e⟩ | ⟨h0', -⟩
    · exact e
    · exact absurd h0 h0'
  clear h1 hk0
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨collBump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨royalty, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  -- the authority named is the drop's own
  obtain ⟨yes, s1, hauth, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hyes, rfl⟩ := require_ok' h2
  rw [hyes] at hauth
  -- and so is the collection
  obtain ⟨yesc, sc, hcoll, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hyesc, rfl⟩ := require_ok' h2
  rw [hyesc] at hcoll
  -- anything sent to the collection's address beforehand goes to the payer
  obtain ⟨stray, s2, _, h⟩ := bind_ok h
  obtain ⟨s2, _, h⟩ := when_ok h
  -- the call to Metaplex Core
  obtain ⟨data, s2, _, h⟩ := bind_ok h      -- room for the instruction's data
  obtain ⟨dataLen, s3, _, h⟩ := bind_ok h   -- the data
  obtain ⟨accs, s4, _, h⟩ := bind_ok h      -- room for the five accounts
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, t0, _, h⟩ := bind_ok h
  obtain ⟨_, t, hcall, h⟩ := bind_ok h
  -- what it made
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨clen, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hclen, rfl⟩ := require_ok' h1
  obtain ⟨k, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := readDataU8_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hkey, rfl⟩ := require_ok' h1
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsame⟩ := pubkeyEq_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hsb, rfl⟩ := require_ok' h1
  obtain ⟨t1, hplain, h⟩ := when_ok h
  have hpl : o.creators = 0 → Plain t o.collection := by
    intro hz
    rcases hplain with ⟨hf, -⟩ | ⟨-, hp⟩
    · rw [hz] at hf; cases hf
    · exact (checkPlain_ok hp).2
  -- that check, when it is made, only reads
  have ht1 : t = t1 := by
    rcases hplain with ⟨-, e⟩ | ⟨-, hp⟩
    · exact e
    · exact (checkPlain_ok hp).1
  subst ht1
  clear hplain
  -- the writes to the drop's account
  obtain ⟨_, c1, hc1, h⟩ := bind_ok h  -- the treasury's address
  obtain ⟨_, cs, hcs, h⟩ := bind_ok h  -- the other treasuries, their shares and how many
  obtain ⟨_, cp, hcp, h⟩ := bind_ok h  -- the other phases and how many
  obtain ⟨_, c2, hc2, h⟩ := bind_ok h  -- the creator's
  obtain ⟨_, cr, hcr, h⟩ := bind_ok h  -- the root of the allowlist
  obtain ⟨_, c3, hc3, h⟩ := bind_ok h  -- the collection's
  obtain ⟨_, c4, hm1, h⟩ := bind_ok h  -- the name prefix
  obtain ⟨_, c5, hm2, h⟩ := bind_ok h  -- the URI prefix
  obtain ⟨_, c6, hb1, h⟩ := bind_ok h  -- the bump
  obtain ⟨_, c7, hb2, h⟩ := bind_ok h  -- the name's length
  obtain ⟨_, c8, hb3, h⟩ := bind_ok h  -- the URI's
  obtain ⟨_, s2, hL, h⟩ := bind_ok h -- the limit per wallet
  obtain ⟨_, sa, hA, h⟩ := bind_ok h -- the start
  obtain ⟨_, sb0, hB, h⟩ := bind_ok h -- the stop
  obtain ⟨_, sp8, hP8, h⟩ := bind_ok h -- how many pictures
  obtain ⟨sbx, hpics, h⟩ := when6_ok h -- and on a drop of pictures, its pictures account
  obtain ⟨kb, sk, hk1, h⟩ := bind_ok h -- and the cards per pack
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk1
  obtain ⟨_, sb, hk2, h⟩ := bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  -- what the writes of the pictures change: the drop's byte 553, and on a drop of pictures the first
  -- 64 bytes of its pictures account's data
  have PF : (AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
      ∀ x : UInt64, x.toNat ≠ (AccountView.dataPtr o.drop).toNat + 553 →
      x.toNat ≠ (AccountView.dataPtr o.drop).toNat + 554 →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) → sb.mem x = sb0.mem x := by
    intro hd hpa x hx1 hx4 hx2
    rw [cardsStore_frame hk2 x hx4 hd]
    have T8 : Touch sb0 sp8 ((AccountView.dataPtr o.drop).toNat + 553)
        ((AccountView.dataPtr o.drop).toNat + 554) :=
      storeU8_touch hP8 (by show _ ≤ (AccountView.dataPtr o.drop + 553).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 553).toNat + 1 ≤ _; aw)
    refine Eq.trans ?_ (T8.frame x (by omega))
    by_cases hc : (o.count != 0) = true
    · rw [if_pos hc] at hpics
      have h0 : o.count ≠ 0 := by simpa using hc
      rcases hpa with hpa | ⟨hp64, -⟩
      · exact absurd hpa h0
      rcases hx2 with hx2 | hx2
      · exact absurd hx2 h0
      exact (picsHeader_touch hpics hp64).frame x hx2
    · rw [if_neg hc] at hpics
      obtain ⟨-, rfl⟩ := pure_ok' hpics
      rfl
  have PFd : (AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
      ∀ x : UInt64, (AccountView.dataPtr o.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr o.drop).toNat + 560 →
      x.toNat ≠ (AccountView.dataPtr o.drop).toNat + 553 →
      x.toNat ≠ (AccountView.dataPtr o.drop).toNat + 554 → sb.mem x = sb0.mem x := by
    intro hd hpa x h1 h2 h3 h4
    refine PF hd hpa x h3 h4 ?_
    rcases hpa with hpa | ⟨-, hpa⟩
    · exact Or.inl hpa
    · right; omega
  refine ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, hT0, hs00, hauth, hcoll, hcall, hck hcb,
    by simpa using hclen, ?_, hsame hsb, hpl, fun hd288 hpa => ?_, fun hd288 hpa => ?_, ?_⟩
  · have e : o.collection + (ABI.accDataOffset + 0) = AccountView.dataPtr o.collection := by
      show o.collection + (ABI.accDataOffset + 0) = o.collection + ABI.accDataOffset
      rw [UInt64.add_zero]
    rw [← e]
    simpa using hkey
  · -- each of these is read back through the writes that came after it, none of which is where it is
    have XA : Touch s2 sa ((AccountView.dataPtr o.drop).toNat + 272)
        ((AccountView.dataPtr o.drop).toNat + 280) :=
      storeU64_touch hA (by show _ ≤ (AccountView.dataPtr o.drop + 272).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 272).toNat + 8 ≤ _; aw) (by omega)
    have XB : Touch sa sb0 ((AccountView.dataPtr o.drop).toNat + 280)
        ((AccountView.dataPtr o.drop).toNat + 288) :=
      storeU64_touch hB (by show _ ≤ (AccountView.dataPtr o.drop + 280).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 280).toNat + 8 ≤ _; aw) (by omega)
    have X3 : Touch sb s3 (AccountView.dataPtr o.drop).toNat ((AccountView.dataPtr o.drop).toNat + 8) :=
      storeU64_touch h3 (by show _ ≤ (AccountView.dataPtr o.drop + 0).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 0).toNat + 8 ≤ _; aw) (by omega)
    have X4 : Touch s3 s4 ((AccountView.dataPtr o.drop).toNat + 16)
        ((AccountView.dataPtr o.drop).toNat + 24) :=
      storeU64_touch h4 (by show _ ≤ (AccountView.dataPtr o.drop + 16).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 16).toNat + 8 ≤ _; aw) (by omega)
    have X5 : Touch s4 s5 ((AccountView.dataPtr o.drop).toNat + 24)
        ((AccountView.dataPtr o.drop).toNat + 32) :=
      storeU64_touch h5 (by show _ ≤ (AccountView.dataPtr o.drop + 24).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 24).toNat + 8 ≤ _; aw) (by omega)
    have X6 : Touch s5 s6 ((AccountView.dataPtr o.drop).toNat + 32)
        ((AccountView.dataPtr o.drop).toNat + 40) :=
      storeU64_touch h6 (by show _ ≤ (AccountView.dataPtr o.drop + 32).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 32).toNat + 8 ≤ _; aw) (by omega)
    have X7 : Touch s6 s' ((AccountView.dataPtr o.drop).toNat + 40)
        ((AccountView.dataPtr o.drop).toNat + 48) :=
      storeU64_touch h (by show _ ≤ (AccountView.dataPtr o.drop + 40).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 40).toNat + 8 ≤ _; aw) (by omega)
    have e12 : (AccountView.dataPtr o.drop + offLimit).toNat = (AccountView.dataPtr o.drop).toNat + 12 := by
      show (AccountView.dataPtr o.drop + 12).toNat = _; aw
    have e272 : (AccountView.dataPtr o.drop + offStart).toNat
        = (AccountView.dataPtr o.drop).toNat + 272 := by
      show (AccountView.dataPtr o.drop + 272).toNat = _; aw
    have e280 : (AccountView.dataPtr o.drop + offStop).toNat
        = (AccountView.dataPtr o.drop).toNat + 280 := by
      show (AccountView.dataPtr o.drop + 280).toNat = _; aw
    have X37 : Touch sb s' (AccountView.dataPtr o.drop).toNat
        ((AccountView.dataPtr o.drop).toNat + 48) :=
      ((((X3.mono (by omega) (by omega)).trans (X4.mono (by omega) (by omega))).trans
        (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))).trans
        (X7.mono (by omega) (by omega))
    have e0 : (AccountView.dataPtr o.drop + offMagic).toNat = (AccountView.dataPtr o.drop).toNat := by
      show (AccountView.dataPtr o.drop + 0).toNat = _; aw
    have e16 : (AccountView.dataPtr o.drop + offCap).toNat
        = (AccountView.dataPtr o.drop).toNat + 16 := by
      show (AccountView.dataPtr o.drop + 16).toNat = _; aw
    have e24 : (AccountView.dataPtr o.drop + offPrice).toNat
        = (AccountView.dataPtr o.drop).toNat + 24 := by
      show (AccountView.dataPtr o.drop + 24).toNat = _; aw
    have e32 : (AccountView.dataPtr o.drop + offMinted).toNat
        = (AccountView.dataPtr o.drop).toNat + 32 := by
      show (AccountView.dataPtr o.drop + 32).toNat = _; aw
    have e40 : (AccountView.dataPtr o.drop + offCollected).toNat
        = (AccountView.dataPtr o.drop).toNat + 40 := by
      show (AccountView.dataPtr o.drop + 40).toNat = _; aw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (X7.readU64 (by omega) (by omega)).trans <| (X6.readU64 (by omega) (by omega)).trans <|
        (X5.readU64 (by omega) (by omega)).trans <| (X4.readU64 (by omega) (by omega)).trans
        (storeU64_read h3 (by omega))
    · exact (X7.readU64 (by omega) (by omega)).trans <| (X6.readU64 (by omega) (by omega)).trans <|
        (X5.readU64 (by omega) (by omega)).trans (storeU64_read h4 (by omega))
    · exact (X7.readU64 (by omega) (by omega)).trans <| (X6.readU64 (by omega) (by omega)).trans
        (storeU64_read h5 (by omega))
    · exact (X7.readU64 (by omega) (by omega)).trans (storeU64_read h6 (by omega))
    · exact storeU64_read h (by omega)
    · exact (X7.readU32 (by omega) (by omega)).trans <| (X6.readU32 (by omega) (by omega)).trans <|
        (X5.readU32 (by omega) (by omega)).trans <| (X4.readU32 (by omega) (by omega)).trans <|
        (X3.readU32 (by omega) (by omega)).trans <|
        (readU32_congr (by omega) fun x h1 h2 => PFd hd288 hpa x (by omega) (by omega) (by omega) (by omega)).trans
        <| (XB.readU32 (by omega) (by omega)).trans <|
        (XA.readU32 (by omega) (by omega)).trans (storeU32_read hL (by omega))
    · exact (X37.readU64 (by omega) (by omega)).trans <|
        (readU64_congr (by omega) fun x h1 h2 => PFd hd288 hpa x (by omega) (by omega) (by omega) (by omega)).trans
        <| (XB.readU64 (by omega) (by omega)).trans (storeU64_read hA (by omega))
    · exact (X37.readU64 (by omega) (by omega)).trans <|
        (readU64_congr (by omega) fun x h1 h2 => PFd hd288 hpa x (by omega) (by omega) (by omega) (by omega)).trans
        (storeU64_read hB (by omega))
  · -- the two lengths, bytes 9 and 10 of the drop's data: what is written after them is the limit,
    -- the start, the stop and the five counts, at bytes 12 to 16, 272 to 288, 0 to 8 and 16 to 48
    generalize AccountView.dataPtr o.drop = d at *
    have e9 : (d + offNameLen).toNat = d.toNat + 9 := by show (d + 9).toNat = _; aw
    have e10 : (d + offUriLen).toNat = d.toNat + 10 := by show (d + 10).toNat = _; aw
    have Y3 : Touch c7 c8 (d.toNat + 10) (d.toNat + 11) :=
      storeU8_touch hb3 (by omega) (by omega)
    have YL : Touch c8 s2 (d.toNat + 12) (d.toNat + 16) :=
      storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
        (by omega)
    have YT : Touch s2 sb0 (d.toNat + 272) (d.toNat + 288) :=
      (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
        (by omega)).trans
      (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
        (by omega))
    have Y0 : Touch sb s3 d.toNat (d.toNat + 8) :=
      storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
        (by omega)
    have YC : Touch s3 s' (d.toNat + 16) (d.toNat + 48) :=
      (((storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
          (by omega)).trans
        (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
          (by omega))
    -- so bytes 8 to 12 are, at the end, as the write of the URI's length left them
    have hrest : ∀ x : UInt64, d.toNat + 8 ≤ x.toNat → x.toNat < d.toNat + 12 →
        s'.mem x = c8.mem x := fun x h1 h2 =>
      (YC.frame x (by omega)).trans <| (Y0.frame x (by omega)).trans <|
        (PFd hd288 hpa x (by omega) (by omega) (by omega) (by omega)).trans <|
        (YT.frame x (by omega)).trans (YL.frame x (by omega))
    have w9 : c7.mem (d + offNameLen) = o.nameLen.toUInt8 := by
      rw [VerifyNames.storeU8_ok hb2, VerifyNames.mem_writeU8, ite_eq_left rfl]
    have w10 : c8.mem (d + offUriLen) = o.uriLen.toUInt8 := by
      rw [VerifyNames.storeU8_ok hb3, VerifyNames.mem_writeU8, ite_eq_left rfl]
    exact ⟨(hrest _ (by omega) (by omega)).trans ((Y3.frame _ (by omega)).trans w9),
      (hrest _ (by omega) (by omega)).trans w10⟩
  · -- the three addresses, read back through everything written after them: the writes that follow
    -- are to bytes 0 to 48 and 80 to 288 of the drop's data, and they are at 48 to 80 and 288 to 453
    generalize hdd : AccountView.dataPtr o.drop = d at *
    have hn := ho.name_fits
    have hu := ho.uri_fits
    -- everything after the four copies leaves bytes 48 to 80 and 288 to 560 as they were
    have G : (d.toNat + 560 ≤ 2 ^ 64) → PicsApart o → ∀ x : UInt64,
        ((d.toNat + 48 ≤ x.toNat ∧ x.toNat < d.toNat + 80) ∨
          (d.toNat + 288 ≤ x.toNat ∧ x.toNat < d.toNat + 553)) →
        s'.mem x = cr.mem x := by
      intro hd352 hpa x hx
      have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
      have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
      have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
      obtain ⟨C3, -⟩ := pubkeyCopy_run hc3 (by omega)
      have M1 := memcpy_touch hm1 (by omega)
      have M2 := memcpy_touch hm2 (by omega)
      rw [e80] at C3
      rw [e112] at M1
      rw [e144] at M2
      have H1 : Touch cr c5 (d.toNat + 80) (d.toNat + 288) :=
        ((C3.mono (by omega) (by omega)).trans (M1.mono (by omega) (by omega))).trans
          (M2.mono (by omega) (by omega))
      have L1 : Touch c5 s2 d.toNat (d.toNat + 48) :=
        (((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
          (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
          (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
            (by show (d + 10).toNat + 1 ≤ _; aw))).trans
          (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
            (by omega))
      have H2 : Touch s2 sb0 (d.toNat + 80) (d.toNat + 288) :=
        (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
          (by omega)).trans
        (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
          (by omega))
      have L2 : Touch sb s' d.toNat (d.toNat + 48) :=
        ((((storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
          (by omega)).trans
        (storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
          (by omega))
      exact (L2.frame x (by omega)).trans <|
        (PFd hd352 hpa x (by omega) (by omega) (by omega) (by omega)).trans <| (H2.frame x (by omega)).trans <|
        (L1.frame x (by omega)).trans (H1.frame x (by omega))
    -- and each copy writes only its own 32 bytes
    have K : (d.toNat + 560 ≤ 2 ^ 64) → Touch t c1 (d.toNat + 48) (d.toNat + 80) ∧
        Touch c1 cs (d.toNat + 352) (d.toNat + 453) ∧ Touch cs cp (d.toNat + 456) (d.toNat + 553) ∧
        Touch cp c2 (d.toNat + 288) (d.toNat + 320) ∧ Touch c2 cr (d.toNat + 320) (d.toNat + 352) := by
      intro hd352
      have e48 : (d + offTreasury).toNat = d.toNat + 48 := by show (d + 48).toNat = _; aw
      have e352 : (d + offTreasury2).toNat = d.toNat + 352 := by show (d + 352).toNat = _; aw
      have e288 : (d + offCreator).toNat = d.toNat + 288 := by show (d + 288).toNat = _; aw
      have e320 : (d + offRoot).toNat = d.toNat + 320 := by show (d + 320).toNat = _; aw
      obtain ⟨C1, -⟩ := pubkeyCopy_run hc1 (by omega)
      have e101 : (101 : UInt64).toNat = 101 := rfl
      have CS := memcpy_touch hcs (by rw [e352, e101]; omega)
      rw [e101] at CS
      have e456 : (d + offPhase2).toNat = d.toNat + 456 := by show (d + 456).toNat = _; aw
      have e97 : (97 : UInt64).toNat = 97 := rfl
      have CP := memcpy_touch hcp (by rw [e456, e97]; omega)
      rw [e97, e456] at CP
      obtain ⟨C2, -⟩ := pubkeyCopy_run hc2 (by omega)
      obtain ⟨CR, -⟩ := pubkeyCopy_run hcr (by omega)
      rw [e48] at C1
      rw [e352] at CS
      rw [e288] at C2
      rw [e320] at CR
      exact ⟨C1, CS, CP, C2, CR⟩
    -- and what is written after the copy of the collection's address leaves bytes 80 to 112 alone,
    -- and everything outside the drop's data: the two prefixes are at 112 to 272, and the rest at 0
    -- to 48 and 272 to 288
    have GC : (d.toNat + 560 ≤ 2 ^ 64) → PicsApart o → ∀ x : UInt64,
        ((d.toNat + 80 ≤ x.toNat ∧ x.toNat < d.toNat + 112) ∨
          ((x.toNat < d.toNat ∨ d.toNat + 560 ≤ x.toNat) ∧
            (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
              (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat))) →
        s'.mem x = c3.mem x := by
      intro hd352 hpa x hx
      have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
      have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
      have M1 := memcpy_touch hm1 (by omega)
      have M2 := memcpy_touch hm2 (by omega)
      rw [e112] at M1
      rw [e144] at M2
      have L1 : Touch c5 s2 d.toNat (d.toNat + 48) :=
        (((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
          (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
          (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
            (by show (d + 10).toNat + 1 ≤ _; aw))).trans
          (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
            (by omega))
      have H2 : Touch s2 sb0 (d.toNat + 272) (d.toNat + 288) :=
        (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
          (by omega)).trans
        (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
          (by omega))
      have L2 : Touch sb s' d.toNat (d.toNat + 48) :=
        ((((storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
          (by omega)).trans
        (storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
          (by omega))
      have hpf : sb.mem x = sb0.mem x := by
        rcases hx with hx | ⟨hx1, hx2⟩
        · exact PFd hd352 hpa x (by omega) (by omega) (by omega) (by omega)
        · exact PF hd352 hpa x (by omega) (by omega) hx2
      exact (L2.frame x (by omega)).trans <| hpf.trans <| (H2.frame x (by omega)).trans <|
        (L1.frame x (by omega)).trans <| (M2.frame x (by omega)).trans (M1.frame x (by omega))
    -- what is written after the writes of the pictures: the five counts, bytes 0 to 48
    have L2' : (d.toNat + 560 ≤ 2 ^ 64) → Touch sb s' d.toNat (d.toNat + 48) := fun hd352 =>
      ((((storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
        (by omega)).trans
      (storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
        (by omega))).trans
      (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
        (by omega))).trans
      (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
        (by omega))).trans
      (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
        (by omega))
    -- and from the call to the writes of the pictures, only the drop's data is written
    have TD : (d.toNat + 560 ≤ 2 ^ 64) → Touch t sp8 d.toNat (d.toNat + 560) := by
      intro hd352
      obtain ⟨C1, CS, CP, C2, CR⟩ := K hd352
      have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
      have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
      have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
      obtain ⟨C3, -⟩ := pubkeyCopy_run hc3 (by omega)
      have M1 := memcpy_touch hm1 (by omega)
      have M2 := memcpy_touch hm2 (by omega)
      rw [e80] at C3
      rw [e112] at M1
      rw [e144] at M2
      exact ((((((((((((((C1.mono (by omega) (by omega)).trans (CS.mono (by omega) (by omega))).trans
        (CP.mono (by omega) (by omega))).trans (C2.mono (by omega) (by omega))).trans
        (CR.mono (by omega) (by omega))).trans (C3.mono (by omega) (by omega))).trans
        (M1.mono (by omega) (by omega))).trans (M2.mono (by omega) (by omega))).trans
        (storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw))).trans
        (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
        (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw) (by show (d + 10).toNat + 1 ≤ _; aw))).trans
        (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU8_touch hP8 (by show _ ≤ (d + 553).toNat; aw) (by show (d + 553).toNat + 1 ≤ _; aw))
    have w553 : sp8.mem (d + offPictures) = o.count.toUInt8 := by
      rw [VerifyNames.storeU8_ok hP8, VerifyNames.mem_writeU8, ite_eq_left rfl]
    clear hm1 hm2 hb1 hb2 hb3 hL hA hB h3 h4 h5 h6 h
    refine ⟨fun hd352 hpa hix hdis => ?_, fun hd352 hpa hix hdis => ?_,
      fun hd352 hpa hkey hdis hkp => ?_, fun hd352 hpa hix hdis => ?_, fun hd352 hpa hix hdis => ?_,
      fun hd352 hpa => ?_, fun hd352 h0 hpa => ?_, fun hd352 hpa hix hdis hkp => ?_⟩
    · obtain ⟨C1, CS, CP, C2, CR⟩ := K hd352
      have e48 : (d + offTreasury).toNat = d.toNat + 48 := by show (d + 48).toNat = _; aw
      have e288 : (d + offCreator).toNat = d.toNat + 288 := by show (d + 288).toNat = _; aw
      have i48 : (ixPtr + ixTreasury).toNat = ixPtr.toNat + 48 := by show (ixPtr + 48).toNat = _; aw
      have i80 : (ixPtr + ixCreator).toNat = ixPtr.toNat + 80 := by show (ixPtr + 80).toNat = _; aw
      have B1 := (pubkeyCopy_run hc1 (by omega)).2
      have B2 := (pubkeyCopy_run hc2 (by omega)).2
      refine ⟨?_, ?_⟩
      · rw [← B1 (by omega) (by omega)]
        exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
          (G hd352 hpa x (by omega)).trans <| (CR.frame x (by omega)).trans <| (C2.frame x (by omega)).trans
            <| (CP.frame x (by omega)).trans (CS.frame x (by omega))
      · exact ((VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
            (G hd352 hpa x (by omega)).trans (CR.frame x (by omega))).trans
          (B2 (by omega) (by omega))).trans
          (VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
            (CP.frame x (by omega)).trans <| (CS.frame x (by omega)).trans (C1.frame x (by omega)))
    · obtain ⟨C1, CS, CP, C2, CR⟩ := K hd352
      have e320 : (d + offRoot).toNat = d.toNat + 320 := by show (d + 320).toNat = _; aw
      have i112 : (ixPtr + ixRoot).toNat = ixPtr.toNat + 112 := by show (ixPtr + 112).toNat = _; aw
      have BR := (pubkeyCopy_run hcr (by omega)).2
      exact ((VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => G hd352 hpa x (by omega)).trans
          (BR (by omega) (by omega))).trans
        (VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
          (C2.frame x (by omega)).trans <| (CP.frame x (by omega)).trans <|
            (CS.frame x (by omega)).trans (C1.frame x (by omega)))
    · -- the collection's address: copied after the other four, which are written to the drop's data
      obtain ⟨C1, CS, CP, C2, CR⟩ := K hd352
      have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
      obtain ⟨C3, B3⟩ := pubkeyCopy_run hc3 (by omega)
      rw [e80] at C3
      have hpre : cr.readBytes (AccountView.keyPtr o.collection) 32
          = t.readBytes (AccountView.keyPtr o.collection) 32 :=
        VerifyNames.readBytes_eq_of_mem_eq hkey fun x h1 h2 =>
          (CR.frame x (by omega)).trans <| (C2.frame x (by omega)).trans <|
            (CP.frame x (by omega)).trans <| (CS.frame x (by omega)).trans (C1.frame x (by omega))
      have hgk : ∀ x : UInt64, (AccountView.keyPtr o.collection).toNat ≤ x.toNat →
          x.toNat < (AccountView.keyPtr o.collection).toNat + 32 → s'.mem x = c3.mem x :=
        fun x h1 h2 => GC hd352 hpa x (Or.inr ⟨by omega, by
          rcases hkp with h0 | h0 | h0
          · exact Or.inl h0
          · right; right; omega
          · right; left; omega⟩)
      refine ⟨?_, ?_⟩
      · exact ((VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
            GC hd352 hpa x (by omega)).trans (B3 hkey (by omega))).trans hpre
      · exact (VerifyNames.readBytes_eq_of_mem_eq hkey fun x h1 h2 =>
          (hgk x h1 h2).trans (C3.frame x (by omega))).trans hpre
    · -- the other treasuries, their shares and how many: copied as they are, and written over by
      -- nothing after
      obtain ⟨C1, CS, CP, C2, CR⟩ := K hd352
      have e352 : (d + offTreasury2).toNat = d.toNat + 352 := by show (d + 352).toNat = _; aw
      have i144 : (ixPtr + ixTreasury2).toNat = ixPtr.toNat + 144 := by
        show (ixPtr + 144).toNat = _; aw
      have e101 : (101 : UInt64).toNat = 101 := rfl
      have W := VerifyNames.memcpy_ok hcs (by rw [e352, e101]; omega) (by rw [i144, e101]; omega)
        (by rw [e352, i144, e101]; omega)
      have hb := W.bytes
      rw [VerifyNames.readBytes_length, e101] at hb
      refine (VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
        (G hd352 hpa x (by omega)).trans <| (CR.frame x (by omega)).trans <| (C2.frame x (by omega)).trans
          (CP.frame x (by omega))).trans
        (hb.trans ?_)
      exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => C1.frame x (by omega)
    · -- the other phases and how many: copied as they are, and written over by nothing after
      obtain ⟨C1, CS, CP, C2, CR⟩ := K hd352
      have e456 : (d + offPhase2).toNat = d.toNat + 456 := by show (d + 456).toNat = _; aw
      have i248 : (ixPtr + ixPhase2).toNat = ixPtr.toNat + 248 := by
        show (ixPtr + 248).toNat = _; aw
      have e97 : (97 : UInt64).toNat = 97 := rfl
      have W := VerifyNames.memcpy_ok hcp (by rw [e456, e97]; omega) (by rw [i248, e97]; omega)
        (by rw [e456, i248, e97]; omega)
      have hb := W.bytes
      rw [VerifyNames.readBytes_length, e97] at hb
      refine (VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
        (G hd352 hpa x (by omega)).trans <| (CR.frame x (by omega)).trans (C2.frame x (by omega))).trans
        (hb.trans ?_)
      exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
        (CS.frame x (by omega)).trans (C1.frame x (by omega))
    · -- how many pictures: written after the phases, and over by nothing but the counts after
      have hpa0 := hpa
      unfold PicsApart at hpa
      rw [hdd] at hpa
      have e553 : (d + offPictures).toNat = d.toNat + 553 := by show (d + 553).toNat = _; aw
      show s'.mem (d + offPictures) = _
      have hsb : sb.mem (d + offPictures) = sp8.mem (d + offPictures) := by
        rw [cardsStore_frame hk2 _ (by omega) hd352]
        by_cases hc : (o.count != 0) = true
        · rw [if_pos hc] at hpics
          rcases hpa with h0 | ⟨hp64, hpa'⟩
          · exact absurd h0 (by simpa using hc)
          · exact (picsHeader_touch hpics hp64).frame (d + offPictures) (by omega)
        · rw [if_neg hc] at hpics
          obtain ⟨-, rfl⟩ := pure_ok' hpics
          rfl
      rw [(L2' hd352).frame (d + offPictures) (by omega), hsb]
      exact w553
    · -- the header of a drop of pictures' account
      unfold PicsApart at hpa
      rw [hdd] at hpa
      have hc : (o.count != 0) = true := by simpa using h0
      rw [if_pos hc] at hpics
      rcases hpa with hpa | ⟨hp64, hpa⟩
      · exact absurd hpa h0
      generalize hp : AccountView.dataPtr o.pics = q at *
      obtain ⟨_, a1, w1, hq⟩ := bind_ok hpics
      obtain ⟨_, a2, w2, hq⟩ := bind_ok hq
      obtain ⟨_, a3, w3, hq⟩ := bind_ok hq
      obtain ⟨_, a4, w4, hq⟩ := bind_ok hq
      obtain ⟨_, a5, w5, w6⟩ := bind_ok hq
      have e8 : (q + picLoader).toNat = q.toNat + 8 := by show (q + 8).toNat = _; aw
      have e40 : (q + picSum).toNat = q.toNat + 40 := by show (q + 40).toNat = _; aw
      have e48 : (q + picCount).toNat = q.toNat + 48 := by show (q + 48).toNat = _; aw
      have e49 : (q + picLoaded).toNat = q.toNat + 49 := by show (q + 49).toNat = _; aw
      have e0 : (q + 0).toNat = q.toNat := by aw
      obtain ⟨C, B⟩ := pubkeyCopy_run w2 (by omega)
      rw [e8] at C
      have T3 : Touch a2 a3 (q.toNat + 40) (q.toNat + 48) :=
        storeU64_touch w3 (by omega) (by omega) (by omega)
      have T4 : Touch a3 a4 (q.toNat + 48) (q.toNat + 49) := storeU8_touch w4 (by omega) (by omega)
      have e56 : (q + picOpened).toNat = q.toNat + 56 := by show (q + 56).toNat = _; aw
      have T6 : Touch a5 sbx (q.toNat + 56) (q.toNat + 64) :=
        storeU64_touch w6 (by omega) (by omega) (by omega)
      have T5 : Touch a4 sbx (q.toNat + 49) (q.toNat + 64) :=
        (storeU8_touch w5 (lo := q.toNat + 49) (hi := q.toNat + 64) (by omega) (by omega)).trans
          (T6.mono (by omega) (by omega))
      have CC : ∀ x : UInt64, q.toNat ≤ x.toNat → x.toNat < q.toNat + 64 → sb.mem x = sbx.mem x :=
        fun x h1 h2 => cardsStore_frame hk2 x (by omega) hd352
      have L := L2' hd352
      refine ⟨?_, ?_, ?_, ?_, ?_, fun hk1 hk2 hk3 => ?_⟩
      · rw [L.readU64 (a := q + 0) (by omega) (by omega),
          readU64_congr (s := sb) (t := sbx) (by omega) fun x h1 h2 => CC x (by omega) (by omega),
          T5.readU64 (a := q + 0) (by omega) (by omega),
          T4.readU64 (a := q + 0) (by omega) (by omega), T3.readU64 (a := q + 0) (by omega) (by omega),
          C.readU64 (a := q + 0) (by omega) (by omega)]
        exact storeU64_read w1 (by omega)
      · rw [L.readU64 (a := q + picSum) (by omega) (by omega),
          readU64_congr (s := sb) (t := sbx) (by omega) fun x h1 h2 => CC x (by omega) (by omega),
          T5.readU64 (a := q + picSum) (by omega) (by omega),
          T4.readU64 (a := q + picSum) (by omega) (by omega)]
        exact storeU64_read w3 (by omega)
      · show s'.mem (q + picCount) = _
        rw [L.frame (q + picCount) (by omega), CC _ (by omega) (by omega),
          T5.frame (q + picCount) (by omega),
          VerifyNames.storeU8_ok w4, VerifyNames.mem_writeU8, ite_eq_left rfl]
      · show s'.mem (q + picLoaded) = _
        rw [L.frame (q + picLoaded) (by omega), CC _ (by omega) (by omega),
          T6.frame (q + picLoaded) (by omega), VerifyNames.storeU8_ok w5, VerifyNames.mem_writeU8,
          ite_eq_left rfl]
      · rw [L.readU64 (a := q + picOpened) (by omega) (by omega),
          readU64_congr (s := sb) (t := sbx) (by omega) fun x h1 h2 => CC x (by omega) (by omega)]
        exact storeU64_read w6 (by omega)
      · unfold PicsApartFrom at hk3
        rw [hp] at hk3
        have hk : (AccountView.keyPtr o.payer).toNat + 32 ≤ q.toNat ∨
            q.toNat + 64 ≤ (AccountView.keyPtr o.payer).toNat := by
          rcases hk3 with h0' | h0' | h0'
          · exact absurd h0' h0
          · right; omega
          · left; omega
        calc s'.readBytes (q + picLoader) 32
            = a2.readBytes (q + picLoader) 32 :=
              VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
                (L.frame x (by omega)).trans <| (CC x (by omega) (by omega)).trans <|
                  (T5.frame x (by omega)).trans <|
                  (T4.frame x (by omega)).trans (T3.frame x (by omega))
          _ = a1.readBytes (AccountView.keyPtr o.payer) 32 := B hk1 (by omega)
          _ = t.readBytes (AccountView.keyPtr o.payer) 32 :=
              VerifyNames.readBytes_eq_of_mem_eq hk1 fun x h1 h2 =>
                ((storeU64_touch (lo := q.toNat) (hi := q.toNat + 64) w1 (by omega) (by omega)
                  hp64).frame x (by omega)).trans <|
                  ((TD hd352).frame x (by omega))
    · -- the cards per pack: byte 554, written after the pictures, from byte 346 of the instruction's
      -- data, which nothing written since the call is at
      unfold PicsApart at hpa
      rw [hdd] at hpa
      unfold PicsApartFrom at hkp
      have e554 : (d + offCards).toNat = d.toNat + 554 := by show (d + 554).toNat = _; aw
      have i346 : (ixPtr + ixCards).toNat = ixPtr.toNat + 346 := by show (ixPtr + 346).toNat = _; aw
      show s'.mem (d + offCards) = t.mem (ixPtr + ixCards)
      rw [(L2' hd352).frame (d + offCards) (by omega), VerifyNames.storeU8_ok hk2,
        VerifyNames.mem_writeU8, ite_eq_left rfl]
      show sbx.mem (ixPtr + ixCards) = _
      have hx : sbx.mem (ixPtr + ixCards) = sp8.mem (ixPtr + ixCards) := by
        by_cases hc : (o.count != 0) = true
        · rw [if_pos hc] at hpics
          rcases hpa with h0 | ⟨hp64, -⟩
          · exact absurd h0 (by simpa using hc)
          · refine (picsHeader_touch hpics hp64).frame _ ?_
            rcases hkp with h0 | h0 | h0
            · exact absurd h0 (by simpa using hc)
            · omega
            · omega
        · rw [if_neg hc] at hpics
          obtain ⟨-, rfl⟩ := pure_ok' hpics
          rfl
      rw [hx, (TD hd352).frame _ (by omega)]

/-- An opening that goes through passed every check, and left the drop's account marked open, with the
cap, the price, the limit per wallet, the start and the stop it was given, nothing minted and nothing
collected. The start and the stop are bytes 272 to 288 of the account's data, so what is assumed of it
is that its first 288 bytes do not run off the end of the address space. -/
theorem openDrop_ok (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        s'.readU64 (AccountView.dataPtr o.drop + offMagic) = magic ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCap) = o.cap ∧
        s'.readU64 (AccountView.dataPtr o.drop + offPrice) = o.price ∧
        s'.readU64 (AccountView.dataPtr o.drop + offMinted) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCollected) = 0 ∧
        s'.readU32 (AccountView.dataPtr o.drop + offLimit) = o.limit.toUInt32 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStart) = o.start ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStop) = o.stop) := by
  obtain ⟨o, _, _, _, _, _, _, _, _, ho, _, _, _, _, _, _, _, _, _, _, hw, _⟩ :=
    openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, ho, hw⟩

/-- **An opening records the treasury and the creator it is told.** An opening is given two addresses
in its data: the first treasury's, which every claim then pays its share (but a claim by that treasury
itself, which pays it nothing: `LeanDrop.VerifyOwn`), and the creator's, who may take the
collection back once the drop is over. An opening that goes through leaves the 32 bytes of each in the
drop's account, at `offTreasury` and at `offCreator`: they are the 32 bytes at `ixTreasury` and at
`ixCreator` of the instruction's data, as that data is in `t`, the state the call to Metaplex Core
left, which is where the opening copies them from.

What is assumed: the drop's 560 bytes of data and the 112 bytes the instruction's data begins with do
not wrap around `2^64` and do not overlap, as they do not in an instruction's input, where the data
comes after the accounts.

Nothing is said here of how the instruction's data in `t` relates to the data the opening began with:
that would be a statement about what the two calls an opening makes can write. -/
theorem openDrop_records_treasury_and_creator (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 112 ≤ 2 ^ 64 →
        (ixPtr.toNat + 112 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury) 32
          = t.readBytes (ixPtr + ixTreasury) 32 ∧
        s'.readBytes (AccountView.dataPtr o.drop + offCreator) 32
          = t.readBytes (ixPtr + ixCreator) 32) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, hrec,
    _⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, hrec⟩

/-- **An opening records the root of the allowlist it is told.** An opening is given, after the
treasury's address and the creator's, 32 bytes more in its data: the root of the tree of the wallets
that may claim, or zeros for a drop anyone may claim from. An opening that goes through leaves them in
the drop's account, at `offRoot`: they are the 32 bytes at `ixRoot` of the instruction's data, as that
data is in `t`, the state the call to Metaplex Core left, which is where the opening copies them from.
That is the root every claim on the drop is then checked against
(`LeanDrop.VerifyAllowlist.allowRule_ok`).

What is assumed: the drop's 560 bytes of data and the 144 bytes the instruction's data begins with do
not wrap around `2^64` and do not overlap, as they do not in an instruction's input, where the data
comes after the accounts.

As with the treasury and the creator, nothing is said here of how the instruction's data in `t`
relates to the data the opening began with. -/
theorem openDrop_records_root (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 144 ≤ 2 ^ 64 →
        (ixPtr.toNat + 144 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offRoot) 32
          = t.readBytes (ixPtr + ixRoot) 32) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, _,
    hroot, _⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, hroot⟩

/-- **An opening records the address of the collection account it is given.** The collection is one
of the accounts an opening is given, and its call to Metaplex Core makes a collection there. An
opening that goes through leaves the 32 bytes of that account's address in the drop's account, at
`offCollection`: they are the address in the collection's entry of the instruction's input, as that
entry is in `t`, the state the call to Metaplex Core left, which is where the opening copies it from;
and as that entry still is in `s'`, the state the opening ends in. That is the address every claim on
the drop, and a handing back of it, is then checked against
(`LeanDrop.VerifyChecks.ClaimChecked.collection_recorded`,
`LeanDrop.VerifyChecks.HandBackChecked.collection_recorded`).

What is assumed: the drop's 560 bytes of data and the 32 bytes of the collection account's address do
not wrap around `2^64` and do not overlap, as they do not in an instruction's input, where each
account has its own entry.

As with the treasury and the creator, nothing is said here of how the address in `t`, or in `s'`,
relates to the address the opening began with and checked. On lean-svm's machine it is the same:
`LeanDrop.VerifyAddress.openDrop_records_its_own_collection`. -/
theorem openDrop_records_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        (AccountView.keyPtr o.collection).toNat + 32 ≤ 2 ^ 64 →
        ((AccountView.keyPtr o.collection).toNat + 32 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ (AccountView.keyPtr o.collection).toNat) →
        PicsApartFrom o (AccountView.keyPtr o.collection).toNat 32 →
        s'.readBytes (AccountView.dataPtr o.drop + offCollection) 32
          = t.readBytes (AccountView.keyPtr o.collection) 32 ∧
        s'.readBytes (AccountView.dataPtr o.drop + offCollection) 32
          = s'.readBytes (AccountView.keyPtr o.collection) 32) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, _, _,
    hcoll, -⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  refine ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, fun h1 hpa h2 h3 hk => ?_⟩
  obtain ⟨e1, e2⟩ := hcoll h1 hpa h2 h3 hk
  exact ⟨e1, e1.trans e2.symm⟩

/-- **An opening records the split it is told.** An opening is given, after the root of its allowlist,
the addresses of its second, third and fourth treasuries, the four treasuries' shares of the price and
how many treasuries there are: 101 bytes at `ixTreasury2` of its data. An opening that goes through
leaves them in the drop's account as they are, at `offTreasury2` (bytes 352 to 453 of its data): they
are the 101 bytes at `ixTreasury2` (bytes 144 to 245) of the instruction's data, as that data is in `t`,
the state the call to Metaplex Core left, which is where the opening copies them from. Those are what
every claim on the drop then pays by (`LeanDrop.VerifyChecks.SplitChecked`, `LeanDrop.payAndMint`).
That the opening checked them, so that they are a split the drop can pay, is `OpenChecked.split`; that
what is left in the drop is so too is `LeanDrop.VerifyText.openDrop_records_a_split`.

What is assumed: the drop's 560 bytes of data and the 245 bytes the instruction's data begins with do
not wrap around `2^64` and do not overlap, as they do not in an instruction's input, where the data
comes after the accounts. -/
theorem openDrop_records_the_split (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 245 ≤ 2 ^ 64 →
        (ixPtr.toNat + 245 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury2) 101
          = t.readBytes (ixPtr + ixTreasury2) 101) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, _, _,
    _, hsplit, -⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, hsplit⟩

/-- **An opening records its phases.** An opening that goes through passed its checks
(`OpenChecked.phases`: one to three phases, each starting after the one before, its stop after the
last one's start, and selling every NFT at any phase's price fitting in 64 bits), and left in the
drop's account, at `offPhase2`, the 97 bytes of its second and third phases and their count, as they
were at `ixPhase2` of its data in `t`, the state its call to Metaplex Core left (and in which they were
checked: the call does not reach the instruction's data). What is assumed is that the drop's 560
bytes and the 345 bytes the data begins with do not wrap around `2^64` and do not overlap. -/
theorem openDrop_records_phases (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 345 ≤ 2 ^ 64 →
        (ixPtr.toNat + 345 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offPhase2) 97
          = t.readBytes (ixPtr + ixPhase2) 97) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, _, _,
    _, -, hphases, -⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, hphases⟩

/-- **An opening leaves the drop with lengths a drop opens with.** An opening that goes through
passed its checks, which refuse a name prefix of more than 32 bytes and a URI prefix of more than 128
(`OpenChecked.name_fits`, `OpenChecked.uri_fits`); it wrote the two lengths it checked to the drop's
account, at `offNameLen` and at `offUriLen`; and nothing it wrote after is at either. So in the state
it ends in, the drop's account records the lengths the opening was given, and `Lengths` holds of it:
the fact about a drop that the minting of every claim on it goes by.

What is assumed is what `openDrop_ok` assumes: that the first 288 bytes of the drop's data, which is
as far as an opening writes after the lengths, do not run off the end of the address space. Nothing is
assumed of where the instruction's data is: the prefixes and the addresses that are copied from it are
copied before the lengths are written.

This is about an opening that goes through. One that fails is not covered, and on Solana leaves no
drop: what a failed instruction wrote is discarded. -/
theorem openDrop_lengths (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        (s'.readU8 (AccountView.dataPtr o.drop + offNameLen)).toNat = o.nameLen.toNat ∧
        (s'.readU8 (AccountView.dataPtr o.drop + offUriLen)).toNat = o.uriLen.toNat ∧
        Lengths s' (AccountView.dataPtr o.drop)) := by
  obtain ⟨o, _, _, _, _, _, _, _, _, ho, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ :=
    openDrop_run a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hd hpa => ?_⟩
  obtain ⟨hn, hu⟩ := hw hd hpa
  have hnf := ho.name_fits
  have huf := ho.uri_fits
  have en : (s'.readU8 (AccountView.dataPtr o.drop + offNameLen)).toNat = o.nameLen.toNat := by
    rw [hn, UInt64.toNat_toUInt8]; omega
  have eu : (s'.readU8 (AccountView.dataPtr o.drop + offUriLen)).toNat = o.uriLen.toNat := by
    rw [hu, UInt64.toNat_toUInt8]; omega
  exact ⟨en, eu, by rw [en]; exact hnf, by rw [eu]; exact huf⟩

/-- **An opening records its pictures.** An opening that goes through leaves the drop's account
holding, at `offPictures`, how many pictures it was given (`OpenChecked.count`: 0 for none, and on a
drop of pictures at most 100 and no more than the cap, `OpenChecked.pics`); and on a drop of pictures
it leaves its pictures account's first 64 bytes holding "LEANPICS", none of the supplies added (a sum
of 0), the count of pictures, none of them added yet, and as who may add them the payer's address as
it is in `t`, the state the call to Metaplex Core left.

What is assumed: the drop's 560 bytes and the pictures account's first 64 do not wrap around `2^64`
and do not overlap (`PicsApart`), nor do they with the 32 bytes of the payer's address. -/
theorem openDrop_records_pictures (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        s'.readU8 (AccountView.dataPtr o.drop + offPictures) = o.count.toUInt8) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → o.count ≠ 0 → PicsApart o →
        s'.readU64 (AccountView.dataPtr o.pics + 0) = picsMagic ∧
        s'.readU64 (AccountView.dataPtr o.pics + picSum) = 0 ∧
        s'.readU8 (AccountView.dataPtr o.pics + picCount) = o.count.toUInt8 ∧
        s'.readU8 (AccountView.dataPtr o.pics + picLoaded) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.pics + picOpened) = 0 ∧
        ((AccountView.keyPtr o.payer).toNat + 32 ≤ 2 ^ 64 →
          ((AccountView.keyPtr o.payer).toNat + 32 ≤ (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ (AccountView.keyPtr o.payer).toNat) →
          PicsApartFrom o (AccountView.keyPtr o.payer).toNat 32 →
          s'.readBytes (AccountView.dataPtr o.pics + picLoader) 32
            = t.readBytes (AccountView.keyPtr o.payer) 32)) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, _, _,
    _, _, _, h8, hh, -⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, h8, hh⟩

/-- So a drop that opens is the model's `opened` drop of the cap and price it was given, which is
sound, and whose whole sale fits in 64 bits: `LeanDrop.Verify.claimStep_succeeds` then says no claim on
it is ever refused for the count of SOL collected. And the start and the stop it records are the ones
it was given, which leave some time at which it is open (`LeanDrop.Math.Open`): no drop opens dead on
arrival. -/
theorem openDrop_opens (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
        let d := AccountView.dataPtr o.drop
        asDrop (s'.readU64 (d + offCap)) (s'.readU64 (d + offPrice))
               (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected)) =
          Math.opened o.cap.toNat o.price.toNat ∧
        Math.Sound (asDrop (s'.readU64 (d + offCap)) (s'.readU64 (d + offPrice))
                           (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offPrice)).toNat * (s'.readU64 (d + offCap)).toNat < 18446744073709551616 ∧
        s'.readU64 (d + offStart) = o.start ∧ s'.readU64 (d + offStop) = o.stop ∧
        ∃ now, Math.Open (s'.readU64 (d + offStart)).toNat (s'.readU64 (d + offStop)).toNat now) := by
  obtain ⟨o, ho, hw⟩ := openDrop_ok a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hd hpa => ?_⟩
  obtain ⟨_, hcap, hprice, hminted, hcollected, _, hstart, hstop⟩ := hw hd hpa
  simp only
  rw [hcap, hprice, hminted, hcollected, hstart, hstop]
  have heq : asDrop o.cap o.price 0 0 = Math.opened o.cap.toNat o.price.toNat := rfl
  exact ⟨heq, heq ▸ Math.opened_sound _ _, ho.sale_fits, rfl, rfl,
    Math.open_at_some_time (ho.window.imp (toNat_eq_zero_iff _).mpr id)⟩

/-- **An opening records the cards per pack it is told.** An opening is given, at `ixCards` of its
data, how many cards a pack of the drop holds (0 for a drop claimed directly), and checks it is at most
`maxCards` and, if it is not 0, that the drop has pictures and names no creator
(`OpenChecked.cards`). An opening that goes through leaves it in the drop's account, at `offCards`: the
byte at `ixCards` of the instruction's data, as that data is in `t`, the state the call to Metaplex
Core left, which is where the opening reads it. And on a drop of pictures it leaves the count of packs
opened, in its pictures account, at 0.

What is assumed: the drop's 560 bytes, the pictures account's first 64 and the first 347 bytes of the
instruction's data do not wrap around `2^64` and do not overlap. -/
theorem openDrop_records_cards (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s0 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o → ixPtr.toNat + 347 ≤ 2 ^ 64 →
        (ixPtr.toNat + 347 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        PicsApartFrom o ixPtr.toNat 347 →
        s'.readU8 (AccountView.dataPtr o.drop + offCards) = t.readU8 (ixPtr + ixCards)) ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → o.count ≠ 0 → PicsApart o →
        s'.readU64 (AccountView.dataPtr o.pics + picOpened) = 0) := by
  obtain ⟨o, s0, _, _, t0, t, accs, data, dataLen, ho, _, _, _, _, hcall, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hh, hk⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  exact ⟨o, s0, t0, t, accs, data, dataLen, ho, hcall, hk, fun hd h0 hpa => (hh hd h0 hpa).2.2.2.2.1⟩

end LeanDrop.VerifyWrites
