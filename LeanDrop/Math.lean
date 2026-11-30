/-!
# The drop's counts, and what is proven about them

A drop as four numbers, and a claim as a step from one drop to the next. The program does the same
with 64-bit words (`LeanDrop.Program.claimStep`), and `LeanDrop.Verify` proves the two agree.

What is proven here, by Lean's kernel, with no `sorry` and no axiom of our own, of a drop from the
moment it opens and through any sequence of claims, however many and whether they succeed or not:

* the count minted never passes the cap;
* the SOL counted as collected is exactly the price times the count minted;
* the NFTs are numbered 1, 2, 3, … in the order they are claimed, so no number is issued twice and
  none is above the cap.
-/

namespace LeanDrop.Math

/-- A drop: how many NFTs it will ever mint, what each costs, how many it has minted, and what it has
collected. -/
structure Drop where
  cap : Nat
  price : Nat
  minted : Nat
  collected : Nat
  deriving Repr, DecidableEq

/-- A drop as it opens. -/
def opened (cap price : Nat) : Drop := ⟨cap, price, 0, 0⟩

/-- One claim: refused when the drop is sold out; otherwise the number of the NFT it mints, and the
drop after. -/
def claim (d : Drop) : Option (Nat × Drop) :=
  if d.minted < d.cap then
    some (d.minted + 1, { d with minted := d.minted + 1, collected := d.collected + d.price })
  else
    none

/-- What must always be true of a drop. -/
def Sound (d : Drop) : Prop := d.minted ≤ d.cap ∧ d.collected = d.price * d.minted

theorem opened_sound (cap price : Nat) : Sound (opened cap price) := by
  simp [Sound, opened]

/-- A claim keeps a drop sound, changes neither its cap nor its price, and mints the next number. -/
theorem claim_sound {d d' : Drop} {n : Nat} (hs : Sound d) (h : claim d = some (n, d')) :
    Sound d' ∧ d'.cap = d.cap ∧ d'.price = d.price ∧ n = d.minted + 1 ∧ d'.minted = d.minted + 1 := by
  unfold claim at h
  split at h
  · next hlt =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, hc⟩ := hs
    refine ⟨⟨by simp only; omega, ?_⟩, rfl, rfl, rfl, rfl⟩
    simp only [hc, Nat.mul_add, Nat.mul_one]
  · cases h

/-- A claim is refused exactly when the drop is sold out. -/
theorem claim_refused_iff (d : Drop) : claim d = none ↔ d.cap ≤ d.minted := by
  unfold claim
  split <;> simp <;> omega

/-- `k` claims, one after the other, each going through or refused: the numbers of the NFTs minted,
in order, and the drop after. -/
def claims (d : Drop) : Nat → List Nat × Drop
  | 0 => ([], d)
  | k + 1 =>
    match claim d with
    | none => claims d k
    | some (n, d') => (n :: (claims d' k).1, (claims d' k).2)

/-- Any number of claims keeps a drop sound, and its cap and price as they were. -/
theorem claims_sound (k : Nat) : ∀ d : Drop, Sound d →
    Sound (claims d k).2 ∧ (claims d k).2.cap = d.cap ∧ (claims d k).2.price = d.price ∧
    d.minted ≤ (claims d k).2.minted := by
  induction k with
  | zero => intro d hs; exact ⟨hs, rfl, rfl, Nat.le_refl _⟩
  | succ k ih =>
    intro d hs
    unfold claims
    cases hc : claim d with
    | none => exact ih d hs
    | some r =>
      obtain ⟨n, d'⟩ := r
      obtain ⟨hs', hcap, hprice, _, hm⟩ := claim_sound hs hc
      obtain ⟨h1, h2, h3, h4⟩ := ih d' hs'
      exact ⟨h1, by simp only; rw [h2, hcap], by simp only; rw [h3, hprice], by simp only; omega⟩

/-- The numbers minted by any sequence of claims are the next ones in order: from a drop that has
minted `m`, they are `m + 1, m + 2, …` up to the count minted after. -/
theorem claims_numbers (k : Nat) : ∀ d : Drop, Sound d →
    (claims d k).1 = List.range' (d.minted + 1) ((claims d k).2.minted - d.minted) := by
  induction k with
  | zero => intro d _; simp [claims]
  | succ k ih =>
    intro d hs
    unfold claims
    cases hc : claim d with
    | none => exact ih d hs
    | some r =>
      obtain ⟨n, d'⟩ := r
      obtain ⟨hs', _, _, hn, hm⟩ := claim_sound hs hc
      have hle := (claims_sound k d' hs').2.2.2
      simp only
      rw [ih d' hs', hn, hm]
      have : (claims d' k).2.minted - d.minted = ((claims d' k).2.minted - (d.minted + 1)) + 1 := by omega
      rw [this, List.range'_succ]

/-! ## A drop, from the moment it opens -/

/-- However many claims are made on a drop, it never mints more than its cap. -/
theorem never_over_cap (cap price k : Nat) : (claims (opened cap price) k).2.minted ≤ cap := by
  obtain ⟨hs, hcap, _, _⟩ := claims_sound k (opened cap price) (opened_sound cap price)
  have := hs.1
  rw [hcap] at this
  exact this

/-- What it counts as collected is exactly the price times what it has minted. -/
theorem collected_is_price_times_minted (cap price k : Nat) :
    (claims (opened cap price) k).2.collected = price * (claims (opened cap price) k).2.minted := by
  obtain ⟨hs, _, hprice, _⟩ := claims_sound k (opened cap price) (opened_sound cap price)
  have := hs.2
  rw [hprice] at this
  exact this

/-- Its NFTs are numbered 1, 2, 3, … up to the count minted. -/
theorem numbered_from_one (cap price k : Nat) :
    (claims (opened cap price) k).1 = List.range' 1 (claims (opened cap price) k).2.minted := by
  have := claims_numbers k (opened cap price) (opened_sound cap price)
  simpa [opened] using this

/-- So no number is issued twice. -/
theorem numbers_distinct (cap price k : Nat) : (claims (opened cap price) k).1.Nodup := by
  rw [numbered_from_one]
  exact List.nodup_range'

/-- And every number issued is between 1 and the cap. -/
theorem numbers_within_cap (cap price k n : Nat) (h : n ∈ (claims (opened cap price) k).1) :
    1 ≤ n ∧ n ≤ cap := by
  rw [numbered_from_one] at h
  have hcap := never_over_cap cap price k
  have := List.mem_range'_1.mp h
  omega

/-- A sound drop whose whole sale fits in 64 bits never counts more than that: the count of SOL
collected cannot overflow, so a claim is never refused for it. -/
theorem collected_fits (d : Drop) (hs : Sound d) (hlt : d.minted < d.cap) :
    d.collected + d.price ≤ d.price * d.cap := by
  obtain ⟨_, hc⟩ := hs
  rw [hc]
  have : d.price * d.minted + d.price = d.price * (d.minted + 1) := by rw [Nat.mul_add, Nat.mul_one]
  rw [this]
  exact Nat.mul_le_mul_left _ hlt

end LeanDrop.Math
