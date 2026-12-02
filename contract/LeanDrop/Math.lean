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

And of claims of up to five NFTs each, all or nothing (`claimK`), through any sequence of them:

* a claim of `k` is exactly `k` single claims, all going through, and is refused, changing nothing,
  when the drop has fewer than `k` left; the three facts above hold just the same.

And of one wallet's count on a drop that limits what a wallet may claim, through any number of attempts
by that wallet (`LeanDrop.Program.receiptStep` is the program's, and `LeanDrop.Verify` proves the two
agree):

* the count never passes the limit, and after `k` attempts it is `k` or the limit, whichever is less.

And of a drop's time to start and time to stop (`LeanDrop.Program.openWindow` and `windowStep` are the
program's, and `LeanDrop.Verify` proves they agree with `Open`):

* a drop that may open, because it has no stop or starts before it, is open at some time: it is not
  dead on arrival;
* once the time is at or past a drop's stop, the drop is never open again.

And of a drop that is over, which is when its collection may be handed back to its creator
(`LeanDrop.Program.handBackStep` is the program's, and `LeanDrop.Verify` proves it agrees with `Over`):

* it mints no more: from then on every claim is refused, for the drop being sold out or for the time
  being at or past its stop.

And of a price split among a drop's treasuries (`LeanDrop.Program.splitStep` and `shareOf` are the
program's, and `LeanDrop.Verify` proves they agree with `Split`, `cut` and `rest`):

* the treasuries get exactly the price between them (`split_adds_up`);
* each but the first gets its share rounded down, and the first at least its own share rounded down
  and fewer than one lamport more for each treasury, so at most 3 lamports more (`rest_bounds`).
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

/-! ## One wallet's count, on a drop with a limit per wallet -/

/-- One attempt by a wallet that has claimed `count` of a drop allowing `limit` to a wallet: refused
when the wallet has reached the limit; otherwise the wallet's count after. -/
def attempt (limit count : Nat) : Option Nat :=
  if count < limit then some (count + 1) else none

/-- An attempt that goes through was below the limit, adds one, and stays within the limit. -/
theorem attempt_ok {limit count count' : Nat} (h : attempt limit count = some count') :
    count < limit ∧ count' = count + 1 ∧ count' ≤ limit := by
  unfold attempt at h
  split at h
  · next hlt =>
    simp only [Option.some.injEq] at h
    omega
  · cases h

/-- An attempt is refused exactly when the wallet has reached the limit. -/
theorem attempt_refused_iff (limit count : Nat) : attempt limit count = none ↔ limit ≤ count := by
  unfold attempt
  split <;> simp <;> omega

/-- `k` attempts by one wallet, one after the other, each going through or refused: its count after. -/
def attempts (limit count : Nat) : Nat → Nat
  | 0 => count
  | k + 1 =>
    match attempt limit count with
    | none => attempts limit count k
    | some count' => attempts limit count' k

/-- Any number of attempts keeps a count that is within the limit within it, and never lowers it. -/
theorem attempts_within_limit (limit k : Nat) : ∀ count : Nat, count ≤ limit →
    attempts limit count k ≤ limit ∧ count ≤ attempts limit count k := by
  induction k with
  | zero => intro count h; exact ⟨h, Nat.le_refl _⟩
  | succ k ih =>
    intro count h
    unfold attempts
    cases ha : attempt limit count with
    | none => exact ih count h
    | some count' =>
      obtain ⟨_, hc, hle⟩ := attempt_ok ha
      obtain ⟨h1, h2⟩ := ih count' hle
      exact ⟨h1, by simp only; omega⟩

/-- From a count within the limit, `k` attempts add `k` to it, or bring it to the limit. -/
theorem attempts_eq (limit k : Nat) : ∀ count : Nat, count ≤ limit →
    attempts limit count k = min (count + k) limit := by
  induction k with
  | zero => intro count h; simp only [attempts]; omega
  | succ k ih =>
    intro count h
    unfold attempts
    cases ha : attempt limit count with
    | none =>
      have := (attempt_refused_iff limit count).mp ha
      simp only
      rw [ih count h]
      omega
    | some count' =>
      obtain ⟨_, hc, hle⟩ := attempt_ok ha
      simp only
      rw [ih count' hle]
      omega

/-- However many times a wallet tries, its count never passes the drop's limit. -/
theorem never_over_limit (limit k : Nat) : attempts limit 0 k ≤ limit :=
  (attempts_within_limit limit k 0 (Nat.zero_le _)).1

/-- A wallet that has tried `k` times has claimed `k`, or the limit if that is less. -/
theorem attempts_from_zero (limit k : Nat) : attempts limit 0 k = min k limit := by
  rw [attempts_eq limit k 0 (Nat.zero_le _), Nat.zero_add]

/-! ## A time to start and a time to stop -/

/-- A drop that starts at `start` and stops at `stop`, each in seconds and 0 for no such time, is open
at time `now`: it has started, if it has a start, and has not stopped, if it has a stop. The stop
itself is not part of it: a drop is open from its start up to, and not including, its stop. -/
def Open (start stop now : Nat) : Prop := (start = 0 ∨ start ≤ now) ∧ (stop = 0 ∨ now < stop)

instance (start stop now : Nat) : Decidable (Open start stop now) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A drop with no start and no stop is always open. -/
theorem open_always (now : Nat) : Open 0 0 now := ⟨Or.inl rfl, Or.inl rfl⟩

/-- A drop that has no stop, or starts before it stops, is open at some time: at its start, for one.
That is the condition a drop opens under, so no drop is dead on arrival. -/
theorem open_at_some_time {start stop : Nat} (h : stop = 0 ∨ start < stop) :
    ∃ now, Open start stop now :=
  ⟨start, Or.inr (Nat.le_refl _), h⟩

/-- And that condition is needed: a drop that is open at some time has no stop, or starts before it. -/
theorem open_only_if {start stop now : Nat} (h : Open start stop now) : stop = 0 ∨ start < stop := by
  obtain ⟨h1, h2⟩ := h
  omega

/-- Before its start a drop is not open. -/
theorem not_open_before_start {start stop now : Nat} (h : now < start) :
    ¬ Open start stop now := by
  rintro ⟨h1, _⟩
  omega

/-- Once the time is at or past a drop's stop, the drop is never open again: not then, and at no
later time. -/
theorem never_open_after_stop {start stop now later : Nat} (h0 : stop ≠ 0) (h : stop ≤ now)
    (hl : now ≤ later) : ¬ Open start stop later := by
  rintro ⟨_, h2⟩
  omega

/-- Between the two a drop is open: from its start up to, and not including, its stop. -/
theorem open_between {start stop now : Nat} (h1 : start ≤ now) (h2 : now < stop) :
    Open start stop now :=
  ⟨Or.inr h1, Or.inr h2⟩

/-! ## A drop that is over -/

/-- A drop that has minted `minted` of `cap` and stops at `stop` (0: never) is over at time `now`: it
is sold out, or it has a stop and the time is at or past it. That is when its collection may be handed
back to its creator. -/
def Over (minted cap stop now : Nat) : Prop := minted = cap ∨ (stop ≠ 0 ∧ stop ≤ now)

instance (minted cap stop now : Nat) : Decidable (Over minted cap stop now) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A drop that is over is still over at any later time, its count being what it was. -/
theorem over_later {minted cap stop now later : Nat} (h : Over minted cap stop now)
    (hl : now ≤ later) : Over minted cap stop later :=
  h.imp id fun ⟨h0, hs⟩ => ⟨h0, Nat.le_trans hs hl⟩

/-- **A drop that is over mints no more.** At that time and at any later one a claim on it does not go
through: either the drop is sold out, and the claim is refused; or the time is at or past its stop, and
the drop is not open, whatever its start. -/
theorem over_mints_no_more {d : Drop} {start stop now later : Nat}
    (h : Over d.minted d.cap stop now) (hl : now ≤ later) :
    claim d = none ∨ ¬ Open start stop later := by
  rcases h with hm | ⟨h0, hs⟩
  · exact Or.inl ((claim_refused_iff d).mpr (by omega))
  · exact Or.inr (never_open_after_stop h0 hs hl)

/-- However many claims are made on a drop that is sold out, none mints and the drop is as it was: the
count that made it over does not change. -/
theorem claims_sold_out (k : Nat) (d : Drop) (h : d.cap ≤ d.minted) : claims d k = ([], d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold claims
    rw [(claim_refused_iff d).mpr h]
    exact ih

/-! ## The price, split among treasuries

A drop's price may be split among one to four treasuries, by whole-percent shares that add up to 100
(`LeanDrop.Program.splitStep` is the program's check of them, and `shareOf` its arithmetic;
`LeanDrop.Verify` proves they agree with what follows). Each treasury but the first gets its share of
the price rounded down (`cut`), and the first what is left (`rest`). -/

/-- The splits a drop may open with: `count` treasuries, one to four; the first with a share of at
least one percent; each of the others with a share of at least one percent exactly when it is one of
the `count`; and the four shares adding up to 100. -/
def Split (count s1 s2 s3 s4 : Nat) : Prop :=
  1 ≤ count ∧ count ≤ 4 ∧ 1 ≤ s1 ∧ (1 ≤ s2 ↔ 2 ≤ count) ∧ (1 ≤ s3 ↔ 3 ≤ count) ∧
    (1 ≤ s4 ↔ 4 ≤ count) ∧ s1 + s2 + s3 + s4 = 100

/-- A treasury's cut of `price` at `share` percent: `price * share / 100`, rounded down. -/
def cut (price share : Nat) : Nat := price * share / 100

/-- The first treasury's: what the other three's cuts leave of the price. -/
def rest (price s2 s3 s4 : Nat) : Nat := price - cut price s2 - cut price s3 - cut price s4

/-- The other three's cuts come to no more than the price: so `rest` takes nothing away that is not
there. -/
theorem cuts_le {count s1 s2 s3 s4 : Nat} (h : Split count s1 s2 s3 s4) (price : Nat) :
    cut price s2 + cut price s3 + cut price s4 ≤ price := by
  obtain ⟨-, -, -, -, -, -, hsum⟩ := h
  unfold cut
  have e : price * s1 + price * s2 + price * s3 + price * s4 = price * 100 := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hsum]
  omega

/-- **The treasuries get exactly the price**: the first's and the other three's cuts add up to it. -/
theorem split_adds_up {count s1 s2 s3 s4 : Nat} (h : Split count s1 s2 s3 s4) (price : Nat) :
    rest price s2 s3 s4 + cut price s2 + cut price s3 + cut price s4 = price := by
  have := cuts_le h price
  unfold rest
  omega

/-- **The first gets at least its own share, rounded down, and fewer than `count` lamports more.** What
the others' rounding down leaves goes to the first: less than one lamport from each of the `count`
treasuries, the first's own included, so at most `count - 1` (and so at most 3). It can be 3: a price
of 99 among four treasuries of 25 percent gives the other three 24 each and the first 27. -/
theorem rest_bounds {count s1 s2 s3 s4 : Nat} (h : Split count s1 s2 s3 s4) (price : Nat) :
    cut price s1 ≤ rest price s2 s3 s4 ∧ rest price s2 s3 s4 ≤ cut price s1 + (count - 1) := by
  obtain ⟨h1, h4, -, h2, h3, h4', hsum⟩ := h
  unfold rest cut
  have e : price * s1 + price * s2 + price * s3 + price * s4 = price * 100 := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, hsum]
  have z2 : s2 = 0 → price * s2 = 0 := fun h => by rw [h, Nat.mul_zero]
  have z3 : s3 = 0 → price * s3 = 0 := fun h => by rw [h, Nat.mul_zero]
  have z4 : s4 = 0 → price * s4 = 0 := fun h => by rw [h, Nat.mul_zero]
  omega

/-- A treasury that is not one of the `count` has a share of 0, and so a cut of 0. -/
theorem unused_cuts {count s1 s2 s3 s4 : Nat} (h : Split count s1 s2 s3 s4) (price : Nat) :
    (count < 2 → cut price s2 = 0) ∧ (count < 3 → cut price s3 = 0) ∧
      (count < 4 → cut price s4 = 0) := by
  obtain ⟨-, -, -, h2, h3, h4, -⟩ := h
  have z : ∀ s : Nat, s = 0 → cut price s = 0 := fun s hs => by rw [hs]; simp [cut]
  exact ⟨fun hc => z _ (by omega), fun hc => z _ (by omega), fun hc => z _ (by omega)⟩

/-! ## Claims of up to five NFTs

One claim may mint `k` NFTs, one to five (the program's `maxPerClaim`), all or nothing: they are
numbered `minted + 1` to `minted + k`, and if the drop has fewer than `k` left the whole claim is
refused and the drop is as it was. -/

/-- A claim of `k` NFTs: refused when `k` is 0 or more than five, or the drop has fewer than `k` left;
otherwise the numbers of the NFTs it mints, and the drop after. -/
def claimK (d : Drop) (k : Nat) : Option (List Nat × Drop) :=
  if k = 0 ∨ 5 < k ∨ d.cap < d.minted + k then
    none
  else
    some (List.range' (d.minted + 1) k,
      { d with minted := d.minted + k, collected := d.collected + k * d.price })

/-- `k` single claims on a drop with room for `k` more all go through: they mint the next `k`
numbers, and add `k` to the count minted and `k` times the price to what is collected. -/
theorem claims_with_room (k : Nat) : ∀ d : Drop, d.minted + k ≤ d.cap →
    claims d k = (List.range' (d.minted + 1) k,
      { d with minted := d.minted + k, collected := d.collected + k * d.price }) := by
  induction k with
  | zero => intro d _; simp [claims]
  | succ k ih =>
    intro d h
    unfold claims
    have hc : claim d = some (d.minted + 1,
        { d with minted := d.minted + 1, collected := d.collected + d.price }) := by
      unfold claim
      split
      · rfl
      · omega
    rw [hc]
    simp only
    rw [ih _ (by simp only; omega), List.range'_succ]
    obtain ⟨cap, price, minted, collected⟩ := d
    simp only [Drop.mk.injEq, Prod.mk.injEq, true_and]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **A claim of `k` NFTs is exactly `k` single claims, all going through**, when `k` is one to five
and the drop has room for `k` more. -/
theorem claimK_eq_claims {d : Drop} {k : Nat} (h1 : 1 ≤ k) (h5 : k ≤ 5) (h : d.minted + k ≤ d.cap) :
    claimK d k = some (claims d k) := by
  rw [claims_with_room k d h]
  unfold claimK
  split
  · omega
  · rfl

/-- A claim of `k` NFTs is refused exactly when `k` is 0 or more than five, or the drop has fewer than
`k` left. -/
theorem claimK_refused_iff (d : Drop) (k : Nat) :
    claimK d k = none ↔ (k = 0 ∨ 5 < k ∨ d.cap < d.minted + k) := by
  unfold claimK
  split <;> simp_all

/-- A claim of `k` NFTs that goes through was of one to five, keeps a drop sound, changes neither its
cap nor its price, adds exactly `k` to the count minted and `k` times the price to what is collected,
and mints the next `k` numbers. -/
theorem claimK_sound {d d' : Drop} {k : Nat} {ns : List Nat} (hs : Sound d)
    (h : claimK d k = some (ns, d')) :
    Sound d' ∧ d'.cap = d.cap ∧ d'.price = d.price ∧ d'.minted = d.minted + k ∧
      d'.collected = d.collected + k * d.price ∧ ns = List.range' (d.minted + 1) k ∧
      1 ≤ k ∧ k ≤ 5 := by
  unfold claimK at h
  split at h
  · cases h
  · next hk =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, hc⟩ := hs
    refine ⟨⟨by simp only; omega, ?_⟩, rfl, rfl, rfl, rfl, rfl, by omega, by omega⟩
    simp only [hc, Nat.mul_add, Nat.mul_comm k d.price]

/-- A claim of one NFT is a single claim. -/
theorem claimK_one (d : Drop) : claimK d 1 = (claim d).map (fun p => ([p.1], p.2)) := by
  unfold claimK claim
  split <;> split
  · omega
  · rfl
  · simp [List.range']
  · omega

/-- Claims of the sizes in `ks`, one after the other, each going through or refused: the numbers of
the NFTs minted, in order, and the drop after. -/
def claimsK (d : Drop) : List Nat → List Nat × Drop
  | [] => ([], d)
  | k :: ks =>
    match claimK d k with
    | none => claimsK d ks
    | some (ns, d') => (ns ++ (claimsK d' ks).1, (claimsK d' ks).2)

/-- Any sequence of claims of up to five keeps a drop sound, and its cap and price as they were. -/
theorem claimsK_sound (ks : List Nat) : ∀ d : Drop, Sound d →
    Sound (claimsK d ks).2 ∧ (claimsK d ks).2.cap = d.cap ∧ (claimsK d ks).2.price = d.price ∧
    d.minted ≤ (claimsK d ks).2.minted := by
  induction ks with
  | nil => intro d hs; exact ⟨hs, rfl, rfl, Nat.le_refl _⟩
  | cons k ks ih =>
    intro d hs
    unfold claimsK
    cases hc : claimK d k with
    | none => exact ih d hs
    | some r =>
      obtain ⟨ns, d'⟩ := r
      obtain ⟨hs', hcap, hprice, hm, _⟩ := claimK_sound hs hc
      obtain ⟨h1, h2, h3, h4⟩ := ih d' hs'
      exact ⟨h1, by simp only; rw [h2, hcap], by simp only; rw [h3, hprice], by simp only; omega⟩

/-- The numbers minted by any sequence of claims of up to five are the next ones in order: from a drop
that has minted `m`, they are `m + 1, m + 2, …` up to the count minted after. -/
theorem claimsK_numbers (ks : List Nat) : ∀ d : Drop, Sound d →
    (claimsK d ks).1 = List.range' (d.minted + 1) ((claimsK d ks).2.minted - d.minted) := by
  induction ks with
  | nil => intro d _; simp [claimsK]
  | cons k ks ih =>
    intro d hs
    unfold claimsK
    cases hc : claimK d k with
    | none => exact ih d hs
    | some r =>
      obtain ⟨ns, d'⟩ := r
      obtain ⟨hs', _, _, hm, _, hn, _⟩ := claimK_sound hs hc
      have hle := (claimsK_sound ks d' hs').2.2.2
      simp only
      rw [ih d' hs', hn, hm]
      have e : (claimsK d' ks).2.minted - d.minted = k + ((claimsK d' ks).2.minted - (d.minted + k)) := by
        omega
      rw [e, ← List.range'_append_1, Nat.add_right_comm]

/-- However many claims of up to five are made on a drop, it never mints more than its cap. -/
theorem never_over_cap_k (cap price : Nat) (ks : List Nat) :
    (claimsK (opened cap price) ks).2.minted ≤ cap := by
  obtain ⟨hs, hcap, _, _⟩ := claimsK_sound ks (opened cap price) (opened_sound cap price)
  have := hs.1
  rw [hcap] at this
  exact this

/-- What it counts as collected is exactly the price times what it has minted. -/
theorem collected_is_price_times_minted_k (cap price : Nat) (ks : List Nat) :
    (claimsK (opened cap price) ks).2.collected = price * (claimsK (opened cap price) ks).2.minted := by
  obtain ⟨hs, _, hprice, _⟩ := claimsK_sound ks (opened cap price) (opened_sound cap price)
  have := hs.2
  rw [hprice] at this
  exact this

/-- Its NFTs are numbered 1, 2, 3, … up to the count minted. -/
theorem numbered_from_one_k (cap price : Nat) (ks : List Nat) :
    (claimsK (opened cap price) ks).1 = List.range' 1 (claimsK (opened cap price) ks).2.minted := by
  have := claimsK_numbers ks (opened cap price) (opened_sound cap price)
  simpa [opened] using this

/-- So no number is issued twice. -/
theorem numbers_distinct_k (cap price : Nat) (ks : List Nat) :
    (claimsK (opened cap price) ks).1.Nodup := by
  rw [numbered_from_one_k]
  exact List.nodup_range'

/-- And every number issued is between 1 and the cap. -/
theorem numbers_within_cap_k (cap price : Nat) (ks : List Nat) (n : Nat)
    (h : n ∈ (claimsK (opened cap price) ks).1) : 1 ≤ n ∧ n ≤ cap := by
  rw [numbered_from_one_k] at h
  have hcap := never_over_cap_k cap price ks
  have := List.mem_range'_1.mp h
  omega

end LeanDrop.Math
