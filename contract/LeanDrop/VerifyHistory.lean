import LeanDrop.VerifyPayment
import LeanDrop.VerifyHandBack

/-!
# A drop's whole life, verified

Every other theorem about the program is about one instruction, run once, in one state of lean-svm's
machine. `LeanDrop.Math` has theorems over any number of claims, and
`LeanDrop.VerifyWrites.claim_is_the_model's` says that one claim is one step of that model. This file
puts a life together: a drop the program opened, after any sequence of instructions that went through
on it.

## What a drop is here, and what a history is

A drop's content is the 560 bytes of its account's data, as a list of bytes: what
`s.readBytes (AccountView.dataPtr drop) 560` gives in a state `s`. `cap`, `price`, `minted` and
`collected` read the four counts from it as numbers, and `terms` is everything else in it: every byte
but the sixteen of `minted` and `collected`.

A step is a relation between a drop's bytes before an instruction and after it:

* `Opens after`: an opening went through, and left the account it was given as its drop holding
  `after`;
* `Claims before after`: a claim went through, on an account that held `before` when it began and
  `after` when it ended;
* `HandsBack before after`: the same of a handing back.

Each says that there is a state of lean-svm's machine in which the program's own function (`openDrop`,
`claim`, `handBack`) ran and ended in `.ok`, with the checks it passed and with what the theorems about
that one instruction assume of the machine, by name: for an opening, that the drop's 560 bytes do not
run off the end of the address space; for a claim, `Setting`, and `SystemModelled` unless the claim
makes no call to the System program; for a handing back, `HandBackSetting`. Those assumptions can
hold together (`claims_setting_can_hold`, `handsBack_setting_can_hold`).

`History b0 b` is a life: an opening that left `b0`, and then any number of claims and handings back,
in any order, the last of which left `b`.

## What is taken from Solana and not proven

**That the next instruction finds what the last one left.** In a `History`, the bytes after one step
are the bytes before the next. lean-svm has no such chain: each of its runs begins in a state that is
simply given. On Solana it is the runtime's rule: an account's data stays as it is between
instructions, and only the program that owns the account can change it. That rule comes in here as
the definition of `History` and nowhere else, and it is the one thing in this file that is assumed of
Solana and not proven of the program.

Three things go with it, and are worth saying out loud.

* Only instructions that go through are steps. One that fails changes nothing on Solana, which
  discards what it wrote, so it is no step of a drop's life.
* The steps are the instructions that were given this account as their drop. Another instruction
  naming it in some other place cannot change its data: on Solana only the owning program writes an
  account's data, and this program writes a drop's data only as a drop. (The one other account whose
  data it writes is a claim's receipt, which it checks to be 8 bytes long, and a drop is 560.) And a
  drop that has opened cannot be opened again: `History.opened_once`.
* A history is a chain of contents, not of addresses: nothing here says that the steps were on the
  same account. A real drop's life is such a chain, and what is proven is proven of every such chain.

## What is proven

Of every `History b0 b`:

* `History.terms`: the terms never change. Every byte of `b` outside `minted` and `collected` is the
  byte of `b0`: the cap, the price, the treasury, the collection, the two prefixes and their lengths,
  the limit per wallet, the start, the stop, the creator, the allowlist's root, the bump and the
  magic are those of the opening (`History.byte`, `History.slice`, `History.cap_and_price`).
* `History.fits`: the lengths it records for its two prefixes are within what a drop has room for.
  This is `LeanDrop.VerifyNames.Lengths`, which the theorems about one claim take as a hypothesis; it
  is derived here, from the opening on, and assumed of no step.
* `History.counts`, `History.collected_is_sum_of_prices`: it has minted no more than its cap, and
  counts as collected exactly the sum of the prices it charged, one for each NFT minted, each the
  price of one of its phases (`prices`), as numbers with no largest one. Its cap is at least 1 and at
  most 4,294,967,295, and selling all of it at the first phase's price fits in 64 bits.
  `History.collected_one_phase`, `History.sound`: on a drop of one phase that sum is the price times
  what it has minted, the model's `Sound`. `History.collected_le_max`: it is never more than the
  highest phase price times what is minted. `History.never_overflows`: on a drop whose phases are as
  an opening checks them (`PhasesValid`, which every opening leaves:
  `LeanDrop.VerifyText.openDrop_records_valid_phases`), every phase's price times the cap fits in 64
  bits, and so does what is collected with any NFTs more the cap leaves room for. (`collected` is
  the drop's count, and a claim by the drop's own treasury is counted in it at the price though it
  pays no one: `LeanDrop.VerifyOwn.claim_counts_the_price`. So it is the lamports the treasury was
  sent only if the treasury never claimed.)
* `History.is_the_model's`: its four counts are those of the model's drop, opened with that cap and
  price, after the claims the history made, each of as many NFTs and at the price of the phase it was
  in (`LeanDrop.Math.claimsAt`), and those claims minted the numbers 1, 2, 3, … in order
  (`History.is_the_model's_one_phase`: on a drop of one phase, as many claims of one at its price as
  it has minted). `History.numbered`: and the claims in the history itself minted exactly those numbers, each
  once, none above the cap; there were as many of them as the drop has minted.
* `Claims.not_sold_out`, `Steps.sold_out`: no claim goes through on a drop that has minted its cap,
  and from then on the account does not change at all, whatever instructions go through on it.

And of the program's entry point, which until now no theorem was about: `entrypoint_ok` says that a
run of `entrypoint` that goes through is exactly one of the three instructions, on what lean-svm's
parser of the input returned; and `entrypoint_step` that it is then one of the three steps above.

## What these rest on

Lean's own three axioms at most. The theorems about counts (`Claims.counts` and everything after it
that speaks of `minted` or `collected` changing) go through `claim_is_the_model's`, and so through the
two lemmas about reading back an 8-byte write. Those are `LeanDrop.Bytes`'s, proved without
`bv_decide`, and not lean-svm's, which were proved with it; so no theorem here rests on `bv_decide`.
The others (the terms, the lengths, what an opening leaves, that a drop is opened once, the entry
point) use neither.
-/

namespace LeanDrop.VerifyHistory

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWrites LeanDrop.VerifyFrame LeanDrop.VerifyHandBack
open LeanDrop.VerifyNames (Lengths readBytes_length readBytes_append readBytes_eq_of_mem_eq
  toNat_add_ofNat add_ofNat_zero add_ofNat_succ)
open LeanDrop.VerifyPayment (claimChecked_unique)

/-! ## A drop's bytes, and the numbers in them -/

/-- The byte at `i` of `b`, as a number (0 past the end). -/
def byteAt (b : List UInt8) (i : Nat) : Nat := (b[i]?.getD 0).toNat

/-- The 64-bit number in the eight bytes at `off` of `b`, the lowest byte first, as Solana and the
program keep one. -/
def u64At (b : List UInt8) (off : Nat) : Nat :=
  byteAt b off + byteAt b (off + 1) * 256 + byteAt b (off + 2) * 65536
    + byteAt b (off + 3) * 16777216
    + (byteAt b (off + 4) + byteAt b (off + 5) * 256 + byteAt b (off + 6) * 65536
        + byteAt b (off + 7) * 16777216) * 4294967296

/-- How many NFTs the drop will ever mint: bytes 16 to 24 (`offCap`). -/
def cap (b : List UInt8) : Nat := u64At b 16
/-- The price of one, in lamports: bytes 24 to 32 (`offPrice`). -/
def price (b : List UInt8) : Nat := u64At b 24
/-- How many it has minted: bytes 32 to 40 (`offMinted`). -/
def minted (b : List UInt8) : Nat := u64At b 32
/-- What it counts as collected, in lamports: bytes 40 to 48 (`offCollected`). -/
def collected (b : List UInt8) : Nat := u64At b 40

/-- How many phases it sells in: byte 552 (`offPhases`). -/
def phases (b : List UInt8) : Nat := byteAt b 552
/-- When it, and its first phase, starts: bytes 272 to 280 (`offStart`). -/
def start (b : List UInt8) : Nat := u64At b 272
/-- When it stops: bytes 280 to 288 (`offStop`). -/
def stop (b : List UInt8) : Nat := u64At b 280
/-- When its second phase starts, and that phase's price: bytes 456 to 472 (`offPhase2`). -/
def start2 (b : List UInt8) : Nat := u64At b 456
def price2 (b : List UInt8) : Nat := u64At b 464
/-- When its third phase starts, and that phase's price: bytes 504 to 520 (`offPhase3`). -/
def start3 (b : List UInt8) : Nat := u64At b 504
def price3 (b : List UInt8) : Nat := u64At b 512
/-- The prices of its phases: `price` alone on a drop of one phase. -/
def prices (b : List UInt8) : List Nat := Math.phasePrices (phases b) (price b) (price2 b) (price3 b)
/-- The highest price of any phase. -/
def maxPrice (b : List UInt8) : Nat := max (price b) (max (price2 b) (price3 b))
/-- Its phases are as an opening checks them (`LeanDrop.Math.PhasesValid`): one to three, each
starting after the one before, the stop (if any) after the last one's start, and each one's price
times the cap fitting in 64 bits. -/
def PhasesValid (b : List UInt8) : Prop :=
  Math.PhasesValid (phases b) (start b) (start2 b) (start3 b) (stop b) (cap b) (price b) (price2 b)
    (price3 b)

/-- The terms of a drop: everything in its account but `minted` and `collected`. That is its first 32
bytes (the magic, the bump, the lengths of the two prefixes, the limit per wallet, the cap and the
price) and everything from byte 48 on (the treasury, the collection, the two prefixes, the start, the
stop, the creator and the allowlist's root). -/
def terms (b : List UInt8) : List UInt8 × List UInt8 := (b.take 32, b.drop 48)

/-- The lengths a drop records for its two prefixes, bytes 9 and 10, are no more than it has room
for: 32 bytes of name and 128 of URI. This is `LeanDrop.VerifyNames.Lengths` said of the bytes
(`fits_readBytes`). -/
structure Fits (b : List UInt8) : Prop where
  name : byteAt b 9 ≤ 32
  uri : byteAt b 10 ≤ 128

/-- The four counts as the model's drop. -/
def model (b : List UInt8) : Math.Drop := ⟨cap b, price b, minted b, collected b⟩

/-! ## From the machine's memory to the bytes -/

theorem getElem?_readBytes (s : SvmState) : ∀ (n : Nat) (d : UInt64) (i : Nat), i < n →
    (s.readBytes d n)[i]? = some (s.mem (d + UInt64.ofNat i)) := by
  intro n
  induction n with
  | zero => intro d i hi; omega
  | succ k ih =>
    intro d i hi
    cases i with
    | zero => simp only [SvmState.readBytes, SvmState.readU8, List.getElem?_cons_zero, add_ofNat_zero]
    | succ j =>
      simp only [SvmState.readBytes, List.getElem?_cons_succ]
      rw [ih (d + 1) j (by omega), add_ofNat_succ]

/-- A byte of what was read is the byte of memory it was read from. -/
theorem byteAt_readBytes (s : SvmState) (d : UInt64) (n i : Nat) (hi : i < n) :
    byteAt (s.readBytes d n) i = (s.mem (d + UInt64.ofNat i)).toNat := by
  unfold byteAt
  rw [getElem?_readBytes s n d i hi]
  rfl

/-- And a 64-bit number in it is the word `readU64` reads there. -/
theorem u64At_readBytes (s : SvmState) (d : UInt64) (n off : Nat) (h : off + 8 ≤ n) :
    u64At (s.readBytes d n) off = (s.readU64 (d + UInt64.ofNat off)).toNat := by
  have e1 : d + UInt64.ofNat (off + 1) = d + UInt64.ofNat off + 1 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  have e2 : d + UInt64.ofNat (off + 2) = d + UInt64.ofNat off + 2 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  have e3 : d + UInt64.ofNat (off + 3) = d + UInt64.ofNat off + 3 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  have e4 : d + UInt64.ofNat (off + 4) = d + UInt64.ofNat off + 4 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  have e5 : d + UInt64.ofNat (off + 5) = d + UInt64.ofNat off + 4 + 1 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc]; rfl
  have e6 : d + UInt64.ofNat (off + 6) = d + UInt64.ofNat off + 4 + 2 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc]; rfl
  have e7 : d + UInt64.ofNat (off + 7) = d + UInt64.ofNat off + 4 + 3 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_assoc]; rfl
  unfold u64At
  rw [byteAt_readBytes s d n off (by omega), byteAt_readBytes s d n (off + 1) (by omega),
    byteAt_readBytes s d n (off + 2) (by omega), byteAt_readBytes s d n (off + 3) (by omega),
    byteAt_readBytes s d n (off + 4) (by omega), byteAt_readBytes s d n (off + 5) (by omega),
    byteAt_readBytes s d n (off + 6) (by omega), byteAt_readBytes s d n (off + 7) (by omega),
    e1, e2, e3, e4, e5, e6, e7, readU64_toNat, readU32_toNat, readU32_toNat]

theorem cap_readBytes (s : SvmState) (d : UInt64) :
    cap (s.readBytes d 560) = (s.readU64 (d + offCap)).toNat := u64At_readBytes s d 560 16 (by omega)

theorem price_readBytes (s : SvmState) (d : UInt64) :
    price (s.readBytes d 560) = (s.readU64 (d + offPrice)).toNat :=
  u64At_readBytes s d 560 24 (by omega)

theorem minted_readBytes (s : SvmState) (d : UInt64) :
    minted (s.readBytes d 560) = (s.readU64 (d + offMinted)).toNat :=
  u64At_readBytes s d 560 32 (by omega)

theorem collected_readBytes (s : SvmState) (d : UInt64) :
    collected (s.readBytes d 560) = (s.readU64 (d + offCollected)).toNat :=
  u64At_readBytes s d 560 40 (by omega)

theorem phases_readBytes (s : SvmState) (d : UInt64) :
    phases (s.readBytes d 560) = (VerifyWindow.phasesOf s d).toNat := by
  unfold phases
  rw [byteAt_readBytes s d 560 552 (by omega)]
  rfl

/-- The prices a drop's bytes list are those the program reads. -/
theorem prices_readBytes (s : SvmState) (d : UInt64) :
    prices (s.readBytes d 560) = Math.phasePrices (VerifyWindow.phasesOf s d).toNat
      (s.readU64 (d + offPrice)).toNat (s.readU64 (d + (offPhase2 + 8))).toNat
      (s.readU64 (d + (offPhase3 + 8))).toNat := by
  unfold prices price2 price3
  rw [phases_readBytes, price_readBytes, u64At_readBytes s d 560 464 (by omega),
    u64At_readBytes s d 560 512 (by omega)]
  rfl

/-- `Fits` of a drop's bytes is `LeanDrop.VerifyNames.Lengths` of the state they were read in. -/
theorem fits_readBytes (s : SvmState) (d : UInt64) : Fits (s.readBytes d 560) ↔ Lengths s d := by
  have e9 := byteAt_readBytes s d 560 9 (by omega)
  have e10 := byteAt_readBytes s d 560 10 (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    rw [e9] at h1
    rw [e10] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [e9]; exact h1, by rw [e10]; exact h2⟩

theorem take_readBytes (s : SvmState) (d : UInt64) {m n : Nat} (h : m ≤ n) :
    (s.readBytes d n).take m = s.readBytes d m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_append]
  exact List.take_left' (readBytes_length s d m)

theorem drop_readBytes (s : SvmState) (d : UInt64) {m n : Nat} (h : m ≤ n) :
    (s.readBytes d n).drop m = s.readBytes (d + UInt64.ofNat m) (n - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_append, Nat.add_sub_cancel_left]
  exact List.drop_left' (readBytes_length s d m)

/-- Two states that agree on a drop's data outside `minted` and `collected` hold drops with the same
terms. -/
theorem terms_eq_of_mem {s t : SvmState} {d : UInt64} (hd : d.toNat + 560 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 560 →
      (x.toNat < d.toNat + 32 ∨ d.toNat + 48 ≤ x.toNat) → t.mem x = s.mem x) :
    terms (t.readBytes d 560) = terms (s.readBytes d 560) := by
  have e48 : (d + UInt64.ofNat 48).toNat = d.toNat + 48 := toNat_add_ofNat _ _ (by omega)
  have h1 : t.readBytes d 32 = s.readBytes d 32 :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => h x x1 (by omega) (Or.inl x2)
  have h2 : t.readBytes (d + UInt64.ofNat 48) (560 - 48) = s.readBytes (d + UInt64.ofNat 48) (560 - 48) :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => h x (by omega) (by omega) (Or.inr (by omega))
  unfold terms
  rw [take_readBytes t d (by omega), take_readBytes s d (by omega), drop_readBytes t d (by omega),
    drop_readBytes s d (by omega), h1, h2]

/-! ## What the terms hold -/

/-- Drops with the same terms have the same byte everywhere outside `minted` and `collected`. -/
theorem getElem?_of_terms {b b' : List UInt8} (h : terms b = terms b') (i : Nat)
    (hi : i < 32 ∨ 48 ≤ i) : b[i]? = b'[i]? := by
  have h1 : b.take 32 = b'.take 32 := congrArg Prod.fst h
  have h2 : b.drop 48 = b'.drop 48 := congrArg Prod.snd h
  rcases hi with hi | hi
  · have := congrArg (fun l : List UInt8 => l[i]?) h1
    simpa only [List.getElem?_take, hi, ite_true] using this
  · have := congrArg (fun l : List UInt8 => l[i - 48]?) h2
    simp only [List.getElem?_drop] at this
    rwa [Nat.add_sub_cancel' hi] at this

theorem byteAt_of_terms {b b' : List UInt8} (h : terms b = terms b') (i : Nat)
    (hi : i < 32 ∨ 48 ≤ i) : byteAt b i = byteAt b' i := by
  unfold byteAt
  rw [getElem?_of_terms h i hi]

theorem u64At_of_terms {b b' : List UInt8} (h : terms b = terms b') (off : Nat)
    (hoff : off + 8 ≤ 32 ∨ 48 ≤ off) : u64At b off = u64At b' off := by
  unfold u64At
  rw [byteAt_of_terms h off (by omega), byteAt_of_terms h (off + 1) (by omega),
    byteAt_of_terms h (off + 2) (by omega), byteAt_of_terms h (off + 3) (by omega),
    byteAt_of_terms h (off + 4) (by omega), byteAt_of_terms h (off + 5) (by omega),
    byteAt_of_terms h (off + 6) (by omega), byteAt_of_terms h (off + 7) (by omega)]

/-- And so the same bytes in any stretch that is clear of the two counts: the `len` bytes at `off`,
where they end by byte 32 or begin at byte 48 or after. -/
theorem slice_of_terms {b b' : List UInt8} (h : terms b = terms b') (off len : Nat)
    (hr : off + len ≤ 32 ∨ 48 ≤ off) : (b.drop off).take len = (b'.drop off).take len := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact getElem?_of_terms h _ (by omega)
  · rfl

theorem fits_of_terms {b b' : List UInt8} (h : terms b = terms b') (hf : Fits b') : Fits b :=
  ⟨by rw [byteAt_of_terms h 9 (by omega)]; exact hf.name,
   by rw [byteAt_of_terms h 10 (by omega)]; exact hf.uri⟩

/-! ## The three kinds of step -/

/-- **An opening went through, and left `after` in the drop's account.** There is a state `s` of
lean-svm's machine in which `openDrop` ran and ended in `.ok`, in a state `s'`; `o` is what its checks
found (`OpenChecked`, which every opening that goes through has passed: `openChecks_ok`), so `o.drop`
is the account it was given as its drop, the instruction's first; and `after` is the 560 bytes of that
account's data in `s'`.

What is assumed of the machine is one thing: that those 560 bytes do not run off the end of the 64-bit
address space, as no account's can, and that on a drop of pictures the first 64 bytes of its pictures
account's data are not among them (`PicsApart`), as they are not: it is another account. -/
def Opens (after : List UInt8) : Prop :=
  ∃ (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (o : OpenArgs),
    openDrop a0 n progId ixPtr ixLen s = .ok () s' ∧
    OpenChecked s a0 progId ixPtr ixLen o ∧
    (AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 ∧ PicsApart o ∧
    after = s'.readBytes (AccountView.dataPtr o.drop) 560

/-- **A claim went through, on a drop that held `before`, and left it holding `after`.** There is a
state `s` of lean-svm's machine in which `claim` ran and ended in `.ok`, in a state `s'`; `c` is the
accounts its checks found (`ClaimChecked`, which every claim that goes through has passed:
`claimAccounts_ok`), so `c.drop` is the account it was given as its drop, the instruction's second,
and `sp` the drop's other treasuries as its checks found them (`SplitChecked`);
`before` is the 560 bytes of that account's data in `s`, and `after` those bytes in `s'`.

What is assumed of the machine is what the theorems about one claim assume, and no more:

* `Setting`: no account's data is longer than Solana's 10 MiB, the input is below `2^48`, and the
  stack is below the input with 10440 bytes to take;
* `SystemModelled`: a call to the System program does what lean-svm's model of it says; or else the
  claim made no such call, the drop being free and the new assets' addresses holding no lamports
  (`NoSweep`). Of Metaplex Core nothing is assumed for a claim of one NFT; for a claim of more,
  `ManySetting`: that each call to it leaves the lengths of the accounts it is given, but the new
  asset's, as it found them, which Solana's rules make so and lean-svm's machine does not.

Nothing is assumed of what the drop holds. In particular `LeanDrop.VerifyNames.Lengths`, which those
theorems take of the state a claim begins in, is not here: `History.fits` derives it.

Nor is anything asked of which account the treasuries are. `ClaimChecked` and `SplitChecked` are of
every kind of claim, whose treasuries are accounts of their own and are paid their shares of the
price, or one of which is the buyer, who pays itself nothing; so all are steps, and a history is any
mix of them (`LeanDrop.VerifyOwn.claim_is_a_step`). -/
def Claims (before after : List UInt8) : Prop :=
  ∃ (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (c : ClaimAccounts) (sp : Splits),
    claim a0 n progId ixPtr ixLen s = .ok () s' ∧
    ClaimChecked s a0 progId c ∧
    SplitChecked s c sp ∧
    Setting s c sp ∧ NoPictures s c ∧ ManySetting s c n ∧
    (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) ∧
    before = s.readBytes (AccountView.dataPtr c.drop) 560 ∧
    after = s'.readBytes (AccountView.dataPtr c.drop) 560

/-- **A handing back went through, on a drop that held `before`, and left it holding `after`.** There
is a state `s` of lean-svm's machine in which `handBack` ran and ended in `.ok`, in a state `s'`; `h`
is the accounts its checks found (`HandBackChecked`, which every handing back that goes through has
passed: `handBackAccounts_ok`), so `h.drop` is the account it was given as its drop, the instruction's
second; `before` is the 560 bytes of that account's data in `s`, and `after` those bytes in `s'`.

What is assumed of the machine is `HandBackSetting`: no account's data is longer than Solana's 10 MiB,
the input is below `2^48`, and the stack is below the input with 576 bytes to take. Of Metaplex Core
nothing is assumed. -/
def HandsBack (before after : List UInt8) : Prop :=
  ∃ (a0 : AccountView) (progId : Ptr) (s s' : SvmState) (h : HandBackAccounts),
    handBack a0 progId s = .ok () s' ∧
    HandBackChecked s a0 progId h ∧
    HandBackSetting s h ∧
    before = s.readBytes (AccountView.dataPtr h.drop) 560 ∧
    after = s'.readBytes (AccountView.dataPtr h.drop) 560

/-! ## What is assumed of the machine can be so

The assumptions each step makes of the machine do not contradict one another: there are states that
meet them. (These are not states in which an instruction goes through, which would take a whole input
and a model of Metaplex Core that accepts the call. They show only that the bounds asked of the stack,
the input and the lengths can hold together; and `LeanDrop.VerifyFrame.systemModelled_with` shows that
`SystemModelled` leaves every other program free to do anything.) -/

theorem readU64_of_no_memory (a : UInt64) :
    SvmState.readU64 { mem := fun _ => 0 } a = 0 := by
  simp [SvmState.readU64, SvmState.readU32]

/-- A claim's: the stack where lean-svm puts it, the input where Solana does, accounts with no data,
and lean-svm's own model of the System program.

With them holds `LeanDrop.VerifyChecks.DistinctAccounts` of the eight entries from the buyer's, which
no step of a history assumes and the theorems about a claim with Metaplex Core as modelled do. Of
this state it says little: the memory is all zeros, so no entry of the input is a full one, and it
holds for want of two (`distinctAccounts_of_none`). `LeanDrop.VerifyOwn.checked_setting_can_hold` is
the state to look at for it: a whole input, with seven full entries holding seven addresses. -/
theorem claims_setting_can_hold : ∃ (s : SvmState) (c : ClaimAccounts) (sp : Splits),
    Setting s c sp ∧ SystemModelled s ∧ DistinctAccounts s c.buyer 12 := by
  have ea : (0x400000008 : UInt64).toNat = 17179869192 := rfl
  have esp : (0x200001000 : UInt64).toNat = 8589938688 := rfl
  refine ⟨{ mem := fun _ => 0 },
    ⟨0x400000008, 0x400000008, 0x400000008, 0x400000008, 0x400000008, 0x400000008, 0x400000008,
      0x400000008⟩, ⟨0x400000008, 0x400000008, 0x400000008⟩, ⟨fun A _ => ?_, ?_, ?_, ?_, ?_,
      fun _ A _ => by rw [readU64_of_no_memory]; exact Nat.zero_le _⟩,
    fun _ _ _ _ _ _ => rfl,
    distinctAccounts_of_none fun _ (hp : (0 : UInt8) = ABI.nonDupMarker) => absurd hp (by decide)⟩
  · rw [readU64_of_no_memory]
    exact Nat.zero_le _
  · show (0x400000008 : UInt64).toNat ≤ 2 ^ 48
    omega
  · show 10440 ≤ (0x200001000 : UInt64).toNat
    omega
  · show (0x200001000 : UInt64).toNat ≤ (0x400000008 : UInt64).toNat
    omega
  · -- the memory is all zeros: no entry is a full one, so there are no new assets to find
    intro xs _ ⟨_, prev, _, _, hx⟩ A hA
    exact absurd (AssetsFrom.full hx A hA).1 (by
      show ¬ (0 : UInt8) = ABI.nonDupMarker; decide)

/-- A handing back's, likewise. -/
theorem handsBack_setting_can_hold : ∃ (s : SvmState) (b : HandBackAccounts), HandBackSetting s b := by
  have ea : (0x400000008 : UInt64).toNat = 17179869192 := rfl
  have esp : (0x200001000 : UInt64).toNat = 8589938688 := rfl
  refine ⟨{ mem := fun _ => 0 },
    ⟨0x400000008, 0x400000008, 0x400000008, 0x400000008, 0x400000008, 0x400000008⟩,
    ⟨fun A _ => ?_, ?_, ?_, ?_⟩⟩
  · rw [readU64_of_no_memory]
    exact Nat.zero_le _
  · show (0x400000008 : UInt64).toNat ≤ 2 ^ 48
    omega
  · show 576 ≤ (0x200001000 : UInt64).toNat
    omega
  · show (0x200001000 : UInt64).toNat ≤ (0x400000008 : UInt64).toNat
    omega

/-! ## What one step does -/

/-- A handing back's checks find one set of accounts, as a claim's do
(`LeanDrop.VerifyPayment.claimChecked_unique`). -/
theorem handBackChecked_unique {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {b b' : HandBackAccounts} (h : HandBackChecked s a0 progId b)
    (h' : HandBackChecked s a0 progId b') : b = b' := by
  obtain ⟨c, d, a, k, y, z⟩ := b
  obtain ⟨c', d', a', k', y', z'⟩ := b'
  have next : ∀ {p q q' : AccountView}, Follows s p q → Follows s p q' → q = q' := by
    intro p q q' f f'
    unfold Follows at f f'
    rw [f] at f'
    injection f'
  have ec : c = c' := h.creator.1.trans h'.creator.1.symm
  subst ec
  have ed : d = d' := next h.drop.1 h'.drop.1
  subst ed
  have ea : a = a' := next h.auth.1 h'.auth.1
  subst ea
  have ek : k = k' := next h.collection.1 h'.collection.1
  subst ek
  have ey : y = y' := next h.sysProg.1 h'.sysProg.1
  subst ey
  have ez : z = z' := next h.coreProg.1 h'.coreProg.1
  subst ez
  rfl

/-- The drop's data, in a claim's input, is 560 bytes that do not run off the end. -/
theorem claim_drop_in_range {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) :
    (AccountView.dataPtr c.drop).toNat + 560 < 2 ^ 64 := by
  have L := layout hc hsp hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  omega

/-- **What an opening leaves.** A drop that has minted nothing and collected nothing; with a cap of at
least 1 and at most 4,294,967,295, which is as many as Metaplex Core can count in a collection; whose
whole sale, the price times the cap, fits in 64 bits; marked open; and with lengths for its two
prefixes that fit (`openDrop_ok`, `openDrop_lengths`, and what `openChecks` refuses). -/
theorem Opens.spec {b : List UInt8} (h : Opens b) :
    minted b = 0 ∧ collected b = 0 ∧ 0 < cap b ∧ cap b ≤ 4294967295 ∧
    price b * cap b < 18446744073709551616 ∧ u64At b 0 = magic.toNat ∧ Fits b := by
  obtain ⟨a0, n, progId, ixPtr, ixLen, s, s', o, hrun, ho, hd, hpa, rfl⟩ := h
  obtain ⟨o1, ho1, hw⟩ := openDrop_ok a0 n progId ixPtr ixLen s s' hrun
  obtain ⟨o2, ho2, hl⟩ := openDrop_lengths a0 n progId ixPtr ixLen s s' hrun
  obtain rfl := openChecked_unique ho ho1
  obtain rfl := openChecked_unique ho ho2
  obtain ⟨hmagic, hcap, hprice, hminted, hcollected, -⟩ := hw hd hpa
  obtain ⟨-, -, hlen⟩ := hl hd hpa
  have hm0 : u64At (s'.readBytes (AccountView.dataPtr o.drop) 560) 0
      = (s'.readU64 (AccountView.dataPtr o.drop + offMagic)).toNat :=
    u64At_readBytes s' _ 560 0 (by omega)
  rw [minted_readBytes, collected_readBytes, cap_readBytes, price_readBytes, hm0, hmagic, hcap,
    hprice, hminted, hcollected]
  exact ⟨rfl, rfl, ho1.some, ho1.cap_fits, ho1.sale_fits, rfl, (fits_readBytes s' _).mpr hlen⟩

/-- **What a claim does to the counts.** It mints `k` more, one to five, which is no more than the
cap, and counts `k` times `p` more as collected, `p` being the price of one of the drop's phases (the
phase the claim is in: `LeanDrop.VerifyWindow.priceNow_eq`), as numbers with no largest one: nothing
wrapped. This is `LeanDrop.VerifyFrame.claim_is_k_steps` said of the bytes. (The step needs the
drop's lengths to fit, which every drop with a history has: `History.fits`.) -/
theorem Claims.counts {b b' : List UInt8} (h : Claims b b') (hf : Fits b) :
    ∃ k p : Nat, 1 ≤ k ∧ k ≤ 5 ∧ p ∈ prices b ∧
      minted b' = minted b + k ∧ minted b' ≤ cap b ∧ collected b' = collected b + k * p := by
  obtain ⟨a0, n, progId, ixPtr, ixLen, s, s', c, sp, hrun, hc, hsp, hs, hnp, hmany, hm, rfl, rfl⟩ := h
  obtain ⟨c', hc', hk⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' hrun
  obtain rfl := claimChecked_unique hc hc'
  obtain ⟨h1, h5, -, h2, h3, h4⟩ := hk sp hsp hs ((fits_readBytes s _).mp hf) hnp hmany hm
  rw [minted_readBytes, minted_readBytes, collected_readBytes, collected_readBytes, cap_readBytes,
    prices_readBytes]
  exact ⟨_, _, h1, h5, VerifyWindow.priceNow_mem s _, h2, h3, h4⟩

/-- **No claim goes through on a drop that has minted its cap.** -/
theorem Claims.not_sold_out {b b' : List UInt8} (h : Claims b b') (hf : Fits b) :
    minted b < cap b := by
  obtain ⟨k, -, h1, -, -, h2, h3, -⟩ := h.counts hf
  omega

/-- **What a claim leaves alone.** On a drop whose lengths fit, a claim changes no byte outside
`minted` and `collected`: the terms after are the terms before. This is
`LeanDrop.VerifyFrame.claim_keeps_the_rest` said of the bytes. -/
theorem Claims.terms {b b' : List UInt8} (h : Claims b b') (hf : Fits b) : terms b' = terms b := by
  obtain ⟨a0, n, progId, ixPtr, ixLen, s, s', c, sp, hrun, hc, hsp, hs, hnp, hmany, hm, rfl, rfl⟩ := h
  obtain ⟨c', hc', hkeep⟩ := claim_keeps_the_rest a0 n progId ixPtr ixLen s s' hrun
  obtain rfl := claimChecked_unique hc hc'
  have hd := claim_drop_in_range hc hsp hs
  exact terms_eq_of_mem (by omega) (hkeep sp hsp hs ((fits_readBytes s _).mp hf) hnp hmany hm)

/-- **A handing back changes nothing of the drop.** This is
`LeanDrop.VerifyHandBack.handBack_keeps_the_drop` said of the bytes. -/
theorem HandsBack.same {b b' : List UInt8} (h : HandsBack b b') : b' = b := by
  obtain ⟨a0, progId, s, s', k, hrun, hc, hs, rfl, rfl⟩ := h
  obtain ⟨k', hc', hkeep⟩ := handBack_keeps_the_drop a0 progId s s' hrun
  obtain rfl := handBackChecked_unique hc hc'
  have L := handBack_layout hc hs
  have l2 := L.auth
  have hlt := k.auth.toNat_lt
  have hd := dataPtr_toNat (A := k.drop) (by omega)
  exact readBytes_eq_of_mem_eq (by omega) (hkeep hs)

/-! ## A history -/

/-- **The life of a drop**: `History b0 b` is that an opening went through and left the drop's account
holding `b0`, and that after it some claims and handings back went through, any number of them in any
order, the last of which left the account holding `b`.

**What is assumed.** In `claimed` and `handedBack` the bytes the step begins with are the bytes the
history before it ended with. That is the one thing here taken from Solana and not proven: an account's
data stays as it is from the end of one instruction to the beginning of the next, and only the program
that owns the account can change it. lean-svm does not model it, each of its runs beginning in a state
that is simply given, so it is stated here, as what a history is.

And with it: only instructions that went through are steps, a failed one changing nothing on Solana;
the steps are the instructions given this account as their drop, since the program writes a drop's
data in no other place and no other program can write it at all; there is one opening, since a drop
that is open cannot be opened again (`History.opened_once`); and each step brings what it assumes of
the machine it ran on (`Opens`, `Claims`, `HandsBack`). -/
inductive History (b0 : List UInt8) : List UInt8 → Prop
  /-- an opening went through, and left `b0` -/
  | opened : Opens b0 → History b0 b0
  /-- and then, the account holding `b`, a claim went through and left `b'` -/
  | claimed {b b' : List UInt8} : History b0 b → Claims b b' → History b0 b'
  /-- or a handing back did -/
  | handedBack {b b' : List UInt8} : History b0 b → HandsBack b b' → History b0 b'

/-- A history begins with an opening. -/
theorem History.opening {b0 b : List UInt8} (h : History b0 b) : Opens b0 := by
  induction h with
  | opened ho => exact ho
  | claimed _ _ ih => exact ih
  | handedBack _ _ ih => exact ih

/-- **The terms never change, and the lengths always fit.** Whatever went through on a drop since it
opened, every byte of its account outside `minted` and `collected` is as the opening left it, and the
lengths it records for its two prefixes fit. The second is what makes the first provable: a claim
keeps the rest of the drop given that the lengths fit when it begins, and here they are shown to,
from the opening on, by the same induction. -/
theorem History.terms_and_fits {b0 b : List UInt8} (h : History b0 b) :
    terms b = terms b0 ∧ Fits b := by
  induction h with
  | opened ho => exact ⟨rfl, ho.spec.2.2.2.2.2.2⟩
  | claimed _ hc ih =>
    have ht := hc.terms ih.2
    exact ⟨ht.trans ih.1, fits_of_terms ht ih.2⟩
  | handedBack _ hb ih =>
    rw [hb.same]
    exact ih

/-- **The terms never change.** After any sequence of claims and handings back, the drop's terms are
those it opened with: everything in its account but `minted` and `collected`. -/
theorem History.terms {b0 b : List UInt8} (h : History b0 b) : terms b = terms b0 :=
  h.terms_and_fits.1

/-- **The lengths always fit**: `LeanDrop.VerifyNames.Lengths`, of every drop with a history. It is
derived, from what an opening leaves and what each step keeps, and assumed of no step. -/
theorem History.fits {b0 b : List UInt8} (h : History b0 b) : Fits b := h.terms_and_fits.2

/-- So every byte outside `minted` and `collected` (bytes 32 to 48) is the byte the opening left. -/
theorem History.byte {b0 b : List UInt8} (h : History b0 b) (i : Nat) (hi : i < 32 ∨ 48 ≤ i) :
    b[i]? = b0[i]? := getElem?_of_terms h.terms i hi

/-- And every stretch of the account that is clear of the two counts is as the opening left it: the
magic `(b.drop 0).take 8`, the bump, the two lengths and the limit per wallet `(b.drop 8).take 8`, the
treasury `(b.drop 48).take 32`, the collection `(b.drop 80).take 32`, the name prefix
`(b.drop 112).take 32`, the URI prefix `(b.drop 144).take 128`, the start and the stop
`(b.drop 272).take 16`, the creator `(b.drop 288).take 32`, the allowlist's root
`(b.drop 320).take 32`, and the other treasuries, their shares and how many there are
`(b.drop 352).take 101`. -/
theorem History.slice {b0 b : List UInt8} (h : History b0 b) (off len : Nat)
    (hr : off + len ≤ 32 ∨ 48 ≤ off) : (b.drop off).take len = (b0.drop off).take len :=
  slice_of_terms h.terms off len hr

/-- **The split never changes.** The drop's second, third and fourth treasuries, the four shares and
the count of treasuries, bytes 352 to 453 of its data, are after any sequence of claims and handings
back those the opening left: `History.slice`, at the 101 bytes an opening copies there. (What they are
after the opening, a split the drop can pay, is `LeanDrop.VerifyText.openDrop_records_a_split`; and
the first treasury, at bytes 48 to 80, is the opening's too.) -/
theorem History.split {b0 b : List UInt8} (h : History b0 b) :
    (b.drop 352).take 101 = (b0.drop 352).take 101 ∧ (b.drop 48).take 32 = (b0.drop 48).take 32 :=
  ⟨h.slice 352 101 (Or.inr (by decide)), h.slice 48 32 (Or.inr (by decide))⟩

/-- The cap and the price are those of the opening. -/
theorem History.cap_and_price {b0 b : List UInt8} (h : History b0 b) :
    cap b = cap b0 ∧ price b = price b0 :=
  ⟨u64At_of_terms h.terms 16 (by omega), u64At_of_terms h.terms 24 (by omega)⟩

/-- **A drop that is open stays open, and cannot be opened again.** A drop with a history has the
program's magic in its first eight bytes; an opening refuses an account that has anything but zeros
there (`OpenChecked.fresh`). So no opening goes through on an account holding the bytes a history
ended with: after its opening, the instructions that go through on a drop are claims and handings
back, which is what `History` lists. -/
theorem History.opened_once {b0 b : List UInt8} (h : History b0 b)
    {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64} {s : SvmState} {o : OpenArgs}
    (ho : OpenChecked s a0 progId ixPtr ixLen o) :
    s.readBytes (AccountView.dataPtr o.drop) 560 ≠ b := by
  intro hb
  have hm : u64At b 0 = magic.toNat :=
    (u64At_of_terms h.terms 0 (by omega)).trans h.opening.spec.2.2.2.2.2.1
  rw [← hb, u64At_readBytes s _ 560 0 (by omega)] at hm
  have hf : s.readU64 (AccountView.dataPtr o.drop + UInt64.ofNat 0) = 0 := ho.fresh
  rw [hf] at hm
  have e0 : (0 : UInt64).toNat = 0 := rfl
  have em : magic.toNat = 5786934499518530892 := rfl
  omega

/-- Drops with the same terms have the same phases and prices. -/
theorem prices_of_terms {b b' : List UInt8} (h : terms b = terms b') : prices b = prices b' := by
  unfold prices phases price price2 price3
  rw [byteAt_of_terms h 552 (by omega), u64At_of_terms h 24 (by omega),
    u64At_of_terms h 464 (by omega), u64At_of_terms h 512 (by omega)]

theorem phasesValid_of_terms {b b' : List UInt8} (h : terms b = terms b') :
    PhasesValid b ↔ PhasesValid b' := by
  unfold PhasesValid phases start stop start2 start3 cap price price2 price3
  rw [byteAt_of_terms h 552 (by omega), u64At_of_terms h 272 (by omega),
    u64At_of_terms h 280 (by omega), u64At_of_terms h 456 (by omega),
    u64At_of_terms h 504 (by omega), u64At_of_terms h 16 (by omega), u64At_of_terms h 24 (by omega),
    u64At_of_terms h 464 (by omega), u64At_of_terms h 512 (by omega)]

/-- The phases and their prices are those of the opening. -/
theorem History.same_prices {b0 b : List UInt8} (h : History b0 b) : prices b = prices b0 :=
  prices_of_terms h.terms

/-- **The counts.** After any sequence of claims and handings back, a drop has minted no more than its
cap, and counts as collected exactly the sum of the prices it charged, one for each NFT minted, each
the price of one of its phases (the phase of the claim that minted it), as numbers with no largest
one; its cap is at least 1 and at most 4,294,967,295; and its first phase's whole sale, the price
times the cap, fits in 64 bits. -/
theorem History.counts {b0 b : List UInt8} (h : History b0 b) :
    minted b ≤ cap b ∧
    (∃ charged : List Nat, charged.length = minted b ∧ collected b = charged.sum ∧
      ∀ p ∈ charged, p ∈ prices b) ∧
    0 < cap b ∧ cap b ≤ 4294967295 ∧ price b * cap b < 18446744073709551616 := by
  induction h with
  | opened ho =>
    obtain ⟨hm, hcol, h1, h2, h3, -⟩ := ho.spec
    rw [hm, hcol]
    exact ⟨Nat.zero_le _, ⟨[], rfl, rfl, fun _ hp => absurd hp List.not_mem_nil⟩, h1, h2, h3⟩
  | claimed hist hc ih =>
    obtain ⟨i1, ⟨charged, j1, j2, j3⟩, i3, i4, i5⟩ := ih
    obtain ⟨k, p, -, -, hp, c1, c2, c3⟩ := hc.counts hist.fits
    have ht := hc.terms hist.fits
    have ecap : cap _ = cap _ := u64At_of_terms ht 16 (by omega)
    have eprice : price _ = price _ := u64At_of_terms ht 24 (by omega)
    have eprices := prices_of_terms ht
    rw [ecap, eprice, eprices]
    refine ⟨by omega, ⟨charged ++ List.replicate k p, ?_, ?_, ?_⟩, i3, i4, i5⟩
    · rw [List.length_append, List.length_replicate, j1, c1]
    · rw [c3, List.sum_append, Math.sum_replicate, j2]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact j3 q hq
      · rw [List.eq_of_mem_replicate hq]; exact hp
  | handedBack _ hb ih =>
    rw [hb.same]
    exact ih

/-- **What is collected is the sum of the prices charged** (`History.counts`, said on its own). -/
theorem History.collected_is_sum_of_prices {b0 b : List UInt8} (h : History b0 b) :
    ∃ charged : List Nat, charged.length = minted b ∧ collected b = charged.sum ∧
      ∀ p ∈ charged, p ∈ prices b :=
  h.counts.2.1

/-- **On a drop of one phase, what is collected is the price times what is minted**, as it was
before drops had phases. -/
theorem History.collected_one_phase {b0 b : List UInt8} (h : History b0 b) (h1 : phases b ≤ 1) :
    collected b = price b * minted b := by
  obtain ⟨charged, j1, j2, j3⟩ := h.collected_is_sum_of_prices
  have hp : prices b = [price b] := by
    unfold prices Math.phasePrices
    rw [if_neg (by omega), if_neg (by omega)]
  have hall : ∀ p ∈ charged, p = price b := fun p hp' => by
    have := j3 p hp'
    rw [hp] at this
    exact List.mem_singleton.mp this
  rw [j2, List.eq_replicate_iff.mpr ⟨j1, hall⟩, Math.sum_replicate, Nat.mul_comm]

/-- **What is collected is at most the highest phase price times what is minted.** -/
theorem History.collected_le_max {b0 b : List UInt8} (h : History b0 b) :
    collected b ≤ maxPrice b * minted b := by
  obtain ⟨charged, j1, j2, j3⟩ := h.collected_is_sum_of_prices
  rw [j2, ← j1]
  exact Math.collected_le_max charged _ fun p hp => Math.le_maxPrice (j3 p hp)

/-- **What is collected never overflows.** Of a drop whose phases are as an opening checks them
(`PhasesValid`, which every opening leaves: `LeanDrop.VerifyText.openDrop_records_valid_phases`):
each phase's price times the cap fits in 64 bits; and for any of its prices `p` and any `k` NFTs more
that the cap leaves room for, what is collected plus `k` times `p` fits in 64 bits too. So no claim on
it is refused for the count of lamports collected (`LeanDrop.Verify.claimStep_succeeds`). -/
theorem History.never_overflows {b0 b : List UInt8} (h : History b0 b) (hv : PhasesValid b0) :
    (∀ p ∈ prices b, p * cap b < 2 ^ 64) ∧
    ∀ p ∈ prices b, ∀ k : Nat, minted b + k ≤ cap b → collected b + k * p < 2 ^ 64 := by
  have hv' : PhasesValid b := (phasesValid_of_terms h.terms).mpr hv
  have hfit : ∀ p ∈ prices b, p * cap b < 2 ^ 64 := fun p hp => Math.phasePrices_fit hv' hp
  refine ⟨hfit, fun p hp k hk => ?_⟩
  obtain ⟨m, hm, hmfit⟩ := Math.exists_bound (cap b) (prices b) hfit
  obtain ⟨charged, j1, j2, j3⟩ := h.collected_is_sum_of_prices
  have hsum : collected b ≤ m * minted b := by
    rw [j2, ← j1]
    exact Math.collected_le_max charged m fun q hq => hm q (j3 q hq)
  have hkp : k * p ≤ k * m := Nat.mul_le_mul_left _ (hm p hp)
  have hcap : m * (minted b + k) ≤ m * cap b := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_add] at hcap
  rw [Nat.mul_comm k m] at hkp
  omega

/-- So a drop of one phase with a history is sound, in the model's sense. -/
theorem History.sound {b0 b : List UInt8} (h : History b0 b) (h1 : phases b ≤ 1) :
    Math.Sound (model b) :=
  ⟨h.counts.1, h.collected_one_phase h1⟩

/-! ## The history is the model's -/

/-- In the model, on a sound drop with room for them, `k` claims all go through: they mint the next
`k` numbers and leave the drop with `k` more minted. -/
theorem claims_go_through (cap price : Nat) : ∀ (k m : Nat), m + k ≤ cap →
    Math.claims ⟨cap, price, m, price * m⟩ k
      = (List.range' (m + 1) k, ⟨cap, price, m + k, price * (m + k)⟩) := by
  intro k
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    have hc : Math.claim ⟨cap, price, m, price * m⟩
        = some (m + 1, ⟨cap, price, m + 1, price * (m + 1)⟩) := by
      unfold Math.claim
      rw [ite_eq_left (show m < cap by omega)]
      rfl
    unfold Math.claims
    rw [hc]
    simp only
    rw [ih (m + 1) (by omega), List.range'_succ]
    have e : m + 1 + k = m + (k + 1) := by omega
    rw [e]

/-- **The history is the model's.** Take the model's drop, opened with the cap and the price this drop
opened with, and make on it the claims this drop's history made, each of as many NFTs and at the price
of the phase it was in (`LeanDrop.Math.claimsAt`). Every one goes through; they mint the numbers 1, 2,
3, … up to the count this drop has minted, in order; and they leave the model's drop with exactly the
four counts this drop's account holds. So whatever `LeanDrop.Math` proves of claims at phase prices on
a drop from its opening (`LeanDrop.Math.collected_is_sum_of_prices`) is true of what the account
holds after any history. -/
theorem History.is_the_model's {b0 b : List UInt8} (h : History b0 b) :
    ∃ steps : List (Nat × Nat), (∀ st ∈ steps, st.2 ∈ prices b0) ∧
      (Math.claimsAt (Math.opened (cap b0) (price b0)) steps).1 = List.range' 1 (minted b) ∧
      (Math.claimsAt (Math.opened (cap b0) (price b0)) steps).2.1 = model b := by
  induction h with
  | opened ho =>
    obtain ⟨hm, hcol, -⟩ := ho.spec
    refine ⟨[], fun _ hs => absurd hs List.not_mem_nil, ?_, ?_⟩
    · rw [hm]; rfl
    · unfold model; rw [hm, hcol]; rfl
  | @claimed b1 b2 hist hc ih =>
    obtain ⟨steps, h1, h2, h3⟩ := ih
    obtain ⟨k, p, k1, k5, hp, c1, c2, c3⟩ := hc.counts hist.fits
    have ht := hc.terms hist.fits
    have ecap : cap b2 = cap b1 := u64At_of_terms ht 16 (by omega)
    have eprice : price b2 = price b1 := u64At_of_terms ht 24 (by omega)
    have hstep : Math.claimAt (model b1) k p = some (List.range' (minted b1 + 1) k, model b2) := by
      unfold Math.claimAt model
      rw [if_neg (by dsimp only; omega)]
      dsimp only
      rw [c1, c3, ecap, eprice]
    refine ⟨steps ++ [(k, p)], fun st hst => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hst with hst | hst
      · exact h1 st hst
      · rw [List.mem_singleton.mp hst]
        show p ∈ prices b0
        rw [← hist.same_prices]; exact hp
    · rw [Math.claimsAt_append, h3, Math.claimsAt_single hstep, h2, c1]
      dsimp only
      rw [Nat.add_comm (minted b1) 1, List.range'_append_1]
    · rw [Math.claimsAt_append, h3, Math.claimsAt_single hstep]
  | handedBack _ hb ih =>
    rw [hb.same]
    exact ih

/-- **And of a drop of one phase, as before**: make as many claims on the model's drop as this drop
has minted, each of one NFT at the drop's price (`LeanDrop.Math.claims`). They mint 1, 2, 3, … and
leave the model's drop with exactly the four counts this drop's account holds. -/
theorem History.is_the_model's_one_phase {b0 b : List UInt8} (h : History b0 b)
    (h1 : phases b0 ≤ 1) :
    Math.claims (Math.opened (cap b0) (price b0)) (minted b)
      = (List.range' 1 (minted b), model b) := by
  have h1' : phases b ≤ 1 := by
    rw [show phases b = phases b0 from byteAt_of_terms h.terms 552 (by omega)]; exact h1
  have hle := h.counts.1
  have hcol := h.collected_one_phase h1'
  obtain ⟨ecap, eprice⟩ := h.cap_and_price
  have := claims_go_through (cap b0) (price b0) (minted b) 0 (by omega)
  rw [Nat.zero_add, Nat.zero_add] at this
  unfold model
  rw [hcol, ecap, eprice]
  exact this

/-- Some more steps on a drop, from when it held `b`: claims and handings back, any number of them in
any order, the last of which left it holding `b'`; and `ns`, the numbers of the NFTs the claims among
them minted, in order. The numbers a claim mints are those after the count minted before it, up to
the count minted after it: one for a claim of one NFT, up to five for a claim of more
(`LeanDrop.VerifyFrame.claim_names_the_nft` is that the first is the number in the first NFT's name).
The same is assumed here as in `History`: each step begins with the bytes the one before it left. -/
inductive Steps (b : List UInt8) : List Nat → List UInt8 → Prop
  /-- no step at all -/
  | refl : Steps b [] b
  /-- and then a claim, which minted the numbers after `minted b1` up to `minted b2` -/
  | claimed {ns : List Nat} {b1 b2 : List UInt8} :
      Steps b ns b1 → Claims b1 b2 →
        Steps b (ns ++ List.range' (minted b1 + 1) (minted b2 - minted b1)) b2
  /-- or a handing back, which mints nothing -/
  | handedBack {ns : List Nat} {b1 b2 : List UInt8} : Steps b ns b1 → HandsBack b1 b2 → Steps b ns b2

/-- A history is an opening and the steps after it. -/
theorem History.steps {b0 b : List UInt8} (h : History b0 b) : ∃ ns, Steps b0 ns b := by
  induction h with
  | opened _ => exact ⟨[], .refl⟩
  | claimed _ hc ih => obtain ⟨ns, hs⟩ := ih; exact ⟨_, hs.claimed hc⟩
  | handedBack _ hb ih => obtain ⟨ns, hs⟩ := ih; exact ⟨ns, hs.handedBack hb⟩

/-- And a history goes on by any further steps. -/
theorem History.and_then {b0 b b' : List UInt8} {ns : List Nat} (h : History b0 b)
    (hs : Steps b ns b') : History b0 b' := by
  induction hs with
  | refl => exact h
  | claimed _ hc ih => exact ih.claimed hc
  | handedBack _ hb ih => exact ih.handedBack hb

/-- Some steps from a drop whose lengths fit leave a drop whose lengths fit. -/
theorem Steps.fits {b b' : List UInt8} {ns : List Nat} (h : Steps b ns b') (hf : Fits b) :
    Fits b' := by
  induction h with
  | refl => exact hf
  | claimed _ hc ih => exact fits_of_terms (hc.terms ih) ih
  | handedBack _ hb ih => rw [hb.same]; exact ih

/-- The claims among some steps mint the next numbers in order: from a drop that has minted `m`, and
whose lengths fit, they are `m + 1, m + 2, …` up to the count minted after, which is `m` and how many
NFTs the claims minted. -/
theorem Steps.numbers {b b' : List UInt8} {ns : List Nat} (h : Steps b ns b') (hf : Fits b) :
    minted b' = minted b + ns.length ∧ ns = List.range' (minted b + 1) ns.length := by
  induction h with
  | refl => exact ⟨(Nat.add_zero _).symm, rfl⟩
  | @claimed ns0 b1 b2 hs hc ih =>
    obtain ⟨i1, i2⟩ := ih
    obtain ⟨k, -, -, -, -, c1, -, -⟩ := hc.counts (hs.fits hf)
    have hk : minted b2 - minted b1 = k := by omega
    rw [hk, List.length_append, List.length_range']
    refine ⟨by omega, ?_⟩
    calc ns0 ++ List.range' (minted b1 + 1) k
        = List.range' (minted b + 1) ns0.length ++
            List.range' (minted b + 1 + 1 * ns0.length) k := by
          rw [← i2, i1]; congr 2; omega
      _ = List.range' (minted b + 1) (ns0.length + k) := List.range'_append ..
  | handedBack _ hb ih =>
    rw [hb.same]
    exact ih

/-- **The claims in a history minted 1, 2, 3, …, each number once.** Of a drop that opened holding
`b0`, after steps whose claims minted the numbers `ns`: there were as many claims as the drop has
minted; the numbers are 1, 2, 3, … up to that count, in the order of the claims, so none was issued
twice and each is between 1 and the cap; and they are the numbers the model's drop mints over the
same claims, each at its phase's price (`History.is_the_model's`). -/
theorem History.numbered {b0 b : List UInt8} {ns : List Nat} (ho : Opens b0) (hs : Steps b0 ns b) :
    ns.length = minted b ∧ ns = List.range' 1 (minted b) ∧ ns.Nodup ∧
    (∀ n ∈ ns, 1 ≤ n ∧ n ≤ cap b0) ∧
    ∃ steps : List (Nat × Nat), (∀ st ∈ steps, st.2 ∈ prices b0) ∧
      ns = (Math.claimsAt (Math.opened (cap b0) (price b0)) steps).1 := by
  have h : History b0 b := (History.opened ho).and_then hs
  obtain ⟨n1, n2⟩ := hs.numbers ho.spec.2.2.2.2.2.2
  rw [ho.spec.1, Nat.zero_add] at n1 n2
  have e : ns = List.range' 1 (minted b) := by rw [n1]; exact n2
  obtain ⟨steps, hst, hmodel, -⟩ := h.is_the_model's
  have hle := h.counts.1
  have ecap := h.cap_and_price.1
  refine ⟨n1.symm, e, ?_, ?_, steps, hst, e.trans hmodel.symm⟩
  · rw [e]; exact List.nodup_range'
  · intro n hn
    rw [e, List.mem_range'] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    omega

/-- **Once a drop has minted its cap, its account never changes again.** Whatever claims and handings
back go through on it from then on, there is no claim among them (`Claims.not_sold_out`), and a
handing back changes nothing: all 560 bytes are as they were, `minted` and `collected` among them. -/
theorem Steps.sold_out {b b' : List UInt8} {ns : List Nat} (h : Steps b ns b')
    (hsold : minted b = cap b) (hf : Fits b) : b' = b ∧ ns = [] := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | claimed _ hc ih =>
    obtain ⟨rfl, -⟩ := ih
    have := hc.not_sold_out hf
    omega
  | handedBack _ hb ih =>
    obtain ⟨rfl, rfl⟩ := ih
    exact ⟨hb.same, rfl⟩

/-! ## The entry point -/

/-- lean-svm's parser of an instruction's input only reads. What it returns: the number of accounts,
which is the input's first word; the first account's entry, 8 bytes in; and, with `after` where
skipping that many entries ends, the instruction's data (its length the word at `after`, its bytes
from 8 after that) and the program's address, which follows the data. -/
theorem parseIxOnly_ok {input : Ptr} {s s' : SvmState} {r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr}
    (h : Input.parseIxOnly input s = .ok r s') :
    s' = s ∧ ∃ after : Ptr,
      Input.skipAccounts (input + 8) (s.readU64 input) s = .ok after s ∧
      r = (s.readU64 input, input + 8, ⟨after + 8, s.readU64 after⟩,
        after + 8 + s.readU64 after) := by
  unfold Input.parseIxOnly Input.numAccounts Input.firstAccount at h
  obtain ⟨n, s1, h1, h⟩ := bind_ok h
  unfold rawLoadU64 at h1
  cases h1
  obtain ⟨after, s1, h1, h⟩ := bind_ok h
  obtain rfl := Input.skipAccounts_preserves_state _ _ _ _ _ h1
  obtain ⟨len, s2, h2, h⟩ := bind_ok h
  unfold rawLoadU64 at h2
  cases h2
  obtain ⟨rfl, rfl⟩ := pure_ok h
  exact ⟨rfl, after, h1, rfl⟩

/-- **The entry point runs one of the five instructions.** A run of `entrypoint` that goes through,
from a state `s` to a state `s'`, is exactly this: lean-svm's parser of the input returned, changing
nothing, a number of accounts `n`, the first account `a0`, the instruction's data `ix` and the
program's address `progId` (`parseIxOnly_ok` says what they are); the data has at least one byte; and
by that first byte

* 0, with six accounts, or seven on a drop of pictures: `openDrop a0 n progId ix.ptr ix.len` ran from
  `s` and ended in `.ok`, in `s'`;
* 1, with eight accounts to nineteen: `claim a0 n progId ix.ptr ix.len` did (how many of those it
  takes is the drop's to say: `LeanDrop.pictureRule`, `LeanDrop.VerifyReceipts.walletRule_ok`);
* 2, with six accounts: `handBack a0 progId` did;
* 3, with three accounts: `addPictures a0 progId ix.ptr ix.len` did;
* 4, with eleven accounts to fifteen: `openPack a0 n progId` did (how many of those it takes is the
  drop's to say: ten and one for each card of a pack, `LeanDrop.packAccounts`).

There is no sixth: any other first byte, and any other number of accounts, is refused. -/
theorem entrypoint_ok (input : Ptr) (s s' : SvmState) (h : entrypoint input s = .ok () s') :
    ∃ (n : UInt64) (a0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      1 ≤ ix.len.toNat ∧
      ((s.readU8 ix.ptr = 0 ∧ (n = 6 ∨ n = 7) ∧ openDrop a0 n progId ix.ptr ix.len s = .ok () s') ∨
       (s.readU8 ix.ptr = 1 ∧ (8 ≤ n ∧ n ≤ 19) ∧ claim a0 n progId ix.ptr ix.len s = .ok () s') ∨
       (s.readU8 ix.ptr = 2 ∧ n = 6 ∧ handBack a0 progId s = .ok () s') ∨
       (s.readU8 ix.ptr = 3 ∧ n = 3 ∧ addPictures a0 progId ix.ptr ix.len s = .ok () s') ∨
       (s.readU8 ix.ptr = 4 ∧ (11 ≤ n ∧ n ≤ 15) ∧ openPack a0 n progId s = .ok () s')) := by
  unfold entrypoint at h
  obtain ⟨r, s1, hparse, h⟩ := bind_ok h
  obtain ⟨hs1, -⟩ := parseIxOnly_ok hparse
  subst s1
  obtain ⟨n, a0, ix, progId⟩ := r
  dsimp only at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlen, rfl⟩ := require_ok' h1
  obtain ⟨op, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  have e0 : ix.ptr + 0 = ix.ptr := UInt64.add_zero _
  rw [e0] at h
  have hlen' : 1 ≤ ix.len.toNat := by
    simp only [ge_iff_le, decide_eq_true_eq] at hlen
    exact UInt64.le_iff_toNat_le.mp hlen
  refine ⟨n, a0, ix, progId, hparse, hlen', ?_⟩
  split at h
  · next hop =>
    have key : ∃ pic : UInt8, (SolanaM.require (n == if (pic == 0) = true then 6 else 7)
        Err.notEnoughAccountKeys >>= fun _ => openDrop a0 n progId ix.ptr ix.len) s = .ok () s' := by
      split at h
      · obtain ⟨pic, s1, h1, h⟩ := bind_ok h
        obtain ⟨rfl, rfl⟩ := loadU8_ok h1
        exact ⟨_, h⟩
      · obtain ⟨pic, s1, h1, h⟩ := bind_ok h
        obtain ⟨rfl, rfl⟩ := pure_ok' h1
        exact ⟨_, h⟩
    obtain ⟨pic, h⟩ := key
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hn, rfl⟩ := require_ok' h1
    refine Or.inl ⟨by simpa using hop, ?_, h⟩
    simp only [beq_iff_eq] at hn
    split at hn
    · exact Or.inl hn
    · exact Or.inr hn
  · split at h
    · next hop =>
      obtain ⟨_, s1, h1, h⟩ := bind_ok h
      obtain ⟨hn, rfl⟩ := require_ok' h1
      exact Or.inr (Or.inl ⟨by simpa using hop, by simpa using hn, h⟩)
    · split at h
      · next hop =>
        obtain ⟨_, s1, h1, h⟩ := bind_ok h
        obtain ⟨hn, rfl⟩ := require_ok' h1
        exact Or.inr (Or.inr (Or.inl ⟨by simpa using hop, by simpa using hn, h⟩))
      · split at h
        · next hop =>
          obtain ⟨_, s1, h1, h⟩ := bind_ok h
          obtain ⟨hn, rfl⟩ := require_ok' h1
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa using hop, by simpa using hn, h⟩)))
        · split at h
          · next hop =>
            obtain ⟨_, s1, h1, h⟩ := bind_ok h
            obtain ⟨hn, rfl⟩ := require_ok' h1
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simpa using hop, by simpa using hn, h⟩)))
          · cases h

/-- **And so it takes one of the three steps.** A run of `entrypoint` that goes through, from `s` to
`s'`, did one of these, by the first byte of the instruction's data:

* it opened a drop: its checks found `o`, and, the 560 bytes of `o.drop`'s data not running off the
  end of the address space, `Opens` holds of those bytes in `s'`;
* it claimed: its checks found `c`, and the drop's other treasuries `sp` (`SplitChecked`), and, on
  the machine a claim runs on (`Setting`, `ManySetting`, and `SystemModelled` or a claim that makes no
  call to the System program), `Claims` holds of the bytes of `c.drop`'s data in `s` and in `s'`;
* it handed back: its checks found `b`, and, on the machine a handing back runs on
  (`HandBackSetting`), `HandsBack` holds of the bytes of `b.drop`'s data in `s` and in `s'`.

So the steps of a `History` are runs of the program's entry point, which is what Solana calls: every
instruction to the program that goes through, on that machine, is one of them. -/
theorem entrypoint_step (input : Ptr) (s s' : SvmState) (h : entrypoint input s = .ok () s') :
    ∃ (n : UInt64) (a0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, a0, ix, progId) s ∧
      ((s.readU8 ix.ptr = 0 ∧ ∃ o : OpenArgs, OpenChecked s a0 progId ix.ptr ix.len o ∧
          ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → PicsApart o →
            Opens (s'.readBytes (AccountView.dataPtr o.drop) 560))) ∨
       (s.readU8 ix.ptr = 1 ∧ ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
          ∀ sp : Splits, SplitChecked s c sp → (Setting s c sp → NoPictures s c → ManySetting s c n →
            (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
              NoSweep s c n)) →
            Claims (s.readBytes (AccountView.dataPtr c.drop) 560)
              (s'.readBytes (AccountView.dataPtr c.drop) 560))) ∨
       (s.readU8 ix.ptr = 2 ∧ ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
          (HandBackSetting s b →
            HandsBack (s.readBytes (AccountView.dataPtr b.drop) 560)
              (s'.readBytes (AccountView.dataPtr b.drop) 560))) ∨
       (s.readU8 ix.ptr = 3 ∧ addPictures a0 progId ix.ptr ix.len s = .ok () s') ∨
       (s.readU8 ix.ptr = 4 ∧ openPack a0 n progId s = .ok () s')) := by
  obtain ⟨n, a0, ix, progId, hparse, -, hrun⟩ := entrypoint_ok input s s' h
  refine ⟨n, a0, ix, progId, hparse, ?_⟩
  rcases hrun with ⟨hop, -, hrun⟩ | ⟨hop, -, hrun⟩ | ⟨hop, -, hrun⟩ | ⟨hop, -, hrun⟩ | ⟨hop, -, hrun⟩
  · obtain ⟨o, ho, -⟩ := openDrop_ok a0 n progId ix.ptr ix.len s s' hrun
    exact Or.inl ⟨hop, o, ho, fun hd hpa =>
      ⟨a0, n, progId, ix.ptr, ix.len, s, s', o, hrun, ho, hd, hpa, rfl⟩⟩
  · obtain ⟨c, hc, -⟩ := claim_was_in_the_window a0 n progId ix.ptr ix.len s s' hrun
    exact Or.inr (Or.inl ⟨hop, c, hc, fun sp hsp hs hnp hmany hm =>
      ⟨a0, n, progId, ix.ptr, ix.len, s, s', c, sp, hrun, hc, hsp, hs, hnp, hmany, hm, rfl, rfl⟩⟩)
  · obtain ⟨b, hb, -⟩ := handBack_ok a0 progId s s' hrun
    exact Or.inr (Or.inr (Or.inl ⟨hop, b, hb, fun hs =>
      ⟨a0, progId, s, s', b, hrun, hb, hs, rfl, rfl⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hop, hrun⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hop, hrun⟩)))

end LeanDrop.VerifyHistory
