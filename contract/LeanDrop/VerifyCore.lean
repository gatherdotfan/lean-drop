import LeanDrop.CoreModel
import LeanDrop.VerifyPayment
import LeanDrop.VerifyHandBack

/-!
# What the calls to Metaplex Core leave, if Core is as modelled

Every other file here takes Metaplex Core to be unknown: whatever Core does, the drop's account is
kept, the treasury has the price, and so on. This file takes Core to be as `LeanDrop.CoreModel` says
(`CoreModelled`), and proves what each of the program's three instructions then leaves in its accounts:

* `claim_makes_the_nft`: a claim whose treasury is not its buyer leaves a new asset of Core's, owned
  by the buyer, in the drop's collection, with the drop's name and URI for it; the asset holding its
  rent and Core's fee, the buyer the less for them and for the price, the treasury the price more; and
  the collection counting one more. `claim_mints` is that and the other case together (`Minted`): a
  buyer who is the drop's treasury is the less for the asset's rent and Core's fee and for no price
  (`LeanDrop.VerifyOwn.claim_makes_the_nft`). `claim_counts_with_the_collection`: so, in either case,
  the drop's count and the collection's go up together.
* `handBack_changes_only_the_authority`: a handing back changes the collection's update authority and
  nothing else. `handBack_takes_the_collection_from_its_authority`: and it takes it from the account
  it was given as the drop's authority, and gives it to a creator who did not have it.
* `openDrop_makes_the_collection`, `openDrop_makes_the_collection_with_royalties`: an opening leaves a
  new collection of Core's with the drop's authority as its update authority, the name and the URI it
  was given and, if it was given royalty creators, the Royalties plugin; holding its rent, which the
  payer paid.

These theorems are about Core *as modelled*, and about runs that go through. The model is our reading
of Core and is compared with the real program by test, not by proof; and where the real Core refuses a
call the model may let it through. So what is proven is: on a machine whose other programs are the
System program as lean-svm models it and Core as `LeanDrop.CoreModel` models it, an instruction that
ends in `.ok` left exactly this.

Three things said here of a claim no longer rest on the model: that the new asset's account is Core's,
how long its data is, and what that data is (`Claimed.owner`, `.len` and `.data`, and the same three of
`Minted`). A claim now reads the account back after its call and does not go through unless they are
so (`LeanDrop.checkMinted`), and `LeanDrop.VerifyNft.claim_leaves_the_nft` proves the three of a claim
that goes through, whatever program answers at Core's address. The model is still what the rest is
known by: the lamports of the asset and of the buyer, the collection's counts, and what the model went
through on.

## What is assumed of the input

One thing, of a claim and of an opening, and of a handing back where it is said to have one way
through: `LeanDrop.VerifyChecks.DistinctAccounts`, that no two full entries of the instruction's
input hold the same address. It is so of every input Solana gives a program, which writes an account
an instruction names twice in full only once; lean-svm's memory does not enforce it. The model finds
an account by its address, as Core does, so with two entries holding one address it could find the
wrong one. Each theorem uses one case of it, which follows from it and the instruction's checks: that
the authority account's address is not the buyer's (a claim), not the payer's (an opening), and not
Core's own or the creator's (a handing back). `claim_mints_where_the_authority_is_not_the_buyer` and
`openDrop_makes_where_the_authority_is_not_the_payer` are the two theorems the others here come from,
stated with that one case in place of the general assumption.

## What lean-svm commits of what a called program writes

`sysInvokeSignedC` asks the machine's handler for a return code and a proposed memory, and when the
code is 0 it takes from the proposed memory only the bytes `cpiAddrWritable` allows: of each account
the call was given as writable, the 8 bytes of its lamports, the 32 of its owner, the 8 of its length
where the runtime keeps it (after the lamports), the 8 of its length in the caller's own description
of the account (`infoPtr + 16`), and its data, up to the length the proposed memory has at
`infoPtr + 16` if that is more than the account had, and no more than 10240 bytes more.

So of the model's patches: an account's new data, its length after the lamports, its owner and its
lamports are committed when the account was given as writable, and so is the length the model writes
into the caller's description of it, which is in the caller's stack and is what lets the new data
through. A patch to an account's data past the length it had is committed only if the model also
raised that length. The model's `createAsset` writes the collection's two counts where the
collection's name and URI lengths say they are, without looking at how long the account is; the
theorems here take the collection to be long enough for them (`CollectionFits`), as every collection
Core has made is.
-/

namespace LeanDrop.VerifyCore

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
  LeanDrop.VerifyPayment
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson)
open LeanDrop.CoreModel (Patch)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## Core, as modelled -/

/-- Metaplex Core is as `LeanDrop.CoreModel` models it: a call to the program whose address is Core's
is answered with the model's return code, and with memory as the model's writes leave it. Nothing is
assumed of any other program. -/
def CoreModelled (rentPerByte : UInt64) (s : SvmState) : Prop :=
  ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation), CoreModel.isCore mem inv.progKeyPtr = true →
    s.cpiHandler mem inv =
      ((CoreModel.core rentPerByte mem inv).1,
        CoreModel.apply (CoreModel.core rentPerByte mem inv).2 mem)

/-- A machine can meet both: one whose other programs are `LeanDrop.CoreModel.handler`, which is the
System program as lean-svm models it and Core as modelled. Core's address is not all zeros, so the two
do not clash. -/
theorem modelled_with_handler (rentPerByte : UInt64) (s : SvmState) :
    SystemModelled { s with cpiHandler := CoreModel.handler rentPerByte } ∧
    CoreModelled rentPerByte { s with cpiHandler := CoreModel.handler rentPerByte } := by
  refine ⟨fun mem inv k0 k1 k2 k3 => ?_, fun mem inv hcore => ?_⟩
  · have hno : CoreModel.isCore mem inv.progKeyPtr = false := by
      unfold CoreModel.isCore
      rw [k0]
      rfl
    show CoreModel.handler rentPerByte mem inv = defaultCpiHandler mem inv
    unfold CoreModel.handler
    rw [hno]
    rfl
  · show CoreModel.handler rentPerByte mem inv = _
    unfold CoreModel.handler
    rw [hcore]
    rfl

/-- Core stays modelled in a state with the same model of the other programs. -/
theorem CoreModelled.of_handler {r : UInt64} {s t : SvmState} (h : CoreModelled r s)
    (hh : t.cpiHandler = s.cpiHandler) : CoreModelled r t :=
  fun mem inv hc => by rw [hh]; exact h mem inv hc

/-! ## Writes, and reading them back -/

/-- A byte outside a write is as it was. -/
theorem write_outside (bs : List UInt8) (base : UInt64) (mem : UInt64 → UInt8) (x : UInt64)
    (hnw : base.toNat + bs.length ≤ 2 ^ 64)
    (hx : x.toNat < base.toNat ∨ base.toNat + bs.length ≤ x.toNat) :
    CoreModel.write bs base mem x = mem x := by
  have hlt : ¬ (x - base < bs.length.toUInt64) := by
    intro h
    have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [UInt64.toNat_sub] at h'
    have e : bs.length.toUInt64.toNat = bs.length % 2 ^ 64 := UInt64.toNat_ofNat' ..
    rw [e] at h'
    have := x.toNat_lt
    have := base.toNat_lt
    omega
  unfold CoreModel.write
  simp only [hlt, ite_false]

/-- A byte inside a write is the write's. -/
theorem write_inside (bs : List UInt8) (base : UInt64) (mem : UInt64 → UInt8) (x : UInt64)
    (hlen : bs.length < 2 ^ 64) (h1 : base.toNat ≤ x.toNat) (h2 : x.toNat < base.toNat + bs.length) :
    CoreModel.write bs base mem x = bs.getD (x.toNat - base.toNat) 0 := by
  have e : bs.length.toUInt64.toNat = bs.length % 2 ^ 64 := UInt64.toNat_ofNat' ..
  have hsub : (x - base).toNat = x.toNat - base.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  have hlt : x - base < bs.length.toUInt64 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hsub, e]
    omega
  unfold CoreModel.write
  simp only [hlt, ite_true, hsub]

theorem apply_cons (p : Patch) (ps : List Patch) (mem : UInt64 → UInt8) :
    CoreModel.apply (p :: ps) mem = CoreModel.apply ps (CoreModel.write p.2 p.1 mem) := rfl

theorem apply_append (ps qs : List Patch) (mem : UInt64 → UInt8) :
    CoreModel.apply (ps ++ qs) mem = CoreModel.apply qs (CoreModel.apply ps mem) := by
  simp only [CoreModel.apply, List.foldl_append]

/-- Byte `x` is outside the patch `p`, which does not wrap around `2^64`. -/
def Outside (p : Patch) (x : UInt64) : Prop :=
  p.1.toNat + p.2.length ≤ 2 ^ 64 ∧ (x.toNat < p.1.toNat ∨ p.1.toNat + p.2.length ≤ x.toNat)

theorem Outside.intro {p : Patch} {x : UInt64} {b l : Nat} (hb : p.1.toNat = b)
    (hl : p.2.length = l) (hnw : b + l ≤ 2 ^ 64) (hx : x.toNat < b ∨ b + l ≤ x.toNat) :
    Outside p x := by
  unfold Outside
  rw [hb, hl]
  exact ⟨hnw, hx⟩

/-- Byte `x` is outside every patch of `ps`. -/
def AllOut : List Patch → UInt64 → Prop
  | [], _ => True
  | p :: ps, x => Outside p x ∧ AllOut ps x

/-- A byte outside every patch is as it was. -/
theorem apply_outside (ps : List Patch) (mem : UInt64 → UInt8) (x : UInt64)
    (h : AllOut ps x) : CoreModel.apply ps mem x = mem x := by
  induction ps generalizing mem with
  | nil => rfl
  | cons p ps ih =>
    rw [apply_cons, ih _ h.2]
    exact write_outside _ _ _ _ h.1.1 h.1.2

/-- A byte inside the `i`th patch, and outside every later one, is that patch's. -/
theorem apply_nth (ps : List Patch) (i : Nat) (p : Patch) (mem : UInt64 → UInt8) (x : UInt64)
    (hp : ps[i]? = some p) (hlen : p.2.length < 2 ^ 64) (h1 : p.1.toNat ≤ x.toNat)
    (h2 : x.toNat < p.1.toNat + p.2.length) (hq : AllOut (ps.drop (i + 1)) x) :
    CoreModel.apply ps mem x = p.2.getD (x.toNat - p.1.toNat) 0 := by
  induction ps generalizing mem i with
  | nil => simp at hp
  | cons q ps ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      have hq' : AllOut ps x := hq
      rw [apply_cons, apply_outside _ _ _ hq']
      exact write_inside _ _ _ _ hlen h1 h2
    | succ k =>
      rw [apply_cons]
      exact ih k _ (by simpa using hp) hq

theorem bytes_length (mem : UInt64 → UInt8) (base : UInt64) (n : Nat) :
    (CoreModel.bytes mem base n).length = n := by
  simp [CoreModel.bytes]

theorem bytes_succ (mem : UInt64 → UInt8) (base : UInt64) (n : Nat) :
    CoreModel.bytes mem base (n + 1) = mem base :: CoreModel.bytes mem (base + 1) n := by
  unfold CoreModel.bytes
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · show mem (base + UInt64.ofNat 0) = mem base
    rw [VerifyNames.add_ofNat_zero]
  · apply List.map_congr_left
    intro i _
    show mem (base + UInt64.ofNat (i + 1)) = mem (base + 1 + UInt64.ofNat i)
    rw [VerifyNames.add_ofNat_succ]

/-- The model's `bytes` of a state's memory are the bytes lean-svm reads there. -/
theorem bytes_eq_readBytes (s : SvmState) (base : UInt64) (n : Nat) :
    CoreModel.bytes s.mem base n = s.readBytes base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => rw [bytes_succ, ih]; rfl

/-- A state whose bytes from `a` are those of `bs` reads `bs` there. -/
theorem readBytes_of_getD {s : SvmState} {a : UInt64} {bs : List UInt8}
    (h : ∀ i, i < bs.length → s.mem (a + UInt64.ofNat i) = bs.getD i 0) :
    s.readBytes a bs.length = bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have h0 := h 0 (by simp)
    rw [VerifyNames.add_ofNat_zero] at h0
    simp only [List.length_cons, SvmState.readBytes, SvmState.readU8]
    rw [h0, ih]
    · rfl
    · intro i hi
      have := h (i + 1) (by simp; omega)
      rwa [VerifyNames.add_ofNat_succ] at this

theorem readBytes_getD (s : SvmState) (a : UInt64) (n i : Nat) (hi : i < n) :
    (s.readBytes a n).getD i 0 = s.mem (a + UInt64.ofNat i) := by
  induction n generalizing a i with
  | zero => omega
  | succ k ih =>
    simp only [SvmState.readBytes, SvmState.readU8]
    cases i with
    | zero => rw [VerifyNames.add_ofNat_zero]; rfl
    | succ j =>
      rw [VerifyNames.add_ofNat_succ, List.getD_cons_succ]
      exact ih _ _ (by omega)

/-- Where memory reads as two lists one after the other, it reads as each of them. -/
theorem readBytes_split {s : SvmState} {a : UInt64} {n : Nat} {xs ys : List UInt8}
    (h : s.readBytes a n = xs ++ ys) :
    s.readBytes a xs.length = xs ∧ s.readBytes (a + UInt64.ofNat xs.length) ys.length = ys := by
  have hn : n = xs.length + ys.length := by
    rw [← VerifyNames.readBytes_length s a n, h, List.length_append]
  subst hn
  rw [VerifyNames.readBytes_append] at h
  exact List.append_inj h (by rw [VerifyNames.readBytes_length])

theorem shr_toNat (v k : UInt64) (hk : k.toNat < 64) : (v >>> k).toNat = v.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

theorem le32_bytes (v : UInt64) :
    ∃ b0 b1 b2 b3 : UInt8, CoreModel.le32 v = [b0, b1, b2, b3] ∧
      b0.toNat = v.toNat % 256 ∧ b1.toNat = v.toNat / 256 % 256 ∧
      b2.toNat = v.toNat / 65536 % 256 ∧ b3.toNat = v.toNat / 16777216 % 256 := by
  refine ⟨_, _, _, _, rfl, UInt64.toNat_toUInt8 v, ?_, ?_, ?_⟩
  · rw [UInt64.toNat_toUInt8, shr_toNat v 8 (by decide)]; rfl
  · rw [UInt64.toNat_toUInt8, shr_toNat v 16 (by decide)]; rfl
  · rw [UInt64.toNat_toUInt8, shr_toNat v 24 (by decide)]; rfl

/-- Four bytes of memory that are `le32 v` read as `v`'s low 32 bits. -/
theorem readU32_of_le32 {s : SvmState} {p v : UInt64}
    (h : ∀ i, i < 4 → s.mem (p + UInt64.ofNat i) = (CoreModel.le32 v).getD i 0) :
    (s.readU32 p).toNat = v.toNat % 2 ^ 32 := by
  obtain ⟨b0, b1, b2, b3, e, h0, h1, h2, h3⟩ := le32_bytes v
  rw [e] at h
  have e0 : s.mem p = b0 := by have := h 0 (by omega); rwa [VerifyNames.add_ofNat_zero] at this
  have e1 : s.mem (p + 1) = b1 := h 1 (by omega)
  have e2 : s.mem (p + 2) = b2 := h 2 (by omega)
  have e3 : s.mem (p + 3) = b3 := h 3 (by omega)
  rw [readU32_toNat, e0, e1, e2, e3, h0, h1, h2, h3]
  omega

/-- Eight bytes of memory that are `le64 v` read as `v`. -/
theorem readU64_of_le64 {s : SvmState} {p v : UInt64}
    (h : ∀ i, i < 8 → s.mem (p + UInt64.ofNat i) = (CoreModel.le64 v).getD i 0) :
    s.readU64 p = v := by
  apply UInt64.toNat_inj.mp
  have lo : (s.readU32 p).toNat = v.toNat % 2 ^ 32 :=
    readU32_of_le32 fun i hi => by
      rw [h i (by omega)]
      obtain ⟨b0, b1, b2, b3, e, -⟩ := le32_bytes v
      obtain ⟨c0, c1, c2, c3, e', -⟩ := le32_bytes (v >>> 32)
      unfold CoreModel.le64
      rw [e, e']
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  have hi : (s.readU32 (p + 4)).toNat = (v >>> 32).toNat % 2 ^ 32 :=
    readU32_of_le32 fun i hi => by
      have e4 : p + 4 + UInt64.ofNat i = p + UInt64.ofNat (4 + i) := by
        rw [UInt64.add_assoc]
        congr 1
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
      rw [e4, h (4 + i) (by omega)]
      obtain ⟨b0, b1, b2, b3, e, -⟩ := le32_bytes v
      obtain ⟨c0, c1, c2, c3, e', -⟩ := le32_bytes (v >>> 32)
      unfold CoreModel.le64
      rw [e, e']
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  rw [readU64_toNat, lo, hi, shr_toNat v 32 (by decide)]
  have := v.toNat_lt
  show v.toNat % 2 ^ 32 + v.toNat / 2 ^ 32 % 2 ^ 32 * 4294967296 = v.toNat
  omega

theorem le64_length (v : UInt64) : (CoreModel.le64 v).length = 8 := rfl
theorem le32_length (v : UInt64) : (CoreModel.le32 v).length = 4 := rfl

/-- The model's `le64`, written over memory, is lean-svm's `memWriteU64` read back: the word. -/
theorem memReadU64_write_le64 (mem : UInt64 → UInt8) (p v : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 (CoreModel.write (CoreModel.le64 v) p mem) p = v :=
  readU64_of_le64 (s := { mem := CoreModel.write (CoreModel.le64 v) p mem }) fun i hi => by
    show CoreModel.write (CoreModel.le64 v) p mem (p + UInt64.ofNat i) = _
    have e : (p + UInt64.ofNat i).toNat = p.toNat + i := VerifyNames.toNat_add_ofNat _ _ (by omega)
    rw [write_inside _ _ _ _ (by rw [le64_length]; omega) (by omega) (by rw [e, le64_length]; omega), e]
    congr 1
    omega

/-- Four bytes of memory that are the little-endian `n`, `n` a 32-bit number, read as `n`. -/
theorem readU32_of_readBytes {s : SvmState} {p : UInt64} {n : Nat} (hn : n < 2 ^ 32)
    (h : s.readBytes p 4 = VerifyNames.le32 n) : (s.readU32 p).toNat = n := by
  have e2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
  simp only [SvmState.readBytes, SvmState.readU8, VerifyNames.le32, e2, e3, List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [readU32_toNat, h0, h1, h2, h3]
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega

/-- A 64-bit word read at `a` in one state and at `b` in another is the same word if their eight
bytes are the same. -/
theorem readU64_shift {s t : SvmState} {a b : UInt64}
    (h : ∀ i, i < 8 → s.mem (a + UInt64.ofNat i) = t.mem (b + UInt64.ofNat i)) :
    s.readU64 a = t.readU64 b := by
  have e5 : ∀ p : UInt64, p + 4 + 1 = p + 5 := fun p => by rw [UInt64.add_assoc]; rfl
  have e6 : ∀ p : UInt64, p + 4 + 2 = p + 6 := fun p => by rw [UInt64.add_assoc]; rfl
  have e7 : ∀ p : UInt64, p + 4 + 3 = p + 7 := fun p => by rw [UInt64.add_assoc]; rfl
  have h0 : s.mem a = t.mem b := by
    have := h 0 (by omega); rwa [VerifyNames.add_ofNat_zero, VerifyNames.add_ofNat_zero] at this
  have h1 : s.mem (a + 1) = t.mem (b + 1) := h 1 (by omega)
  have h2 : s.mem (a + 2) = t.mem (b + 2) := h 2 (by omega)
  have h3 : s.mem (a + 3) = t.mem (b + 3) := h 3 (by omega)
  have h4 : s.mem (a + 4) = t.mem (b + 4) := h 4 (by omega)
  have h5 : s.mem (a + 5) = t.mem (b + 5) := h 5 (by omega)
  have h6 : s.mem (a + 6) = t.mem (b + 6) := h 6 (by omega)
  have h7 : s.mem (a + 7) = t.mem (b + 7) := h 7 (by omega)
  simp only [SvmState.readU64, SvmState.readU32, e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7]

/-- 32 bytes that are the bytes of an address that is Core's are Core's address. -/
theorem isCore_of_bytes {s t : SvmState} {p q : UInt64}
    (h : ∀ i, i < 32 → s.mem (p + UInt64.ofNat i) = t.mem (q + UInt64.ofNat i))
    (hq : IsCore t q) : IsCore s p := by
  have sh : ∀ (a : UInt64) (j i : Nat), a + UInt64.ofNat j + UInt64.ofNat i = a + UInt64.ofNat (j + i) :=
    fun a j i => by rw [UInt64.add_assoc, UInt64.ofNat_add]
  have w : ∀ j : Nat, j + 8 ≤ 32 → s.readU64 (p + UInt64.ofNat j) = t.readU64 (q + UInt64.ofNat j) :=
    fun j hj => readU64_shift fun i hi => by rw [sh, sh]; exact h _ (by omega)
  obtain ⟨c0, c1, c2, c3⟩ := hq
  exact ⟨(w 0 (by omega)).trans c0, (w 8 (by omega)).trans c1, (w 16 (by omega)).trans c2,
    (w 24 (by omega)).trans c3⟩

/-! ## The model's own tests, as the program's -/

theorem keyEq_self (mem : UInt64 → UInt8) (p : UInt64) : CoreModel.keyEq mem p p = true := by
  simp [CoreModel.keyEq]

theorem keyEq_iff (t : SvmState) (p q : UInt64) :
    CoreModel.keyEq t.mem p q = true ↔ SameKey t p q := by
  unfold CoreModel.keyEq SameKey
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem isCore_iff (t : SvmState) (p : UInt64) : CoreModel.isCore t.mem p = true ↔ IsCore t p := by
  unfold CoreModel.isCore IsCore
  rw [UInt64.add_zero]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem isSystem_iff (t : SvmState) (p : UInt64) :
    CoreModel.isSystem t.mem p = true ↔ IsSystem t p := by
  unfold CoreModel.isSystem IsSystem
  rw [UInt64.add_zero]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

theorem info?_cons (mem : UInt64 → UInt8) (a : CpiAccountInfo) (l : List CpiAccountInfo)
    (k : UInt64) : CoreModel.info? mem (a :: l) k =
      if CoreModel.keyEq mem a.keyPtr k = true then some a else CoreModel.info? mem l k := by
  unfold CoreModel.info?
  rw [List.find?_cons]
  cases CoreModel.keyEq mem a.keyPtr k <;> rfl

/-! ## What a called program may write, of an account given as writable -/

/-- A callee given an account as writable may write the account's owner. -/
theorem cpiAccountWritable_owner (pm : UInt64 → UInt8) (info : CpiAccountInfo) (x : UInt64)
    (hw : info.isWritable = true) (h1 : info.ownerPtr.toNat ≤ x.toNat)
    (h2 : x.toNat < info.ownerPtr.toNat + 32) : cpiAccountWritable pm info x = true := by
  have hlt : x - info.ownerPtr < 32 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
    show _ < 32
    omega
  unfold cpiAccountWritable
  simp only [hw, hlt, Bool.not_true, Bool.false_eq_true, ite_false, decide_true, Bool.true_or,
    Bool.or_true]

/-- A callee given an account as writable may write the length of its data, where the runtime keeps
it: the 8 bytes after the account's lamports. -/
theorem cpiAccountWritable_len (pm : UInt64 → UInt8) (info : CpiAccountInfo) (x : UInt64)
    (hw : info.isWritable = true) (h1 : (info.lamportsPtr + 8).toNat ≤ x.toNat)
    (h2 : x.toNat < (info.lamportsPtr + 8).toNat + 8) : cpiAccountWritable pm info x = true := by
  have hlt : x - (info.lamportsPtr + 8) < 8 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
    show _ < 8
    omega
  unfold cpiAccountWritable
  simp only [hw, hlt, Bool.not_true, Bool.false_eq_true, ite_false, decide_true, Bool.true_or,
    Bool.or_true]

/-- A callee given an account as writable may write the account's data: the bytes it had, and, if
the callee's own description of the account says it is longer now (by no more than 10240 bytes), the
bytes up to that length. -/
theorem cpiAccountWritable_data (pm : UInt64 → UInt8) (info : CpiAccountInfo) (x : UInt64)
    (hw : info.isWritable = true) (hL : info.dataLen.toNat + 10240 < 2 ^ 64)
    (h1 : info.dataPtr.toNat ≤ x.toNat)
    (h2 : x.toNat < info.dataPtr.toNat + info.dataLen.toNat ∨
      (x.toNat < info.dataPtr.toNat + (memReadU64 pm (info.infoPtr + 16)).toNat ∧
        (memReadU64 pm (info.infoPtr + 16)).toNat ≤ info.dataLen.toNat + 10240)) :
    cpiAccountWritable pm info x = true := by
  have e : (info.dataLen + 10240).toNat = info.dataLen.toNat + 10240 := by aw
  have hsub : (x - info.dataPtr).toNat = x.toNat - info.dataPtr.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  have hlt : x - info.dataPtr <
      (if memReadU64 pm (info.infoPtr + 16) > info.dataLen then
        (if memReadU64 pm (info.infoPtr + 16) ≤ info.dataLen + 10240
          then memReadU64 pm (info.infoPtr + 16) else info.dataLen + 10240)
      else info.dataLen) := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [hsub]
    split
    · next hgt =>
      have hgt' := UInt64.lt_iff_toNat_lt.mp hgt
      split
      · omega
      · next hle =>
        have : ¬ (memReadU64 pm (info.infoPtr + 16)).toNat ≤ (info.dataLen + 10240).toNat :=
          fun hc => hle (UInt64.le_iff_toNat_le.mpr hc)
        omega
    · next hgt =>
      have : ¬ info.dataLen.toNat < (memReadU64 pm (info.infoPtr + 16)).toNat :=
        fun hc => hgt (UInt64.lt_iff_toNat_lt.mpr hc)
      omega
  unfold cpiAccountWritable
  simp only [hw, hlt, Bool.not_true, Bool.false_eq_true, ite_false, decide_true, Bool.or_true]

/-! ## The structures a call is given, in full

`LeanDrop.VerifyFrame` reads of these only what the runtime's bound on a callee goes by. The model
reads the rest: the addresses the instruction names and how, and each account's address and whether
it was given as writable. -/

/-- The `SolAccountMeta` at `p` (whose address is `n`) names account `A`, with these two flags. -/
structure MetaAt (t : SvmState) (p : UInt64) (n : Nat) (A : UInt64) (w sg : UInt8) : Prop where
  pos : p.toNat = n
  key : t.readU64 p = A + 8
  writable : t.mem (p + 8) = w
  signer : t.mem (p + 9) = sg

/-- It still does after writes elsewhere. -/
theorem MetaAt.push {t t' : SvmState} {p A : UInt64} {w sg : UInt8} {n lo hi : Nat}
    (h : MetaAt t p n A w sg) (T : Touch t t' lo hi) (hn : n + 16 ≤ 2 ^ 64)
    (hd : hi ≤ n ∨ n + 16 ≤ lo) : MetaAt t' p n A w sg := by
  have hp := h.pos
  exact ⟨hp, (T.readU64 (a := p) (by omega) (by omega)).trans h.key,
    (T.frame _ (by aw)).trans h.writable, (T.frame _ (by aw)).trans h.signer⟩

/-- `writeMeta` writes only the 16 bytes at `p`, and leaves there the account's address and the two
flags. -/
theorem writeMeta_run {p A : UInt64} {w sg : UInt8} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeMeta p A w sg s = .ok u s') (hp : p.toNat = n) (hn : n + 16 ≤ 2 ^ 64) :
    Touch s s' n (n + 16) ∧ MetaAt s' p n A w sg := by
  unfold writeMeta at h
  obtain ⟨_, s1, w1, h⟩ := bind_ok h
  obtain ⟨_, s2, w2, h⟩ := bind_ok h
  have T1 : Touch s s1 n (n + 8) := storeU64_touch w1 (by aw) (by aw) (by omega)
  have T2 : Touch s1 s2 (n + 8) (n + 9) := storeU8_touch w2 (by aw) (by aw)
  have T3 : Touch s2 s' (n + 9) (n + 10) := storeU8_touch h (by aw) (by aw)
  have r : s1.readU64 p = A + 8 := by
    have := storeU64_read w1 (by aw)
    rwa [UInt64.add_zero] at this
  refine ⟨((T1.mono (Nat.le_refl _) (by omega)).trans (T2.mono (by omega) (by omega))).trans
    (T3.mono (by omega) (by omega)), hp, ?_, ?_, ?_⟩
  · exact (T3.readU64 (a := p) (by omega) (by omega)).trans
      ((T2.readU64 (a := p) (by omega) (by omega)).trans r)
  · rw [T3.frame (p + 8) (by aw), VerifyNames.storeU8_ok w2, VerifyNames.mem_writeU8, ite_eq_left rfl]
  · rw [VerifyNames.storeU8_ok h, VerifyNames.mem_writeU8, ite_eq_left rfl]

/-- The `SolAccountInfo` at `q` says of account `A` all the model reads of it: what `InfoAt` says,
its address, and whether it was given as writable (`wr`, not 0). -/
structure InfoFull (t : SvmState) (q : UInt64) (n : Nat) (A L : UInt64) (wr : UInt8) : Prop where
  info : InfoAt t q n A L
  key : t.readU64 q = A + 8
  writable : t.mem (q + 49) = wr

theorem InfoFull.push {t t' : SvmState} {q A L : UInt64} {wr : UInt8} {n lo hi : Nat}
    (h : InfoFull t q n A L wr) (T : Touch t t' lo hi) (hn : n + 56 ≤ 2 ^ 64)
    (hd : hi ≤ n ∨ n + 56 ≤ lo) : InfoFull t' q n A L wr := by
  have hp := h.info.pos
  exact ⟨h.info.push T hn hd, (T.readU64 (a := q) (by omega) (by omega)).trans h.key,
    (T.frame _ (by aw)).trans h.writable⟩

/-- `writeAccountInfo` writes only the 56 bytes at `q`, and leaves there what the account's entry
has: its addresses, the length of its data, and whether it is writable. -/
theorem writeAccountInfo_full {q A : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeAccountInfo q A s = .ok u s') (hq : q.toNat = n) (hn : n + 56 ≤ 2 ^ 64) :
    Touch s s' n (n + 56) ∧
      InfoFull s' q n A (s.readU64 (A + ABI.accDataLenOffset)) (s.mem (A + ABI.accIsWritableOffset)) := by
  obtain ⟨T, I⟩ := writeAccountInfo_run h hq hn
  refine ⟨T, I, ?_, ?_⟩
  all_goals
    unfold writeAccountInfo at h
    obtain ⟨dlen, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := dataLen_ok h1
    obtain ⟨isSig, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
    obtain ⟨isWrt, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
    obtain ⟨isExe, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
    obtain ⟨_, s2, w1, h⟩ := bind_ok h
    obtain ⟨_, s3, w2, h⟩ := bind_ok h
    obtain ⟨_, s4, w3, h⟩ := bind_ok h
    obtain ⟨_, s5, w4, h⟩ := bind_ok h
    obtain ⟨_, s6, w5, h⟩ := bind_ok h
    obtain ⟨_, s7, w6, h⟩ := bind_ok h
    obtain ⟨_, s8, w7, h⟩ := bind_ok h
    obtain ⟨_, s9, w8, h⟩ := bind_ok h
  · have T2 : Touch s2 s' (n + 8) (n + 56) :=
      (((((((storeU64_touch w2 (by aw) (by aw) hn).trans (storeU64_touch w3 (by aw) (by aw) hn)).trans
        (storeU64_touch w4 (by aw) (by aw) hn)).trans (storeU64_touch w5 (by aw) (by aw) hn)).trans
        (storeU64_touch w6 (by aw) (by aw) hn)).trans (storeU8_touch w7 (by aw) (by aw))).trans
        (storeU8_touch w8 (by aw) (by aw))).trans (storeU8_touch h (by aw) (by aw))
    have r : s2.readU64 q = A + 8 := by
      have := storeU64_read w1 (by aw)
      rwa [UInt64.add_zero] at this
    exact (T2.readU64 (a := q) (by omega) (by omega)).trans r
  · have T9 : Touch s9 s' (n + 50) (n + 51) := storeU8_touch h (by aw) (by aw)
    rw [T9.frame (q + 49) (by aw), VerifyNames.storeU8_ok w8, VerifyNames.mem_writeU8, ite_eq_left rfl]
    rfl

/-- What `InfoFull` says is the whole of the account as the runtime decodes it. -/
theorem InfoFull.infoOf {t : SvmState} {q A L : UInt64} {wr : UInt8} {n : Nat}
    (h : InfoFull t q n A L wr) :
    infoOf t.mem q =
      { infoPtr := q, keyPtr := A + 8, lamportsPtr := A + 72, dataLen := L, dataPtr := A + 88,
        ownerPtr := A + 40, isSigner := t.mem (q + 48) != 0, isWritable := wr != 0 } := by
  have e1 : memReadU64 t.mem q = A + 8 := h.key
  have e2 : memReadU64 t.mem (q + 8) = A + 72 := h.info.lamports
  have e3 : memReadU64 t.mem (q + 16) = L := h.info.len
  have e4 : memReadU64 t.mem (q + 24) = A + 88 := h.info.data
  have e5 : memReadU64 t.mem (q + 32) = A + 40 := h.info.owner
  unfold VerifyFrame.infoOf
  rw [e1, e2, e3, e4, e5, h.writable]

/-- `writeInstruction` writes only the 40 bytes at `p`, and leaves there the address of the program
called, where the accounts it names are, and where its data is and how long. -/
theorem writeInstruction_full {p k m nm dp dl : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeInstruction p k m nm dp dl s = .ok u s') (hp : p.toNat = n) (hn : n + 40 ≤ 2 ^ 64) :
    Touch s s' n (n + 40) ∧ s'.readU64 (p + 0) = k ∧ s'.readU64 (p + 8) = m ∧
      s'.readU64 (p + 24) = dp ∧ s'.readU64 (p + 32) = dl := by
  obtain ⟨T, rk, rd⟩ := writeInstruction_run h hp hn
  refine ⟨T, rk, ?_, rd, ?_⟩
  all_goals
    unfold writeInstruction at h
    obtain ⟨_, s1, w1, h⟩ := bind_ok h
    obtain ⟨_, s2, w2, h⟩ := bind_ok h
    obtain ⟨_, s3, w3, h⟩ := bind_ok h
    obtain ⟨_, s4, w4, h⟩ := bind_ok h
  · have T3 : Touch s2 s' (n + 16) (n + 40) :=
      ((storeU64_touch w3 (by aw) (by aw) hn).trans (storeU64_touch w4 (by aw) (by aw) hn)).trans
        (storeU64_touch h (by aw) (by aw) hn)
    exact (T3.readU64 (a := p + 8) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  · exact storeU64_read h (by aw)

/-! ## The model's `createAsset`, when it goes through -/

/-- The data the model's `createAsset` gives a new asset. -/
def assetData (mem : UInt64 → UInt8) (inv : CpiInvocation) (coll payer : CpiAccountInfo) :
    List UInt8 :=
  let d := inv.dataPtr
  let n := (memReadU32 mem (d + 2)).toUInt64
  let u := (memReadU32 mem (d + 6 + n)).toUInt64
  let owner := if CoreModel.isCore mem (CoreModel.metaKey mem inv 4) then payer.keyPtr
    else CoreModel.metaKey mem inv 4
  [1] ++ CoreModel.bytes mem owner 32 ++ [2] ++ CoreModel.bytes mem coll.keyPtr 32
    ++ CoreModel.bytes mem (d + 2) (8 + n + u).toNat ++ [0]

/-- What it takes from the payer: the asset's rent and Core's fee. -/
def assetCost (r : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (coll payer : CpiAccountInfo) : UInt64 :=
  CoreModel.rent r (assetData mem inv coll payer).length.toUInt64 + CoreModel.assetFee

/-- Where a collection whose data is at `d` keeps its two counts: after its name and its URI. -/
def countsPtr (mem : UInt64 → UInt8) (d : UInt64) : UInt64 :=
  d + 41 + (memReadU32 mem (d + 33)).toUInt64
    + (memReadU32 mem (d + 37 + (memReadU32 mem (d + 33)).toUInt64)).toUInt64

/-- The conditions the model's `createAsset` goes through under. -/
def assetOk (r : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (asset coll payer : CpiAccountInfo) : Bool :=
  let d := inv.dataPtr
  let n := (memReadU32 mem (d + 2)).toUInt64
  let u := (memReadU32 mem (d + 6 + n)).toUInt64
  mem (d + 1) == 0 && mem (d + 10 + n + u) == 0 &&
    asset.isWritable && CoreModel.metaWritable mem inv 0 && CoreModel.metaSigner mem inv 0 &&
    CoreModel.isEmpty mem asset &&
    coll.isWritable && CoreModel.metaWritable mem inv 1 && CoreModel.isCollection mem inv coll &&
    CoreModel.metaSigner mem inv 2 &&
    CoreModel.keyEq mem (CoreModel.metaKey mem inv 2) (coll.dataPtr + 1) &&
    payer.isWritable && CoreModel.metaWritable mem inv 3 && CoreModel.metaSigner mem inv 3 &&
    CoreModel.isCore mem (CoreModel.metaKey mem inv 5) &&
    !CoreModel.keyEq mem asset.keyPtr payer.keyPtr && !CoreModel.keyEq mem asset.keyPtr coll.keyPtr &&
    !CoreModel.keyEq mem coll.keyPtr payer.keyPtr &&
    memReadU32 mem (countsPtr mem coll.dataPtr) != 0xFFFFFFFF &&
    memReadU32 mem (countsPtr mem coll.dataPtr + 4) != 0xFFFFFFFF &&
    memReadU64 mem payer.lamportsPtr >= assetCost r mem inv coll payer

/-- What the model's `createAsset` writes when it goes through. -/
def assetPatches (r : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (asset coll payer : CpiAccountInfo) : List Patch :=
  CoreModel.make mem inv asset payer (assetData mem inv coll payer) (assetCost r mem inv coll payer) ++
    [(countsPtr mem coll.dataPtr,
        CoreModel.le32 ((memReadU32 mem (countsPtr mem coll.dataPtr)).toUInt64 + 1)),
     (countsPtr mem coll.dataPtr + 4,
        CoreModel.le32 ((memReadU32 mem (countsPtr mem coll.dataPtr + 4)).toUInt64 + 1))]

theorem createAsset_eq (r : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (asset coll payer : CpiAccountInfo)
    (h0 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some asset)
    (h1 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 1) = some coll)
    (h3 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 3) = some payer) :
    CoreModel.createAsset r mem inv =
      if assetOk r mem inv asset coll payer = true then (0, assetPatches r mem inv asset coll payer)
      else (1, []) := by
  unfold CoreModel.createAsset
  simp only [h0, h1, h3]
  rfl

/-- **The model's `createAsset`, when it answers 0**: it found the asset, the collection and the payer
among the accounts it was given, its conditions held of them (`assetOk`), and what it writes is
`assetPatches`. -/
theorem createAsset_zero {r : UInt64} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hrc : (CoreModel.createAsset r mem inv).1 = 0) :
    ∃ asset coll payer : CpiAccountInfo,
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some asset ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 1) = some coll ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 3) = some payer ∧
      assetOk r mem inv asset coll payer = true ∧
      (CoreModel.createAsset r mem inv).2 = assetPatches r mem inv asset coll payer := by
  have hfound : ∃ asset coll payer : CpiAccountInfo,
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some asset ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 1) = some coll ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 3) = some payer := by
    unfold CoreModel.createAsset at hrc
    dsimp only at hrc
    split at hrc
    · next a b c h0 h1 h3 => exact ⟨a, b, c, h0, h1, h3⟩
    · exact absurd hrc (by decide)
  obtain ⟨asset, coll, payer, h0, h1, h3⟩ := hfound
  rw [createAsset_eq r mem inv asset coll payer h0 h1 h3] at hrc ⊢
  by_cases hok : assetOk r mem inv asset coll payer = true
  · rw [ite_eq_left hok]
    exact ⟨asset, coll, payer, h0, h1, h3, hok, rfl⟩
  · rw [ite_eq_right hok] at hrc
    exact absurd hrc (by decide)

/-- A call whose data begins with a 0 is, to the model, a `CreateV1`. -/
theorem core_createAsset {r : UInt64} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hl : inv.dataLen ≠ 0) (h0 : mem inv.dataPtr = 0) :
    CoreModel.core r mem inv = CoreModel.createAsset r mem inv := by
  unfold CoreModel.core
  rw [ite_eq_right (by simpa using hl), h0]
  rfl

/-! ## The call a claim makes to Core, in full -/

/-- What `coreCreateSigned` has done in `t`, where it makes its call: taken the 576 bytes of stack at
`buf` and written only there. What it wrote is a call to the program whose account is `c.coreProg`,
with the instruction's data at `data`; the first six of the accounts the instruction names, and how
(writable, signing); and the six accounts it passes, each as its entry in the instruction's input has
it in `s`. -/
structure CreateCall (s t : SvmState) (buf : UInt64) (c : ClaimAccounts) (data dataLen : UInt64) :
    Prop where
  took : buf.toNat + 576 = s.stackSp.toNat
  handler : t.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 576 ≤ x.toNat) → t.mem x = s.mem x
  prog : t.readU64 buf = c.coreProg + 8
  metas : t.readU64 (buf + 8) = buf + 40
  data : t.readU64 (buf + 24) = data
  dataLen : t.readU64 (buf + 32) = dataLen
  m0 : MetaAt t (buf + 40) (buf.toNat + 40) c.asset 1 1
  m1 : MetaAt t (buf + 40 + 16) (buf.toNat + 56) c.collection 1 0
  m2 : MetaAt t (buf + 40 + 32) (buf.toNat + 72) c.auth 0 1
  m3 : MetaAt t (buf + 40 + 48) (buf.toNat + 88) c.buyer 1 1
  m4 : MetaAt t (buf + 40 + 64) (buf.toNat + 104) c.buyer 0 0
  m5 : MetaAt t (buf + 40 + 80) (buf.toNat + 120) c.coreProg 0 0
  i0 : InfoFull t (buf + 168) (buf.toNat + 168) c.asset
    (s.readU64 (c.asset + ABI.accDataLenOffset)) (s.mem (c.asset + ABI.accIsWritableOffset))
  i1 : InfoFull t (buf + 168 + 56) (buf.toNat + 224) c.collection
    (s.readU64 (c.collection + ABI.accDataLenOffset)) (s.mem (c.collection + ABI.accIsWritableOffset))
  i2 : InfoFull t (buf + 168 + 112) (buf.toNat + 280) c.auth
    (s.readU64 (c.auth + ABI.accDataLenOffset)) (s.mem (c.auth + ABI.accIsWritableOffset))
  i3 : InfoFull t (buf + 168 + 168) (buf.toNat + 336) c.buyer
    (s.readU64 (c.buyer + ABI.accDataLenOffset)) (s.mem (c.buyer + ABI.accIsWritableOffset))
  i4 : InfoFull t (buf + 168 + 224) (buf.toNat + 392) c.sysProg
    (s.readU64 (c.sysProg + ABI.accDataLenOffset)) (s.mem (c.sysProg + ABI.accIsWritableOffset))
  i5 : InfoFull t (buf + 168 + 280) (buf.toNat + 448) c.coreProg
    (s.readU64 (c.coreProg + ABI.accDataLenOffset)) (s.mem (c.coreProg + ABI.accIsWritableOffset))

/-- `coreCreateSigned`, up to its call, which answered 0. Nothing is assumed of the program called.
The six accounts whose addresses are at `accs` are a claim's, laid out as a claim's are, above the
stack. -/
theorem coreCreateSigned_call {c : ClaimAccounts} {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreCreateSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 576 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat) {sp : Splits}
    (L : Layout s c sp)
    (r0 : s.readU64 (accs + 0) = c.coreProg) (r1 : s.readU64 (accs + 8) = c.asset)
    (r2 : s.readU64 (accs + 16) = c.collection) (r3 : s.readU64 (accs + 24) = c.auth)
    (r4 : s.readU64 (accs + 32) = c.buyer) (r5 : s.readU64 (accs + 40) = c.sysProg) :
    ∃ (t : SvmState) (buf : UInt64), CreateCall s t buf c data dataLen ∧
      sysInvokeSignedC buf (buf + 168) 6 (buf + 504 + 56) 1 t = .ok 0 s' := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := L
  unfold coreCreateSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨asset, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨buyer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  rw [r0, r1, r2, r3, r4, r5] at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 576) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 576 ≤ 2 ^ 64 := by omega
  -- the eight account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨Y0, M0⟩ := writeMeta_run m1 (n := buf.toNat + 40) (by aw) (by omega)
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨Y1, M1⟩ := writeMeta_run m2 (n := buf.toNat + 56) (by aw) (by omega)
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨Y2, M2⟩ := writeMeta_run m3 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨Y3, M3⟩ := writeMeta_run m4 (n := buf.toNat + 88) (by aw) (by omega)
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  obtain ⟨Y4, M4⟩ := writeMeta_run m5 (n := buf.toNat + 104) (by aw) (by omega)
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  obtain ⟨Y5, M5⟩ := writeMeta_run m6 (n := buf.toNat + 120) (by aw) (by omega)
  obtain ⟨_, t7, m7, h⟩ := bind_ok h
  have Y6 : Touch t6 t7 (buf.toNat + 136) (buf.toNat + 168) :=
    writeMeta_touch m7 (n := buf.toNat + 136) (by aw) (by omega) (by omega) (by omega)
  obtain ⟨_, t8, m8, h⟩ := bind_ok h
  have Y7 : Touch t7 t8 (buf.toNat + 136) (buf.toNat + 168) :=
    writeMeta_touch m8 (n := buf.toNat + 152) (by aw) (by omega) (by omega) (by omega)
  clear m1 m2 m3 m4 m5 m6 m7 m8
  -- what is written after each of them
  have YT5 : Touch t6 t8 (buf.toNat + 136) (buf.toNat + 168) := Y6.trans Y7
  have YT4 : Touch t5 t8 (buf.toNat + 120) (buf.toNat + 168) :=
    (Y5.mono (by omega) (by omega)).trans (YT5.mono (by omega) (by omega))
  have YT3 : Touch t4 t8 (buf.toNat + 104) (buf.toNat + 168) :=
    (Y4.mono (by omega) (by omega)).trans (YT4.mono (by omega) (by omega))
  have YT2 : Touch t3 t8 (buf.toNat + 88) (buf.toNat + 168) :=
    (Y3.mono (by omega) (by omega)).trans (YT3.mono (by omega) (by omega))
  have YT1 : Touch t2 t8 (buf.toNat + 72) (buf.toNat + 168) :=
    (Y2.mono (by omega) (by omega)).trans (YT2.mono (by omega) (by omega))
  have YT0 : Touch t1 t8 (buf.toNat + 56) (buf.toNat + 168) :=
    (Y1.mono (by omega) (by omega)).trans (YT1.mono (by omega) (by omega))
  have M : Touch s1 t8 (buf.toNat + 40) (buf.toNat + 168) :=
    (Y0.mono (by omega) (by omega)).trans (YT0.mono (by omega) (by omega))
  clear Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7
  -- the six account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_full i0 (n := buf.toNat + 168) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, I1⟩ := writeAccountInfo_full i1 (n := buf.toNat + 224) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, I2⟩ := writeAccountInfo_full i2 (n := buf.toNat + 280) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, I3⟩ := writeAccountInfo_full i3 (n := buf.toNat + 336) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, I4⟩ := writeAccountInfo_full i4 (n := buf.toNat + 392) (by aw) (by omega)
  obtain ⟨_, u6, i5, h⟩ := bind_ok h
  obtain ⟨X5, I5⟩ := writeAccountInfo_full i5 (n := buf.toNat + 448) (by aw) (by omega)
  clear i0 i1 i2 i3 i4 i5
  -- each is of the account's entry as it was in `s`: the entries are above the stack
  have R0 : Touch s1 t8 buf.toNat (buf.toNat + 576) := M.mono (by omega) (by omega)
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 576) := R0.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 576) := R1.trans (X1.mono (by omega) (by omega))
  have R3 : Touch s1 u3 buf.toNat (buf.toNat + 576) := R2.trans (X2.mono (by omega) (by omega))
  have R4 : Touch s1 u4 buf.toNat (buf.toNat + 576) := R3.trans (X3.mono (by omega) (by omega))
  have R5 : Touch s1 u5 buf.toNat (buf.toNat + 576) := R4.trans (X4.mono (by omega) (by omega))
  have R6 : Touch s1 u6 buf.toNat (buf.toNat + 576) := R5.trans (X5.mono (by omega) (by omega))
  have hpre : ∀ {st : SvmState}, Touch s1 st buf.toNat (buf.toNat + 576) → ∀ A : UInt64,
      s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      st.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) ∧
      st.mem (A + ABI.accIsWritableOffset) = s.mem (A + ABI.accIsWritableOffset) := by
    intro st R A h1 h2
    exact ⟨(R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _),
      (R.frame _ (by aw)).trans (by rw [hmem])⟩
  obtain ⟨a1, a2⟩ := hpre R0 c.asset (by omega) (by omega)
  rw [a1, a2] at I0
  obtain ⟨a1, a2⟩ := hpre R1 c.collection (by omega) (by omega)
  rw [a1, a2] at I1
  obtain ⟨a1, a2⟩ := hpre R2 c.auth (by omega) (by omega)
  rw [a1, a2] at I2
  obtain ⟨a1, a2⟩ := hpre R3 c.buyer (by omega) (by omega)
  rw [a1, a2] at I3
  obtain ⟨a1, a2⟩ := hpre R4 c.sysProg (by omega) (by omega)
  rw [a1, a2] at I4
  obtain ⟨a1, a2⟩ := hpre R5 c.coreProg (by omega) (by omega)
  rw [a1, a2] at I5
  clear a1 a2 hpre R0 R1 R2 R3 R4 R5
  have XT4 : Touch u5 u6 (buf.toNat + 448) (buf.toNat + 504) := X5
  have XT3 : Touch u4 u6 (buf.toNat + 392) (buf.toNat + 504) :=
    (X4.mono (by omega) (by omega)).trans (XT4.mono (by omega) (by omega))
  have XT2 : Touch u3 u6 (buf.toNat + 336) (buf.toNat + 504) :=
    (X3.mono (by omega) (by omega)).trans (XT3.mono (by omega) (by omega))
  have XT1 : Touch u2 u6 (buf.toNat + 280) (buf.toNat + 504) :=
    (X2.mono (by omega) (by omega)).trans (XT2.mono (by omega) (by omega))
  have XT0 : Touch u1 u6 (buf.toNat + 224) (buf.toNat + 504) :=
    (X1.mono (by omega) (by omega)).trans (XT1.mono (by omega) (by omega))
  have XA : Touch t8 u6 (buf.toNat + 168) (buf.toNat + 504) :=
    (X0.mono (by omega) (by omega)).trans (XT0.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4 X5
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, rk, rm, rd, rl⟩ := writeInstruction_full wi (n := buf.toNat) rfl (by omega)
  clear wi
  -- the signer seeds
  obtain ⟨_, v2, w1, h⟩ := bind_ok h
  obtain ⟨_, v3, w2, h⟩ := bind_ok h
  obtain ⟨_, v4, w3, h⟩ := bind_ok h
  obtain ⟨_, v5, w4, h⟩ := bind_ok h
  obtain ⟨_, v6, w5, h⟩ := bind_ok h
  obtain ⟨_, v7, w6, h⟩ := bind_ok h
  obtain ⟨_, v8, w7, h⟩ := bind_ok h
  obtain ⟨_, v9, w8, h⟩ := bind_ok h
  obtain ⟨_, v10, w9, h⟩ := bind_ok h
  obtain ⟨_, v11, w10, h⟩ := bind_ok h
  have XS : Touch v1 v11 (buf.toNat + 504) (buf.toNat + 576) :=
    (((((((((storeU32_touch w1 (by aw) (by aw) hB3).trans
      (storeU8_touch w2 (by aw) (by aw))).trans
      (storeU64_touch w3 (by aw) (by aw) hB3)).trans
      (storeU64_touch w4 (by aw) (by aw) hB3)).trans
      (storeU64_touch w5 (by aw) (by aw) hB3)).trans
      (storeU64_touch w6 (by aw) (by aw) hB3)).trans
      (storeU64_touch w7 (by aw) (by aw) hB3)).trans
      (storeU64_touch w8 (by aw) (by aw) hB3)).trans
      (storeU64_touch w9 (by aw) (by aw) hB3)).trans
      (storeU64_touch w10 (by aw) (by aw) hB3)
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have R : Touch s1 v11 buf.toNat (buf.toNat + 576) :=
    (((M.mono (by omega) (by omega)).trans (XA.mono (by omega) (by omega))).trans
      (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  refine ⟨v11, buf, ⟨hb, R.handler.trans hh1, fun x hx => (R.frame x hx).trans (by rw [hmem]),
    (XS.readU64 (by omega) (by omega)).trans rk, (XS.readU64 (by aw) (by aw)).trans rm,
    (XS.readU64 (by aw) (by aw)).trans rd, (XS.readU64 (by aw) (by aw)).trans rl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hinv⟩
  · exact (((M0.push YT0 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M1.push YT1 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M2.push YT2 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M3.push YT3 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M4.push YT4 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M5.push YT5 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact ((I0.push XT0 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact ((I1.push XT1 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact ((I2.push XT2 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact ((I3.push XT3 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact ((I4.push XT4 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact (I5.push XI (by omega) (by omega)).push XS (by omega) (by omega)

/-! ## What is committed of what the model's `createAsset` writes -/

/-- Account `A` as a call is given it, by the `SolAccountInfo` at `q`. -/
@[reducible] def acct (q A L : UInt64) (sg : Bool) (wr : UInt8) : CpiAccountInfo :=
  { infoPtr := q, keyPtr := A + 8, lamportsPtr := A + 72, dataLen := L, dataPtr := A + 88,
    ownerPtr := A + 40, isSigner := sg, isWritable := wr != 0 }

theorem InfoFull.acct {t : SvmState} {q A L : UInt64} {wr : UInt8} {n : Nat}
    (h : InfoFull t q n A L wr) :
    VerifyFrame.infoOf t.mem q = VerifyCore.acct q A L (t.mem (q + 48) != 0) wr :=
  h.infoOf

/-- **What lean-svm commits of the model's `createAsset`.** The eight writes are: the asset's data,
its length where the runtime keeps it, its length in the caller's description of it (at `q + 16`, in
the caller's stack), its owner, its lamports, the payer's lamports, and the collection's two counts.
The asset `A`, the payer `B` and the collection `C` were each given as writable; the asset had no data;
and the counts lie within the collection's data as long as it was. Then every one of the eight is
committed: the state after the call has the model's bytes in each of those places, and every other
byte as it was. -/
theorem asset_commit {t s' : SvmState} {pm : UInt64 → UInt8} {infos : List CpiAccountInfo}
    {A B C q cnt len cost v LC LB : UInt64} {made key m1 m2 : List UInt8} {sg0 sg1 sg3 : Bool}
    {wA wC wB : UInt8} {i2 i4 i5 : CpiAccountInfo}
    (hmem : ∀ a : UInt64, s'.mem a = if cpiAddrWritable pm infos a = true then pm a else t.mem a)
    (hpm : pm = CoreModel.apply [(A + 88, made), (A + 72 + 8, CoreModel.le64 len),
      (q + 16, CoreModel.le64 len), (A + 40, key), (A + 72, CoreModel.le64 cost),
      (B + 72, CoreModel.le64 v), (cnt, m1), (cnt + 4, m2)] t.mem)
    (hinfos : infos = [acct q A 0 sg0 wA, acct (q + 56) C LC sg1 wC, i2,
      acct (q + 168) B LB sg3 wB, i4, i5])
    (hwA : (wA != 0) = true) (hwC : (wC != 0) = true) (hwB : (wB != 0) = true)
    (hlen : made.length = len.toNat) (hlen' : len.toNat ≤ 10240) (hkey : key.length = 32)
    (hm1 : m1.length = 4) (hm2 : m2.length = 4)
    (hq : q.toNat + 24 ≤ A.toNat ∧ q.toNat + 24 ≤ B.toNat ∧ q.toNat + 24 ≤ C.toNat)
    (hAw : A.toNat + 88 + len.toNat < 2 ^ 64) (hBw : B.toNat + 80 ≤ 2 ^ 64)
    (hAB : A.toNat + 88 + len.toNat ≤ B.toNat + 72 ∨ B.toNat + 80 ≤ A.toNat + 40)
    (hAc : A.toNat + 88 + len.toNat ≤ cnt.toNat ∨ cnt.toNat + 8 ≤ A.toNat + 40)
    (hBc : B.toNat + 80 ≤ cnt.toNat ∨ cnt.toNat + 8 ≤ B.toNat + 72)
    (hcin : C.toNat + 88 ≤ cnt.toNat ∧ cnt.toNat + 8 ≤ C.toNat + 88 + LC.toNat)
    (hCw : C.toNat + 88 + LC.toNat + 10240 ≤ 2 ^ 64) :
    (∀ i, i < made.length → s'.mem (A + 88 + UInt64.ofNat i) = made.getD i 0) ∧
    (∀ i, i < 8 → s'.mem (A + 80 + UInt64.ofNat i) = (CoreModel.le64 len).getD i 0) ∧
    (∀ i, i < 32 → s'.mem (A + 40 + UInt64.ofNat i) = key.getD i 0) ∧
    (∀ i, i < 8 → s'.mem (A + 72 + UInt64.ofNat i) = (CoreModel.le64 cost).getD i 0) ∧
    (∀ i, i < 8 → s'.mem (B + 72 + UInt64.ofNat i) = (CoreModel.le64 v).getD i 0) ∧
    (∀ i, i < 4 → s'.mem (cnt + UInt64.ofNat i) = m1.getD i 0) ∧
    (∀ i, i < 4 → s'.mem (cnt + 4 + UInt64.ofNat i) = m2.getD i 0) ∧
    (∀ x : UInt64, (x.toNat < q.toNat + 16 ∨ q.toNat + 24 ≤ x.toNat) →
      (x.toNat < A.toNat + 40 ∨ A.toNat + 88 + len.toNat ≤ x.toNat) →
      (x.toNat < B.toNat + 72 ∨ B.toNat + 80 ≤ x.toNat) →
      (x.toNat < cnt.toNat ∨ cnt.toNat + 8 ≤ x.toNat) → s'.mem x = t.mem x) := by
  have eA88 : (A + 88).toNat = A.toNat + 88 := by aw
  have eA80 : (A + 72 + 8).toNat = A.toNat + 80 := by aw
  have eA80' : (A + 80).toNat = A.toNat + 80 := by aw
  have eq16 : (q + 16).toNat = q.toNat + 16 := by aw
  have eA40 : (A + 40).toNat = A.toNat + 40 := by aw
  have eA72 : (A + 72).toNat = A.toNat + 72 := by aw
  have eB72 : (B + 72).toNat = B.toNat + 72 := by aw
  have eC88 : (C + 88).toNat = C.toNat + 88 := by aw
  have ec4 : (cnt + 4).toNat = cnt.toNat + 4 := by aw
  have O1 : ∀ x : UInt64, (x.toNat < A.toNat + 88 ∨ A.toNat + 88 + len.toNat ≤ x.toNat) →
      Outside (A + 88, made) x := fun x hx => Outside.intro eA88 hlen (by omega) hx
  have O2 : ∀ x : UInt64, (x.toNat < A.toNat + 80 ∨ A.toNat + 88 ≤ x.toNat) →
      Outside (A + 72 + 8, CoreModel.le64 len) x :=
    fun x hx => Outside.intro eA80 (le64_length _) (by omega) hx
  have O3 : ∀ x : UInt64, (x.toNat < q.toNat + 16 ∨ q.toNat + 24 ≤ x.toNat) →
      Outside (q + 16, CoreModel.le64 len) x :=
    fun x hx => Outside.intro eq16 (le64_length _) (by omega) hx
  have O4 : ∀ x : UInt64, (x.toNat < A.toNat + 40 ∨ A.toNat + 72 ≤ x.toNat) →
      Outside (A + 40, key) x := fun x hx => Outside.intro eA40 hkey (by omega) hx
  have O5 : ∀ x : UInt64, (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) →
      Outside (A + 72, CoreModel.le64 cost) x :=
    fun x hx => Outside.intro eA72 (le64_length _) (by omega) hx
  have O6 : ∀ x : UInt64, (x.toNat < B.toNat + 72 ∨ B.toNat + 80 ≤ x.toNat) →
      Outside (B + 72, CoreModel.le64 v) x :=
    fun x hx => Outside.intro eB72 (le64_length _) (by omega) hx
  have O7 : ∀ x : UInt64, (x.toNat < cnt.toNat ∨ cnt.toNat + 4 ≤ x.toNat) →
      Outside (cnt, m1) x := fun x hx => Outside.intro (b := cnt.toNat) rfl hm1 (by omega) hx
  have O8 : ∀ x : UInt64, (x.toNat < cnt.toNat + 4 ∨ cnt.toNat + 8 ≤ x.toNat) →
      Outside (cnt + 4, m2) x := fun x hx => Outside.intro ec4 hm2 (by omega) hx
  obtain ⟨ps, hps⟩ : ∃ ps : List Patch, ps = [(A + 88, made), (A + 72 + 8, CoreModel.le64 len),
      (q + 16, CoreModel.le64 len), (A + 40, key), (A + 72, CoreModel.le64 cost),
      (B + 72, CoreModel.le64 v), (cnt, m1), (cnt + 4, m2)] := ⟨_, rfl⟩
  rw [← hps] at hpm
  -- what the model proposes for each of the eight
  have P1 : ∀ x : UInt64, A.toNat + 88 ≤ x.toNat → x.toNat < A.toNat + 88 + len.toNat →
      pm x = made.getD (x.toNat - (A.toNat + 88)) 0 := by
    intro x h1 h2
    have := apply_nth ps 0 (A + 88, made) t.mem x (by rw [hps]; rfl) (by show made.length < _; omega)
      (by show (A + 88).toNat ≤ _; omega) (by show _ < (A + 88).toNat + made.length; omega)
      (by rw [hps]; exact ⟨O2 x (by omega), O3 x (by omega), O4 x (by omega), O5 x (by omega),
        O6 x (by omega), O7 x (by omega), O8 x (by omega), trivial⟩)
    rw [hpm, this]
    show made.getD (x.toNat - (A + 88).toNat) 0 = _
    rw [eA88]
  have P2 : ∀ x : UInt64, A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 →
      pm x = (CoreModel.le64 len).getD (x.toNat - (A.toNat + 80)) 0 := by
    intro x h1 h2
    have := apply_nth ps 1 (A + 72 + 8, CoreModel.le64 len) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 len).length < _; rw [le64_length]; omega)
      (by show (A + 72 + 8).toNat ≤ _; omega)
      (by show _ < (A + 72 + 8).toNat + (CoreModel.le64 len).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O3 x (by omega), O4 x (by omega), O5 x (by omega),
        O6 x (by omega), O7 x (by omega), O8 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 len).getD (x.toNat - (A + 72 + 8).toNat) 0 = _
    rw [eA80]
  have P3 : ∀ x : UInt64, q.toNat + 16 ≤ x.toNat → x.toNat < q.toNat + 24 →
      pm x = (CoreModel.le64 len).getD (x.toNat - (q.toNat + 16)) 0 := by
    intro x h1 h2
    have := apply_nth ps 2 (q + 16, CoreModel.le64 len) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 len).length < _; rw [le64_length]; omega)
      (by show (q + 16).toNat ≤ _; omega)
      (by show _ < (q + 16).toNat + (CoreModel.le64 len).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O4 x (by omega), O5 x (by omega),
        O6 x (by omega), O7 x (by omega), O8 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 len).getD (x.toNat - (q + 16).toNat) 0 = _
    rw [eq16]
  have P4 : ∀ x : UInt64, A.toNat + 40 ≤ x.toNat → x.toNat < A.toNat + 72 →
      pm x = key.getD (x.toNat - (A.toNat + 40)) 0 := by
    intro x h1 h2
    have := apply_nth ps 3 (A + 40, key) t.mem x (by rw [hps]; rfl)
      (by show key.length < _; omega) (by show (A + 40).toNat ≤ _; omega)
      (by show _ < (A + 40).toNat + key.length; omega)
      (by rw [hps]; exact ⟨O5 x (by omega), O6 x (by omega), O7 x (by omega), O8 x (by omega),
        trivial⟩)
    rw [hpm, this]
    show key.getD (x.toNat - (A + 40).toNat) 0 = _
    rw [eA40]
  have P5 : ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 →
      pm x = (CoreModel.le64 cost).getD (x.toNat - (A.toNat + 72)) 0 := by
    intro x h1 h2
    have := apply_nth ps 4 (A + 72, CoreModel.le64 cost) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 cost).length < _; rw [le64_length]; omega)
      (by show (A + 72).toNat ≤ _; omega)
      (by show _ < (A + 72).toNat + (CoreModel.le64 cost).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O6 x (by omega), O7 x (by omega), O8 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 cost).getD (x.toNat - (A + 72).toNat) 0 = _
    rw [eA72]
  have P6 : ∀ x : UInt64, B.toNat + 72 ≤ x.toNat → x.toNat < B.toNat + 80 →
      pm x = (CoreModel.le64 v).getD (x.toNat - (B.toNat + 72)) 0 := by
    intro x h1 h2
    have := apply_nth ps 5 (B + 72, CoreModel.le64 v) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 v).length < _; rw [le64_length]; omega)
      (by show (B + 72).toNat ≤ _; omega)
      (by show _ < (B + 72).toNat + (CoreModel.le64 v).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O7 x (by omega), O8 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 v).getD (x.toNat - (B + 72).toNat) 0 = _
    rw [eB72]
  have P7 : ∀ x : UInt64, cnt.toNat ≤ x.toNat → x.toNat < cnt.toNat + 4 →
      pm x = m1.getD (x.toNat - cnt.toNat) 0 := by
    intro x h1 h2
    have := apply_nth ps 6 (cnt, m1) t.mem x (by rw [hps]; rfl)
      (by show m1.length < _; omega) h1 (by show _ < cnt.toNat + m1.length; omega)
      (by rw [hps]; exact ⟨O8 x (by omega), trivial⟩)
    rw [hpm, this]
  have P8 : ∀ x : UInt64, cnt.toNat + 4 ≤ x.toNat → x.toNat < cnt.toNat + 8 →
      pm x = m2.getD (x.toNat - (cnt.toNat + 4)) 0 := by
    intro x h1 h2
    have := apply_nth ps 7 (cnt + 4, m2) t.mem x (by rw [hps]; rfl)
      (by show m2.length < _; omega) (by show (cnt + 4).toNat ≤ _; omega)
      (by show _ < (cnt + 4).toNat + m2.length; omega) (by rw [hps]; exact trivial)
    rw [hpm, this]
    show m2.getD (x.toNat - (cnt + 4).toNat) 0 = _
    rw [ec4]
  -- the length the model gives the asset in the caller's description of it, which is what lets its
  -- new data through
  have hnew : memReadU64 pm (q + 16) = len :=
    readU64_of_le64 (s := { mem := pm }) fun i hi => by
      have e : (q + 16 + UInt64.ofNat i).toNat = q.toNat + 16 + i := by
        rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eq16]
      show pm (q + 16 + UInt64.ofNat i) = _
      rw [P3 _ (by omega) (by omega), e]
      congr 1
      omega
  -- each of the eight but that one is the asset's, the payer's or the collection's to write
  have WAd : ∀ x : UInt64, A.toNat + 88 ≤ x.toNat → x.toNat < A.toNat + 88 + len.toNat →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_data pm _ x hwA
      (by show (0 : UInt64).toNat + 10240 < 2 ^ 64; decide) (by show (A + 88).toNat ≤ _; omega)
      (Or.inr ⟨by show x.toNat < (A + 88).toNat + (memReadU64 pm (q + 16)).toNat; rw [hnew]; omega,
        by show (memReadU64 pm (q + 16)).toNat ≤ (0 : UInt64).toNat + 10240; rw [hnew]; exact hlen'⟩)]
    rfl
  have WAl : ∀ x : UInt64, A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_len pm _ x hwA
      (by show (A + 72 + 8).toNat ≤ _; omega) (by show _ < (A + 72 + 8).toNat + 8; omega)]
    rfl
  have WAo : ∀ x : UInt64, A.toNat + 40 ≤ x.toNat → x.toNat < A.toNat + 72 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_owner pm _ x hwA
      (by show (A + 40).toNat ≤ _; omega) (by show _ < (A + 40).toNat + 32; omega)]
    rfl
  have WAm : ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_lamports pm _ x hwA
      (by show (A + 72).toNat ≤ _; omega) (by show _ < (A + 72).toNat + 8; omega)]
    rfl
  have WB : ∀ x : UInt64, B.toNat + 72 ≤ x.toNat → x.toNat < B.toNat + 80 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAddrWritable_cons, cpiAddrWritable_cons,
      cpiAddrWritable_cons, cpiAccountWritable_lamports pm (acct (q + 168) B LB sg3 wB) x hwB
      (by show (B + 72).toNat ≤ _; omega) (by show _ < (B + 72).toNat + 8; omega)]
    simp only [Bool.true_or, Bool.or_true]
  have WC : ∀ x : UInt64, cnt.toNat ≤ x.toNat → x.toNat < cnt.toNat + 8 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAddrWritable_cons,
      cpiAccountWritable_data pm (acct (q + 56) C LC sg1 wC) x hwC
      (by show LC.toNat + 10240 < 2 ^ 64; omega) (by show (C + 88).toNat ≤ _; omega)
      (Or.inl (by show x.toNat < (C + 88).toNat + LC.toNat; omega))]
    simp only [Bool.true_or, Bool.or_true]
  have commit : ∀ x : UInt64, cpiAddrWritable pm infos x = true → s'.mem x = pm x :=
    fun x hw => by rw [hmem x, ite_eq_left hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have e : (A + 88 + UInt64.ofNat i).toNat = A.toNat + 88 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA88]
    rw [commit _ (WAd _ (by omega) (by omega)), P1 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (A + 80 + UInt64.ofNat i).toNat = A.toNat + 80 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA80']
    rw [commit _ (WAl _ (by omega) (by omega)), P2 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (A + 40 + UInt64.ofNat i).toNat = A.toNat + 40 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA40]
    rw [commit _ (WAo _ (by omega) (by omega)), P4 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (A + 72 + UInt64.ofNat i).toNat = A.toNat + 72 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA72]
    rw [commit _ (WAm _ (by omega) (by omega)), P5 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (B + 72 + UInt64.ofNat i).toNat = B.toNat + 72 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eB72]
    rw [commit _ (WB _ (by omega) (by omega)), P6 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (cnt + UInt64.ofNat i).toNat = cnt.toNat + i :=
      VerifyNames.toNat_add_ofNat _ _ (by omega)
    rw [commit _ (WC _ (by omega) (by omega)), P7 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (cnt + 4 + UInt64.ofNat i).toNat = cnt.toNat + 4 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), ec4]
    rw [commit _ (WC _ (by omega) (by omega)), P8 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro x h1 h2 h3 h4
    have hx : pm x = t.mem x := by
      rw [hpm]
      exact apply_outside ps t.mem x (by
        rw [hps]
        exact ⟨O1 x (by omega), O2 x (by omega), O3 x (by omega), O4 x (by omega), O5 x (by omega),
          O6 x (by omega), O7 x (by omega), O8 x (by omega), trivial⟩)
    rw [hmem x, hx]
    exact ite_self _

theorem bytes_getD (mem : UInt64 → UInt8) (base : UInt64) (n i : Nat) (h : i < n) :
    (CoreModel.bytes mem base n).getD i 0 = mem (base + UInt64.ofNat i) := by
  have := bytes_eq_readBytes { mem := mem } base n
  rw [show ({ mem := mem } : SvmState).mem = mem from rfl] at this
  rw [this]
  exact readBytes_getD _ _ _ _ h

theorem info?_acct_hit (mem : UInt64 → UInt8) (q A L : UInt64) (sg : Bool) (wr : UInt8)
    (l : List CpiAccountInfo) (k : UInt64) (h : CoreModel.keyEq mem (A + 8) k = true) :
    CoreModel.info? mem (acct q A L sg wr :: l) k = some (acct q A L sg wr) := by
  rw [info?_cons]
  exact ite_eq_left h

theorem info?_acct_head (mem : UInt64 → UInt8) (q A L : UInt64) (sg : Bool) (wr : UInt8)
    (l : List CpiAccountInfo) :
    CoreModel.info? mem (acct q A L sg wr :: l) (A + 8) = some (acct q A L sg wr) :=
  info?_acct_hit mem q A L sg wr l _ (keyEq_self _ _)

theorem info?_acct_tail (mem : UInt64 → UInt8) (q A L : UInt64) (sg : Bool) (wr : UInt8)
    (l : List CpiAccountInfo) (k : UInt64) (h : CoreModel.keyEq mem (A + 8) k = false) :
    CoreModel.info? mem (acct q A L sg wr :: l) k = CoreModel.info? mem l k := by
  rw [info?_cons]
  exact ite_eq_right (by rw [h]; decide)

/-- Two addresses are the same in one state if they are in another where their bytes are the same. -/
theorem sameKey_congr {s t : SvmState} {p q : UInt64} (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hq : q.toNat + 32 ≤ 2 ^ 64)
    (hfp : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x)
    (hfq : ∀ x : UInt64, q.toNat ≤ x.toNat → x.toNat < q.toNat + 32 → t.mem x = s.mem x) :
    SameKey t p q ↔ SameKey s p q := by
  have rp : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (p + j) = s.readU64 (p + j) := fun j hj =>
    readU64_congr (by aw) fun x h1 h2 => hfp x (by revert h1; aw) (by revert h2; aw)
  have rq : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (q + j) = s.readU64 (q + j) := fun j hj =>
    readU64_congr (by aw) fun x h1 h2 => hfq x (by revert h1; aw) (by revert h2; aw)
  have p0 := rp 0 (by decide)
  have q0 := rq 0 (by decide)
  rw [UInt64.add_zero] at p0 q0
  unfold SameKey
  rw [p0, q0, rp 8 (by decide), rq 8 (by decide), rp 16 (by decide), rq 16 (by decide),
    rp 24 (by decide), rq 24 (by decide)]

/-- An address is the System program's in one state if it is in another where its bytes are the
same. -/
theorem isSystem_congr {s t : SvmState} {p : UInt64} (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hfp : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x)
    (h : IsSystem t p) : IsSystem s p := by
  have rp : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (p + j) = s.readU64 (p + j) := fun j hj =>
    readU64_congr (by aw) fun x h1 h2 => hfp x (by revert h1; aw) (by revert h2; aw)
  obtain ⟨z0, z1, z2, z3⟩ := h
  exact ⟨(rp 0 (by decide)).symm.trans z0, (rp 8 (by decide)).symm.trans z1,
    (rp 16 (by decide)).symm.trans z2, (rp 24 (by decide)).symm.trans z3⟩

/-! ## The asset Core makes, as modelled -/

/-- A Core asset's account data, as the model's `createAsset` makes it: `1` (an asset), its owner's
address, `2` and its collection's address (its update authority is that collection), its name and
its URI, each as a 32-bit length and its bytes, and `0` for a sequence number it does not have. -/
def assetV1 (owner collection name uri : List UInt8) : List UInt8 :=
  [1] ++ owner ++ [2] ++ collection ++ VerifyNames.le32 name.length ++ name
    ++ VerifyNames.le32 uri.length ++ uri ++ [0]

theorem assetV1_length (owner collection name uri : List UInt8) (ho : owner.length = 32)
    (hc : collection.length = 32) :
    (assetV1 owner collection name uri).length = 75 + name.length + uri.length := by
  simp only [assetV1, List.length_append, List.length_cons, List.length_nil, VerifyNames.le32, ho, hc]
  omega

/-- Where a Core collection whose data is at `d` keeps its two counts, of the assets ever minted into
it and of those it holds now, 32 bits each: after its name and its URI, whose lengths are read from
the state `s`. -/
def collCounts (s : SvmState) (d : UInt64) : UInt64 :=
  d + 41 + (s.readU32 (d + 33)).toUInt64
    + (s.readU32 (d + 37 + (s.readU32 (d + 33)).toUInt64)).toUInt64

/-- The collection's data, as long as its entry says it is, has room for what every Core collection
has: the 49 bytes, its name and its URI, by the lengths it records for them. The two counts are the
last 8 of those. Core's own collections are all so. The model's `createAsset` does not look: it writes
the counts where the two lengths say, and lean-svm's machine commits a write to an account's data only
within the length the account has. -/
def CollectionFits (s : SvmState) (coll : AccountView) : Prop :=
  49 + (s.readU32 (AccountView.dataPtr coll + 33)).toNat
      + (s.readU32 (AccountView.dataPtr coll + 37
          + (s.readU32 (AccountView.dataPtr coll + 33)).toUInt64)).toNat
    ≤ (s.readU64 (coll + ABI.accDataLenOffset)).toNat

/-- What the call to Core in a claim found and left, with Core as modelled: `u` is the state
`coreCreateSigned` began in and `s'` the state it ended in. -/
structure AssetMade (r : UInt64) (u s' : SvmState) (c : ClaimAccounts) (name uri : List UInt8) :
    Prop where
  /-- what the model went through on: nothing at the asset's address, and the System program's -/
  was_empty : u.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
    u.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧ IsSystem u (AccountView.ownerPtr c.asset)
  /-- the collection Core's, a collection, with the authority account's address as its update
  authority -/
  coll_core : IsCore u (AccountView.ownerPtr c.collection) ∧
    u.mem (AccountView.dataPtr c.collection) = 5
  authority : SameKey u (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1)
  /-- and the buyer holding the asset's rent and Core's fee -/
  paid : (CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee).toNat
    ≤ (u.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
  /-- what it left: the asset -/
  owner : IsCore s' (AccountView.ownerPtr c.asset)
  len : s'.readU64 (c.asset + ABI.accDataLenOffset) = (75 + name.length + uri.length).toUInt64
  data : s'.readBytes (AccountView.dataPtr c.asset) (75 + name.length + uri.length) =
    assetV1 (u.readBytes (AccountView.keyPtr c.buyer) 32)
      (u.readBytes (AccountView.keyPtr c.collection) 32) name uri
  lamports : s'.readU64 (c.asset + ABI.accLamportsOffset) =
    CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee
  /-- the buyer, who paid for it -/
  buyer : s'.readU64 (c.buyer + ABI.accLamportsOffset) = u.readU64 (c.buyer + ABI.accLamportsOffset)
    - (CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee)
  /-- the collection's two counts -/
  minted : (s'.readU32 (collCounts u (AccountView.dataPtr c.collection))).toNat =
    (u.readU32 (collCounts u (AccountView.dataPtr c.collection))).toNat + 1
  held : (s'.readU32 (collCounts u (AccountView.dataPtr c.collection) + 4)).toNat =
    (u.readU32 (collCounts u (AccountView.dataPtr c.collection) + 4)).toNat + 1
  /-- and nothing else, above the stack -/
  frame : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat →
    (x.toNat < c.asset.toNat + 40 ∨
      c.asset.toNat + 88 + (75 + name.length + uri.length) ≤ x.toNat) →
    (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
    (x.toNat < (collCounts u (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts u (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
    s'.mem x = u.mem x

/-- Address arithmetic with offsets that are numbers and not numerals. -/
local macro "aw'" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat',
    UInt32.toNat_toUInt64]) <;> omega))

/-- **The call to Core in a claim, with Core as modelled.** `coreCreateSigned` goes through from `u`
to `s'`, on a machine where Core is as modelled; the six accounts at `accs` are a claim's, laid out
as a claim's are; the instruction's data, which is on the stack above the 576 bytes the call takes,
is `CreateV1` for `name` and `uri`; the program called is Core; the buyer's address is not the
authority's; and the collection has room for its counts. Then `AssetMade`: what the model went
through on, and what is in the asset's account, the buyer's and the collection's after. -/
theorem coreCreateSigned_made {c : ClaimAccounts} {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {r : UInt64} {u s' : SvmState} {name uri : List UInt8}
    (h : coreCreateSigned accs data dataLen dropKey bump u = .ok () s')
    (hmodel : CoreModelled r u) (hsp : 576 ≤ u.stackSp.toNat) {sp : Splits} (L : Layout u c sp)
    (hdata : u.stackSp.toNat ≤ data.toNat ∧ data.toNat + 224 ≤ c.buyer.toNat)
    (r0 : u.readU64 (accs + 0) = c.coreProg) (r1 : u.readU64 (accs + 8) = c.asset)
    (r2 : u.readU64 (accs + 16) = c.collection) (r3 : u.readU64 (accs + 24) = c.auth)
    (r4 : u.readU64 (accs + 32) = c.buyer) (r5 : u.readU64 (accs + 40) = c.sysProg)
    (hbytes : u.readBytes data dataLen.toNat = createV1 name uri) (hdl : dataLen.toNat ≤ 216)
    (hcore : IsCore u (AccountView.keyPtr c.coreProg))
    (hdist : ¬ SameKey u (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer))
    (hfits : CollectionFits u c.collection) :
    AssetMade r u s' c name uri := by
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  obtain ⟨t, buf, C, hinv⟩ := coreCreateSigned_call h hsp (by omega) L r0 r1 r2 r3 r4 r5
  have hb := C.took
  have hfr : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat → t.mem x = u.mem x :=
    fun x hx => C.frame x (by omega)
  have hfri : ∀ (p : UInt64) (i : Nat), u.stackSp.toNat ≤ p.toNat → p.toNat + i < 2 ^ 64 →
      t.mem (p + UInt64.ofNat i) = u.mem (p + UInt64.ofNat i) :=
    fun p i h1 h2 => hfr _ (by rw [VerifyNames.toNat_add_ofNat _ _ h2]; omega)
  -- the instruction's data: two zeros, the name and the URI with their lengths, a zero
  have hcv : createV1 name uri = ([0, 0] ++ (VerifyNames.le32 name.length ++ (name ++
      (VerifyNames.le32 uri.length ++ uri)))) ++ [0] := by
    simp [createV1, List.append_assoc]
  have hdlen : dataLen.toNat = 11 + name.length + uri.length := by
    have := congrArg List.length hbytes
    rw [VerifyNames.readBytes_length, hcv] at this
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32] at this
    omega
  have hbt : t.readBytes data dataLen.toNat = createV1 name uri := by
    rw [← hbytes]
    exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 _ => hfr x (by omega)
  rw [hcv] at hbt
  obtain ⟨hb1, -⟩ := readBytes_split hbt
  obtain ⟨hb2, hmid⟩ := readBytes_split hb1
  obtain ⟨hn4, hrest⟩ := readBytes_split hmid
  obtain ⟨-, hrest2⟩ := readBytes_split hrest
  obtain ⟨hu4, -⟩ := readBytes_split hrest2
  replace hb2 : t.readBytes data 2 = [0, 0] := hb2
  replace hn4 : t.readBytes (data + 2) 4 = VerifyNames.le32 name.length := hn4
  replace hu4 : t.readBytes (data + 2 + UInt64.ofNat 4 + UInt64.ofNat name.length) 4
      = VerifyNames.le32 uri.length := hu4
  replace hmid : t.readBytes (data + 2) (8 + name.length + uri.length)
      = VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)) := by
    have e : (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri))).length
        = 8 + name.length + uri.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
      omega
    rw [← e]
    exact hmid
  clear hb1 hrest hrest2 hbt
  have hnl : (t.readU32 (data + 2)).toNat = name.length := readU32_of_readBytes (by omega) hn4
  have hn64 : (memReadU32 t.mem (data + 2)).toUInt64.toNat = name.length := by
    rw [UInt32.toNat_toUInt64]
    exact hnl
  have haddr : data + 6 + (memReadU32 t.mem (data + 2)).toUInt64
      = data + 2 + UInt64.ofNat 4 + UInt64.ofNat name.length := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64]
    omega
  have hul : (t.readU32 (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toNat = uri.length := by
    rw [haddr]
    exact readU32_of_readBytes (by omega) hu4
  have hu64 : (memReadU32 t.mem (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toUInt64.toNat
      = uri.length := by
    rw [UInt32.toNat_toUInt64]
    exact hul
  have hmidlen : (8 + (memReadU32 t.mem (data + 2)).toUInt64
      + (memReadU32 t.mem (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toUInt64).toNat
      = 8 + name.length + uri.length := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, hn64, hu64]
    omega
  clear hnl hul haddr hn4 hu4
  -- what the call is given
  obtain ⟨inv, hinvdef⟩ : ∃ inv, inv = decodeCpiInvocation t.mem buf (buf + 168) 6 (buf + 504 + 56) 1 :=
    ⟨_, rfl⟩
  have hpk : inv.progKeyPtr = c.coreProg + 8 := by rw [hinvdef]; exact C.prog
  have hmp : inv.metasPtr = buf + 40 := by rw [hinvdef]; exact C.metas
  have hdp : inv.dataPtr = data := by rw [hinvdef]; exact C.data
  have hdlq : inv.dataLen = dataLen := by rw [hinvdef]; exact C.dataLen
  have e2 : buf + 168 + 56 + 56 = buf + 168 + 112 := by rw [UInt64.add_assoc (buf + 168)]; rfl
  have e3 : buf + 168 + 56 + 56 + 56 = buf + 168 + 168 := by
    rw [e2, UInt64.add_assoc (buf + 168)]; rfl
  obtain ⟨LA, hLA⟩ : ∃ LA, LA = u.readU64 (c.asset + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wA, hwAdef⟩ : ∃ w, w = u.mem (c.asset + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  obtain ⟨LC, hLC⟩ : ∃ LC, LC = u.readU64 (c.collection + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wC, hwCdef⟩ : ∃ w, w = u.mem (c.collection + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ LB, LB = u.readU64 (c.buyer + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wB, hwBdef⟩ : ∃ w, w = u.mem (c.buyer + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  have I0 := C.i0
  have I1 := C.i1
  have I2 := C.i2
  have I3 := C.i3
  rw [← hLA, ← hwAdef] at I0
  rw [← hLC, ← hwCdef] at I1
  rw [← hLB, ← hwBdef] at I3
  have hinfos0 : inv.infos = [VerifyFrame.infoOf t.mem (buf + 168),
      VerifyFrame.infoOf t.mem (buf + 168 + 56), VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56 + 56 + 56 + 56)] := by
    rw [hinvdef]
    rfl
  rw [e3, e2, I0.acct, I1.acct, I2.acct, I3.acct] at hinfos0
  obtain ⟨sg0, sg1, sg2, sg3, i4, i5, hinfos⟩ : ∃ (sg0 sg1 sg2 sg3 : Bool) (i4 i5 : CpiAccountInfo),
      inv.infos = [acct (buf + 168) c.asset LA sg0 wA, acct (buf + 168 + 56) c.collection LC sg1 wC,
        acct (buf + 168 + 112) c.auth (u.readU64 (c.auth + ABI.accDataLenOffset)) sg2
          (u.mem (c.auth + ABI.accIsWritableOffset)),
        acct (buf + 168 + 168) c.buyer LB sg3 wB, i4, i5] := ⟨_, _, _, _, _, _, hinfos0⟩
  clear hinfos0
  -- the program called is Core, and Core is as modelled
  have hcoreT : IsCore t (c.coreProg + 8) :=
    isCore_of_bytes (fun i hi => hfri _ i (by aw) (by aw)) hcore
  have hcoreKey : CoreModel.isCore t.mem inv.progKeyPtr = true := by
    rw [hpk]
    exact (isCore_iff t _).mpr hcoreT
  obtain ⟨hrc, hmem⟩ := sysInvoke_commit hinv
  rw [← hinvdef] at hrc hmem
  have hh : t.cpiHandler t.mem inv = ((CoreModel.core r t.mem inv).1,
      CoreModel.apply (CoreModel.core r t.mem inv).2 t.mem) := by
    rw [C.handler]
    exact hmodel _ _ hcoreKey
  rw [hh] at hrc hmem
  dsimp only at hrc hmem
  have hd0 : t.mem inv.dataPtr = 0 := by
    rw [hdp]
    have := readBytes_getD t data 2 0 (by omega)
    rw [hb2, VerifyNames.add_ofNat_zero] at this
    exact this.symm
  have hdl0 : inv.dataLen ≠ 0 := by
    rw [hdlq]
    intro h0
    rw [h0] at hdlen
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  rw [core_createAsset hdl0 hd0] at hrc hmem
  obtain ⟨ia, ic, ip, h0, h1, h3, hok, hpatch⟩ := createAsset_zero hrc
  rw [hpatch] at hmem
  -- the accounts the instruction names
  have hk0 : CoreModel.metaKey t.mem inv 0 = c.asset + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    have e : buf + 40 + 16 * 0 = buf + 40 := UInt64.add_zero _
    rw [e]
    exact C.m0.key
  have hk1 : CoreModel.metaKey t.mem inv 1 = c.collection + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m1.key
  have hk2 : CoreModel.metaKey t.mem inv 2 = c.auth + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m2.key
  have hk3 : CoreModel.metaKey t.mem inv 3 = c.buyer + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m3.key
  have hk4 : CoreModel.metaKey t.mem inv 4 = c.buyer + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m4.key
  -- the model's conditions
  unfold assetOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, c3⟩, -⟩, -⟩, c6⟩, c7⟩, -⟩, c9⟩, -⟩, c11⟩, c12⟩, -⟩, -⟩, -⟩,
    c16⟩, c17⟩, c18⟩, c19⟩, c20⟩, c21⟩ := hok
  -- which of the accounts it was given the model takes for the asset, the collection and the payer
  rw [hk0, hinfos, info?_acct_head] at h0
  injection h0 with h0
  subst h0
  rw [hk1, hinfos] at h1
  by_cases k01 : CoreModel.keyEq t.mem (c.asset + 8) (c.collection + 8) = true
  · rw [info?_acct_hit _ _ _ _ _ _ _ _ k01] at h1
    injection h1 with h1
    subst h1
    exact absurd (c17.symm.trans (keyEq_self _ _)) (by decide)
  rw [info?_acct_tail _ _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr k01), info?_acct_head] at h1
  injection h1 with h1
  subst h1
  have hdistT : CoreModel.keyEq t.mem (c.auth + 8) (c.buyer + 8) = false :=
    Bool.eq_false_iff.mpr fun hk => hdist ((sameKey_congr (p := c.auth + 8) (q := c.buyer + 8)
      (by aw) (by aw)
      (fun x h1 _ => hfr x (by revert h1; aw)) (fun x h1 _ => hfr x (by revert h1; aw))).mp
      ((keyEq_iff t _ _).mp hk))
  rw [hk3, hinfos] at h3
  by_cases k03 : CoreModel.keyEq t.mem (c.asset + 8) (c.buyer + 8) = true
  · rw [info?_acct_hit _ _ _ _ _ _ _ _ k03] at h3
    injection h3 with h3
    subst h3
    exact absurd (c16.symm.trans (keyEq_self _ _)) (by decide)
  rw [info?_acct_tail _ _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr k03)] at h3
  by_cases k13 : CoreModel.keyEq t.mem (c.collection + 8) (c.buyer + 8) = true
  · rw [info?_acct_hit _ _ _ _ _ _ _ _ k13] at h3
    injection h3 with h3
    subst h3
    exact absurd (c18.symm.trans (keyEq_self _ _)) (by decide)
  rw [info?_acct_tail _ _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr k13),
    info?_acct_tail _ _ _ _ _ _ _ _ hdistT, info?_acct_head] at h3
  injection h3 with h3
  subst h3
  clear k01 k03 k13 c16 c17 c18
  -- what the conditions say of the three
  have hwA : (wA != 0) = true := c3
  have hwC : (wC != 0) = true := c7
  have hwB : (wB != 0) = true := c12
  unfold CoreModel.isEmpty at c6
  simp only [Bool.and_eq_true, beq_iff_eq] at c6
  obtain ⟨⟨elam, hLA0⟩, esys⟩ := c6
  replace hLA0 : LA = 0 := hLA0
  subst hLA0
  unfold CoreModel.isCollection at c9
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c9
  obtain ⟨⟨eown, -⟩, e5⟩ := c9
  rw [hk2] at c11
  -- the asset's data
  have kb : t.readBytes (c.buyer + 8) 32 = u.readBytes (c.buyer + 8) 32 :=
    VerifyNames.readBytes_eq_of_mem_eq (by aw) fun x h1 _ => hfr x (by revert h1; aw)
  have kc : t.readBytes (c.collection + 8) 32 = u.readBytes (c.collection + 8) 32 :=
    VerifyNames.readBytes_eq_of_mem_eq (by aw) fun x h1 _ => hfr x (by revert h1; aw)
  have hmade : assetData t.mem inv (acct (buf + 168 + 56) c.collection LC sg1 wC)
      (acct (buf + 168 + 168) c.buyer LB sg3 wB)
      = assetV1 (u.readBytes (c.buyer + 8) 32) (u.readBytes (c.collection + 8) 32) name uri := by
    unfold assetData
    rw [hdp, hk4]
    simp only [ite_self]
    rw [hmidlen, bytes_eq_readBytes, bytes_eq_readBytes, bytes_eq_readBytes, hmid, kb, kc]
    simp [assetV1, List.append_assoc]
  have hV1len : (assetV1 (u.readBytes (c.buyer + 8) 32) (u.readBytes (c.collection + 8) 32) name
      uri).length = 75 + name.length + uri.length :=
    assetV1_length _ _ _ _ (VerifyNames.readBytes_length ..) (VerifyNames.readBytes_length ..)
  have hlen64 : (75 + name.length + uri.length).toUInt64.toNat = 75 + name.length + uri.length := by
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    omega
  have hcost : assetCost r t.mem inv (acct (buf + 168 + 56) c.collection LC sg1 wC)
      (acct (buf + 168 + 168) c.buyer LB sg3 wB)
      = CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee := by
    unfold assetCost
    rw [hmade, hV1len]
  -- the collection's counts are where they were when the call began, within its data
  have hLCn : LC.toNat = (u.readU64 (c.collection + ABI.accDataLenOffset)).toNat := by rw [hLC]
  have hf : 49 + (u.readU32 (c.collection + 88 + 33)).toNat
      + (u.readU32 (c.collection + 88 + 37 + (u.readU32 (c.collection + 88 + 33)).toUInt64)).toNat
      ≤ LC.toNat := by rw [hLC]; exact hfits
  have hcn : memReadU32 t.mem (c.collection + 88 + 33) = u.readU32 (c.collection + 88 + 33) :=
    readU32_congr (s := t) (t := u) (by aw) fun x h1 _ => hfr x (by revert h1; aw)
  have hcu : memReadU32 t.mem (c.collection + 88 + 37 + (u.readU32 (c.collection + 88 + 33)).toUInt64)
      = u.readU32 (c.collection + 88 + 37 + (u.readU32 (c.collection + 88 + 33)).toUInt64) :=
    readU32_congr (s := t) (t := u) (by aw') fun x h1 _ => hfr x (by revert h1; aw')
  have hcntE : countsPtr t.mem (c.collection + 88) = collCounts u (c.collection + 88) := by
    unfold countsPtr collCounts
    rw [hcn, hcu]
  have hcntN : (collCounts u (c.collection + 88)).toNat = c.collection.toNat + 129
      + (u.readU32 (c.collection + 88 + 33)).toNat
      + (u.readU32 (c.collection + 88 + 37 + (u.readU32 (c.collection + 88 + 33)).toUInt64)).toNat := by
    unfold collCounts
    aw'
  -- what is committed
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := asset_commit (A := c.asset) (B := c.buyer)
    (C := c.collection) (q := buf + 168) (LC := LC) hmem rfl hinfos hwA hwC hwB
    (by rw [hmade, hV1len, hlen64]) (by rw [hmade, hV1len, hlen64]; omega)
    (bytes_length _ _ _) (le32_length _) (le32_length _)
    (by refine ⟨?_, ?_, ?_⟩ <;> aw)
    (by rw [hmade, hV1len, hlen64]; omega) (by omega)
    (by rw [hmade, hV1len, hlen64]; omega)
    (by rw [hmade, hV1len, hlen64, hcntE, hcntN]; omega)
    (by rw [hcntE, hcntN]; omega) (by rw [hcntE, hcntN]; omega) (by omega)
  rw [hcntE] at R6 R7 R8 c19 c20
  rw [hmade, hV1len] at R1 R2 R8
  rw [hlen64] at R8
  rw [hcost] at R4 R5 c21
  -- the two counts were not at their most, so one more is one more
  have hone : ∀ p : UInt64, u.stackSp.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      memReadU32 t.mem p ≠ 0xFFFFFFFF →
      (∀ i, i < 4 → s'.mem (p + UInt64.ofNat i)
        = (CoreModel.le32 ((memReadU32 t.mem p).toUInt64 + 1)).getD i 0) →
      (s'.readU32 p).toNat = (u.readU32 p).toNat + 1 := by
    intro p hp1 hp2 hne hw
    have e : memReadU32 t.mem p = u.readU32 p :=
      readU32_congr (s := t) (t := u) hp2 fun x h1 _ => hfr x (by omega)
    rw [e] at hne hw
    have hlt := (u.readU32 p).toNat_lt
    have hne' : (u.readU32 p).toNat ≠ 4294967295 := fun hc => hne (UInt32.toNat_inj.mp hc)
    rw [readU32_of_le32 hw]
    aw'
  refine ⟨⟨?_, hLA.symm, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← elam]
    exact (lamports_congr (by omega) fun x h1 _ => hfr x (by omega)).symm
  · exact isSystem_congr (p := c.asset + 40) (by aw) (fun x h1 _ => hfr x (by revert h1; aw))
      ((isSystem_iff t _).mp esys)
  · rw [hpk] at eown
    have hsk : SameKey t (c.collection + 40) (c.coreProg + 8) := (keyEq_iff t _ _).mp eown
    have hsk' : SameKey u (c.collection + 40) (c.coreProg + 8) :=
      (sameKey_congr (by aw) (by aw) (fun x h1 _ => hfr x (by revert h1; aw))
        (fun x h1 _ => hfr x (by revert h1; aw))).mp hsk
    obtain ⟨a0, a1, a2, a3⟩ := hsk'
    obtain ⟨b0, b1, b2, b3⟩ := hcore
    rw [← UInt64.add_zero (c.collection + 40), ← UInt64.add_zero (c.coreProg + 8)] at a0
    exact ⟨a0.trans b0, a1.trans b1, a2.trans b2, a3.trans b3⟩
  · show u.mem (c.collection + 88) = 5
    rw [← e5]
    exact (hfr _ (by aw)).symm
  · exact (sameKey_congr (p := c.auth + 8) (q := c.collection + 88 + 1) (by aw) (by aw)
      (fun x h1 _ => hfr x (by revert h1; aw))
      (fun x h1 _ => hfr x (by revert h1; aw))).mp ((keyEq_iff t _ _).mp c11)
  · have e : t.readU64 (c.buyer + 72) = u.readU64 (c.buyer + 72) :=
      lamports_congr (by omega) fun x h1 _ => hfr x (by omega)
    rw [← e]
    exact UInt64.le_iff_toNat_le.mp c21
  · refine isCore_of_bytes (s := s') (t := t) (p := c.asset + 40) (q := c.coreProg + 8)
      (fun i hi => ?_) hcoreT
    rw [R3 i hi, hpk, bytes_getD _ _ _ _ hi]
  · exact readU64_of_le64 R2
  · have := readBytes_of_getD (s := s') (a := c.asset + 88)
      (bs := assetV1 (u.readBytes (c.buyer + 8) 32) (u.readBytes (c.collection + 8) 32) name uri)
      fun i hi => R1 i (by rw [hV1len] at hi; exact hi)
    rw [hV1len] at this
    exact this
  · exact readU64_of_le64 R4
  · have e : t.readU64 (c.buyer + 72) = u.readU64 (c.buyer + 72) :=
      lamports_congr (by omega) fun x h1 _ => hfr x (by omega)
    rw [← e]
    exact readU64_of_le64 R5
  · exact hone (collCounts u (c.collection + 88)) (by rw [hcntN]; omega) (by rw [hcntN]; omega)
      c19 R6
  · exact hone (collCounts u (c.collection + 88) + 4) (by aw') (by aw') c20 R7
  · intro x hx h1 h2 h3
    exact (R8 x (by aw) h1 h2 h3).trans (hfr x hx)

/-! ## A claim, end to end -/

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- The eight accounts' layout is the same in a state that differs, among the accounts, only in the
lamports of the buyer, of the drop's four treasuries and of the asset. (It is said of the eight, with
the buyer in the other treasuries' places: that is all Core's call goes by.) -/
theorem Layout.of_lamports {s t : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp)
    (hfr : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) :
    Layout t c ⟨c.buyer, c.buyer, c.buyer⟩ := by
  have hlen : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      (A.toNat + 88 ≤ c.buyer.toNat + 72 ∨ c.buyer.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ c.treasury.toNat + 72 ∨ c.treasury.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t2.toNat + 72 ∨ sp.t2.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t3.toNat + 72 ∨ sp.t3.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t4.toNat + 72 ∨ sp.t4.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ c.asset.toNat + 72 ∨ c.asset.toNat ≤ A.toNat) →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A g1 g2 g3 g4 g5 g6 g7 g8
    exact readU64_congr (by aw) fun y hy1 hy2 =>
      hfr y (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw)
  have six : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := L.six A hA
    exact hlen A g1 g2 g3 g4 g5 g6 g7 g8
  have e1 := six c.buyer (by simp)
  have e3 := six c.auth (by simp)
  have e5 := six c.collection (by simp)
  have e6 := six c.asset (by simp)
  have e7 := six c.sysProg (by simp)
  have e8 := six c.coreProg (by simp)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, m2, m3, m4, -⟩ := L
  have e4 : t.readU64 (c.treasury + ABI.accDataLenOffset)
      = s.readU64 (c.treasury + ABI.accDataLenOffset) := by
    by_cases hb : c.treasury.toNat = c.buyer.toNat
    · rw [UInt64.toNat_inj.mp hb]; exact e1
    · exact hlen c.treasury (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  exact ⟨by rw [e1]; exact l1, l2, by rw [e3, e4]; exact l3, by rw [e3]; exact l4,
    by rw [e5]; exact l5, by rw [e6]; exact l6, by rw [e7]; exact l7, by rw [e8]; exact l8,
    Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h, fun h => absurd rfl h,
    fun h => absurd rfl h⟩

/-- A collection that has room for its counts still has, and keeps them in the same place, in a state
where its length and its data, but for the counts themselves, are as they were. -/
theorem CollectionFits.of_frame {s t : SvmState} {C : AccountView} (h : CollectionFits s C)
    (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64)
    (hfr : ∀ x : UInt64, C.toNat + 80 ≤ x.toNat → x.toNat < C.toNat + 88 + lenOf s C →
      (x.toNat < (collCounts s (AccountView.dataPtr C)).toNat ∨
        (collCounts s (AccountView.dataPtr C)).toNat + 8 ≤ x.toNat) → t.mem x = s.mem x) :
    CollectionFits t C ∧
      collCounts t (AccountView.dataPtr C) = collCounts s (AccountView.dataPtr C) := by
  have hdp := dataPtr_toNat (A := C) (by omega)
  have h' : 49 + (s.readU32 (AccountView.dataPtr C + 33)).toNat
      + (s.readU32 (AccountView.dataPtr C + 37
          + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat ≤ lenOf s C := h
  have hcN : (collCounts s (AccountView.dataPtr C)).toNat = C.toNat + 129
      + (s.readU32 (AccountView.dataPtr C + 33)).toNat
      + (s.readU32 (AccountView.dataPtr C + 37
          + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat := by
    unfold collCounts
    aw'
  have e33 : t.readU32 (AccountView.dataPtr C + 33) = s.readU32 (AccountView.dataPtr C + 33) :=
    readU32_congr (by aw) fun x h1 h2 =>
      hfr x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)
  have ecu : t.readU32 (AccountView.dataPtr C + 37
        + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)
      = s.readU32 (AccountView.dataPtr C + 37 + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64) :=
    readU32_congr (by aw') fun x h1 h2 =>
      hfr x (by revert h1; aw') (by revert h2; aw') (by left; revert h2; aw')
  have elen : t.readU64 (C + ABI.accDataLenOffset) = s.readU64 (C + ABI.accDataLenOffset) :=
    readU64_congr (by aw) fun x h1 h2 =>
      hfr x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)
  refine ⟨?_, ?_⟩
  · unfold CollectionFits
    rw [e33, ecu, elen]
    exact h
  · unfold collCounts
    rw [e33, ecu]

/-- The name a claim gives its NFT: the drop's name prefix and the NFT's number, which is one more
than the drop had minted, in decimal. `d` is where the drop's data is, in the state the claim begins
in. -/
def nftName (s : SvmState) (d : UInt64) : List UInt8 :=
  s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat
    ++ decimal ((s.readU64 (d + offMinted)).toNat + 1)

/-- The URI a claim gives its NFT: the drop's URI prefix, the NFT's number and `.json`. -/
def nftUri (s : SvmState) (d : UInt64) : List UInt8 :=
  s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat
    ++ decimal ((s.readU64 (d + offMinted)).toNat + 1) ++ dotJson

/-- What a claim that goes through leaves, with Core as modelled, when none of the drop's treasuries is
its buyer (`LeanDrop.VerifyPayment.NoneIsBuyer`) and its split is one it can pay
(`LeanDrop.VerifyChecks.DropSplit`): `s` is the state the claim began in and `s'` the state it ended
in, `sp` the drop's other treasuries as the claim's checks found them. (What a claim by one of the
treasuries leaves is `Minted`, of every claim: the same, but that the buyer pays itself nothing.)

`owner`, `len` and `data` now hold without the model: a claim checks them after its call to Core, and
`LeanDrop.VerifyNft.claim_leaves_the_nft` proves those three, as they are stated here, of any program
that answers at Core's address. -/
structure Claimed (r : UInt64) (s s' : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop where
  /-- What the model's `createAsset` went through on. The asset's address had no data and was the
  System program's; and it held no lamports when Core was called, the claim having sent the buyer
  whatever was there (`LeanDrop.VerifyFrame.claim_sweeps_the_asset`). -/
  asset_was_new : s.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧
    IsSystem s (AccountView.ownerPtr c.asset)
  /-- The collection was Core's, and a collection. -/
  collection_was_cores : IsCore s (AccountView.ownerPtr c.collection) ∧
    s.mem (AccountView.dataPtr c.collection) = 5
  /-- Its update authority was the address of the account the claim was given as the drop's
  authority. -/
  authority : SameKey s (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1)
  /-- The asset is Core's. (Without the model too: `LeanDrop.VerifyNft.claim_leaves_the_nft`.) -/
  owner : IsCore s' (AccountView.ownerPtr c.asset)
  /-- Its data is 75 bytes and its name and its URI. (Without the model too:
  `LeanDrop.VerifyNft.claim_leaves_the_nft`.) -/
  len : (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat
    = 75 + (nftName s (AccountView.dataPtr c.drop)).length
      + (nftUri s (AccountView.dataPtr c.drop)).length
  /-- And it is an asset owned by the buyer, in the drop's collection, with that name and URI.
  (Without the model too: `LeanDrop.VerifyNft.claim_leaves_the_nft`.) -/
  data : s'.readBytes (AccountView.dataPtr c.asset)
      (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length)
    = assetV1 (s.readBytes (AccountView.keyPtr c.buyer) 32)
        (s.readBytes (AccountView.keyPtr c.collection) 32)
        (nftName s (AccountView.dataPtr c.drop)) (nftUri s (AccountView.dataPtr c.drop))
  /-- The asset holds its rent and Core's fee. -/
  asset_lamports : s'.readU64 (c.asset + ABI.accLamportsOffset)
    = CoreModel.rent r (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length).toUInt64 + CoreModel.assetFee
  /-- The buyer has what it had and what was at the asset's address, less the price and less what the
  asset now holds. -/
  buyer_lamports : (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (AccountView.dataPtr c.drop + offPrice)).toNat
      + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
  /-- The first treasury has its amount more: what the other three's shares leave of the price, the
  whole price on a drop with one treasury. -/
  treasury_lamports : (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
      + (restIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))).toNat
  /-- And each other treasury the drop has, its share of the price rounded down. -/
  others_lamports :
    (2 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
      (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))
              1).toNat) ∧
    (3 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
      (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))
              2).toNat) ∧
    (4 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
      (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))
              3).toNat)
  /-- The collection counts one more minted, -/
  minted : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + 1
  /-- and one more held. -/
  held : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + 1
  /-- Every other byte of the collection's entry is as it was: its address, its owner, its lamports,
  the length of its data, and its data but for those two counts. -/
  collection_rest : ∀ x : UInt64, c.collection.toNat ≤ x.toNat →
    x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x
  /-- And of all eight accounts, a claim changes only: the asset's owner, lamports, length and data;
  the lamports of the buyer and of the treasury; the collection's two counts; and the drop's `minted`
  and `collected`. (The other treasuries' entries come after the eight.) -/
  rest : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
    x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
    (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 88
      + (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length) ≤ x.toNat) →
    (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
    (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
    (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → s'.mem x = s.mem x

/-- What a claim that goes through leaves, with Core as modelled, whichever accounts its treasuries
are: `s` is the state the claim began in and `s'` the state it ended in, `sp` the drop's other
treasuries as the claim's checks found them. It is `Claimed` with the lamports said of every case at
once: each of the drop's four treasuries that is not the buyer is paid its amount (the price split by
the shares the drop records: `restIn`, `cutIn`) by the buyer; a treasury that is the buyer is paid
nothing, and its amount is not in what the buyer pays (`paidAll`). Everything else is said once.

As in `Claimed`, `owner`, `len` and `data` now hold without the model
(`LeanDrop.VerifyNft.claim_leaves_the_nft`). -/
structure Minted (r : UInt64) (s s' : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop where
  /-- What the model's `createAsset` went through on. The asset's address had no data and was the
  System program's; and it held no lamports when Core was called, the claim having sent the buyer
  whatever was there (`LeanDrop.VerifyFrame.claim_sweeps_the_asset`). -/
  asset_was_new : s.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧
    IsSystem s (AccountView.ownerPtr c.asset)
  /-- The collection was Core's, and a collection. -/
  collection_was_cores : IsCore s (AccountView.ownerPtr c.collection) ∧
    s.mem (AccountView.dataPtr c.collection) = 5
  /-- Its update authority was the address of the account the claim was given as the drop's
  authority. -/
  authority : SameKey s (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1)
  /-- The asset is Core's. (Without the model too: `LeanDrop.VerifyNft.claim_leaves_the_nft`.) -/
  owner : IsCore s' (AccountView.ownerPtr c.asset)
  /-- Its data is 75 bytes and its name and its URI. (Without the model too:
  `LeanDrop.VerifyNft.claim_leaves_the_nft`.) -/
  len : (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat
    = 75 + (nftName s (AccountView.dataPtr c.drop)).length
      + (nftUri s (AccountView.dataPtr c.drop)).length
  /-- And it is an asset owned by the buyer, in the drop's collection, with that name and URI.
  (Without the model too: `LeanDrop.VerifyNft.claim_leaves_the_nft`.) -/
  data : s'.readBytes (AccountView.dataPtr c.asset)
      (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length)
    = assetV1 (s.readBytes (AccountView.keyPtr c.buyer) 32)
        (s.readBytes (AccountView.keyPtr c.collection) 32)
        (nftName s (AccountView.dataPtr c.drop)) (nftUri s (AccountView.dataPtr c.drop))
  /-- The asset holds its rent and Core's fee. -/
  asset_lamports : s'.readU64 (c.asset + ABI.accLamportsOffset)
    = CoreModel.rent r (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length).toUInt64 + CoreModel.assetFee
  /-- The buyer has what it had and what was at the asset's address, less what it paid the drop's
  treasuries that are not itself and less what the asset now holds: the NFT's cost. -/
  buyer_lamports : (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + paidAll s c sp (s.readU64 (AccountView.dataPtr c.drop + offPrice))
      + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
  /-- When the first treasury is not the buyer, it has its amount more. -/
  treasury_lamports : c.treasury ≠ c.buyer →
    (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
      + (restIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))).toNat
  /-- And each other that is not the buyer, its amount. -/
  others_lamports :
    (sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        + (cutIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))
            1).toNat) ∧
    (sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        + (cutIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))
            2).toNat) ∧
    (sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        + (cutIn s (AccountView.dataPtr c.drop) (s.readU64 (AccountView.dataPtr c.drop + offPrice))
            3).toNat)
  /-- The collection counts one more minted, -/
  minted : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + 1
  /-- and one more held. -/
  held : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + 1
  /-- Every other byte of the collection's entry is as it was: its address, its owner, its lamports,
  the length of its data, and its data but for those two counts. -/
  collection_rest : ∀ x : UInt64, c.collection.toNat ≤ x.toNat →
    x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x
  /-- And of all eight accounts, a claim changes only: the asset's owner, lamports, length and data;
  the lamports of the buyer and of the treasury (which, when the treasury is the buyer, are the same
  eight bytes); the collection's two counts; and the drop's `minted` and `collected`. (The other
  treasuries' entries come after the eight.) -/
  rest : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
    x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
    (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 88
      + (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length) ≤ x.toNat) →
    (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
    (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
    (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → s'.mem x = s.mem x

/-- When the buyer pays no one (each of the drop's treasuries is the buyer or is owed nothing), the
buyer has what it had and what was at the asset's address, less what the asset now holds, and less
nothing else. -/
theorem Minted.buyer_lamports_own {r : UInt64} {s s' : SvmState} {c : ClaimAccounts} {sp : Splits}
    (M : Minted r s s' c sp)
    (h0 : paidAll s c sp (s.readU64 (AccountView.dataPtr c.drop + offPrice)) = 0) :
    (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat := by
  have := M.buyer_lamports
  omega

/-- None of the treasuries being the buyer, on a drop whose split it can pay, the buyer pays the whole
price: the four amounts, which add up to it. -/
theorem paidAll_none {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (hsplit : DropSplit s (AccountView.dataPtr c.drop)) (hnone : NoneIsBuyer s c sp)
    (hsp : SplitChecked s c sp) (price : UInt64) :
    paidAll s c sp price = price.toNat := by
  obtain ⟨-, -, -, -, asum, u2, u3, u4⟩ := hsplit.amounts price
  obtain ⟨n1, n2, n3, n4⟩ := hnone
  obtain ⟨last, -, ⟨-, w2, w3, w4⟩⟩ := hsp.after
  have ge : ∀ k : Nat, k < 256 →
      (¬ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ k.toUInt64 ↔
        (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat < k) := by
    intro k hk
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have p : ∀ (A : AccountView) (a : UInt64), (A = c.buyer → a = 0) → (A ≠ c.buyer → True) →
      paidTo c A a = a.toNat := by
    intro A a h _
    unfold paidTo
    by_cases e : A = c.buyer
    · rw [if_pos e, h e]; rfl
    · rw [if_neg e]
  unfold paidAll
  rw [p c.treasury _ (fun e => absurd e n1) (fun _ => trivial)]
  have k2 : sp.t2 = c.buyer → cutIn s (AccountView.dataPtr c.drop) price 1 = 0 := fun e => by
    by_cases c2 : 2 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat
    · exact absurd e (n2 c2)
    · exact u2 (by omega)
  have k3 : sp.t3 = c.buyer → cutIn s (AccountView.dataPtr c.drop) price 2 = 0 := fun e => by
    by_cases c3 : 3 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat
    · exact absurd e (n3 c3)
    · exact u3 (by omega)
  have k4 : sp.t4 = c.buyer → cutIn s (AccountView.dataPtr c.drop) price 3 = 0 := fun e => by
    by_cases c4 : 4 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat
    · exact absurd e (n4 c4)
    · exact u4 (by omega)
  rw [p sp.t2 _ k2 (fun _ => trivial), p sp.t3 _ k3 (fun _ => trivial),
    p sp.t4 _ k4 (fun _ => trivial)]
  exact asum

/-- A claim none of whose treasuries is its buyer, on a drop whose split it can pay, left `Claimed`. -/
theorem Minted.claimed {r : UInt64} {s s' : SvmState} {c : ClaimAccounts} {sp : Splits}
    (M : Minted r s s' c sp) (hsplit : DropSplit s (AccountView.dataPtr c.drop))
    (hsp : SplitChecked s c sp) (hne : NoneIsBuyer s c sp) : Claimed r s s' c sp := by
  have hpaid := paidAll_none hsplit hne hsp (s.readU64 (AccountView.dataPtr c.drop + offPrice))
  have hb := M.buyer_lamports
  rw [hpaid] at hb
  obtain ⟨n1, n2, n3, n4⟩ := hne
  obtain ⟨o2, o3, o4⟩ := M.others_lamports
  exact ⟨M.asset_was_new, M.collection_was_cores, M.authority, M.owner, M.len, M.data,
    M.asset_lamports, hb, M.treasury_lamports n1, ⟨fun h => o2 (n2 h), fun h => o3 (n3 h),
      fun h => o4 (n4 h)⟩, M.minted, M.held, M.collection_rest, M.rest⟩

set_option maxHeartbeats 1000000 in
/-- `claim_mints`, taking of the input only the one case of `DistinctAccounts` its proof uses: that
the authority account's address is not the buyer's. The model, as Core does, finds the payer, who is
the buyer, among the accounts it was given by its address, and the authority's entry is given to it
before the buyer's: if it held the buyer's address the model would take the asset's rent from it.
`claim_mints` is this with that case had from the general assumption
(`LeanDrop.VerifyChecks.ClaimChecked.authority_is_not_the_buyer`). -/
theorem claim_mints_where_the_authority_is_not_the_buyer (r : UInt64) (a0 : AccountView)
    (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s →
        CoreModelled r s →
        ¬ SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) →
        CollectionFits s c.collection → Minted r s s' c sp) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hsys hcorem hdist hfits => ?_⟩
  obtain ⟨t, s3, number, hpm, hnum, Lt, hroom, hstack, hlt', wh, hup, -, hafter, hafterT, -, -⟩ :=
    hrun sp hsp hs hl
  have L := layout hc hsp hs
  obtain ⟨hbk, hk, ha, hP⟩ := L.payees
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the payments and the sweep
  obtain ⟨t0, hmint, hsp1, hsp2, hhas, ht1, ht2, ht3, ht4, hpaid, hz, hfr, hh0⟩ :=
    payAndMint_moves_to_mint hpm Lt (by omega) hstack
      (isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega)) (hsys.of_handler wh)
  obtain ⟨er, e1, e2, e3, ep⟩ := cuts_of_frame L hup (s.readU64 (AccountView.dataPtr c.drop + offPrice))
  rw [er] at ht1
  rw [e1] at ht2
  rw [e2] at ht3
  rw [e3] at ht4
  rw [ep] at hhas hpaid
  have hpre : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t0.mem x = s.mem x :=
    fun x hx g1 g2 g3 g4 g5 g6 => (hfr x (by omega) g1 g2 g3 g4 g5 g6).trans (hup x hx)
  -- the eight accounts: past them the other treasuries' entries begin
  have far : ∀ A ∈ [sp.t2, sp.t3, sp.t4], ∀ x : UInt64, x.toNat < c.coreProg.toNat + lenOf s c.coreProg
      + 10336 → (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) := by
    intro A hA x hx hxb
    by_cases e : A.toNat = c.buyer.toNat
    · rw [e]; exact hxb
    · have m2 := L.t2
      have m3 := L.t3
      have m4 := L.t4
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl <;> omega
  have hdrop : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      t0.mem x = s.mem x := fun x h1 h2 => hpre x (by omega) (by omega) (by omega)
        (far _ (by simp) x (by omega) (by omega)) (far _ (by simp) x (by omega) (by omega))
        (far _ (by simp) x (by omega) (by omega)) (by omega)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hdrop _ (by omega) (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  -- minting, up to the call
  obtain ⟨u, v, accs, data, dataLen, hcall, hchk, hspu, haccs, hupu, r0, r1, r2, r3, r4, r5, hbytes,
    hhu, hdatapos, hdl⟩ := mint_run hmint (hl.of_frame r9 r10) (by omega) (by omega)
  -- the check after the call writes only to the stack, below where the call's own stack ends
  obtain ⟨hspv, -⟩ := coreCreateSigned_took hcall (by omega)
  obtain ⟨hsps, -, hfrs⟩ := VerifyMinted.checkMinted_frame hchk (by omega)
  rw [r9, r10, hnum,
    VerifyNames.readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega),
    VerifyNames.readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offUri) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega)] at hbytes
  replace hbytes : u.readBytes data dataLen.toNat = createV1 (nftName s (AccountView.dataPtr c.drop))
      (nftUri s (AccountView.dataPtr c.drop)) := hbytes
  have hpu : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → u.mem x = s.mem x :=
    fun x hx g1 g2 g3 g4 g5 g6 => (hupu x (by omega)).trans (hpre x hx g1 g2 g3 g4 g5 g6)
  -- among the eight accounts, only the buyer's, the treasury's and the asset's lamports moved
  have hpu8 : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → u.mem x = s.mem x :=
    fun x hx hx' g1 g2 g6 => hpu x hx g1 g2 (far _ (by simp) x hx' g1) (far _ (by simp) x hx' g1)
      (far _ (by simp) x hx' g1) g6
  have hpui : ∀ (p : UInt64) (i : Nat), c.buyer.toNat ≤ p.toNat → p.toNat + i < 2 ^ 64 →
      p.toNat + i < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (p.toNat + i < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ p.toNat) →
      (p.toNat + i < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ p.toNat) →
      (p.toNat + i < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ p.toNat) →
      u.mem (p + UInt64.ofNat i) = s.mem (p + UInt64.ofNat i) := by
    intro p i h1 h2 h2' h3 h4 h5
    have e := VerifyNames.toNat_add_ofNat p i h2
    exact hpu8 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the collection, as the call finds it, is as the claim found it
  obtain ⟨hfitsU, hcntU⟩ := CollectionFits.of_frame (t := u) hfits (by omega)
    fun x h1 h2 _ => hpu8 x (by omega) (by omega) (by omega) (by omega) (by omega)
  have hLname : (nftName s (AccountView.dataPtr c.drop)).length
      + (nftUri s (AccountView.dataPtr c.drop)).length + 11 = dataLen.toNat := by
    have := congrArg List.length hbytes
    rw [VerifyNames.readBytes_length] at this
    simp only [createV1, List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
      at this
    omega
  -- the call to Core
  have AM := coreCreateSigned_made (r := r) hcall (hcorem.of_handler (hhu.trans (hh0.trans wh)))
    (by omega) (Layout.of_lamports L hpu) (by omega) r0 r1 r2 r3 r4 r5 hbytes hdl
    (isCore_of_bytes (p := c.coreProg + 8) (q := c.coreProg + 8)
      (fun i hi => hpui _ i (by aw) (by aw) (by aw) (by aw) (by aw) (by aw)) hc.core)
    (fun hk => hdist ((sameKey_congr (s := s) (t := u) (p := c.auth + 8) (q := c.buyer + 8)
      (by aw) (by aw)
      (fun x h1 h2 => hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw) (by revert h1 h2; aw))
      (fun x h1 h2 => hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw) (by revert h1 h2; aw))).mp hk))
    hfitsU
  obtain ⟨⟨-, wlen, wsys⟩, ⟨wcore, wkey⟩, wauth, wpaid, mowner, mlen, mdata, mlam, mbuyer, mminted,
    mheld, mframe⟩ := AM
  rw [hcntU] at mminted mheld mframe
  have hcntN : c.collection.toNat + 129 ≤ (collCounts s (AccountView.dataPtr c.collection)).toNat ∧
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8
        ≤ c.collection.toNat + 88 + lenOf s c.collection := by
    have hf : 49 + (s.readU32 (c.collection + 88 + 33)).toNat
        + (s.readU32 (c.collection + 88 + 37 + (s.readU32 (c.collection + 88 + 33)).toUInt64)).toNat
        ≤ lenOf s c.collection := hfits
    show c.collection.toNat + 129 ≤ (collCounts s (c.collection + 88)).toNat ∧
      (collCounts s (c.collection + 88)).toNat + 8 ≤ _
    unfold collCounts
    constructor <;> aw'
  obtain ⟨hcnt1, hcnt2⟩ := hcntN
  have hlen64 : (75 + (nftName s (AccountView.dataPtr c.drop)).length
      + (nftUri s (AccountView.dataPtr c.drop)).length).toUInt64.toNat
      = 75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length := by
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    omega
  -- from the call to the end of the claim, nothing of these changes: the check that follows the
  -- call writes to the stack, and the rest of the claim the drop's two counts and the receipt's
  have hend : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) → s'.mem x = v.mem x :=
    fun x h0 h1 h2 => (hafter x h1 (by omega)).trans (hfrs x (Or.inr (by omega)))
  have elamA : s'.readU64 (c.asset + ABI.accLamportsOffset)
      = v.readU64 (c.asset + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hend x (by omega) (by omega) (by omega)
  have elamB : s'.readU64 (c.buyer + ABI.accLamportsOffset)
      = v.readU64 (c.buyer + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hend x (by omega) (by omega) (by omega)
  have ulamB : u.readU64 (c.buyer + ABI.accLamportsOffset)
      = t0.readU64 (c.buyer + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hupu x (by omega)
  have tlamB : t.readU64 (c.buyer + ABI.accLamportsOffset)
      = s.readU64 (c.buyer + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hup x (by omega)
  have tlamA : t.readU64 (c.asset + ABI.accLamportsOffset)
      = s.readU64 (c.asset + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hup x (by omega)
  have hlamS : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  have hlamU : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      u.readU64 (A + ABI.accLamportsOffset) = t0.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hupu y (by omega)
  rw [ulamB] at mbuyer wpaid
  rw [tlamB, tlamA] at hpaid
  rw [tlamB] at hhas
  -- what the payments gave each treasury, put away from the arithmetic below
  have HT : ∀ _ : Unit,
      (c.treasury ≠ c.buyer → (t0.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + (restIn s (AccountView.dataPtr c.drop)
          (s.readU64 (AccountView.dataPtr c.drop + offPrice))).toNat) ∧
      (sp.t2 ≠ c.buyer → (t0.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + (cutIn s (AccountView.dataPtr c.drop)
          (s.readU64 (AccountView.dataPtr c.drop + offPrice)) 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (t0.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + (cutIn s (AccountView.dataPtr c.drop)
          (s.readU64 (AccountView.dataPtr c.drop + offPrice)) 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (t0.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + (cutIn s (AccountView.dataPtr c.drop)
          (s.readU64 (AccountView.dataPtr c.drop + offPrice)) 3).toNat) :=
    fun _ => ⟨ht1, ht2, ht3, ht4⟩
  clear ht1 ht2 ht3 ht4
  -- the other treasuries, which Core is not given: what the payments left them, to the end
  have hother : ∀ A ∈ [sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
      s'.readU64 (A + ABI.accLamportsOffset) = t0.readU64 (A + ABI.accLamportsOffset) := by
    intro A hA hne
    have hn : A.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    obtain ⟨g1, g2, -, g4⟩ := hP A (by simp at hA ⊢; rcases hA with h | h | h <;> simp [h])
    have hA' : c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ A.toNat := by
      have m2 := L.t2
      have m3 := L.t3
      have m4 := L.t4
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl <;> omega
    rw [hafterT A hA hn, ← hlamU A (by omega) g1]
    refine lamports_congr g1 fun x h1 h2 => ?_
    exact (hfrs x (Or.inr (by omega))).trans (mframe x (by omega) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← wlen]
    exact (readU64_congr (by aw) fun x h1 h2 =>
      hpu8 x (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw) (by revert h1 h2; aw)).symm
  · exact isSystem_congr (s := s) (t := u) (p := c.asset + 40) (by aw)
      (fun x h1 h2 => hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw) (by revert h1 h2; aw)) wsys
  · exact isCore_of_bytes (s := s) (t := u) (p := c.collection + 40) (q := c.collection + 40)
      (fun i hi => (hpui _ i (by aw) (by aw) (by aw) (by aw) (by aw) (by aw)).symm) wcore
  · show s.mem (c.collection + 88) = 5
    rw [← wkey]
    exact (hpu8 _ (by aw) (by aw) (by aw) (by aw) (by aw)).symm
  · exact (sameKey_congr (s := s) (t := u) (p := c.auth + 8) (q := c.collection + 88 + 1)
      (by aw) (by aw)
      (fun x h1 h2 => hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw) (by revert h1 h2; aw))
      (fun x h1 h2 => hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw) (by revert h1 h2; aw))).mp wauth
  · exact isCore_of_bytes (s := s') (t := v) (p := c.asset + 40) (q := c.asset + 40)
      (fun i hi => hend _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)) mowner
  · have e : s'.readU64 (c.asset + ABI.accDataLenOffset) = v.readU64 (c.asset + ABI.accDataLenOffset) :=
      readU64_congr (by aw) fun x h1 h2 => hend x (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
    rw [e, mlen, hlen64]
  · have kb : u.readBytes (AccountView.keyPtr c.buyer) 32 = s.readBytes (AccountView.keyPtr c.buyer) 32 :=
      VerifyNames.readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun x h1 h2 =>
        hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
          (by revert h1 h2; aw)
    have kc : u.readBytes (AccountView.keyPtr c.collection) 32
        = s.readBytes (AccountView.keyPtr c.collection) 32 :=
      VerifyNames.readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
        hpu8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
          (by revert h1 h2; aw)
    rw [kb, kc] at mdata
    rw [← mdata]
    exact VerifyNames.readBytes_eq_of_mem_eq (a := c.asset + 88) (by aw) fun x h1 h2 =>
      hend x (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
  · rw [elamA, mlam]
  · -- the buyer paid the treasuries that are not itself, and Core for the asset
    rw [elamA, elamB, mlam, mbuyer,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr wpaid)]
    omega
  · -- Core is not given the treasury, when it is an account of its own
    intro hne
    have hn : c.treasury.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    have g := hP c.treasury (by simp)
    have ht1 := (HT ()).1
    rw [hlamS c.treasury (by omega) (by omega)] at ht1
    have elamT : s'.readU64 (c.treasury + ABI.accLamportsOffset)
        = u.readU64 (c.treasury + ABI.accLamportsOffset) :=
      lamports_congr (by omega) fun x h1 h2 =>
        (hend x (by omega) (by omega) (by omega)).trans (mframe x (by omega) (by omega) (by omega) (by omega))
    rw [elamT, hlamU c.treasury (by omega) (by omega)]
    exact ht1 hne
  · intro hne
    have g := hP sp.t2 (by simp)
    have ht2 := (HT ()).2.1
    rw [hlamS sp.t2 (by omega) (by omega)] at ht2
    rw [hother sp.t2 (by simp) hne]
    exact ht2 hne
  · intro hne
    have g := hP sp.t3 (by simp)
    have ht3 := (HT ()).2.2.1
    rw [hlamS sp.t3 (by omega) (by omega)] at ht3
    rw [hother sp.t3 (by simp) hne]
    exact ht3 hne
  · intro hne
    have g := hP sp.t4 (by simp)
    have ht4 := (HT ()).2.2.2
    rw [hlamS sp.t4 (by omega) (by omega)] at ht4
    rw [hother sp.t4 (by simp) hne]
    exact ht4 hne
  · have e1 : s'.readU32 (collCounts s (AccountView.dataPtr c.collection))
        = v.readU32 (collCounts s (AccountView.dataPtr c.collection)) :=
      readU32_congr (by omega) fun x h1 h2 => hend x (by omega) (by omega) (by omega)
    have e2 : u.readU32 (collCounts s (AccountView.dataPtr c.collection))
        = s.readU32 (collCounts s (AccountView.dataPtr c.collection)) :=
      readU32_congr (by omega) fun x h1 h2 => hpu8 x (by omega) (by omega) (by omega) (by omega)
        (by omega)
    rw [e1, mminted, e2]
  · have e1 : s'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)
        = v.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4) :=
      readU32_congr (by aw) fun x h1 h2 => hend x (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
    have e2 : u.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)
        = s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4) :=
      readU32_congr (by aw) fun x h1 h2 =>
        hpu8 x (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
          (by revert h1 h2; aw) (by revert h1 h2; aw)
    rw [e1, mheld, e2]
  · intro x h1 h2 h3
    exact (hend x (by omega) (by omega) (by omega)).trans
      ((mframe x (by omega) (by omega) (by omega) h3).trans
        (hpu8 x (by omega) (by omega) (by omega) (by omega) (by omega)))
  · intro x h1 h2 h3 h4 h5 h6 h7
    have hsv : s3.stackSp.toNat + 4 ≤ x.toNat := by clear h3 h4 h5 h6 h7; omega
    have huv : u.stackSp.toNat ≤ x.toNat := by clear h3 h4 h5 h6 h7; omega
    have ha' : x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat := by
      clear h4 h5 h6 h7
      rcases h3 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact ((hafter x h2 h7).trans (hfrs x (Or.inr hsv))).trans
      ((mframe x huv h3 h4 h6).trans (hpu8 x h1 h2 h4 h5 ha'))

/-- **A claim, end to end, with Core as modelled, whichever accounts its treasuries are.** What
`claim_makes_the_nft` says of a claim none of whose treasuries is its buyer and
`LeanDrop.VerifyOwn.claim_makes_the_nft` of one whose buyer is each of them, as one theorem, and under
the same assumptions as either: `Minted`. The asset, the collection and what the model went through on
are the same in every case; the lamports are said of each treasury.

Of the input it assumes `DistinctAccounts`, of the claim's first eight accounts: that no two full
entries hold the same address, which is so of every input Solana gives a program and which lean-svm's
memory does not enforce (`LeanDrop.VerifyChecks.DistinctAccounts`). A claim with a receipt or more
treasuries has more accounts, and what is so of more is so of the first eight
(`DistinctAccounts.mono`). -/
theorem claim_mints (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 →
        CollectionFits s c.collection → Minted r s s' c sp) := by
  obtain ⟨c, hc, hmints⟩ :=
    claim_mints_where_the_authority_is_not_the_buyer r a0 n progId ixPtr ixLen s s' h
  exact ⟨c, hc, fun sp hsp hs hl hsys hcorem hdist hfits =>
    hmints sp hsp hs hl hsys hcorem (hc.authority_is_not_the_buyer hdist) hfits⟩

/-- **A claim, end to end, with Core as modelled.** On the machine a claim runs on (`Setting`), on a
drop whose lengths are a drop's (`Lengths`) and whose split is one it can pay (`DropSplit`), with the
System program as lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it
(`CoreModelled`), a claim that goes through passed its checks and, none of its treasuries being its
buyer (`NoneIsBuyer`), left (`Claimed`), in the state `s'` it ends in and against the state `s` it
began in:

* the new asset's account Core's, its data `[1] ++ the buyer's address ++ [2] ++ the collection's
  address ++ the name ++ the URI ++ [0]`, each of the two a 32-bit length and its bytes (`assetV1`):
  an asset owned by the buyer, in the drop's collection, named the drop's prefix and the NFT's number,
  with the drop's URI prefix, the number and `.json` as its URI; and its length the length of that;
* the asset holding its rent and Core's fee; the buyer what it had and what was at the asset's
  address, less the price and less what the asset holds, as numbers with no subtraction; each
  treasury the drop has its amount more, the amounts adding up to the price;
* the collection counting one more minted and one more held, and otherwise as it was.

It also says what the model went through on, which is so of every claim that goes through under it:
the asset's address had no data and was the System program's, the collection was Core's and a
collection, and its update authority was the address of the account given as the drop's authority.

Two things are assumed beside the machine and the models. `DistinctAccounts`, of the claim's first
eight accounts: that no two full entries of its input hold the same address. On Solana none do (the
runtime writes an account named twice in full once, and a claim's checks refuse the mark it leaves in
place of the second anywhere but in the treasuries' places); in lean-svm's machine two entries can,
and the model, as Core does, finds the payer among the accounts it was given by its address. What is
used of it is one case, that the buyer's address is not the authority's
(`LeanDrop.VerifyChecks.ClaimChecked.authority_is_not_the_buyer`): the authority's entry comes first,
so if it held the buyer's address the model would take the asset's rent from it. And
`CollectionFits`: that the collection's data has room for its counts where its name's and its URI's
lengths say they are, which the model does not look at.

That no treasury is the buyer is needed for the lamports and for nothing else: a buyer who is one of
the drop's treasuries pays itself nothing, so there the buyer is not the less for its own amount and
no account is the more for it. That case is `Minted`, of every claim (`claim_mints`), and
`claim_mints_and_pays_the_split`.

This is about Core *as modelled*, and about a claim that goes through: it says what such a claim
left, not that a claim goes through. The first of the three points above, but for the lamports, is no
longer the model's alone: that the asset's account is Core's, how long its data is and what its data is
(`Claimed.owner`, `.len`, `.data`) are proven of any program at Core's address by
`LeanDrop.VerifyNft.claim_leaves_the_nft`, with none of `CoreModelled`, `CollectionFits` or
`DistinctAccounts`. -/
theorem claim_makes_the_nft (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 →
        CollectionFits s c.collection → DropSplit s (AccountView.dataPtr c.drop) →
        NoneIsBuyer s c sp → Claimed r s s' c sp) := by
  obtain ⟨c, hc, hmints⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  exact ⟨c, hc, fun sp hsp hs hl hsys hcorem hdist hfits hsplit hne =>
    (hmints sp hsp hs hl hsys hcorem hdist hfits).claimed hsplit hsp hne⟩

/-- **A claim pays the split, end to end, with Core as modelled.** On the machine a claim runs on, on
a drop whose lengths are a drop's and whose split is one it can pay (`DropSplit`, which every drop
the program opened has), with the System program as lean-svm models it and Metaplex Core as
`LeanDrop.CoreModel` models it, of the drop's treasuries as the claim's checks found them
(`SplitChecked`): with `price` the price the drop records, in the state `s'` the claim ends in and
against the state `s` it began in,

* the second, third and fourth treasuries are owed their shares of the price rounded down, exactly
  (`Math.cut`), and the first what those leave (`Math.rest`, which is at least its own share rounded
  down: `Math.rest_bounds`); the four add up to the price; and a treasury the drop does not have is
  owed 0;
* each of the drop's treasuries that is not the buyer ends with exactly its amount more;
* the buyer ends with what it had and what was at the asset's address, less what it owed the
  treasuries that are not itself (`paidAll`: a treasury that is the buyer is paid nothing) and less
  the NFT's cost, which is what the asset now holds, its rent and Core's fee;
* and the drop's `collected` is more by the whole price.

It assumes what `claim_mints` assumes, and the split. -/
theorem claim_mints_and_pays_the_split (r : UInt64) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 → CollectionFits s c.collection →
        DropSplit s (AccountView.dataPtr c.drop) →
        let d := AccountView.dataPtr c.drop
        let price := s.readU64 (d + offPrice)
        let count := (s.readU8 (d + offTreasuries)).toNat
        (cutIn s d price 1).toNat = Math.cut price.toNat (shareIn s d 1).toNat ∧
        (cutIn s d price 2).toNat = Math.cut price.toNat (shareIn s d 2).toNat ∧
        (cutIn s d price 3).toNat = Math.cut price.toNat (shareIn s d 3).toNat ∧
        (restIn s d price).toNat
          = Math.rest price.toNat (shareIn s d 1).toNat (shareIn s d 2).toNat (shareIn s d 3).toNat ∧
        (restIn s d price).toNat + (cutIn s d price 1).toNat + (cutIn s d price 2).toNat
          + (cutIn s d price 3).toNat = price.toNat ∧
        (count < 2 → cutIn s d price 1 = 0) ∧ (count < 3 → cutIn s d price 2 = 0) ∧
        (count < 4 → cutIn s d price 3 = 0) ∧
        (c.treasury ≠ c.buyer → (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + (restIn s d price).toNat) ∧
        (2 ≤ count → sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + (cutIn s d price 1).toNat) ∧
        (3 ≤ count → sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + (cutIn s d price 2).toNat) ∧
        (4 ≤ count → sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + (cutIn s d price 3).toNat) ∧
        (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
            + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
          = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
            + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
        s'.readU64 (c.asset + ABI.accLamportsOffset)
          = CoreModel.rent r (75 + (nftName s d).length + (nftUri s d).length).toUInt64
            + CoreModel.assetFee ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + price.toNat) := by
  obtain ⟨c, hc, hmints⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hcounts⟩ := claim_is_the_model's a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hl hsys hcorem hdist hfits hsplit => ?_⟩
  have M := hmints sp hsp hs hl hsys hcorem hdist hfits
  obtain ⟨a1, a2, a3, a4, asum, u2, u3, u4⟩ := hsplit.amounts
    (s.readU64 (AccountView.dataPtr c.drop + offPrice))
  have L := layout hc hsp hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨-, -, -, hcol⟩ := hcounts (by omega)
  obtain ⟨o2, o3, o4⟩ := M.others_lamports
  exact ⟨a1, a2, a3, a4, asum, u2, u3, u4, M.treasury_lamports, fun _ => o2, fun _ => o3,
    fun _ => o4, M.buyer_lamports, M.asset_lamports, hcol⟩

/-! ## The drop's count and the collection's -/

/-- **A claim adds one to the drop's count and one to the collection's.** With Core as modelled, and
under what `claim_mints` assumes, whichever accounts the treasuries are: a claim that goes through
leaves the drop's `minted` one more (`LeanDrop.VerifyWrites.claim_is_the_model's`) and the
collection's count of the assets minted
into it one more, the collection still with room for its counts and keeping them where it did. So if
the two were equal when the claim began, they are equal when it ends.

That is one claim. It is not put together over a drop's life as the drop's own counts are
(`LeanDrop.VerifyHistory`): Core has other instructions than the three this program sends, and they
change a collection outside this program. The count of assets held goes down when an owner burns
their NFT; and once the collection is handed back its new update authority can mint into it.

Through `claim_is_the_model's` this uses the two lemmas about reading back an 8-byte write:
`LeanDrop.Bytes`'s, proved without `bv_decide`, and not lean-svm's. -/
theorem claim_counts_with_the_collection (r : UInt64) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 →
        CollectionFits s c.collection →
        CollectionFits s' c.collection ∧
        collCounts s' (AccountView.dataPtr c.collection)
          = collCounts s (AccountView.dataPtr c.collection) ∧
        (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
          = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
        (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
          = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + 1 ∧
        ((s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
            = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat →
          (s'.readU32 (collCounts s' (AccountView.dataPtr c.collection))).toNat
            = (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat)) := by
  obtain ⟨c, hc, hmade⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hcounts⟩ := claim_is_the_model's a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hl hsys hcm hdist hfits => ?_⟩
  have M := hmade sp hsp hs hl hsys hcm hdist hfits
  have L := layout hc hsp hs
  have l2 := L.auth
  have l5 := L.asset
  have hlt := c.auth.toNat_lt
  have hlt' := c.asset.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨-, hmint, -, -⟩ := hcounts (by omega)
  obtain ⟨hfits', hcnt'⟩ := CollectionFits.of_frame (t := s') hfits (by omega)
    fun x h1 h2 h3 => M.collection_rest x (by omega) h2 h3
  refine ⟨hfits', hcnt', hmint, M.minted, fun heq => ?_⟩
  rw [hcnt', M.minted, hmint, heq]

/-! ## A handing back -/

/-- The conditions the model's `updateCollection` goes through under. -/
def updateOk (mem : UInt64 → UInt8) (inv : CpiInvocation) (coll payer : CpiAccountInfo) : Bool :=
  mem (inv.dataPtr + 1) == 0 && mem (inv.dataPtr + 2) == 0 &&
    coll.isWritable && CoreModel.metaWritable mem inv 0 && CoreModel.isCollection mem inv coll &&
    payer.isWritable && CoreModel.metaWritable mem inv 1 && CoreModel.metaSigner mem inv 1 &&
    (CoreModel.isCore mem (CoreModel.metaKey mem inv 2) || CoreModel.metaSigner mem inv 2) &&
    CoreModel.keyEq mem
      (if CoreModel.isCore mem (CoreModel.metaKey mem inv 2) then payer.keyPtr
        else CoreModel.metaKey mem inv 2) (coll.dataPtr + 1)

theorem updateCollection_eq (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (coll payer : CpiAccountInfo)
    (h0 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some coll)
    (h1 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 1) = some payer) :
    CoreModel.updateCollection mem inv =
      if updateOk mem inv coll payer = true then
        (if CoreModel.isCore mem (CoreModel.metaKey mem inv 3) = true then (0, [])
          else (0, [(coll.dataPtr + 1, CoreModel.bytes mem (CoreModel.metaKey mem inv 3) 32)]))
      else (1, []) := by
  unfold CoreModel.updateCollection
  simp only [h0, h1]
  rfl

/-- **The model's `updateCollection`, when it answers 0**: it found the collection and the payer
among the accounts it was given, its conditions held of them (`updateOk`), and it writes nothing, or
the new update authority's address where the collection keeps its update authority. -/
theorem updateCollection_zero {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hrc : (CoreModel.updateCollection mem inv).1 = 0) :
    ∃ coll payer : CpiAccountInfo,
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some coll ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 1) = some payer ∧
      updateOk mem inv coll payer = true ∧
      ((CoreModel.updateCollection mem inv).2 = [] ∨
        (CoreModel.updateCollection mem inv).2 =
          [(coll.dataPtr + 1, CoreModel.bytes mem (CoreModel.metaKey mem inv 3) 32)]) := by
  have hfound : ∃ coll payer : CpiAccountInfo,
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some coll ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 1) = some payer := by
    unfold CoreModel.updateCollection at hrc
    dsimp only at hrc
    split at hrc
    · next a b h0 h1 => exact ⟨a, b, h0, h1⟩
    · exact absurd hrc (by decide)
  obtain ⟨coll, payer, h0, h1⟩ := hfound
  rw [updateCollection_eq mem inv coll payer h0 h1] at hrc ⊢
  by_cases hok : updateOk mem inv coll payer = true
  · rw [ite_eq_left hok]
    refine ⟨coll, payer, h0, h1, hok, ?_⟩
    by_cases hnone : CoreModel.isCore mem (CoreModel.metaKey mem inv 3) = true
    · rw [ite_eq_left hnone]
      exact Or.inl rfl
    · rw [ite_eq_right hnone]
      exact Or.inr rfl
  · rw [ite_eq_right hok] at hrc
    exact absurd hrc (by decide)

/-- A call whose data begins with a 16 is, to the model, an `UpdateCollectionV1`. -/
theorem core_updateCollection {r : UInt64} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hl : inv.dataLen ≠ 0) (h0 : mem inv.dataPtr = 16) :
    CoreModel.core r mem inv = CoreModel.updateCollection mem inv := by
  unfold CoreModel.core
  rw [ite_eq_right (by simpa using hl), h0]
  rfl

/-- What `coreUpdateCollectionSigned` has done in `t`, where it makes its call: taken the 496 bytes
of stack at `buf` and written only there. What it wrote is a call to the program whose account is
`b.coreProg`, with three bytes of data of which the first is 16; the first three of the accounts the
instruction names; and, first of the accounts it passes, the collection, as its entry in the
instruction's input has it in `s`. -/
structure UpdateCall (s t : SvmState) (buf : UInt64) (b : HandBackAccounts) : Prop where
  took : buf.toNat + 496 = s.stackSp.toNat
  handler : t.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 496 ≤ x.toNat) → t.mem x = s.mem x
  prog : t.readU64 buf = b.coreProg + 8
  metas : t.readU64 (buf + 8) = buf + 40
  data : t.readU64 (buf + 24) = buf + 416
  dataLen : t.readU64 (buf + 32) = 3
  d0 : t.mem (buf + 416) = 16
  m0 : MetaAt t (buf + 40) (buf.toNat + 40) b.collection 1 0
  m1 : MetaAt t (buf + 40 + 16) (buf.toNat + 56) b.creator 1 1
  m2 : MetaAt t (buf + 40 + 32) (buf.toNat + 72) b.auth 0 1
  i0 : InfoFull t (buf + 136) (buf.toNat + 136) b.collection
    (s.readU64 (b.collection + ABI.accDataLenOffset)) (s.mem (b.collection + ABI.accIsWritableOffset))

/-- `coreUpdateCollectionSigned`, up to its call, which answered 0. Nothing is assumed of the program
called. The collection's entry is above the stack. -/
theorem coreUpdateCollectionSigned_call {b : HandBackAccounts} {accs dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreUpdateCollectionSigned accs dropKey bump s = .ok () s')
    (hsp : 496 ≤ s.stackSp.toNat)
    (habove : s.stackSp.toNat ≤ b.collection.toNat ∧ b.collection.toNat + 88 ≤ 2 ^ 64)
    (r0 : s.readU64 (accs + 0) = b.coreProg) (r1 : s.readU64 (accs + 8) = b.collection)
    (r2 : s.readU64 (accs + 16) = b.creator) (r3 : s.readU64 (accs + 24) = b.auth)
    (r4 : s.readU64 (accs + 32) = b.sysProg) :
    ∃ (t : SvmState) (buf : UInt64), UpdateCall s t buf b ∧
      sysInvokeSignedC buf (buf + 136) 5 (buf + 424 + 56) 1 t = .ok 0 s' := by
  unfold coreUpdateCollectionSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨creator, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  rw [r0, r1, r2, r3, r4] at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 496) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 496 ≤ 2 ^ 64 := by omega
  -- the three bytes of data
  obtain ⟨_, d1, wd0, h⟩ := bind_ok h
  obtain ⟨_, d2, wd1, h⟩ := bind_ok h
  obtain ⟨_, d3, wd2, h⟩ := bind_ok h
  have D0 : Touch s1 d1 (buf.toNat + 416) (buf.toNat + 424) := storeU8_touch wd0 (by aw) (by aw)
  have D1 : Touch d1 d2 (buf.toNat + 417) (buf.toNat + 424) := storeU8_touch wd1 (by aw) (by aw)
  have D2 : Touch d2 d3 (buf.toNat + 417) (buf.toNat + 424) := storeU8_touch wd2 (by aw) (by aw)
  have hd0 : d3.mem (buf + 416) = 16 := by
    rw [D2.frame _ (by aw), D1.frame _ (by aw), VerifyNames.storeU8_ok wd0, UInt64.add_zero,
      VerifyNames.mem_writeU8, ite_eq_left rfl]
  have D : Touch s1 d3 (buf.toNat + 416) (buf.toNat + 424) :=
    (D0.trans (D1.mono (by omega) (by omega))).trans (D2.mono (by omega) (by omega))
  clear wd0 wd1 wd2 D0 D1 D2
  -- the six account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨Y0, M0⟩ := writeMeta_run m1 (n := buf.toNat + 40) (by aw) (by omega)
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨Y1, M1⟩ := writeMeta_run m2 (n := buf.toNat + 56) (by aw) (by omega)
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨Y2, M2⟩ := writeMeta_run m3 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  have Y3 : Touch t3 t4 (buf.toNat + 88) (buf.toNat + 136) :=
    writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) (by omega)
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  have Y4 : Touch t4 t5 (buf.toNat + 88) (buf.toNat + 136) :=
    writeMeta_touch m5 (n := buf.toNat + 104) (by aw) (by omega) (by omega) (by omega)
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  have Y5 : Touch t5 t6 (buf.toNat + 88) (buf.toNat + 136) :=
    writeMeta_touch m6 (n := buf.toNat + 120) (by aw) (by omega) (by omega) (by omega)
  clear m1 m2 m3 m4 m5 m6
  have YT2 : Touch t3 t6 (buf.toNat + 88) (buf.toNat + 136) := (Y3.trans Y4).trans Y5
  have YT1 : Touch t2 t6 (buf.toNat + 72) (buf.toNat + 136) :=
    (Y2.mono (by omega) (by omega)).trans (YT2.mono (by omega) (by omega))
  have YT0 : Touch t1 t6 (buf.toNat + 56) (buf.toNat + 136) :=
    (Y1.mono (by omega) (by omega)).trans (YT1.mono (by omega) (by omega))
  have M : Touch d3 t6 (buf.toNat + 40) (buf.toNat + 136) :=
    (Y0.mono (by omega) (by omega)).trans (YT0.mono (by omega) (by omega))
  clear Y0 Y1 Y2 Y3 Y4 Y5
  -- the five account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_full i0 (n := buf.toNat + 136) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, -⟩ := writeAccountInfo_run i1 (n := buf.toNat + 192) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, -⟩ := writeAccountInfo_run i2 (n := buf.toNat + 248) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, -⟩ := writeAccountInfo_run i3 (n := buf.toNat + 304) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, -⟩ := writeAccountInfo_run i4 (n := buf.toNat + 360) (by aw) (by omega)
  clear i0 i1 i2 i3 i4
  -- the collection's is of its entry as it was in `s`, which is above the stack
  have R0 : Touch s1 t6 buf.toNat (buf.toNat + 496) :=
    (D.mono (by omega) (by omega)).trans (M.mono (by omega) (by omega))
  have a1 : t6.readU64 (b.collection + ABI.accDataLenOffset)
      = s.readU64 (b.collection + ABI.accDataLenOffset) :=
    (R0.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _)
  have a2 : t6.mem (b.collection + ABI.accIsWritableOffset)
      = s.mem (b.collection + ABI.accIsWritableOffset) :=
    (R0.frame _ (by aw)).trans (by rw [hmem])
  rw [a1, a2] at I0
  clear a1 a2
  have XT0 : Touch u1 u5 (buf.toNat + 192) (buf.toNat + 416) :=
    (((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))).trans (X4.mono (by omega) (by omega))
  have XA : Touch t6 u5 (buf.toNat + 136) (buf.toNat + 416) :=
    (X0.mono (by omega) (by omega)).trans (XT0.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, rk, rm, rd, rl⟩ := writeInstruction_full wi (n := buf.toNat) rfl (by omega)
  clear wi
  -- the signer seeds
  obtain ⟨_, v2, w1, h⟩ := bind_ok h
  obtain ⟨_, v3, w2, h⟩ := bind_ok h
  obtain ⟨_, v4, w3, h⟩ := bind_ok h
  obtain ⟨_, v5, w4, h⟩ := bind_ok h
  obtain ⟨_, v6, w5, h⟩ := bind_ok h
  obtain ⟨_, v7, w6, h⟩ := bind_ok h
  obtain ⟨_, v8, w7, h⟩ := bind_ok h
  obtain ⟨_, v9, w8, h⟩ := bind_ok h
  obtain ⟨_, v10, w9, h⟩ := bind_ok h
  obtain ⟨_, v11, w10, h⟩ := bind_ok h
  have XS : Touch v1 v11 (buf.toNat + 424) (buf.toNat + 496) :=
    (((((((((storeU32_touch w1 (by aw) (by aw) hB3).trans
      (storeU8_touch w2 (by aw) (by aw))).trans
      (storeU64_touch w3 (by aw) (by aw) hB3)).trans
      (storeU64_touch w4 (by aw) (by aw) hB3)).trans
      (storeU64_touch w5 (by aw) (by aw) hB3)).trans
      (storeU64_touch w6 (by aw) (by aw) hB3)).trans
      (storeU64_touch w7 (by aw) (by aw) hB3)).trans
      (storeU64_touch w8 (by aw) (by aw) hB3)).trans
      (storeU64_touch w9 (by aw) (by aw) hB3)).trans
      (storeU64_touch w10 (by aw) (by aw) hB3)
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have R : Touch s1 v11 buf.toNat (buf.toNat + 496) :=
    ((R0.trans (XA.mono (by omega) (by omega))).trans (XI.mono (by omega) (by omega))).trans
      (XS.mono (by omega) (by omega))
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  refine ⟨v11, buf, ⟨hb, R.handler.trans hh1, fun x hx => (R.frame x hx).trans (by rw [hmem]),
    (XS.readU64 (by omega) (by omega)).trans rk, (XS.readU64 (by aw) (by aw)).trans rm,
    (XS.readU64 (by aw) (by aw)).trans rd, (XS.readU64 (by aw) (by aw)).trans rl,
    ?_, ?_, ?_, ?_, ?_⟩, hinv⟩
  · rw [XS.frame _ (by aw), XI.frame _ (by aw), XA.frame _ (by aw), M.frame _ (by aw)]
    exact hd0
  · exact (((M0.push YT0 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M1.push YT1 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M2.push YT2 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact ((I0.push XT0 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)

open LeanDrop.VerifyHandBack in
/-- The layout of a handing back's accounts is the same in a state that differs only below them. -/
theorem HandBackLayout.of_frame {s t : SvmState} {b : HandBackAccounts} (L : HandBackLayout s b)
    (hfr : ∀ x : UInt64, b.creator.toNat ≤ x.toNat → t.mem x = s.mem x) : HandBackLayout t b := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := L
  have hlen : ∀ A : UInt64, b.creator.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A h1 h2
    exact readU64_congr (by aw) fun y hy1 _ => hfr y (by revert hy1; aw)
  have e1 := hlen b.creator (by omega) (by omega)
  have e3 := hlen b.auth (by omega) (by omega)
  have e4 := hlen b.collection (by omega) (by omega)
  have e5 := hlen b.sysProg (by omega) (by omega)
  have e6 := hlen b.coreProg (by omega) (by omega)
  exact ⟨by rw [e1]; exact l1, l2, by rw [e3]; exact l3, by rw [e4]; exact l4, by rw [e5]; exact l5,
    by rw [e6]; exact l6⟩

open LeanDrop.VerifyHandBack in
/-- **The call to Core in a handing back, with Core as modelled.** `coreUpdateCollectionSigned` goes
through from `u` to `s'`, on a machine where Core is as modelled; the five accounts at `accs` are a
handing back's, laid out as its are, above the stack; and the program called is Core. Then the
collection was Core's and a collection; its update authority was the address of the account given as
the drop's authority, or, if that account's address is Core's own (which the model reads as no
authority given, the payer being it), the creator's; and the call changed no byte above the stack but
the 32 where the collection keeps its update authority. -/
theorem coreUpdateCollectionSigned_made {b : HandBackAccounts} {accs dropKey : UInt64} {bump : UInt8}
    {r : UInt64} {u s' : SvmState}
    (h : coreUpdateCollectionSigned accs dropKey bump u = .ok () s')
    (hmodel : CoreModelled r u) (hsp : 496 ≤ u.stackSp.toNat) (L : HandBackLayout u b)
    (hstack : u.stackSp.toNat ≤ b.creator.toNat)
    (r0 : u.readU64 (accs + 0) = b.coreProg) (r1 : u.readU64 (accs + 8) = b.collection)
    (r2 : u.readU64 (accs + 16) = b.creator) (r3 : u.readU64 (accs + 24) = b.auth)
    (r4 : u.readU64 (accs + 32) = b.sysProg)
    (hcore : IsCore u (AccountView.keyPtr b.coreProg)) :
    (IsCore u (AccountView.ownerPtr b.collection) ∧ u.mem (AccountView.dataPtr b.collection) = 5) ∧
    (¬ IsCore u (AccountView.keyPtr b.auth) →
      SameKey u (AccountView.keyPtr b.auth) (AccountView.dataPtr b.collection + 1)) ∧
    (IsCore u (AccountView.keyPtr b.auth) →
      SameKey u (AccountView.keyPtr b.creator) (AccountView.dataPtr b.collection + 1)) ∧
    (∀ x : UInt64, u.stackSp.toNat ≤ x.toNat →
      (x.toNat < b.collection.toNat + 89 ∨ b.collection.toNat + 121 ≤ x.toNat) →
      s'.mem x = u.mem x) := by
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.collection
  have l4 := L.sysProg
  have l5 := L.coreProg
  have l6 := L.top
  obtain ⟨t, buf, C, hinv⟩ := coreUpdateCollectionSigned_call h hsp ⟨by omega, by omega⟩ r0 r1 r2 r3 r4
  have hb := C.took
  have hfr : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat → t.mem x = u.mem x :=
    fun x hx => C.frame x (by omega)
  have hfri : ∀ (p : UInt64) (i : Nat), u.stackSp.toNat ≤ p.toNat → p.toNat + i < 2 ^ 64 →
      t.mem (p + UInt64.ofNat i) = u.mem (p + UInt64.ofNat i) :=
    fun p i h1 h2 => hfr _ (by rw [VerifyNames.toNat_add_ofNat _ _ h2]; omega)
  have hsk : ∀ p q : UInt64, u.stackSp.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      u.stackSp.toNat ≤ q.toNat → q.toNat + 32 ≤ 2 ^ 64 → (SameKey t p q ↔ SameKey u p q) :=
    fun p q h1 h2 h3 h4 => sameKey_congr h2 h4 (fun x g _ => hfr x (by omega))
      (fun x g _ => hfr x (by omega))
  -- what the call is given
  obtain ⟨inv, hinvdef⟩ : ∃ inv, inv = decodeCpiInvocation t.mem buf (buf + 136) 5 (buf + 424 + 56) 1 :=
    ⟨_, rfl⟩
  have hpk : inv.progKeyPtr = b.coreProg + 8 := by rw [hinvdef]; exact C.prog
  have hmp : inv.metasPtr = buf + 40 := by rw [hinvdef]; exact C.metas
  have hdp : inv.dataPtr = buf + 416 := by rw [hinvdef]; exact C.data
  have hdlq : inv.dataLen = 3 := by rw [hinvdef]; exact C.dataLen
  obtain ⟨LC, hLC⟩ : ∃ LC, LC = u.readU64 (b.collection + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wC, hwCdef⟩ : ∃ w, w = u.mem (b.collection + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  have I0 := C.i0
  rw [← hLC, ← hwCdef] at I0
  have hinfos0 : inv.infos = VerifyFrame.infoOf t.mem (buf + 136)
      :: decodeCpiInfos t.mem (buf + 136 + 56) 4 := by
    rw [hinvdef]
    rfl
  rw [I0.acct] at hinfos0
  obtain ⟨sg0, rest, hinfos⟩ : ∃ (sg0 : Bool) (rest : List CpiAccountInfo),
      inv.infos = acct (buf + 136) b.collection LC sg0 wC :: rest := ⟨_, _, hinfos0⟩
  clear hinfos0
  -- the program called is Core, and Core is as modelled
  have hcoreT : IsCore t (b.coreProg + 8) :=
    isCore_of_bytes (fun i hi => hfri _ i (by aw) (by aw)) hcore
  have hcoreKey : CoreModel.isCore t.mem inv.progKeyPtr = true := by
    rw [hpk]
    exact (isCore_iff t _).mpr hcoreT
  obtain ⟨hrc, hmem⟩ := sysInvoke_commit hinv
  rw [← hinvdef] at hrc hmem
  have hh : t.cpiHandler t.mem inv = ((CoreModel.core r t.mem inv).1,
      CoreModel.apply (CoreModel.core r t.mem inv).2 t.mem) := by
    rw [C.handler]
    exact hmodel _ _ hcoreKey
  rw [hh] at hrc hmem
  dsimp only at hrc hmem
  have hd0 : t.mem inv.dataPtr = 16 := by rw [hdp]; exact C.d0
  have hdl0 : inv.dataLen ≠ 0 := by rw [hdlq]; decide
  rw [core_updateCollection hdl0 hd0] at hrc hmem
  obtain ⟨ic, ip, h0, h1, hok, hpatch⟩ := updateCollection_zero hrc
  have hk0 : CoreModel.metaKey t.mem inv 0 = b.collection + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    have e : buf + 40 + 16 * 0 = buf + 40 := UInt64.add_zero _
    rw [e]
    exact C.m0.key
  have hk1 : CoreModel.metaKey t.mem inv 1 = b.creator + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m1.key
  have hk2 : CoreModel.metaKey t.mem inv 2 = b.auth + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m2.key
  -- the collection is the first account given; the payer's address is the creator's
  rw [hk0, hinfos, info?_acct_head] at h0
  injection h0 with h0
  subst h0
  have hpayer : CoreModel.keyEq t.mem ip.keyPtr (b.creator + 8) = true := by
    rw [hk1] at h1
    unfold CoreModel.info? at h1
    have g := List.find?_some h1
    exact g
  -- the model's conditions
  unfold updateOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, c5⟩, -⟩, -⟩, -⟩, -⟩, c10⟩ := hok
  rw [hk2] at c10
  unfold CoreModel.isCollection at c5
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c5
  obtain ⟨⟨eown, -⟩, e5⟩ := c5
  have hauthT : IsCore t (b.auth + 8) ↔ IsCore u (b.auth + 8) :=
    ⟨fun g => isCore_of_bytes (fun i hi => (hfri _ i (by aw) (by aw)).symm) g,
      fun g => isCore_of_bytes (fun i hi => hfri _ i (by aw) (by aw)) g⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hpk] at eown
    have g := (hsk (b.collection + 40) (b.coreProg + 8) (by aw) (by aw) (by aw) (by aw)).mp
      ((keyEq_iff t _ _).mp eown)
    obtain ⟨a0, a1, a2, a3⟩ := g
    obtain ⟨b0, b1, b2, b3⟩ := hcore
    rw [← UInt64.add_zero (b.collection + 40), ← UInt64.add_zero (b.coreProg + 8)] at a0
    exact ⟨a0.trans b0, a1.trans b1, a2.trans b2, a3.trans b3⟩
  · show u.mem (b.collection + 88) = 5
    rw [← e5]
    exact (hfr _ (by aw)).symm
  · intro hn
    have hno : CoreModel.isCore t.mem (b.auth + 8) = false :=
      Bool.eq_false_iff.mpr fun g => hn (hauthT.mp ((isCore_iff t _).mp g))
    rw [hno] at c10
    exact (hsk (b.auth + 8) (b.collection + 88 + 1) (by aw) (by aw) (by aw) (by aw)).mp
      ((keyEq_iff t _ _).mp c10)
  · intro hy
    have hyes : CoreModel.isCore t.mem (b.auth + 8) = true := (isCore_iff t _).mpr (hauthT.mpr hy)
    rw [hyes] at c10
    obtain ⟨p0, p1, p2, p3⟩ := (keyEq_iff t _ _).mp hpayer
    obtain ⟨q0, q1, q2, q3⟩ := (keyEq_iff t _ _).mp c10
    exact (hsk (b.creator + 8) (b.collection + 88 + 1) (by aw) (by aw) (by aw) (by aw)).mp
      ⟨p0.symm.trans q0, p1.symm.trans q1, p2.symm.trans q2, p3.symm.trans q3⟩
  · intro x hx hout
    have hpm : CoreModel.apply (CoreModel.updateCollection t.mem inv).2 t.mem x = t.mem x := by
      rcases hpatch with hp | hp
      · rw [hp]
        rfl
      · rw [hp]
        exact apply_outside _ _ _ ⟨Outside.intro (b := b.collection.toNat + 89)
          (by show (b.collection + 88 + 1).toNat = _; aw) (bytes_length _ _ _) (by omega) hout,
          trivial⟩
    rw [hmem x, hpm]
    exact (ite_self _).trans (hfr x hx)

open LeanDrop.VerifyHandBack in
/-- **A handing back, with Core as modelled, changes only the collection's update authority.** On
the machine a handing back runs on (`HandBackSetting`), with Metaplex Core as `LeanDrop.CoreModel`
models it (`CoreModelled`), a handing back that goes through passed its checks and:

* found the collection Core's, and a collection;
* found its update authority to be the address of the account it was given as the drop's authority.
  That is what the model goes through on, with one case beside it: an account whose own address is
  Core's, which the model, as Core does, reads as no authority given, the payer being it. A handing
  back does not look at the authority account's address; the model goes through for such an account
  only if the collection's update authority was already the creator's address. (On Solana the
  runtime refuses that call before Core runs: the program marks the account as signing, and can sign
  only for the drop's authority. lean-svm does not model that, and nor does the model of Core. Nor is
  there such an account to give on Solana: Core's own account is another of the six, and no two full
  entries of an input hold one address. With that assumed, `DistinctAccounts`, there is the first
  case and no other: `handBack_takes_the_collection_from_its_authority`);
* left, where the collection keeps its update authority, the creator account's address
  (`LeanDrop.VerifyHandBack.handBack_ok`, which needs no model);
* and changed nothing else: every byte from the stack pointer up, which is all six accounts, is as
  it was but those 32. So the rest of the collection's data, its length, its owner and its lamports
  are as they were, and no account's lamports changed.

This is about Core *as modelled*, and about a handing back that goes through. -/
theorem handBack_changes_only_the_authority (r : UInt64) (a0 : AccountView) (progId : Ptr)
    (s s' : SvmState) (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b → CoreModelled r s →
        (IsCore s (AccountView.ownerPtr b.collection) ∧
          s.mem (AccountView.dataPtr b.collection) = 5) ∧
        (¬ IsCore s (AccountView.keyPtr b.auth) →
          SameKey s (AccountView.keyPtr b.auth) (AccountView.dataPtr b.collection + 1)) ∧
        (IsCore s (AccountView.keyPtr b.auth) →
          SameKey s (AccountView.keyPtr b.creator) (AccountView.dataPtr b.collection + 1)) ∧
        s'.readBytes (AccountView.dataPtr b.collection + 1) 32
          = s.readBytes (AccountView.keyPtr b.creator) 32 ∧
        (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
          (x.toNat < (AccountView.dataPtr b.collection).toNat + 1 ∨
            (AccountView.dataPtr b.collection).toNat + 33 ≤ x.toNat) → s'.mem x = s.mem x)) := by
  obtain ⟨b, s1, t0, accs, hc, hrule, hcall, hsame, -, hkey⟩ := handBack_run a0 progId s s' h
  refine ⟨b, hc, fun hs hcm => ?_⟩
  have L := handBack_layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.collection
  have l4 := L.sysProg
  have l5 := L.coreProg
  have l6 := L.top
  have hroom := hs.room
  have hstack := hs.stack
  obtain ⟨hh, hsp80, hacc, hup, r0, r1, r2, r3, r4⟩ := hkey hroom
  have hupi : ∀ (p : UInt64) (i : Nat), s.stackSp.toNat ≤ p.toNat → p.toNat + i < 2 ^ 64 →
      t0.mem (p + UInt64.ofNat i) = s.mem (p + UInt64.ofNat i) :=
    fun p i h1 h2 => hup _ (by rw [VerifyNames.toNat_add_ofNat _ _ h2]; omega)
  have hsk : ∀ p q : UInt64, s.stackSp.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      s.stackSp.toNat ≤ q.toNat → q.toNat + 32 ≤ 2 ^ 64 → (SameKey t0 p q ↔ SameKey s p q) :=
    fun p q h1 h2 h3 h4 => sameKey_congr h2 h4 (fun x g _ => hup x (by omega))
      (fun x g _ => hup x (by omega))
  have hauth : IsCore t0 (b.auth + 8) ↔ IsCore s (b.auth + 8) :=
    ⟨fun g => isCore_of_bytes (fun i hi => (hupi _ i (by aw) (by aw)).symm) g,
      fun g => isCore_of_bytes (fun i hi => hupi _ i (by aw) (by aw)) g⟩
  obtain ⟨⟨wcore, wkey⟩, wauth1, wauth2, wframe⟩ := coreUpdateCollectionSigned_made (r := r) hcall
    (hcm.of_handler hh) (by omega) (HandBackLayout.of_frame L fun x hx => hup x (by omega))
    (by omega) r0 r1 r2 r3 r4
    (isCore_of_bytes (p := b.coreProg + 8) (q := b.coreProg + 8)
      (fun i hi => hupi _ i (by aw) (by aw)) hc.core)
  have hdc := dataPtr_toNat (A := b.collection) (by omega)
  have hfin : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      (x.toNat < b.collection.toNat + 89 ∨ b.collection.toNat + 121 ≤ x.toNat) →
      s'.mem x = s.mem x :=
    fun x hx hout => (wframe x (by omega) hout).trans (hup x hx)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact isCore_of_bytes (s := s) (t := t0) (p := b.collection + 40) (q := b.collection + 40)
      (fun i hi => (hupi _ i (by aw) (by aw)).symm) wcore
  · show s.mem (b.collection + 88) = 5
    rw [← wkey]
    exact (hup _ (by aw)).symm
  · intro hn
    exact (hsk (b.auth + 8) (b.collection + 88 + 1) (by aw) (by aw) (by aw) (by aw)).mp
      (wauth1 fun g => hn (hauth.mp g))
  · intro hy
    exact (hsk (b.creator + 8) (b.collection + 88 + 1) (by aw) (by aw) (by aw) (by aw)).mp
      (wauth2 (hauth.mpr hy))
  · rw [sameKey_bytes hsame]
    exact VerifyNames.readBytes_eq_of_mem_eq (a := b.creator + 8) (by aw) fun x h1 h2 =>
      hfin x (by revert h1; aw) (by left; revert h2; aw)
  · intro x hx hout
    exact hfin x hx (by omega)

open LeanDrop.VerifyHandBack in
/-- **A handing back, with Core as modelled, takes the collection from the authority it was given and
gives it to the creator, who did not have it.** This is `handBack_changes_only_the_authority` with
one case where that has two. Under what it assumes and `DistinctAccounts` of the handing back's six
accounts (no two full entries of its input hold the same address, which is so of every input Solana
gives a program and which lean-svm's memory does not enforce:
`LeanDrop.VerifyChecks.DistinctAccounts`), a handing back that goes through passed its checks and:

* found the collection Core's, and a collection;
* found its update authority to be the address of the account it was given as the drop's authority.
  There is no other way through: the authority account's address is not Core's own, Core's own entry
  being another full entry of the input (`HandBackChecked.authority_is_not_core`), so the model reads
  an authority as given, and goes through only for the collection's;
* found that update authority not to be the creator's address, the creator's entry being another
  full entry again (`HandBackChecked.authority_is_not_the_creator`). So a handing back that goes
  through is never of a collection the creator already has: it changes whose the collection is;
* left, where the collection keeps its update authority, the creator account's address;
* and changed nothing else from the stack pointer up, as in
  `handBack_changes_only_the_authority`.

This is about Core *as modelled*, and about a handing back that goes through. -/
theorem handBack_takes_the_collection_from_its_authority (r : UInt64) (a0 : AccountView)
    (progId : Ptr) (s s' : SvmState) (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b → CoreModelled r s → DistinctAccounts s a0 6 →
        (IsCore s (AccountView.ownerPtr b.collection) ∧
          s.mem (AccountView.dataPtr b.collection) = 5) ∧
        SameKey s (AccountView.keyPtr b.auth) (AccountView.dataPtr b.collection + 1) ∧
        ¬ SameKey s (AccountView.keyPtr b.creator) (AccountView.dataPtr b.collection + 1) ∧
        s'.readBytes (AccountView.dataPtr b.collection + 1) 32
          = s.readBytes (AccountView.keyPtr b.creator) 32 ∧
        (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
          (x.toNat < (AccountView.dataPtr b.collection).toNat + 1 ∨
            (AccountView.dataPtr b.collection).toNat + 33 ≤ x.toNat) → s'.mem x = s.mem x)) := by
  obtain ⟨b, hc, hk⟩ := handBack_changes_only_the_authority r a0 progId s s' h
  refine ⟨b, hc, fun hs hcm hd => ?_⟩
  obtain ⟨hcoll, hauth, -, hbytes, hframe⟩ := hk hs hcm
  have ha := hauth (hc.authority_is_not_core hd)
  exact ⟨hcoll, ha, fun hcr => hc.authority_is_not_the_creator hd (ha.trans hcr.symm), hbytes,
    hframe⟩

/-! ## An opening: the model's `createCollection`, when it goes through -/

/-- Where the model's `createCollection` takes the collection's update authority from: the second
account the instruction names, or, if that account's address is Core's own (which Core reads as no
authority given), the payer. -/
def collAuth (mem : UInt64 → UInt8) (inv : CpiInvocation) (payer : CpiAccountInfo) : UInt64 :=
  if CoreModel.isCore mem (CoreModel.metaKey mem inv 1) then payer.keyPtr
  else CoreModel.metaKey mem inv 1

/-- The data the model's `createCollection` gives a new collection. -/
def collData (mem : UInt64 → UInt8) (inv : CpiInvocation) (payer : CpiAccountInfo) : List UInt8 :=
  let d := inv.dataPtr
  let n := (memReadU32 mem (d + 1)).toUInt64
  let u := (memReadU32 mem (d + 5 + n)).toUInt64
  let pl := d + 9 + n + u
  let base := [5] ++ CoreModel.bytes mem (collAuth mem inv payer) 32
    ++ CoreModel.bytes mem (d + 1) (8 + n + u).toNat ++ CoreModel.le64 0
  let k := (memReadU32 mem (pl + 8)).toUInt64
  if mem pl == 1 then
    let plugin := base.length.toUInt64 + 9
    base ++ [3] ++ CoreModel.le64 (plugin + 8 + 33 * k) ++ CoreModel.bytes mem (pl + 5) (8 + 33 * k).toNat
      ++ [4] ++ CoreModel.le32 1 ++ [0, 0] ++ CoreModel.le64 plugin ++ CoreModel.le32 0
  else base

/-- The model's test of the plugins a `CreateCollectionV1` asks for: none, or one `Royalties` plugin
with no rule set, an authority that is no one, at most 100%, shares that add up to 100 and no creator
twice. -/
def collWellFormed (mem : UInt64 → UInt8) (inv : CpiInvocation) : Bool :=
  let d := inv.dataPtr
  let n := (memReadU32 mem (d + 1)).toUInt64
  let u := (memReadU32 mem (d + 5 + n)).toUInt64
  let pl := d + 9 + n + u
  let k := (memReadU32 mem (pl + 8)).toUInt64
  let after := pl + 12 + 33 * k
  if mem pl == 1 then
    memReadU32 mem (pl + 1) == 1 && mem (pl + 5) == 0 && mem after == 0 &&
    mem (after + 1) == 1 && mem (after + 2) == 0 &&
    (mem (pl + 6)).toNat + 256 * (mem (pl + 7)).toNat ≤ 10000 &&
    CoreModel.shares mem (pl + 12) k.toNat == 100 && CoreModel.distinctCreators mem (pl + 12) k.toNat
  else mem pl == 0

/-- The conditions the model's `createCollection` goes through under. -/
def collOk (r : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (coll payer : CpiAccountInfo) : Bool :=
  coll.isWritable && CoreModel.metaWritable mem inv 0 && CoreModel.metaSigner mem inv 0 &&
    CoreModel.isEmpty mem coll &&
    payer.isWritable && CoreModel.metaWritable mem inv 2 && CoreModel.metaSigner mem inv 2 &&
    !CoreModel.keyEq mem coll.keyPtr payer.keyPtr && collWellFormed mem inv &&
    memReadU64 mem payer.lamportsPtr >= CoreModel.rent r (collData mem inv payer).length.toUInt64

theorem createCollection_eq (r : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (coll payer : CpiAccountInfo)
    (h0 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some coll)
    (h2 : CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 2) = some payer) :
    CoreModel.createCollection r mem inv =
      if collOk r mem inv coll payer = true then
        (0, CoreModel.make mem inv coll payer (collData mem inv payer)
          (CoreModel.rent r (collData mem inv payer).length.toUInt64))
      else (1, []) := by
  unfold CoreModel.createCollection
  simp only [h0, h2]
  rfl

/-- **The model's `createCollection`, when it answers 0**: it found the collection and the payer among
the accounts it was given, its conditions held of them (`collOk`), and what it writes is `make` of
`collData`, for the rent of that many bytes. -/
theorem createCollection_zero {r : UInt64} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hrc : (CoreModel.createCollection r mem inv).1 = 0) :
    ∃ coll payer : CpiAccountInfo,
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some coll ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 2) = some payer ∧
      collOk r mem inv coll payer = true ∧
      (CoreModel.createCollection r mem inv).2 =
        CoreModel.make mem inv coll payer (collData mem inv payer)
          (CoreModel.rent r (collData mem inv payer).length.toUInt64) := by
  have hfound : ∃ coll payer : CpiAccountInfo,
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 0) = some coll ∧
      CoreModel.info? mem inv.infos (CoreModel.metaKey mem inv 2) = some payer := by
    unfold CoreModel.createCollection at hrc
    dsimp only at hrc
    split at hrc
    · next a b h0 h2 => exact ⟨a, b, h0, h2⟩
    · exact absurd hrc (by decide)
  obtain ⟨coll, payer, h0, h2⟩ := hfound
  rw [createCollection_eq r mem inv coll payer h0 h2] at hrc ⊢
  by_cases hok : collOk r mem inv coll payer = true
  · rw [ite_eq_left hok]
    exact ⟨coll, payer, h0, h2, hok, rfl⟩
  · rw [ite_eq_right hok] at hrc
    exact absurd hrc (by decide)

/-- A call whose data begins with a 1 is, to the model, a `CreateCollectionV1`. -/
theorem core_createCollection {r : UInt64} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hl : inv.dataLen ≠ 0) (h0 : mem inv.dataPtr = 1) :
    CoreModel.core r mem inv = CoreModel.createCollection r mem inv := by
  unfold CoreModel.core
  rw [ite_eq_right (by simpa using hl), h0]
  rfl

/-! ## The call an opening makes to Core, in full -/

/-- What `coreCreateCollectionSigned` has done in `t`, where it makes its call: taken the 456 bytes of
stack at `buf` and written only there. What it wrote is a call to the program whose account is
`o.coreProg`, with the instruction's data at `data`; the first three of the accounts the instruction
names, and how (writable, signing); and the first three of the accounts it passes, the collection, the
authority and the payer, each as its entry in the instruction's input has it in `s`. -/
structure CollectionCall (s t : SvmState) (buf : UInt64) (o : OpenArgs) (data dataLen : UInt64) :
    Prop where
  took : buf.toNat + 456 = s.stackSp.toNat
  handler : t.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 456 ≤ x.toNat) → t.mem x = s.mem x
  prog : t.readU64 buf = o.coreProg + 8
  metas : t.readU64 (buf + 8) = buf + 40
  data : t.readU64 (buf + 24) = data
  dataLen : t.readU64 (buf + 32) = dataLen
  m0 : MetaAt t (buf + 40) (buf.toNat + 40) o.collection 1 1
  m1 : MetaAt t (buf + 40 + 16) (buf.toNat + 56) o.authority 0 0
  m2 : MetaAt t (buf + 40 + 32) (buf.toNat + 72) o.payer 1 1
  i0 : InfoFull t (buf + 104) (buf.toNat + 104) o.collection
    (s.readU64 (o.collection + ABI.accDataLenOffset)) (s.mem (o.collection + ABI.accIsWritableOffset))
  i1 : InfoFull t (buf + 104 + 56) (buf.toNat + 160) o.authority
    (s.readU64 (o.authority + ABI.accDataLenOffset)) (s.mem (o.authority + ABI.accIsWritableOffset))
  i2 : InfoFull t (buf + 104 + 112) (buf.toNat + 216) o.payer
    (s.readU64 (o.payer + ABI.accDataLenOffset)) (s.mem (o.payer + ABI.accIsWritableOffset))

/-- `coreCreateCollectionSigned`, up to its call, which answered 0. Nothing is assumed of the program
called. The entries of the collection, the authority and the payer are above the stack. -/
theorem coreCreateCollectionSigned_call {o : OpenArgs} {accs data dataLen dropKey : UInt64}
    {bump : UInt8} {s s' : SvmState}
    (h : coreCreateCollectionSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 456 ≤ s.stackSp.toNat)
    (habove : ∀ A ∈ [o.collection, o.authority, o.payer],
      s.stackSp.toNat ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64)
    (r0 : s.readU64 (accs + 0) = o.coreProg) (r1 : s.readU64 (accs + 8) = o.collection)
    (r2 : s.readU64 (accs + 16) = o.authority) (r3 : s.readU64 (accs + 24) = o.payer)
    (r4 : s.readU64 (accs + 32) = o.sysProg) :
    ∃ (t : SvmState) (buf : UInt64), CollectionCall s t buf o data dataLen ∧
      sysInvokeSignedC buf (buf + 104) 5 (buf + 384 + 56) 1 t = .ok 0 s' := by
  have hC := habove o.collection (by simp)
  have hA := habove o.authority (by simp)
  have hP := habove o.payer (by simp)
  clear habove
  unfold coreCreateCollectionSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨authority, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨payer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  rw [r0, r1, r2, r3, r4] at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 456) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 456 ≤ 2 ^ 64 := by omega
  -- the four account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨Y0, M0⟩ := writeMeta_run m1 (n := buf.toNat + 40) (by aw) (by omega)
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨Y1, M1⟩ := writeMeta_run m2 (n := buf.toNat + 56) (by aw) (by omega)
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨Y2, M2⟩ := writeMeta_run m3 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  have Y3 : Touch t3 t4 (buf.toNat + 88) (buf.toNat + 104) :=
    writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) (by omega)
  clear m1 m2 m3 m4
  have YT2 : Touch t3 t4 (buf.toNat + 88) (buf.toNat + 104) := Y3
  have YT1 : Touch t2 t4 (buf.toNat + 72) (buf.toNat + 104) :=
    (Y2.mono (by omega) (by omega)).trans (YT2.mono (by omega) (by omega))
  have YT0 : Touch t1 t4 (buf.toNat + 56) (buf.toNat + 104) :=
    (Y1.mono (by omega) (by omega)).trans (YT1.mono (by omega) (by omega))
  have M : Touch s1 t4 (buf.toNat + 40) (buf.toNat + 104) :=
    (Y0.mono (by omega) (by omega)).trans (YT0.mono (by omega) (by omega))
  clear Y0 Y1 Y2 Y3
  -- the five account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_full i0 (n := buf.toNat + 104) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, I1⟩ := writeAccountInfo_full i1 (n := buf.toNat + 160) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, I2⟩ := writeAccountInfo_full i2 (n := buf.toNat + 216) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, -⟩ := writeAccountInfo_run i3 (n := buf.toNat + 272) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, -⟩ := writeAccountInfo_run i4 (n := buf.toNat + 328) (by aw) (by omega)
  clear i0 i1 i2 i3 i4
  -- each is of the account's entry as it was in `s`: the entries are above the stack
  have R0 : Touch s1 t4 buf.toNat (buf.toNat + 456) := M.mono (by omega) (by omega)
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 456) := R0.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 456) := R1.trans (X1.mono (by omega) (by omega))
  have hpre : ∀ {st : SvmState}, Touch s1 st buf.toNat (buf.toNat + 456) → ∀ A : UInt64,
      s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      st.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) ∧
      st.mem (A + ABI.accIsWritableOffset) = s.mem (A + ABI.accIsWritableOffset) := by
    intro st R A h1 h2
    exact ⟨(R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _),
      (R.frame _ (by aw)).trans (by rw [hmem])⟩
  obtain ⟨a1, a2⟩ := hpre R0 o.collection (by omega) (by omega)
  rw [a1, a2] at I0
  obtain ⟨a1, a2⟩ := hpre R1 o.authority (by omega) (by omega)
  rw [a1, a2] at I1
  obtain ⟨a1, a2⟩ := hpre R2 o.payer (by omega) (by omega)
  rw [a1, a2] at I2
  clear a1 a2 hpre R0 R1 R2
  have XT2 : Touch u3 u5 (buf.toNat + 272) (buf.toNat + 384) :=
    (X3.mono (by omega) (by omega)).trans (X4.mono (by omega) (by omega))
  have XT1 : Touch u2 u5 (buf.toNat + 216) (buf.toNat + 384) :=
    (X2.mono (by omega) (by omega)).trans (XT2.mono (by omega) (by omega))
  have XT0 : Touch u1 u5 (buf.toNat + 160) (buf.toNat + 384) :=
    (X1.mono (by omega) (by omega)).trans (XT1.mono (by omega) (by omega))
  have XA : Touch t4 u5 (buf.toNat + 104) (buf.toNat + 384) :=
    (X0.mono (by omega) (by omega)).trans (XT0.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, rk, rm, rd, rl⟩ := writeInstruction_full wi (n := buf.toNat) rfl (by omega)
  clear wi
  -- the signer seeds
  obtain ⟨_, v2, w1, h⟩ := bind_ok h
  obtain ⟨_, v3, w2, h⟩ := bind_ok h
  obtain ⟨_, v4, w3, h⟩ := bind_ok h
  obtain ⟨_, v5, w4, h⟩ := bind_ok h
  obtain ⟨_, v6, w5, h⟩ := bind_ok h
  obtain ⟨_, v7, w6, h⟩ := bind_ok h
  obtain ⟨_, v8, w7, h⟩ := bind_ok h
  obtain ⟨_, v9, w8, h⟩ := bind_ok h
  obtain ⟨_, v10, w9, h⟩ := bind_ok h
  obtain ⟨_, v11, w10, h⟩ := bind_ok h
  have XS : Touch v1 v11 (buf.toNat + 384) (buf.toNat + 456) :=
    (((((((((storeU32_touch w1 (by aw) (by aw) hB3).trans
      (storeU8_touch w2 (by aw) (by aw))).trans
      (storeU64_touch w3 (by aw) (by aw) hB3)).trans
      (storeU64_touch w4 (by aw) (by aw) hB3)).trans
      (storeU64_touch w5 (by aw) (by aw) hB3)).trans
      (storeU64_touch w6 (by aw) (by aw) hB3)).trans
      (storeU64_touch w7 (by aw) (by aw) hB3)).trans
      (storeU64_touch w8 (by aw) (by aw) hB3)).trans
      (storeU64_touch w9 (by aw) (by aw) hB3)).trans
      (storeU64_touch w10 (by aw) (by aw) hB3)
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have R : Touch s1 v11 buf.toNat (buf.toNat + 456) :=
    (((M.mono (by omega) (by omega)).trans (XA.mono (by omega) (by omega))).trans
      (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  refine ⟨v11, buf, ⟨hb, R.handler.trans hh1, fun x hx => (R.frame x hx).trans (by rw [hmem]),
    (XS.readU64 (by omega) (by omega)).trans rk, (XS.readU64 (by aw) (by aw)).trans rm,
    (XS.readU64 (by aw) (by aw)).trans rd, (XS.readU64 (by aw) (by aw)).trans rl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, hinv⟩
  · exact (((M0.push YT0 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M1.push YT1 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact (((M2.push YT2 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
      (by omega)).push XS (by omega) (by omega)
  · exact ((I0.push XT0 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact ((I1.push XT1 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)
  · exact ((I2.push XT2 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
      (by omega)

/-! ## What is committed of what the model's `createCollection` writes -/

/-- **What lean-svm commits of the model's `createCollection`.** The six writes are: the collection's
data, its length where the runtime keeps it, its length in the caller's description of it (at
`q + 16`, in the caller's stack), its owner, its lamports, and the payer's lamports. The collection `A`
and the payer `B` (the first and the third of the accounts passed) were each given as writable, and
the collection had no data. Then every one of the six is committed: the state after the call has the
model's bytes in each of those places, and every other byte as it was. -/
theorem collection_commit {t s' : SvmState} {pm : UInt64 → UInt8} {infos : List CpiAccountInfo}
    {A B q len cost v LB : UInt64} {made key : List UInt8} {sg0 sg2 : Bool}
    {wA wB : UInt8} {i1 i3 i4 : CpiAccountInfo}
    (hmem : ∀ a : UInt64, s'.mem a = if cpiAddrWritable pm infos a = true then pm a else t.mem a)
    (hpm : pm = CoreModel.apply [(A + 88, made), (A + 72 + 8, CoreModel.le64 len),
      (q + 16, CoreModel.le64 len), (A + 40, key), (A + 72, CoreModel.le64 cost),
      (B + 72, CoreModel.le64 v)] t.mem)
    (hinfos : infos = [acct q A 0 sg0 wA, i1, acct (q + 112) B LB sg2 wB, i3, i4])
    (hwA : (wA != 0) = true) (hwB : (wB != 0) = true)
    (hlen : made.length = len.toNat) (hlen' : len.toNat ≤ 10240) (hkey : key.length = 32)
    (hq : q.toNat + 24 ≤ A.toNat ∧ q.toNat + 24 ≤ B.toNat)
    (hAw : A.toNat + 88 + len.toNat < 2 ^ 64) (hBw : B.toNat + 80 ≤ 2 ^ 64)
    (hAB : A.toNat + 88 + len.toNat ≤ B.toNat + 72 ∨ B.toNat + 80 ≤ A.toNat + 40) :
    (∀ i, i < made.length → s'.mem (A + 88 + UInt64.ofNat i) = made.getD i 0) ∧
    (∀ i, i < 8 → s'.mem (A + 80 + UInt64.ofNat i) = (CoreModel.le64 len).getD i 0) ∧
    (∀ i, i < 32 → s'.mem (A + 40 + UInt64.ofNat i) = key.getD i 0) ∧
    (∀ i, i < 8 → s'.mem (A + 72 + UInt64.ofNat i) = (CoreModel.le64 cost).getD i 0) ∧
    (∀ i, i < 8 → s'.mem (B + 72 + UInt64.ofNat i) = (CoreModel.le64 v).getD i 0) ∧
    (∀ x : UInt64, (x.toNat < q.toNat + 16 ∨ q.toNat + 24 ≤ x.toNat) →
      (x.toNat < A.toNat + 40 ∨ A.toNat + 88 + len.toNat ≤ x.toNat) →
      (x.toNat < B.toNat + 72 ∨ B.toNat + 80 ≤ x.toNat) → s'.mem x = t.mem x) := by
  have eA88 : (A + 88).toNat = A.toNat + 88 := by aw
  have eA80 : (A + 72 + 8).toNat = A.toNat + 80 := by aw
  have eA80' : (A + 80).toNat = A.toNat + 80 := by aw
  have eq16 : (q + 16).toNat = q.toNat + 16 := by aw
  have eA40 : (A + 40).toNat = A.toNat + 40 := by aw
  have eA72 : (A + 72).toNat = A.toNat + 72 := by aw
  have eB72 : (B + 72).toNat = B.toNat + 72 := by aw
  have O1 : ∀ x : UInt64, (x.toNat < A.toNat + 88 ∨ A.toNat + 88 + len.toNat ≤ x.toNat) →
      Outside (A + 88, made) x := fun x hx => Outside.intro eA88 hlen (by omega) hx
  have O2 : ∀ x : UInt64, (x.toNat < A.toNat + 80 ∨ A.toNat + 88 ≤ x.toNat) →
      Outside (A + 72 + 8, CoreModel.le64 len) x :=
    fun x hx => Outside.intro eA80 (le64_length _) (by omega) hx
  have O3 : ∀ x : UInt64, (x.toNat < q.toNat + 16 ∨ q.toNat + 24 ≤ x.toNat) →
      Outside (q + 16, CoreModel.le64 len) x :=
    fun x hx => Outside.intro eq16 (le64_length _) (by omega) hx
  have O4 : ∀ x : UInt64, (x.toNat < A.toNat + 40 ∨ A.toNat + 72 ≤ x.toNat) →
      Outside (A + 40, key) x := fun x hx => Outside.intro eA40 hkey (by omega) hx
  have O5 : ∀ x : UInt64, (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) →
      Outside (A + 72, CoreModel.le64 cost) x :=
    fun x hx => Outside.intro eA72 (le64_length _) (by omega) hx
  have O6 : ∀ x : UInt64, (x.toNat < B.toNat + 72 ∨ B.toNat + 80 ≤ x.toNat) →
      Outside (B + 72, CoreModel.le64 v) x :=
    fun x hx => Outside.intro eB72 (le64_length _) (by omega) hx
  obtain ⟨ps, hps⟩ : ∃ ps : List Patch, ps = [(A + 88, made), (A + 72 + 8, CoreModel.le64 len),
      (q + 16, CoreModel.le64 len), (A + 40, key), (A + 72, CoreModel.le64 cost),
      (B + 72, CoreModel.le64 v)] := ⟨_, rfl⟩
  rw [← hps] at hpm
  -- what the model proposes for each of the six
  have P1 : ∀ x : UInt64, A.toNat + 88 ≤ x.toNat → x.toNat < A.toNat + 88 + len.toNat →
      pm x = made.getD (x.toNat - (A.toNat + 88)) 0 := by
    intro x h1 h2
    have := apply_nth ps 0 (A + 88, made) t.mem x (by rw [hps]; rfl) (by show made.length < _; omega)
      (by show (A + 88).toNat ≤ _; omega) (by show _ < (A + 88).toNat + made.length; omega)
      (by rw [hps]; exact ⟨O2 x (by omega), O3 x (by omega), O4 x (by omega), O5 x (by omega),
        O6 x (by omega), trivial⟩)
    rw [hpm, this]
    show made.getD (x.toNat - (A + 88).toNat) 0 = _
    rw [eA88]
  have P2 : ∀ x : UInt64, A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 →
      pm x = (CoreModel.le64 len).getD (x.toNat - (A.toNat + 80)) 0 := by
    intro x h1 h2
    have := apply_nth ps 1 (A + 72 + 8, CoreModel.le64 len) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 len).length < _; rw [le64_length]; omega)
      (by show (A + 72 + 8).toNat ≤ _; omega)
      (by show _ < (A + 72 + 8).toNat + (CoreModel.le64 len).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O3 x (by omega), O4 x (by omega), O5 x (by omega),
        O6 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 len).getD (x.toNat - (A + 72 + 8).toNat) 0 = _
    rw [eA80]
  have P3 : ∀ x : UInt64, q.toNat + 16 ≤ x.toNat → x.toNat < q.toNat + 24 →
      pm x = (CoreModel.le64 len).getD (x.toNat - (q.toNat + 16)) 0 := by
    intro x h1 h2
    have := apply_nth ps 2 (q + 16, CoreModel.le64 len) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 len).length < _; rw [le64_length]; omega)
      (by show (q + 16).toNat ≤ _; omega)
      (by show _ < (q + 16).toNat + (CoreModel.le64 len).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O4 x (by omega), O5 x (by omega), O6 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 len).getD (x.toNat - (q + 16).toNat) 0 = _
    rw [eq16]
  have P4 : ∀ x : UInt64, A.toNat + 40 ≤ x.toNat → x.toNat < A.toNat + 72 →
      pm x = key.getD (x.toNat - (A.toNat + 40)) 0 := by
    intro x h1 h2
    have := apply_nth ps 3 (A + 40, key) t.mem x (by rw [hps]; rfl)
      (by show key.length < _; omega) (by show (A + 40).toNat ≤ _; omega)
      (by show _ < (A + 40).toNat + key.length; omega)
      (by rw [hps]; exact ⟨O5 x (by omega), O6 x (by omega), trivial⟩)
    rw [hpm, this]
    show key.getD (x.toNat - (A + 40).toNat) 0 = _
    rw [eA40]
  have P5 : ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 →
      pm x = (CoreModel.le64 cost).getD (x.toNat - (A.toNat + 72)) 0 := by
    intro x h1 h2
    have := apply_nth ps 4 (A + 72, CoreModel.le64 cost) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 cost).length < _; rw [le64_length]; omega)
      (by show (A + 72).toNat ≤ _; omega)
      (by show _ < (A + 72).toNat + (CoreModel.le64 cost).length; rw [le64_length]; omega)
      (by rw [hps]; exact ⟨O6 x (by omega), trivial⟩)
    rw [hpm, this]
    show (CoreModel.le64 cost).getD (x.toNat - (A + 72).toNat) 0 = _
    rw [eA72]
  have P6 : ∀ x : UInt64, B.toNat + 72 ≤ x.toNat → x.toNat < B.toNat + 80 →
      pm x = (CoreModel.le64 v).getD (x.toNat - (B.toNat + 72)) 0 := by
    intro x h1 h2
    have := apply_nth ps 5 (B + 72, CoreModel.le64 v) t.mem x (by rw [hps]; rfl)
      (by show (CoreModel.le64 v).length < _; rw [le64_length]; omega)
      (by show (B + 72).toNat ≤ _; omega)
      (by show _ < (B + 72).toNat + (CoreModel.le64 v).length; rw [le64_length]; omega)
      (by rw [hps]; exact trivial)
    rw [hpm, this]
    show (CoreModel.le64 v).getD (x.toNat - (B + 72).toNat) 0 = _
    rw [eB72]
  -- the length the model gives the collection in the caller's description of it, which is what lets
  -- its new data through
  have hnew : memReadU64 pm (q + 16) = len :=
    readU64_of_le64 (s := { mem := pm }) fun i hi => by
      have e : (q + 16 + UInt64.ofNat i).toNat = q.toNat + 16 + i := by
        rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eq16]
      show pm (q + 16 + UInt64.ofNat i) = _
      rw [P3 _ (by omega) (by omega), e]
      congr 1
      omega
  -- each of the six but that one is the collection's or the payer's to write
  have WAd : ∀ x : UInt64, A.toNat + 88 ≤ x.toNat → x.toNat < A.toNat + 88 + len.toNat →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_data pm _ x hwA
      (by show (0 : UInt64).toNat + 10240 < 2 ^ 64; decide) (by show (A + 88).toNat ≤ _; omega)
      (Or.inr ⟨by show x.toNat < (A + 88).toNat + (memReadU64 pm (q + 16)).toNat; rw [hnew]; omega,
        by show (memReadU64 pm (q + 16)).toNat ≤ (0 : UInt64).toNat + 10240; rw [hnew]; exact hlen'⟩)]
    rfl
  have WAl : ∀ x : UInt64, A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_len pm _ x hwA
      (by show (A + 72 + 8).toNat ≤ _; omega) (by show _ < (A + 72 + 8).toNat + 8; omega)]
    rfl
  have WAo : ∀ x : UInt64, A.toNat + 40 ≤ x.toNat → x.toNat < A.toNat + 72 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_owner pm _ x hwA
      (by show (A + 40).toNat ≤ _; omega) (by show _ < (A + 40).toNat + 32; omega)]
    rfl
  have WAm : ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAccountWritable_lamports pm _ x hwA
      (by show (A + 72).toNat ≤ _; omega) (by show _ < (A + 72).toNat + 8; omega)]
    rfl
  have WB : ∀ x : UInt64, B.toNat + 72 ≤ x.toNat → x.toNat < B.toNat + 80 →
      cpiAddrWritable pm infos x = true := by
    intro x h1 h2
    rw [hinfos, cpiAddrWritable_cons, cpiAddrWritable_cons, cpiAddrWritable_cons,
      cpiAccountWritable_lamports pm (acct (q + 112) B LB sg2 wB) x hwB
      (by show (B + 72).toNat ≤ _; omega) (by show _ < (B + 72).toNat + 8; omega)]
    simp only [Bool.true_or, Bool.or_true]
  have commit : ∀ x : UInt64, cpiAddrWritable pm infos x = true → s'.mem x = pm x :=
    fun x hw => by rw [hmem x, ite_eq_left hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have e : (A + 88 + UInt64.ofNat i).toNat = A.toNat + 88 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA88]
    rw [commit _ (WAd _ (by omega) (by omega)), P1 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (A + 80 + UInt64.ofNat i).toNat = A.toNat + 80 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA80']
    rw [commit _ (WAl _ (by omega) (by omega)), P2 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (A + 40 + UInt64.ofNat i).toNat = A.toNat + 40 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA40]
    rw [commit _ (WAo _ (by omega) (by omega)), P4 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (A + 72 + UInt64.ofNat i).toNat = A.toNat + 72 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eA72]
    rw [commit _ (WAm _ (by omega) (by omega)), P5 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro i hi
    have e : (B + 72 + UInt64.ofNat i).toNat = B.toNat + 72 + i := by
      rw [VerifyNames.toNat_add_ofNat _ _ (by omega), eB72]
    rw [commit _ (WB _ (by omega) (by omega)), P6 _ (by omega) (by omega), e]
    congr 1
    omega
  · intro x h1 h2 h3
    have hx : pm x = t.mem x := by
      rw [hpm]
      exact apply_outside ps t.mem x (by
        rw [hps]
        exact ⟨O1 x (by omega), O2 x (by omega), O3 x (by omega), O4 x (by omega), O5 x (by omega),
          O6 x (by omega), trivial⟩)
    rw [hmem x, hx]
    exact ite_self _

/-! ## The collection Core makes, as modelled -/

/-- What the call to Core in an opening found and left, with Core as modelled: `u` is the state
`coreCreateCollectionSigned` began in, `s'` the state it ended in, and `made` the data the model gave
the collection. -/
structure CollectionMade (r : UInt64) (u s' : SvmState) (o : OpenArgs) (made : List UInt8) :
    Prop where
  /-- what the model went through on: nothing at the collection's address, and the System program's -/
  was_empty : u.readU64 (o.collection + ABI.accLamportsOffset) = 0 ∧
    u.readU64 (o.collection + ABI.accDataLenOffset) = 0 ∧
    IsSystem u (AccountView.ownerPtr o.collection)
  /-- and the payer holding the collection's rent -/
  paid : (CoreModel.rent r made.length.toUInt64).toNat
    ≤ (u.readU64 (o.payer + ABI.accLamportsOffset)).toNat
  /-- what it left: the collection -/
  owner : IsCore s' (AccountView.ownerPtr o.collection)
  len : s'.readU64 (o.collection + ABI.accDataLenOffset) = made.length.toUInt64
  data : s'.readBytes (AccountView.dataPtr o.collection) made.length = made
  lamports : s'.readU64 (o.collection + ABI.accLamportsOffset)
    = CoreModel.rent r made.length.toUInt64
  /-- the payer, who paid for it -/
  payer : s'.readU64 (o.payer + ABI.accLamportsOffset)
    = u.readU64 (o.payer + ABI.accLamportsOffset) - CoreModel.rent r made.length.toUInt64
  /-- and nothing else, above the stack -/
  frame : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat →
    (x.toNat < o.collection.toNat + 40 ∨ o.collection.toNat + 88 + made.length ≤ x.toNat) →
    (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) → s'.mem x = u.mem x

/-- **The call to Core in an opening, with Core as modelled.** `coreCreateCollectionSigned` goes
through from `u` to `s'`, on a machine where Core is as modelled; the five accounts at `accs` are an
opening's, above the stack and one after another (the collection, the authority, the payer, and after
them Core's program), each at least an entry's 10336 bytes after the one before; the instruction's
data, which is above the stack, begins with a 1 (`CreateCollectionV1`) and is such that the model
makes of it `[5]`, the update authority's 32 bytes and `tail` (`hmade`: this is where the data is
read, and it is asked of every memory that is `u`'s from the stack pointer up); the program called is
Core; and the payer's address is not the authority's.

Then there are 32 bytes `auth` with `CollectionMade` of `[5] ++ auth ++ tail`: what the model went
through on, and what is in the collection's account and the payer's after. `auth` is the authority
account's address, or, if that address is Core's own (which the model, as Core does, reads as no
authority given), the payer's. -/
theorem coreCreateCollectionSigned_made {o : OpenArgs} {accs data dataLen dropKey : UInt64}
    {bump : UInt8} {r : UInt64} {u s' : SvmState} {tail : List UInt8}
    (h : coreCreateCollectionSigned accs data dataLen dropKey bump u = .ok () s')
    (hmodel : CoreModelled r u) (hsp : 456 ≤ u.stackSp.toNat)
    (hC : u.stackSp.toNat ≤ o.collection.toNat)
    (hCA : o.collection.toNat + 10336 ≤ o.authority.toNat)
    (hAP : o.authority.toNat + 10336 ≤ o.payer.toNat)
    (hPK : o.payer.toNat + 10336 ≤ o.coreProg.toNat) (hK : o.coreProg.toNat + 88 ≤ 2 ^ 64)
    (r0 : u.readU64 (accs + 0) = o.coreProg) (r1 : u.readU64 (accs + 8) = o.collection)
    (r2 : u.readU64 (accs + 16) = o.authority) (r3 : u.readU64 (accs + 24) = o.payer)
    (r4 : u.readU64 (accs + 32) = o.sysProg)
    (hdata : u.stackSp.toNat ≤ data.toNat) (hd0 : u.mem data = 1) (hdl : dataLen ≠ 0)
    (hmade : ∀ (t : SvmState) (inv : CpiInvocation) (payer : CpiAccountInfo),
      (∀ x : UInt64, u.stackSp.toNat ≤ x.toNat → t.mem x = u.mem x) → inv.dataPtr = data →
      collData t.mem inv payer
        = [5] ++ CoreModel.bytes t.mem (collAuth t.mem inv payer) 32 ++ tail)
    (htail : tail.length ≤ 10000)
    (hcore : IsCore u (AccountView.keyPtr o.coreProg))
    (hdist : ¬ SameKey u (AccountView.keyPtr o.authority) (AccountView.keyPtr o.payer)) :
    ∃ auth : List UInt8, auth.length = 32 ∧
      (¬ IsCore u (AccountView.keyPtr o.authority) →
        auth = u.readBytes (AccountView.keyPtr o.authority) 32) ∧
      (IsCore u (AccountView.keyPtr o.authority) →
        auth = u.readBytes (AccountView.keyPtr o.payer) 32) ∧
      CollectionMade r u s' o ([5] ++ auth ++ tail) := by
  obtain ⟨t, buf, C, hinv⟩ := coreCreateCollectionSigned_call h hsp
    (by
      intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩) r0 r1 r2 r3 r4
  have hb := C.took
  have hfr : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat → t.mem x = u.mem x :=
    fun x hx => C.frame x (by omega)
  have hfri : ∀ (p : UInt64) (i : Nat), u.stackSp.toNat ≤ p.toNat → p.toNat + i < 2 ^ 64 →
      t.mem (p + UInt64.ofNat i) = u.mem (p + UInt64.ofNat i) :=
    fun p i h1 h2 => hfr _ (by rw [VerifyNames.toNat_add_ofNat _ _ h2]; omega)
  -- what the call is given
  obtain ⟨inv, hinvdef⟩ : ∃ inv, inv = decodeCpiInvocation t.mem buf (buf + 104) 5 (buf + 384 + 56) 1 :=
    ⟨_, rfl⟩
  have hpk : inv.progKeyPtr = o.coreProg + 8 := by rw [hinvdef]; exact C.prog
  have hmp : inv.metasPtr = buf + 40 := by rw [hinvdef]; exact C.metas
  have hdp : inv.dataPtr = data := by rw [hinvdef]; exact C.data
  have hdlq : inv.dataLen = dataLen := by rw [hinvdef]; exact C.dataLen
  have e2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by rw [UInt64.add_assoc (buf + 104)]; rfl
  obtain ⟨LA, hLA⟩ : ∃ LA, LA = u.readU64 (o.collection + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wA, hwAdef⟩ : ∃ w, w = u.mem (o.collection + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ LB, LB = u.readU64 (o.payer + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wB, hwBdef⟩ : ∃ w, w = u.mem (o.payer + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  have I0 := C.i0
  have I1 := C.i1
  have I2 := C.i2
  rw [← hLA, ← hwAdef] at I0
  rw [← hLB, ← hwBdef] at I2
  have hinfos0 : inv.infos = [VerifyFrame.infoOf t.mem (buf + 104),
      VerifyFrame.infoOf t.mem (buf + 104 + 56), VerifyFrame.infoOf t.mem (buf + 104 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 104 + 56 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 104 + 56 + 56 + 56 + 56)] := by
    rw [hinvdef]
    rfl
  rw [e2, I0.acct, I1.acct, I2.acct] at hinfos0
  obtain ⟨sg0, sg1, sg2, i3, i4, hinfos⟩ : ∃ (sg0 sg1 sg2 : Bool) (i3 i4 : CpiAccountInfo),
      inv.infos = [acct (buf + 104) o.collection LA sg0 wA,
        acct (buf + 104 + 56) o.authority (u.readU64 (o.authority + ABI.accDataLenOffset)) sg1
          (u.mem (o.authority + ABI.accIsWritableOffset)),
        acct (buf + 104 + 112) o.payer LB sg2 wB, i3, i4] := ⟨_, _, _, _, _, hinfos0⟩
  clear hinfos0
  -- the program called is Core, and Core is as modelled
  have hcoreT : IsCore t (o.coreProg + 8) :=
    isCore_of_bytes (fun i hi => hfri _ i (by aw) (by aw)) hcore
  have hcoreKey : CoreModel.isCore t.mem inv.progKeyPtr = true := by
    rw [hpk]
    exact (isCore_iff t _).mpr hcoreT
  obtain ⟨hrc, hmem⟩ := sysInvoke_commit hinv
  rw [← hinvdef] at hrc hmem
  have hh : t.cpiHandler t.mem inv = ((CoreModel.core r t.mem inv).1,
      CoreModel.apply (CoreModel.core r t.mem inv).2 t.mem) := by
    rw [C.handler]
    exact hmodel _ _ hcoreKey
  rw [hh] at hrc hmem
  dsimp only at hrc hmem
  have hd0' : t.mem inv.dataPtr = 1 := by
    rw [hdp, hfr _ hdata]
    exact hd0
  have hdl0 : inv.dataLen ≠ 0 := by rw [hdlq]; exact hdl
  rw [core_createCollection hdl0 hd0'] at hrc hmem
  obtain ⟨ic, ip, h0, h2, hok, hpatch⟩ := createCollection_zero hrc
  rw [hpatch] at hmem
  -- the accounts the instruction names
  have hk0 : CoreModel.metaKey t.mem inv 0 = o.collection + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    have e : buf + 40 + 16 * 0 = buf + 40 := UInt64.add_zero _
    rw [e]
    exact C.m0.key
  have hk1 : CoreModel.metaKey t.mem inv 1 = o.authority + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m1.key
  have hk2 : CoreModel.metaKey t.mem inv 2 = o.payer + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m2.key
  -- the model's conditions
  unfold collOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, -⟩, -⟩, c4⟩, c5⟩, -⟩, -⟩, c8⟩, -⟩, c10⟩ := hok
  -- which of the accounts it was given the model takes for the collection and the payer
  rw [hk0, hinfos, info?_acct_head] at h0
  injection h0 with h0
  subst h0
  have hdistT : CoreModel.keyEq t.mem (o.authority + 8) (o.payer + 8) = false :=
    Bool.eq_false_iff.mpr fun hk => hdist ((sameKey_congr (p := o.authority + 8) (q := o.payer + 8)
      (by aw) (by aw)
      (fun x h1 _ => hfr x (by revert h1; aw)) (fun x h1 _ => hfr x (by revert h1; aw))).mp
      ((keyEq_iff t _ _).mp hk))
  rw [hk2, hinfos] at h2
  by_cases k02 : CoreModel.keyEq t.mem (o.collection + 8) (o.payer + 8) = true
  · rw [info?_acct_hit _ _ _ _ _ _ _ _ k02] at h2
    injection h2 with h2
    subst h2
    exact absurd (c8.symm.trans (keyEq_self _ _)) (by decide)
  rw [info?_acct_tail _ _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr k02),
    info?_acct_tail _ _ _ _ _ _ _ _ hdistT, info?_acct_head] at h2
  injection h2 with h2
  subst h2
  clear k02 c8
  -- what the conditions say of the two
  have hwA : (wA != 0) = true := c1
  have hwB : (wB != 0) = true := c5
  unfold CoreModel.isEmpty at c4
  simp only [Bool.and_eq_true, beq_iff_eq] at c4
  obtain ⟨⟨elam, hLA0⟩, esys⟩ := c4
  replace hLA0 : LA = 0 := hLA0
  subst hLA0
  -- the collection's data
  obtain ⟨auth, hauth⟩ : ∃ a, a = CoreModel.bytes t.mem
      (collAuth t.mem inv (acct (buf + 104 + 112) o.payer LB sg2 wB)) 32 := ⟨_, rfl⟩
  have hmd := hmade t inv (acct (buf + 104 + 112) o.payer LB sg2 wB) hfr hdp
  rw [← hauth] at hmd
  have hauthlen : auth.length = 32 := by rw [hauth]; exact bytes_length _ _ _
  obtain ⟨made, hmadeq⟩ : ∃ m, m = [5] ++ auth ++ tail := ⟨_, rfl⟩
  rw [← hmadeq] at hmd
  have hmlen : made.length = 33 + tail.length := by
    rw [hmadeq]
    simp only [List.length_append, List.length_cons, List.length_nil, hauthlen]
  have hlen64 : made.length.toUInt64.toNat = 33 + tail.length := by
    rw [hmlen]
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    omega
  rw [hmd] at hmem c10
  -- what is committed
  obtain ⟨R1, R2, R3, R4, R5, R6⟩ := collection_commit (A := o.collection) (B := o.payer)
    (q := buf + 104) hmem rfl hinfos hwA hwB
    (by rw [hlen64, hmlen]) (by rw [hlen64]; omega) (bytes_length _ _ _)
    (by constructor <;> aw) (by rw [hlen64]; omega) (by omega) (by rw [hlen64]; omega)
  have ePay : t.readU64 (o.payer + 72) = u.readU64 (o.payer + 72) :=
    lamports_congr (by omega) fun x h1 _ => hfr x (by omega)
  have hauthT : IsCore t (o.authority + 8) ↔ IsCore u (o.authority + 8) :=
    ⟨fun g => isCore_of_bytes (fun i hi => (hfri _ i (by aw) (by aw)).symm) g,
      fun g => isCore_of_bytes (fun i hi => hfri _ i (by aw) (by aw)) g⟩
  refine ⟨auth, hauthlen, ?_, ?_, ?_⟩
  · intro hn
    have hno : CoreModel.isCore t.mem (o.authority + 8) = false :=
      Bool.eq_false_iff.mpr fun g => hn (hauthT.mp ((isCore_iff t _).mp g))
    rw [hauth]
    unfold collAuth
    rw [hk1, hno, bytes_eq_readBytes]
    exact VerifyNames.readBytes_eq_of_mem_eq (a := o.authority + 8) (by aw)
      fun x h1 _ => hfr x (by revert h1; aw)
  · intro hy
    have hyes : CoreModel.isCore t.mem (o.authority + 8) = true :=
      (isCore_iff t _).mpr (hauthT.mpr hy)
    rw [hauth]
    unfold collAuth
    rw [hk1, hyes, bytes_eq_readBytes]
    exact VerifyNames.readBytes_eq_of_mem_eq (a := o.payer + 8) (by aw)
      fun x h1 _ => hfr x (by revert h1; aw)
  rw [← hmadeq]
  refine ⟨⟨?_, hLA.symm, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← elam]
    exact (lamports_congr (by omega) fun x h1 _ => hfr x (by omega)).symm
  · exact isSystem_congr (p := o.collection + 40) (by aw) (fun x h1 _ => hfr x (by revert h1; aw))
      ((isSystem_iff t _).mp esys)
  · rw [← ePay]
    exact UInt64.le_iff_toNat_le.mp c10
  · refine isCore_of_bytes (s := s') (t := t) (p := o.collection + 40) (q := o.coreProg + 8)
      (fun i hi => ?_) hcoreT
    rw [R3 i hi, hpk, bytes_getD _ _ _ _ hi]
  · exact readU64_of_le64 R2
  · exact readBytes_of_getD (s := s') (a := o.collection + 88) (bs := made) fun i hi => R1 i hi
  · exact readU64_of_le64 R4
  · rw [← ePay]
    exact readU64_of_le64 R5
  · intro x hx h1 h2
    exact (R6 x (by aw) (by rw [hlen64]; rw [hmlen] at h1; exact h1) h2).trans (hfr x hx)

/-! ## An opening, around its call to Core -/

theorem storeU16_handler {p o : UInt64} {v : UInt16} {s s' : SvmState} {u : Unit}
    (h : storeU16 p o v s = .ok u s') : s'.cpiHandler = s.cpiHandler := by
  simp only [storeU16, rawStoreU16] at h
  cases h
  rfl

/-- `collectionData` leaves the model of the other programs as it was. -/
theorem collectionData_handler {data src nameLen uriLen creators len : UInt64} {royalty : UInt16}
    {s s' : SvmState} (h : collectionData data src nameLen uriLen creators royalty s = .ok len s') :
    s'.cpiHandler = s.cpiHandler := by
  unfold collectionData at h
  obtain ⟨_, s1, h1, k⟩ := bind_ok h
  obtain ⟨_, s2, h2, k⟩ := bind_ok k
  obtain ⟨_, s3, h3, k⟩ := bind_ok k
  clear h
  generalize data + 5 + nameLen = u at k
  obtain ⟨_, s4, h4, k⟩ := bind_ok k
  obtain ⟨_, s5, h5, k⟩ := bind_ok k
  generalize u + 4 + uriLen = p at k
  have e5 : s5.cpiHandler = s.cpiHandler := by
    rw [memcpy_handler h5, storeU32_handler h4, memcpy_handler h3, storeU32_handler h2,
      storeU8_handler h1]
  dsimp only at k
  by_cases hc : (creators == 0) = true
  · rw [ite_eq_left hc] at k
    obtain ⟨_, s6, h6, k⟩ := bind_ok k
    obtain ⟨-, rfl⟩ := pure_ok k
    rw [storeU8_handler h6, e5]
  · rw [ite_eq_right hc] at k
    obtain ⟨_, g1s, g1, k⟩ := bind_ok k
    obtain ⟨_, g2s, g2, k⟩ := bind_ok k
    obtain ⟨_, g3s, g3, k⟩ := bind_ok k
    obtain ⟨_, g4s, g4, k⟩ := bind_ok k
    obtain ⟨_, g5s, g5, k⟩ := bind_ok k
    obtain ⟨_, g6s, g6, k⟩ := bind_ok k
    generalize p + 12 + creators * 33 = t at k
    obtain ⟨_, g7s, g7, k⟩ := bind_ok k
    obtain ⟨_, g8s, g8, k⟩ := bind_ok k
    obtain ⟨_, g9s, g9, k⟩ := bind_ok k
    obtain ⟨-, rfl⟩ := pure_ok k
    rw [storeU8_handler g9, storeU8_handler g8, storeU8_handler g7, memcpy_handler g6,
      storeU32_handler g5, storeU16_handler g4, storeU8_handler g3, storeU32_handler g2,
      storeU8_handler g1, e5]

/-- The name an opening gives its collection: the bytes of the instruction's data after the two
prefixes, as long as the opening says the name is. -/
def collName (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) : List UInt8 :=
  s.readBytes (ixPtr + ixHeader + o.nameLen + o.uriLen) o.collNameLen.toNat

/-- The URI an opening gives its collection: the bytes after the name. -/
def collUri (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) : List UInt8 :=
  s.readBytes (ixPtr + ixHeader + o.nameLen + o.uriLen + o.collNameLen) o.collUriLen.toNat

/-- The royalty creators an opening names, 33 bytes each (an address and a share): the bytes after
the URI. -/
def collCreators (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) : List UInt8 :=
  s.readBytes (ixPtr + ixHeader + o.nameLen + o.uriLen + o.collNameLen + o.collUriLen)
    (o.creators.toNat * 33)

/-- **An opening, around its call to Metaplex Core.** Nothing is assumed of Core here. On the machine
an opening runs on (`OpenSetting`), with the System program as lean-svm models it, and with the
instruction's data after the payer's lamports (Solana puts it after all the accounts): an opening that
goes through passed its checks, and made its call to Core (`coreCreateCollectionSigned`, from `t` to
`t'`) with

* the model of the other programs as it was, and at most 952 bytes of stack taken, of which the
  lowest 40, at `accs`, hold the five accounts, and the 352 above them, at `data`, the instruction's
  data;
* that data being `createCollectionV1` of the name, the URI and the creators the opening was given
  and of its royalty, as they were in `s`;
* no lamports at the collection's address, the payer having what was there
  (`LeanDrop.VerifyPayment.openDrop_sweeps_the_collection`), and every other byte from the stack
  pointer up as it was in `s`.

In `t'`, the state the call left, it found the collection Core's, with the authority account's
address where a collection keeps its update authority, and, if no royalty creators were asked for,
`Plain`. And from `t'` to the end it wrote only the 560 bytes of the drop's data. -/
theorem openDrop_around_its_call (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → SystemModelled s → o.payer.toNat + 80 ≤ ixPtr.toNat →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
            (s.readU8 (ixPtr + ixCollBump)) t = .ok () t' ∧
          t.cpiHandler = s.cpiHandler ∧
          (s.stackSp.toNat ≤ t.stackSp.toNat + 952 ∧ t.stackSp.toNat + 40 = data.toNat ∧
            data.toNat + 352 ≤ s.stackSp.toNat) ∧
          (t.readU64 (accs + 0) = o.coreProg ∧ t.readU64 (accs + 8) = o.collection ∧
            t.readU64 (accs + 16) = o.authority ∧ t.readU64 (accs + 24) = o.payer ∧
            t.readU64 (accs + 32) = o.sysProg) ∧
          t.readBytes data dataLen.toNat = VerifyCollection.createCollectionV1 (collName s o ixPtr)
            (collUri s o ixPtr) (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr) ∧
          dataLen.toNat ≤ 349 ∧
          t.readU64 (o.collection + ABI.accLamportsOffset) = 0 ∧
          (t.readU64 (o.payer + ABI.accLamportsOffset)).toNat
            = (s.readU64 (o.payer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat ∧
          (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
            (x.toNat < o.collection.toNat + 72 ∨ o.collection.toNat + 80 ≤ x.toNat) →
            (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) ∧
          IsCore t' (AccountView.ownerPtr o.collection) ∧
          SameKey t' (AccountView.dataPtr o.collection + 1) (AccountView.keyPtr o.authority) ∧
          (o.creators = 0 → Plain t' o.collection) ∧
          (∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) → s'.mem x = t'.mem x)) := by
  unfold openDrop at h
  obtain ⟨o, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, ho⟩ := openChecks_ok _ _ _ _ _ _ _ h1
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨collBump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨royalty, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  -- the check of the authority's address, and of the collection's
  obtain ⟨yes, sA, hauth, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h2
  obtain ⟨yesc, s1, hcoll, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h2
  -- the sweep
  obtain ⟨stray, s2, hstray, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := lamports_ok hstray
  obtain ⟨s2, hsweep, h⟩ := when_ok h
  -- the instruction's data and the five accounts
  obtain ⟨data, s3, ha, h⟩ := bind_ok h
  obtain ⟨dataLen, s4, hcd, h⟩ := bind_ok h
  obtain ⟨accs, s5, ha2, h⟩ := bind_ok h
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, t0, w4, h⟩ := bind_ok h
  -- the call to Metaplex Core
  obtain ⟨_, t, hcall, h⟩ := bind_ok h
  -- what it made
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨clen, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h1
  obtain ⟨k, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := readDataU8_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h1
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
  have ht1 : t = t1 := by
    rcases hplain with ⟨-, e⟩ | ⟨-, hp⟩
    · exact e
    · exact (checkPlain_ok hp).1
  subst ht1
  clear hplain h1
  -- the writes to the drop's account
  obtain ⟨_, c1, hc1, h⟩ := bind_ok h
  obtain ⟨_, cs, hcs, h⟩ := bind_ok h
  obtain ⟨_, c2, hc2, h⟩ := bind_ok h
  obtain ⟨_, cr, hcr, h⟩ := bind_ok h
  obtain ⟨_, c3, hc3, h⟩ := bind_ok h
  obtain ⟨_, c4, hm1, h⟩ := bind_ok h
  obtain ⟨_, c5, hm2, h⟩ := bind_ok h
  obtain ⟨_, c6, hb1, h⟩ := bind_ok h
  obtain ⟨_, c7, hb2, h⟩ := bind_ok h
  obtain ⟨_, c8, hb3, h⟩ := bind_ok h
  obtain ⟨_, d1, hL, h⟩ := bind_ok h
  obtain ⟨_, d2, hA, h⟩ := bind_ok h
  obtain ⟨_, d3, hB, h⟩ := bind_ok h
  obtain ⟨_, d4, h3, h⟩ := bind_ok h
  obtain ⟨_, d5, h4, h⟩ := bind_ok h
  obtain ⟨_, d6, h5, h⟩ := bind_ok h
  obtain ⟨_, d7, h6, h⟩ := bind_ok h
  refine ⟨o, ho, fun hs hmodel hix => ?_⟩
  have hlow := hs.low
  have hnl := ho.name_fits
  have hul := ho.uri_fits
  -- from the call to the end, only the drop's 560 bytes are written
  have hafter : ∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
      (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) → s'.mem x = t.mem x := by
    have hdn := dataPtr_toNat (A := o.drop) (by omega)
    clear hcall hsame hpl hck hcb hsb hauth hcoll hsweep ha hcd ha2 w0 w1 w2 w3 w4
    generalize AccountView.dataPtr o.drop = d at *
    have hd352 : d.toNat + 560 ≤ 2 ^ 64 := by omega
    have e48 : (d + offTreasury).toNat = d.toNat + 48 := by show (d + 48).toNat = _; aw
    have e288 : (d + offCreator).toNat = d.toNat + 288 := by show (d + 288).toNat = _; aw
    have e320 : (d + offRoot).toNat = d.toNat + 320 := by show (d + 320).toNat = _; aw
    have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
    have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
    have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
    have e352 : (d + offTreasury2).toNat = d.toNat + 352 := by show (d + 352).toNat = _; aw
    have e101 : (101 : UInt64).toNat = 101 := rfl
    have CS := memcpy_touch hcs (by rw [e352, e101]; omega)
    rw [e352, e101] at CS
    obtain ⟨C1, -⟩ := pubkeyCopy_run hc1 (by omega)
    obtain ⟨C2, -⟩ := pubkeyCopy_run hc2 (by omega)
    obtain ⟨CR, -⟩ := pubkeyCopy_run hcr (by omega)
    obtain ⟨C3, -⟩ := pubkeyCopy_run hc3 (by omega)
    have M1 := memcpy_touch hm1 (by omega)
    have M2 := memcpy_touch hm2 (by omega)
    rw [e48] at C1
    rw [e288] at C2
    rw [e320] at CR
    rw [e80] at C3
    rw [e112] at M1
    rw [e144] at M2
    have W : Touch t c5 d.toNat (d.toNat + 560) :=
      ((((((C1.mono (by omega) (by omega)).trans (CS.mono (by omega) (by omega))).trans
        (C2.mono (by omega) (by omega))).trans
        (CR.mono (by omega) (by omega))).trans (C3.mono (by omega) (by omega))).trans
        (M1.mono (by omega) (by omega))).trans (M2.mono (by omega) (by omega))
    have S1 : Touch c5 d3 d.toNat (d.toNat + 560) :=
      (((((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
        (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
        (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
          (by show (d + 10).toNat + 1 ≤ _; aw))).trans
        (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
          (by omega))
    have S2 : Touch d3 s' d.toNat (d.toNat + 560) :=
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
    exact ((W.trans S1).trans S2).frame
  clear hc1 hc2 hcr hc3 hm1 hm2 hb1 hb2 hb3 hL hA hB h3 h4 h5 h6 h
  -- where the accounts are: one after another, each ending before the next begins
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hroom := hs.room
  have hstack := hs.stack
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  -- the checks of the authority's address and of the collection's write only to the stack
  obtain ⟨asp, ah, afr⟩ := VerifyCollection.isDropAddress_twice_frame hauth hcoll (by omega)
  have hlam1 : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      s1.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => afr y (by omega)
  -- the sweep, if there is anything to sweep
  have P : s2.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s2.stackSp.toNat + 560 ∧
      s2.cpiHandler = s.cpiHandler ∧
      s2.readU64 (o.collection + ABI.accLamportsOffset) = 0 ∧
      (s2.readU64 (o.payer + ABI.accLamportsOffset)).toNat
        = (s.readU64 (o.payer + ABI.accLamportsOffset)).toNat
          + (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < o.collection.toNat + 72 ∨ o.collection.toNat + 80 ≤ x.toNat) →
        (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) → s2.mem x = s.mem x := by
    have ec := hlam1 o.collection (by omega) (by omega)
    have ep := hlam1 o.payer (by omega) (by omega)
    rcases hsweep with ⟨hz, rfl⟩ | ⟨-, hsw⟩
    · have hz0 : s1.readU64 (o.collection + ABI.accLamportsOffset) = 0 := by simpa using hz
      have hz' : (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat = 0 := by
        rw [← ec, hz0]; rfl
      exact ⟨by omega, by omega, ah, hz0, by rw [ep]; omega, fun x hx _ _ => afr x (by omega)⟩
    · obtain ⟨-, -, hc2, hp2, hsp2, hh2, hfr2⟩ := systemTransferSigned_moves hsw
        (hmodel.of_handler ah)
        (isSystem_of_frame ho.system (by omega) fun x h1 _ => afr x (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [ec] at hc2 hp2
      rw [ep] at hp2
      refine ⟨by omega, by omega, hh2.trans ah, UInt64.toNat_inj.mp (by rw [hc2]; show _ = 0; omega),
        hp2, fun x hx h1 h2 => (hfr2 x (by omega) h1 h2).trans (afr x (by omega))⟩
  obtain ⟨p1, p2, hh2, hzero, hpayer, hfr⟩ := P
  -- the instruction's data, which is written on the stack
  have hlt := s2.stackSp.toNat_lt
  obtain ⟨hdata, hsp3, hmem3, hh3⟩ := stackAlloc_ok (k := 352) ha (by decide) rfl (by omega)
  have hdl := hs.data_low
  have hda := hs.data_above
  have hsrc : (ixPtr + ixHeader + o.nameLen + o.uriLen).toNat
      = ixPtr.toNat + 352 + o.nameLen.toNat + o.uriLen.toNat := by
    show (ixPtr + 352 + o.nameLen + o.uriLen).toNat = _
    aw
  have hcl := ho.coll_name_fits
  have hcu := ho.coll_uri_fits
  have hcr := ho.creators_fit
  obtain ⟨hbytes, -, hlen349, hsp4, hfr4⟩ := VerifyCollection.collectionData_run data
    (ixPtr + ixHeader + o.nameLen + o.uriLen) o.collNameLen o.collUriLen o.creators dataLen _ s3 s4
    hcl hcu hcr (by omega) (by rw [hsrc]; omega) (Or.inr (by rw [hsrc]; omega)) hcd
  have hh4 := collectionData_handler hcd
  -- the five accounts
  obtain ⟨haccs, hsp5, hmem5, hh5⟩ := stackAlloc_ok (k := 40) ha2 (by decide) rfl
    (by rw [hsp4, hsp3]; omega)
  rw [hsp4, hsp3] at haccs
  have hA2 : accs.toNat + 40 ≤ 2 ^ 64 := by omega
  have T4 : Touch u4 t0 (accs.toNat + 32) (accs.toNat + 40) := storeU64_touch w4 (by aw) (by aw) hA2
  have T3 : Touch u3 t0 (accs.toNat + 24) (accs.toNat + 40) :=
    (storeU64_touch w3 (by aw) (by aw) hA2).trans (T4.mono (by omega) (by omega))
  have T2 : Touch u2 t0 (accs.toNat + 16) (accs.toNat + 40) :=
    (storeU64_touch w2 (by aw) (by aw) hA2).trans (T3.mono (by omega) (by omega))
  have T1 : Touch u1 t0 (accs.toNat + 8) (accs.toNat + 40) :=
    (storeU64_touch w1 (by aw) (by aw) hA2).trans (T2.mono (by omega) (by omega))
  have T0 : Touch s5 t0 accs.toNat (accs.toNat + 40) :=
    (storeU64_touch w0 (by aw) (by aw) hA2).trans (T1.mono (by omega) (by omega))
  have r0 : t0.readU64 (accs + 0) = o.coreProg :=
    (T1.readU64 (a := accs + 0) (by aw) (by aw)).trans (storeU64_read w0 (by aw))
  have r1 : t0.readU64 (accs + 8) = o.collection :=
    (T2.readU64 (a := accs + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  have r2 : t0.readU64 (accs + 16) = o.authority :=
    (T3.readU64 (a := accs + 16) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  have r3 : t0.readU64 (accs + 24) = o.payer :=
    (T4.readU64 (a := accs + 24) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  have r4 : t0.readU64 (accs + 32) = o.sysProg := storeU64_read w4 (by aw)
  -- all of that is below the stack pointer the sweep left
  have hup : ∀ y : UInt64, s2.stackSp.toNat ≤ y.toNat → t0.mem y = s2.mem y := by
    intro y hy
    rw [T0.frame y (by omega), hmem5, hfr4 y (by omega), hmem3]
  have hlam : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t0.readU64 (A + ABI.accLamportsOffset) = s2.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  -- what the data was made of is as it was in `s`: it is in the instruction's data, after the accounts
  have hin : ∀ (a : UInt64) (n : Nat), ixPtr.toNat ≤ a.toNat → a.toNat + n ≤ 2 ^ 64 →
      s3.readBytes a n = s.readBytes a n := fun a n h1 h2 =>
    VerifyNames.readBytes_eq_of_mem_eq h2 fun x g1 _ => by
      rw [hmem3]
      exact hfr x (by omega) (by omega) (by omega)
  rw [hin _ _ (by rw [hsrc]; omega) (by rw [hsrc]; omega),
    hin (ixPtr + ixHeader + o.nameLen + o.uriLen + o.collNameLen) _
      (by rw [UInt64.toNat_add, hsrc]; omega) (by rw [UInt64.toNat_add, hsrc]; omega),
    hin (ixPtr + ixHeader + o.nameLen + o.uriLen + o.collNameLen + o.collUriLen) _
      (by rw [UInt64.toNat_add, UInt64.toNat_add, hsrc]; omega)
      (by rw [UInt64.toNat_add, UInt64.toNat_add, hsrc]; omega)] at hbytes
  have hbt : t0.readBytes data dataLen.toNat = s4.readBytes data dataLen.toNat :=
    VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x g1 _ => by
      rw [T0.frame x (by omega), hmem5]
  refine ⟨t0, t, accs, data, dataLen, hcall, ?_, ⟨?_, ?_, by omega⟩, ⟨r0, r1, r2, r3, r4⟩,
    hbt.trans hbytes, hlen349, ?_, ?_, fun x hx h1 h2 => ?_, hck hcb, hsame hsb, hpl, hafter⟩
  · rw [T0.handler, hh5, hh4, hh3, hh2]
  · rw [T0.sp, hsp5]; omega
  · rw [T0.sp, hsp5]; omega
  · rw [hlam o.collection (by omega) (by omega)]; exact hzero
  · rw [hlam o.payer (by omega) (by omega)]; exact hpayer
  · exact (hup x (by omega)).trans (hfr x (by omega) h1 h2)

/-! ## An opening, end to end -/

/-- A Core collection's account data, as the model's `createCollection` makes it with no plugins: `5`
(a collection), its update authority's address, its name and its URI, each as a 32-bit length and its
bytes, and two 32-bit counts, of the assets ever minted into it and of those it holds now: none. -/
def collectionV1 (authority name uri : List UInt8) : List UInt8 :=
  [5] ++ authority ++ VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length ++ uri
    ++ [0, 0, 0, 0, 0, 0, 0, 0]

theorem collectionV1_length (authority name uri : List UInt8) (ha : authority.length = 32) :
    (collectionV1 authority name uri).length = 49 + name.length + uri.length := by
  simp only [collectionV1, List.length_append, List.length_cons, List.length_nil, VerifyNames.le32, ha]
  omega

/-- A collection "A" at "BC", whose update authority's address is 32 sevens. -/
example : collectionV1 (List.replicate 32 7) [0x41] [0x42, 0x43] =
    [5] ++ List.replicate 32 7 ++ [1, 0, 0, 0, 0x41, 2, 0, 0, 0, 0x42, 0x43, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- **What the model makes of a `CreateCollectionV1` with no plugins.** If the instruction's data is
`createCollectionV1` of a name and a URI with no royalty creators, the model's `collData` is `5`, the
update authority's 32 bytes, the name and the URI each with its length, and eight zeros. -/
theorem collData_plain {t : SvmState} {inv : CpiInvocation} {payer : CpiAccountInfo}
    {name uri : List UInt8} {royalty len : Nat}
    (hb : t.readBytes inv.dataPtr len = VerifyCollection.createCollectionV1 name uri royalty [])
    (hn : name.length < 2 ^ 32) (hu : uri.length < 2 ^ 32) :
    collData t.mem inv payer = [5] ++ CoreModel.bytes t.mem (collAuth t.mem inv payer) 32
      ++ (VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length ++ uri
        ++ [0, 0, 0, 0, 0, 0, 0, 0]) := by
  obtain ⟨d, hd⟩ : ∃ d, d = inv.dataPtr := ⟨_, rfl⟩
  rw [← hd] at hb
  have hcv : VerifyCollection.createCollectionV1 name uri royalty [] = ([1] ++
      (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)))) ++ [0] := by
    simp [VerifyCollection.createCollectionV1, List.append_assoc]
  rw [hcv] at hb
  obtain ⟨hb1, hlast⟩ := readBytes_split hb
  obtain ⟨-, hmid⟩ := readBytes_split hb1
  obtain ⟨hn4, hrest⟩ := readBytes_split hmid
  obtain ⟨-, hrest2⟩ := readBytes_split hrest
  obtain ⟨hu4, -⟩ := readBytes_split hrest2
  have elen : (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri))).length
      = 8 + name.length + uri.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
    omega
  replace hn4 : t.readBytes (d + 1) 4 = VerifyNames.le32 name.length := hn4
  replace hu4 : t.readBytes (d + 1 + UInt64.ofNat 4 + UInt64.ofNat name.length) 4
      = VerifyNames.le32 uri.length := hu4
  replace hmid : t.readBytes (d + 1) (8 + name.length + uri.length)
      = VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)) := by
    rw [← elen]
    exact hmid
  replace hlast : t.readBytes (d + UInt64.ofNat (9 + name.length + uri.length)) 1 = [0] := by
    have e : ([1] ++ (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)))).length
        = 9 + name.length + uri.length := by
      rw [List.length_append, elen]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [← e]
    exact hlast
  clear hb hb1 hrest hrest2
  have hnl : (t.readU32 (d + 1)).toNat = name.length := readU32_of_readBytes (by omega) hn4
  have hn64 : (memReadU32 t.mem (d + 1)).toUInt64.toNat = name.length := by
    rw [UInt32.toNat_toUInt64]
    exact hnl
  have haddr : d + 5 + (memReadU32 t.mem (d + 1)).toUInt64
      = d + 1 + UInt64.ofNat 4 + UInt64.ofNat name.length := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64]
    omega
  have hul : (t.readU32 (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toNat = uri.length := by
    rw [haddr]
    exact readU32_of_readBytes (by omega) hu4
  have hu64 : (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64.toNat
      = uri.length := by
    rw [UInt32.toNat_toUInt64]
    exact hul
  have hmidlen : (8 + (memReadU32 t.mem (d + 1)).toUInt64
      + (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64).toNat
      = 8 + name.length + uri.length := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, hn64, hu64]
    omega
  have hpl : d + 9 + (memReadU32 t.mem (d + 1)).toUInt64
      + (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64
      = d + UInt64.ofNat (9 + name.length + uri.length) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64, hu64]
    omega
  have hpl0 : t.mem (d + 9 + (memReadU32 t.mem (d + 1)).toUInt64
      + (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64) = 0 := by
    rw [hpl]
    have := readBytes_getD t (d + UInt64.ofNat (9 + name.length + uri.length)) 1 0 (by omega)
    rw [hlast, VerifyNames.add_ofNat_zero] at this
    exact this.symm
  have hm : CoreModel.bytes t.mem (d + 1) (8 + name.length + uri.length)
      = VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)) := by
    rw [bytes_eq_readBytes]
    exact hmid
  have hz : CoreModel.le64 0 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  unfold collData
  rw [← hd]
  simp only [hpl0, show ((0 : UInt8) == 1) = false from rfl, Bool.false_eq_true, ite_false, hmidlen,
    hm, hz, List.append_assoc]

/-- What an opening that goes through leaves, with Core as modelled: `s` is the state the opening
began in, `s'` the state it ended in, and `made` the data of the collection. -/
structure Opened (r : UInt64) (s s' : SvmState) (o : OpenArgs) (made : List UInt8) : Prop where
  /-- What the model's `createCollection` went through on. The collection's address had no data and
  was the System program's; and it held no lamports when Core was called, the opening having sent the
  payer whatever was there (`LeanDrop.VerifyPayment.openDrop_sweeps_the_collection`). -/
  collection_was_new : s.readU64 (o.collection + ABI.accDataLenOffset) = 0 ∧
    IsSystem s (AccountView.ownerPtr o.collection)
  /-- The collection is Core's. -/
  owner : IsCore s' (AccountView.ownerPtr o.collection)
  /-- Its data is as long as `made`, -/
  len : (s'.readU64 (o.collection + ABI.accDataLenOffset)).toNat = made.length
  /-- and is `made`. -/
  data : s'.readBytes (AccountView.dataPtr o.collection) made.length = made
  /-- The collection holds the rent of that many bytes. -/
  collection_lamports : s'.readU64 (o.collection + ABI.accLamportsOffset)
    = CoreModel.rent r made.length.toUInt64
  /-- The payer has what it had and what was at the collection's address, less that rent. -/
  payer_lamports : (s'.readU64 (o.payer + ABI.accLamportsOffset)).toNat
      + (CoreModel.rent r made.length.toUInt64).toNat
    = (s.readU64 (o.payer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat
  /-- And from the stack pointer up, which is all six accounts and the instruction's data, an opening
  changes only: the collection's owner, lamports, length and data; the payer's lamports; and the 560
  bytes of the drop's data. -/
  rest : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    (x.toNat < o.collection.toNat + 40 ∨ o.collection.toNat + 88 + made.length ≤ x.toNat) →
    (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) →
    (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
      (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) → s'.mem x = s.mem x

/-- What is assumed of the machine an opening runs on, beside `OpenSetting`, to follow it through its
call to Metaplex Core. These are about the machine, not about Core. -/
structure OpenCallSetting (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) : Prop where
  /-- room on the stack for the 456 bytes the call to Metaplex Core takes, after the 952 an opening
  takes before it (`OpenSetting.room`) -/
  room : 1408 ≤ s.stackSp.toNat
  /-- the System program's account has no more data than Solana allows (`OpenSetting.sizes` says so
  of the three accounts before it), so that the entry of Core's program, which comes after it, is
  where it should be and does not wrap around `2^64` -/
  sys_size : lenOf s o.sysProg ≤ 10485760
  /-- the instruction's data is after its accounts, as Solana lays the input out: so the collection's
  name and URI are not where the sweep of the collection's address writes -/
  data_after : o.coreProg.toNat ≤ ixPtr.toNat

/-- `openDrop_makes`, taking of the input only the one case of `DistinctAccounts` its proof uses: that
the authority account's address is not the payer's. The model, as Core does, finds the payer among
the accounts it was given by its address, and the authority's entry is given to it before the
payer's: if it held the payer's address the model would take the collection's rent from it.
`openDrop_makes` is this with that case had from the general assumption
(`LeanDrop.VerifyChecks.OpenChecked.authority_is_not_the_payer`). -/
theorem openDrop_makes_where_the_authority_is_not_the_payer (r : UInt64) (a0 : AccountView)
    (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s → CoreModelled r s →
        ¬ SameKey s (AccountView.keyPtr o.authority) (AccountView.keyPtr o.payer) →
        ∀ tail : List UInt8, tail.length ≤ 10000 →
        (∀ (t : SvmState) (inv : CpiInvocation) (payer : CpiAccountInfo) (len : Nat),
          t.readBytes inv.dataPtr len = VerifyCollection.createCollectionV1 (collName s o ixPtr)
            (collUri s o ixPtr) (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr) →
          collData t.mem inv payer
            = [5] ++ CoreModel.bytes t.mem (collAuth t.mem inv payer) 32 ++ tail) →
        Opened r s s' o ([5] ++ s.readBytes (AccountView.keyPtr o.authority) 32 ++ tail)) := by
  obtain ⟨o, ho, hrun⟩ := openDrop_around_its_call a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hcm hdist tail htl htail => ?_⟩
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hstack := hs.stack
  have hroom := hcs.room
  have hixa := hcs.data_after
  have hlt := s.stackSp.toNat_lt
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  obtain ⟨t, t', accs, data, dataLen, hcall, hh, ⟨sp1, sp2, sp3⟩, ⟨r0, r1, r2, r3, r4⟩, hbytes, hdl,
    hzero, hpayer, hfr, -, hsame, -, hafter⟩ := hrun hs hsys (by omega)
  have hfri : ∀ (p : UInt64) (i : Nat), s.stackSp.toNat ≤ p.toNat → p.toNat + i < 2 ^ 64 →
      (p.toNat + i < o.collection.toNat + 72 ∨ o.collection.toNat + 80 ≤ p.toNat) →
      (p.toNat + i < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ p.toNat) →
      t.mem (p + UInt64.ofNat i) = s.mem (p + UInt64.ofNat i) := by
    intro p i h1 h2 h3 h4
    have e := VerifyNames.toNat_add_ofNat p i h2
    exact hfr _ (by omega) (by omega) (by omega)
  -- the instruction's data begins with a 1
  have hpos : 0 < dataLen.toNat := by
    have hl := congrArg List.length hbytes
    rw [VerifyNames.readBytes_length, VerifyCollection.createCollectionV1_length] at hl
    omega
  have hd0 : t.mem data = 1 := by
    have h0 := readBytes_getD t data dataLen.toNat 0 hpos
    rw [hbytes, VerifyNames.add_ofNat_zero] at h0
    rw [← h0]
    rfl
  have hdl0 : dataLen ≠ 0 := by
    intro h0
    rw [h0] at hpos
    exact absurd hpos (by decide)
  -- the call to Core
  obtain ⟨auth, hal, -, -, CM⟩ := coreCreateCollectionSigned_made (r := r) (o := o) (tail := tail)
    hcall (hcm.of_handler hh) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    r0 r1 r2 r3 r4 (by omega) hd0 hdl0
    (fun t2 inv payer hfr2 hdp => htail t2 inv payer dataLen.toNat (by
      rw [hdp, ← hbytes]
      exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x g1 _ => hfr2 x (by omega)))
    htl
    (isCore_of_bytes (p := o.coreProg + 8) (q := o.coreProg + 8)
      (fun i hi => hfri _ i (by aw) (by aw) (by aw) (by aw)) ho.core)
    (fun hk => hdist ((sameKey_congr (s := s) (t := t) (p := o.authority + 8) (q := o.payer + 8)
      (by aw) (by aw)
      (fun x h1 h2 => hfr x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw))
      (fun x h1 h2 => hfr x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw))).mp hk))
  have hmlen : ([5] ++ auth ++ tail).length = 33 + tail.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hal]
  obtain ⟨⟨-, wlen, wsys⟩, wpaid, mowner, mlen, mdata, mlam, mpayer, mframe⟩ := CM
  have hdC := dataPtr_toNat (A := o.collection) (by omega)
  have hdD := dataPtr_toNat (A := o.drop) (by omega)
  -- the update authority the model wrote is the authority account's address: the opening checked
  have hd1 := (readBytes_split mdata).1
  have hd2 := (readBytes_split hd1).2
  rw [hal] at hd2
  have hauthS : auth = s.readBytes (AccountView.keyPtr o.authority) 32 := by
    rw [← hd2]
    refine Eq.trans (sameKey_bytes hsame) ?_
    exact VerifyNames.readBytes_eq_of_mem_eq (a := o.authority + 8) (by aw) fun x h1 h2 =>
      (mframe x (by revert h1; aw) (by rw [hmlen]; revert h1; aw) (by revert h1 h2; aw)).trans
        (hfr x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw))
  subst hauthS
  -- from the call to the end of the opening, nothing of these changes
  have hend : ∀ x : UInt64, (x.toNat < o.drop.toNat + 88 ∨ o.drop.toNat + 648 ≤ x.toNat) →
      s'.mem x = t'.mem x := fun x hx => hafter x (by omega)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← wlen]
    exact (readU64_congr (by aw) fun x h1 h2 =>
      hfr x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)).symm
  · exact isSystem_congr (s := s) (t := t) (p := o.collection + 40) (by aw)
      (fun x h1 h2 => hfr x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)) wsys
  · exact isCore_of_bytes (s := s') (t := t') (p := o.collection + 40) (q := o.collection + 40)
      (fun i hi => hend _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)) mowner
  · have e : s'.readU64 (o.collection + ABI.accDataLenOffset)
        = t'.readU64 (o.collection + ABI.accDataLenOffset) :=
      readU64_congr (by aw) fun x h1 h2 => hend x (by revert h1 h2; aw)
    rw [e, mlen, hmlen]
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    omega
  · refine Eq.trans (VerifyNames.readBytes_eq_of_mem_eq (a := o.collection + 88) ?_
      fun x h1 h2 => hend x (by revert h1; aw)) mdata
    rw [hmlen]
    aw
  · rw [← mlam]
    exact lamports_congr (by omega) fun x h1 h2 => hend x (by omega)
  · have e1 : s'.readU64 (o.payer + ABI.accLamportsOffset)
        = t'.readU64 (o.payer + ABI.accLamportsOffset) :=
      lamports_congr (by omega) fun x h1 h2 => hend x (by omega)
    have e2 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr wpaid)
    rw [e1, mpayer, e2]
    omega
  · intro x hx h1 h2 h3
    exact (hafter x h3).trans ((mframe x (by omega) h1 h2).trans (hfr x hx (by omega) h2))

/-- **An opening, end to end, with Core as modelled, for any data the model makes.** `tail` is what
the model's `createCollection` puts after `5` and the update authority's address when the
instruction's data is `createCollectionV1` of the name, the URI and the creators this opening was
given and of its royalty (`htail`). Then an opening that goes through left `Opened` of `5`, the
authority account's address and `tail`. `openDrop_makes_the_collection` is this for an opening with
no royalty creators.

Of the input it assumes `DistinctAccounts`, of the opening's six accounts: that no two full entries
hold the same address, which is so of every input Solana gives a program and which lean-svm's memory
does not enforce (`LeanDrop.VerifyChecks.DistinctAccounts`). -/
theorem openDrop_makes (r : UInt64) (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s → CoreModelled r s →
        DistinctAccounts s a0 6 →
        ∀ tail : List UInt8, tail.length ≤ 10000 →
        (∀ (t : SvmState) (inv : CpiInvocation) (payer : CpiAccountInfo) (len : Nat),
          t.readBytes inv.dataPtr len = VerifyCollection.createCollectionV1 (collName s o ixPtr)
            (collUri s o ixPtr) (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr) →
          collData t.mem inv payer
            = [5] ++ CoreModel.bytes t.mem (collAuth t.mem inv payer) 32 ++ tail) →
        Opened r s s' o ([5] ++ s.readBytes (AccountView.keyPtr o.authority) 32 ++ tail)) := by
  obtain ⟨o, ho, hmk⟩ :=
    openDrop_makes_where_the_authority_is_not_the_payer r a0 progId ixPtr ixLen s s' h
  exact ⟨o, ho, fun hs hcs hsys hcm hdist =>
    hmk hs hcs hsys hcm (ho.authority_is_not_the_payer hdist)⟩

/-- **An opening, end to end, with Core as modelled.** On the machine an opening runs on
(`OpenSetting`, and `OpenCallSetting` for its call to Core), with the System program as lean-svm
models it and Metaplex Core as `LeanDrop.CoreModel` models it (`CoreModelled`), an opening with no
royalty creators that goes through passed its checks and left (`Opened`), in the state `s'` it ends
in and against the state `s` it began in:

* the collection's account Core's, its data `[5] ++ the authority account's address ++ the name ++
  the URI ++ eight zeros`, each of the two a 32-bit length and its bytes (`collectionV1`): a
  collection whose update authority is the account the opening was given as the drop's authority,
  with the name and the URI the opening was given, nothing minted and nothing held, and no plugins;
  and its length the length of that, `49` and the two strings;
* the collection holding the rent of that many bytes, and the payer what it had and what was at the
  collection's address, less that rent, as numbers with no subtraction;
* and every other byte from the stack pointer up, which is all six accounts and the instruction's
  data, as it was, but for the 560 bytes of the drop's own data, which an opening writes
  (`LeanDrop.VerifyWrites.openDrop_ok`).

It also says what the model went through on, which is so of every such opening that goes through
under it: the collection's address had no data and was the System program's.

One thing is assumed beside the machine and the models: `DistinctAccounts`, of the opening's six
accounts, that no two full entries of its input hold the same address. On Solana none do (the runtime
writes an account named twice in full once, and an opening's checks refuse the mark it leaves in
place of the second); in lean-svm's machine two entries can, and the model, as Core does, finds the
payer among the accounts it was given by its address. What is used of it is one case, that the
payer's address is not the authority's
(`LeanDrop.VerifyChecks.OpenChecked.authority_is_not_the_payer`): the authority's entry comes before
the payer's, so if it held the payer's address the model would take the collection's rent from it.

The model takes the update authority to be the payer when the authority account's own address is
Core's. That is not assumed away: after its call an opening checks that the collection's update
authority is the authority account's address, so the 32 bytes are that address either way.

This is about Core *as modelled*, and about an opening that goes through: it says what such an
opening left, not that an opening goes through. -/
theorem openDrop_makes_the_collection (r : UInt64) (a0 : AccountView) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s → CoreModelled r s →
        DistinctAccounts s a0 6 →
        o.creators = 0 →
        Opened r s s' o (collectionV1 (s.readBytes (AccountView.keyPtr o.authority) 32)
          (collName s o ixPtr) (collUri s o ixPtr))) := by
  obtain ⟨o, ho, hmk⟩ := openDrop_makes r a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hcm hdist hz => ?_⟩
  have hcr : collCreators s o ixPtr = [] := by
    unfold collCreators
    rw [hz]
    rfl
  have hnl : (collName s o ixPtr).length = o.collNameLen.toNat := VerifyNames.readBytes_length ..
  have hul : (collUri s o ixPtr).length = o.collUriLen.toNat := VerifyNames.readBytes_length ..
  have hcn := ho.coll_name_fits
  have hcu := ho.coll_uri_fits
  have key := hmk hs hcs hsys hcm hdist
    (VerifyNames.le32 (collName s o ixPtr).length ++ collName s o ixPtr
      ++ VerifyNames.le32 (collUri s o ixPtr).length ++ collUri s o ixPtr ++ [0, 0, 0, 0, 0, 0, 0, 0])
    (by
      simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
      omega)
    (fun t inv payer len hb => collData_plain (by rw [hcr] at hb; exact hb) (by omega) (by omega))
  have e : [5] ++ s.readBytes (AccountView.keyPtr o.authority) 32
      ++ (VerifyNames.le32 (collName s o ixPtr).length ++ collName s o ixPtr
        ++ VerifyNames.le32 (collUri s o ixPtr).length ++ collUri s o ixPtr ++ [0, 0, 0, 0, 0, 0, 0, 0])
      = collectionV1 (s.readBytes (AccountView.keyPtr o.authority) 32) (collName s o ixPtr)
        (collUri s o ixPtr) := by
    simp only [collectionV1, List.append_assoc]
  rw [e] at key
  exact key

/-! ## An opening with royalties -/

/-- What Core keeps after a collection's own data when it has the one plugin an opening with royalty
creators asks for, as the model's `createCollection` builds it. `base` is how long the collection's
own data is. First Core's header: `3`, and where the registry is, as 64 bits. Then the plugin as the
instruction gave it, at `base + 9`: `0` (Royalties), the royalty in hundredths of a percent as 16
bits, the creators as a 32-bit count and their bytes (33 each: an address and a share), and `0` for no
rule set. Then the registry: `4`; one entry, which is `0` (Royalties), `0` (an authority that is no
one) and where the plugin is, as 64 bits; and no entries of the other kind. -/
def royaltiesSection (base royalty : Nat) (creators : List UInt8) : List UInt8 :=
  [3] ++ CoreModel.le64 (base + 9 + 8 + creators.length).toUInt64
    ++ ([0] ++ VerifyCollection.le16 royalty ++ VerifyNames.le32 (creators.length / 33) ++ creators
      ++ [0])
    ++ [4] ++ [1, 0, 0, 0] ++ [0, 0] ++ CoreModel.le64 (base + 9).toUInt64 ++ [0, 0, 0, 0]

/-- After a collection of 52 bytes ("A" at "BC"), royalties of 5% (500 hundredths of a percent,
`0x01f4`), all of them to one creator whose address is 32 sevens: the plugin is at byte 61 and the
registry at byte 102. -/
example : royaltiesSection 52 500 (List.replicate 32 7 ++ [100]) =
    [3, 102, 0, 0, 0, 0, 0, 0, 0] ++ [0, 0xf4, 0x01, 1, 0, 0, 0] ++ List.replicate 32 7 ++ [100, 0]
      ++ [4, 1, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

theorem royaltiesSection_length (base royalty : Nat) (creators : List UInt8) :
    (royaltiesSection base royalty creators).length = 36 + creators.length := by
  simp only [royaltiesSection, List.length_append, List.length_cons, List.length_nil,
    VerifyNames.le32, VerifyCollection.le16, le64_length]
  omega

/-- A Core collection's account data, as the model's `createCollection` makes it with a `Royalties`
plugin: the collection as it is with no plugins (`collectionV1`), and after it the plugin and Core's
record of it (`royaltiesSection`). -/
def collectionWithRoyalties (authority name uri : List UInt8) (royalty : Nat)
    (creators : List UInt8) : List UInt8 :=
  collectionV1 authority name uri
    ++ royaltiesSection (collectionV1 authority name uri).length royalty creators

/-- **What the model makes of a `CreateCollectionV1` with royalties.** If the instruction's data is
`createCollectionV1` of a name, a URI and the bytes of `k` royalty creators, `k` not 0, the model's
`collData` is `5`, the update authority's 32 bytes, the name and the URI each with its length, eight
zeros, and `royaltiesSection`. -/
theorem collData_royalties {t : SvmState} {inv : CpiInvocation} {payer : CpiAccountInfo}
    {name uri creators : List UInt8} {royalty len k : Nat}
    (hb : t.readBytes inv.dataPtr len
      = VerifyCollection.createCollectionV1 name uri royalty creators)
    (hn : name.length < 2 ^ 32) (hu : uri.length < 2 ^ 32)
    (hk : creators.length = k * 33) (hk0 : 0 < k) (hk1 : k < 2 ^ 24) :
    collData t.mem inv payer = [5] ++ CoreModel.bytes t.mem (collAuth t.mem inv payer) 32
      ++ (VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length ++ uri
        ++ [0, 0, 0, 0, 0, 0, 0, 0]
        ++ royaltiesSection (49 + name.length + uri.length) royalty creators) := by
  obtain ⟨d, hd⟩ : ∃ d, d = inv.dataPtr := ⟨_, rfl⟩
  rw [← hd] at hb
  have hne : creators ≠ [] := by
    intro h0
    rw [h0] at hk
    simp only [List.length_nil] at hk
    omega
  have hdiv : creators.length / 33 = k := by rw [hk]; omega
  obtain ⟨plug, hplugdef⟩ : ∃ p, p = [0] ++ VerifyCollection.le16 royalty
      ++ (VerifyNames.le32 k ++ (creators ++ [0])) := ⟨_, rfl⟩
  have hpluglen : plug.length = 8 + 33 * k := by
    rw [hplugdef]
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32,
      VerifyCollection.le16, hk]
    omega
  have hcv : VerifyCollection.createCollectionV1 name uri royalty creators = (([1] ++
      (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri))))
        ++ [1, 1, 0, 0, 0]) ++ (plug ++ [1, 0]) := by
    rw [hplugdef]
    simp [VerifyCollection.createCollectionV1, hne, hdiv, List.append_assoc]
  rw [hcv] at hb
  have elen : (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri))).length
      = 8 + name.length + uri.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
    omega
  have elen1 : ([1] ++ (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)))).length
      = 9 + name.length + uri.length := by
    rw [List.length_append, elen]
    simp only [List.length_cons, List.length_nil]
    omega
  obtain ⟨hfront, hback⟩ := readBytes_split hb
  obtain ⟨hb1, hone⟩ := readBytes_split hfront
  obtain ⟨hplug, -⟩ := readBytes_split hback
  obtain ⟨-, hmid⟩ := readBytes_split hb1
  obtain ⟨hn4, hrest⟩ := readBytes_split hmid
  obtain ⟨-, hrest2⟩ := readBytes_split hrest
  obtain ⟨hu4, -⟩ := readBytes_split hrest2
  replace hn4 : t.readBytes (d + 1) 4 = VerifyNames.le32 name.length := hn4
  replace hu4 : t.readBytes (d + 1 + UInt64.ofNat 4 + UInt64.ofNat name.length) 4
      = VerifyNames.le32 uri.length := hu4
  replace hmid : t.readBytes (d + 1) (8 + name.length + uri.length)
      = VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)) := by
    rw [← elen]
    exact hmid
  replace hone : t.readBytes (d + UInt64.ofNat (9 + name.length + uri.length)) 5 = [1, 1, 0, 0, 0] := by
    rw [← elen1]
    exact hone
  replace hplug : t.readBytes (d + UInt64.ofNat (14 + name.length + uri.length)) (8 + 33 * k) = plug := by
    have e : (([1] ++ (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri))))
        ++ [1, 1, 0, 0, 0]).length = 14 + name.length + uri.length := by
      rw [List.length_append, elen1]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [← e, ← hpluglen]
    exact hplug
  clear hb hfront hback hb1 hrest hrest2
  -- the count of creators, inside the plugin
  have hk4 : t.readBytes (d + UInt64.ofNat (14 + name.length + uri.length) + UInt64.ofNat 3) 4
      = VerifyNames.le32 k := by
    have hp := hplug
    rw [hplugdef, ← hpluglen, hplugdef] at hp
    obtain ⟨-, hp2⟩ := readBytes_split hp
    exact (readBytes_split hp2).1
  have hnl : (t.readU32 (d + 1)).toNat = name.length := readU32_of_readBytes (by omega) hn4
  have hn64 : (memReadU32 t.mem (d + 1)).toUInt64.toNat = name.length := by
    rw [UInt32.toNat_toUInt64]
    exact hnl
  have haddr : d + 5 + (memReadU32 t.mem (d + 1)).toUInt64
      = d + 1 + UInt64.ofNat 4 + UInt64.ofNat name.length := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64]
    omega
  have hul : (t.readU32 (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toNat = uri.length := by
    rw [haddr]
    exact readU32_of_readBytes (by omega) hu4
  have hu64 : (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64.toNat
      = uri.length := by
    rw [UInt32.toNat_toUInt64]
    exact hul
  have hmidlen : (8 + (memReadU32 t.mem (d + 1)).toUInt64
      + (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64).toNat
      = 8 + name.length + uri.length := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, hn64, hu64]
    omega
  -- where the plugins begin
  obtain ⟨pl, hpldef⟩ : ∃ pl, pl = d + 9 + (memReadU32 t.mem (d + 1)).toUInt64
      + (memReadU32 t.mem (d + 5 + (memReadU32 t.mem (d + 1)).toUInt64)).toUInt64 := ⟨_, rfl⟩
  have hpl : pl = d + UInt64.ofNat (9 + name.length + uri.length) := by
    rw [hpldef]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64, hu64]
    omega
  have hpl5 : pl + 5 = d + UInt64.ofNat (14 + name.length + uri.length) := by
    rw [hpl]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
    omega
  have hpl8 : pl + 8 = d + UInt64.ofNat (14 + name.length + uri.length) + UInt64.ofNat 3 := by
    rw [hpl]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat']
    omega
  have hpl1 : (t.mem pl == 1) = true := by
    rw [hpl]
    have := readBytes_getD t (d + UInt64.ofNat (9 + name.length + uri.length)) 5 0 (by omega)
    rw [hone, VerifyNames.add_ofNat_zero] at this
    rw [← this]
    rfl
  have hk64 : (memReadU32 t.mem (pl + 8)).toUInt64.toNat = k := by
    rw [UInt32.toNat_toUInt64, hpl8]
    exact readU32_of_readBytes (by omega) hk4
  have hplen : (8 + 33 * (memReadU32 t.mem (pl + 8)).toUInt64).toNat = 8 + 33 * k := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, hk64]
    omega
  have hm : CoreModel.bytes t.mem (d + 1) (8 + name.length + uri.length)
      = VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)) := by
    rw [bytes_eq_readBytes]
    exact hmid
  have hpb : CoreModel.bytes t.mem (pl + 5) (8 + 33 * k) = plug := by
    rw [bytes_eq_readBytes, hpl5]
    exact hplug
  have hz : CoreModel.le64 0 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
  have h1 : CoreModel.le32 1 = [1, 0, 0, 0] := by decide
  have h0 : CoreModel.le32 0 = [0, 0, 0, 0] := by decide
  -- the collection's own data, and how long it is
  obtain ⟨base, hbase⟩ : ∃ b, b = [5] ++ CoreModel.bytes t.mem (collAuth t.mem inv payer) 32
      ++ (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ uri)))
      ++ [0, 0, 0, 0, 0, 0, 0, 0] := ⟨_, rfl⟩
  have hbl : base.length = 49 + name.length + uri.length := by
    rw [hbase]
    simp only [List.length_append, List.length_cons, List.length_nil, bytes_length, elen]
    omega
  have hreg : (49 + name.length + uri.length + 9).toUInt64 + 8
        + 33 * (memReadU32 t.mem (pl + 8)).toUInt64
      = (49 + name.length + uri.length + 9 + 8 + creators.length).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat,
      UInt64.toNat_ofNat', hk64, hk]
    omega
  have hpv : base.length.toUInt64 + 9 = (49 + name.length + uri.length + 9).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp only [Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hbl]
    omega
  unfold collData
  rw [← hd]
  simp only [← hpldef, hpl1, ↓reduceIte, hmidlen, hm, hz, ← hbase, hpv, hreg, hplen, hpb, h1, h0]
  rw [hbase, hplugdef]
  simp only [royaltiesSection, hdiv, List.append_assoc]

theorem collectionWithRoyalties_length (authority name uri : List UInt8) (royalty : Nat)
    (creators : List UInt8) (ha : authority.length = 32) :
    (collectionWithRoyalties authority name uri royalty creators).length
      = 85 + name.length + uri.length + creators.length := by
  unfold collectionWithRoyalties
  rw [List.length_append, royaltiesSection_length, collectionV1_length _ _ _ ha]
  omega

/-- **An opening with royalties, end to end, with Core as modelled.** Under what
`openDrop_makes_the_collection` assumes, an opening that names royalty creators and goes through left
(`Opened`) the collection's account Core's, its data the collection as it is with no plugins
(`collectionV1`: `5`, the authority account's address, the name, the URI and eight zeros) and after
it the `Royalties` plugin and Core's record of it, exactly as the model's `createCollection` builds
them (`royaltiesSection`, `collectionWithRoyalties`): Core's header, `3` and where the registry is;
the plugin as the opening asked for it, which is `0`, the royalty the opening was given, the creators
it was given with their count, and `0` for no rule set; and the registry, `4`, one entry (Royalties,
an authority that is no one, where the plugin is) and none of the other kind. Its length is the
length of that (`collectionWithRoyalties_length`: 85, the two strings, and 33 for each creator); it
holds the rent of that many bytes, which the payer paid; and nothing else changed, as in
`openDrop_makes_the_collection`.

The offsets are written as the model writes them, with `LeanDrop.CoreModel.le64`.

This is about Core *as modelled*, and about an opening that goes through. The model goes through
only for creators Core accepts (shares that add up to 100, no creator twice, at most 100% in all);
nothing here says what those are of the opening's creators beyond their bytes. -/
theorem openDrop_makes_the_collection_with_royalties (r : UInt64) (a0 : AccountView)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s → CoreModelled r s →
        DistinctAccounts s a0 6 →
        o.creators ≠ 0 →
        Opened r s s' o (collectionWithRoyalties (s.readBytes (AccountView.keyPtr o.authority) 32)
          (collName s o ixPtr) (collUri s o ixPtr) (s.readU16 (ixPtr + ixRoyalty)).toNat
          (collCreators s o ixPtr))) := by
  obtain ⟨o, ho, hmk⟩ := openDrop_makes r a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hcm hdist hz => ?_⟩
  have hcl : (collCreators s o ixPtr).length = o.creators.toNat * 33 :=
    VerifyNames.readBytes_length ..
  have hk0 : 0 < o.creators.toNat :=
    Nat.pos_of_ne_zero fun h0 => hz ((toNat_eq_zero_iff _).mp h0)
  have hcf := ho.creators_fit
  have hnl : (collName s o ixPtr).length = o.collNameLen.toNat := VerifyNames.readBytes_length ..
  have hul : (collUri s o ixPtr).length = o.collUriLen.toNat := VerifyNames.readBytes_length ..
  have hcn := ho.coll_name_fits
  have hcu := ho.coll_uri_fits
  have key := hmk hs hcs hsys hcm hdist
    (VerifyNames.le32 (collName s o ixPtr).length ++ collName s o ixPtr
      ++ VerifyNames.le32 (collUri s o ixPtr).length ++ collUri s o ixPtr ++ [0, 0, 0, 0, 0, 0, 0, 0]
      ++ royaltiesSection (49 + (collName s o ixPtr).length + (collUri s o ixPtr).length)
        (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr))
    (by
      simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32,
        royaltiesSection_length]
      omega)
    (fun t inv payer len hb => collData_royalties hb (by omega) (by omega) hcl hk0 (by omega))
  have e : [5] ++ s.readBytes (AccountView.keyPtr o.authority) 32
      ++ (VerifyNames.le32 (collName s o ixPtr).length ++ collName s o ixPtr
        ++ VerifyNames.le32 (collUri s o ixPtr).length ++ collUri s o ixPtr ++ [0, 0, 0, 0, 0, 0, 0, 0]
        ++ royaltiesSection (49 + (collName s o ixPtr).length + (collUri s o ixPtr).length)
          (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr))
      = collectionWithRoyalties (s.readBytes (AccountView.keyPtr o.authority) 32)
        (collName s o ixPtr) (collUri s o ixPtr) (s.readU16 (ixPtr + ixRoyalty)).toNat
        (collCreators s o ixPtr) := by
    unfold collectionWithRoyalties
    rw [collectionV1_length _ _ _ (VerifyNames.readBytes_length ..)]
    simp only [collectionV1, List.append_assoc]
  rw [e] at key
  exact key

/-! ## That a collection has room for its counts, as an invariant

`claim_makes_the_nft` takes `CollectionFits` of the state a claim begins in. It is not an assumption
about a drop's collection but something the program's instructions leave so and keep so, with Core
as modelled: an opening leaves it so (`openDrop_leaves_room_for_the_counts`, and with royalties
`openDrop_with_royalties_leaves_room_for_the_counts`), a claim keeps it
(`claim_counts_with_the_collection`), and so does a handing back
(`handBack_keeps_room_for_the_counts`). As everywhere in this file these are about instructions that
go through, and about Core as modelled; what other instructions of Core's do to a collection between
them is not covered. -/

/-- A collection that has room for its counts keeps them after its name and its URI and within its
data. -/
theorem CollectionFits.counts_within {s : SvmState} {C : AccountView} (h : CollectionFits s C)
    (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64) :
    C.toNat + 129 ≤ (collCounts s (AccountView.dataPtr C)).toNat ∧
      (collCounts s (AccountView.dataPtr C)).toNat + 8 ≤ C.toNat + 88 + lenOf s C := by
  have hdp := dataPtr_toNat (A := C) (by omega)
  have h' : 49 + (s.readU32 (AccountView.dataPtr C + 33)).toNat
      + (s.readU32 (AccountView.dataPtr C + 37
          + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat ≤ lenOf s C := h
  unfold collCounts
  constructor <;> aw'

/-- A collection that has room for its counts still has, and keeps them in the same place, in a state
where the length of its data, and its data from its name's length up to its counts, are as they
were: what is before them, the update authority among it, may have changed. -/
theorem CollectionFits.of_lengths {s t : SvmState} {C : AccountView} (h : CollectionFits s C)
    (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64)
    (hfr : ∀ x : UInt64, (C.toNat + 80 ≤ x.toNat ∧ x.toNat < C.toNat + 88) ∨
      (C.toNat + 121 ≤ x.toNat ∧ x.toNat < (collCounts s (AccountView.dataPtr C)).toNat) →
      t.mem x = s.mem x) :
    CollectionFits t C ∧
      collCounts t (AccountView.dataPtr C) = collCounts s (AccountView.dataPtr C) := by
  have hdp := dataPtr_toNat (A := C) (by omega)
  have h' : 49 + (s.readU32 (AccountView.dataPtr C + 33)).toNat
      + (s.readU32 (AccountView.dataPtr C + 37
          + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat ≤ lenOf s C := h
  have hcN : (collCounts s (AccountView.dataPtr C)).toNat = C.toNat + 129
      + (s.readU32 (AccountView.dataPtr C + 33)).toNat
      + (s.readU32 (AccountView.dataPtr C + 37
          + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat := by
    unfold collCounts
    aw'
  have e33 : t.readU32 (AccountView.dataPtr C + 33) = s.readU32 (AccountView.dataPtr C + 33) :=
    readU32_congr (by aw) fun x h1 h2 => hfr x (Or.inr ⟨by revert h1; aw, by revert h2; aw⟩)
  have ecu : t.readU32 (AccountView.dataPtr C + 37
        + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)
      = s.readU32 (AccountView.dataPtr C + 37 + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64) :=
    readU32_congr (by aw') fun x h1 h2 => hfr x (Or.inr ⟨by revert h1; aw', by revert h2; aw'⟩)
  have elen : t.readU64 (C + ABI.accDataLenOffset) = s.readU64 (C + ABI.accDataLenOffset) :=
    readU64_congr (by aw) fun x h1 h2 => hfr x (Or.inl ⟨by revert h1; aw, by revert h2; aw⟩)
  refine ⟨?_, ?_⟩
  · unfold CollectionFits
    rw [e33, ecu, elen]
    exact h
  · unfold collCounts
    rw [e33, ecu]

/-- **An account whose data begins as a collection's does has room for its counts.** The account's
data is `collectionV1 auth name uri` and then anything (`tail`: nothing, or Core's plugins), and its
length is the length of that. The authority is an address, 32 bytes; and the name and the URI are
shorter than `2^32` bytes, so that the 32 bits a collection keeps each length in hold it. -/
theorem collectionFits_of_data {s : SvmState} {C : AccountView} {auth name uri tail : List UInt8}
    (hauth : auth.length = 32) (hn : name.length < 2 ^ 32) (hu : uri.length < 2 ^ 32)
    (hlen : lenOf s C = (collectionV1 auth name uri ++ tail).length)
    (hdata : s.readBytes (AccountView.dataPtr C) (collectionV1 auth name uri ++ tail).length
      = collectionV1 auth name uri ++ tail) : CollectionFits s C := by
  have hL : (collectionV1 auth name uri ++ tail).length
      = 49 + name.length + uri.length + tail.length := by
    simp only [collectionV1, List.length_append, List.length_cons, List.length_nil, VerifyNames.le32,
      hauth]
    omega
  have hcv : collectionV1 auth name uri ++ tail = ([5] ++ auth) ++ (VerifyNames.le32 name.length ++
      (name ++ (VerifyNames.le32 uri.length ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail))))) := by
    simp [collectionV1, List.append_assoc]
  have e33 : ([5] ++ auth).length = 33 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hauth]
  rw [hL] at hlen
  rw [hcv] at hdata
  obtain ⟨-, h1⟩ := readBytes_split hdata
  obtain ⟨hn4, h2⟩ := readBytes_split h1
  obtain ⟨-, h3⟩ := readBytes_split h2
  obtain ⟨hu4, -⟩ := readBytes_split h3
  rw [e33] at hn4 hu4
  replace hn4 : s.readBytes (AccountView.dataPtr C + 33) 4 = VerifyNames.le32 name.length := hn4
  replace hu4 : s.readBytes (AccountView.dataPtr C + UInt64.ofNat 33 + UInt64.ofNat 4
      + UInt64.ofNat name.length) 4 = VerifyNames.le32 uri.length := hu4
  have hnl : (s.readU32 (AccountView.dataPtr C + 33)).toNat = name.length :=
    readU32_of_readBytes hn hn4
  have haddr : AccountView.dataPtr C + 37 + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64
      = AccountView.dataPtr C + UInt64.ofNat 33 + UInt64.ofNat 4 + UInt64.ofNat name.length := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', UInt32.toNat_toUInt64, hnl]
    omega
  have hul : (s.readU32 (AccountView.dataPtr C + 37
      + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat = uri.length := by
    rw [haddr]
    exact readU32_of_readBytes hu hu4
  unfold CollectionFits
  rw [hnl, hul, hlen]
  omega

/-- What an opening with no royalty creators leaves (`Opened`, of `collectionV1`) is a collection
with room for its counts. -/
theorem Opened.fits {r : UInt64} {s s' : SvmState} {o : OpenArgs} {auth name uri : List UInt8}
    (h : Opened r s s' o (collectionV1 auth name uri)) (hauth : auth.length = 32)
    (hn : name.length < 2 ^ 32) (hu : uri.length < 2 ^ 32) : CollectionFits s' o.collection := by
  have e : collectionV1 auth name uri = collectionV1 auth name uri ++ [] := (List.append_nil _).symm
  have hl := h.len
  have hd := h.data
  rw [e] at hl hd
  exact collectionFits_of_data hauth hn hu hl hd

/-- And so is what an opening with royalty creators leaves (`Opened`, of `collectionWithRoyalties`):
the counts are where they are with none, and the account is only longer. -/
theorem Opened.fits_with_royalties {r : UInt64} {s s' : SvmState} {o : OpenArgs}
    {auth name uri creators : List UInt8} {royalty : Nat}
    (h : Opened r s s' o (collectionWithRoyalties auth name uri royalty creators))
    (hauth : auth.length = 32) (hn : name.length < 2 ^ 32) (hu : uri.length < 2 ^ 32) :
    CollectionFits s' o.collection :=
  collectionFits_of_data (tail := royaltiesSection (collectionV1 auth name uri).length royalty
    creators) hauth hn hu h.len h.data

/-- **An opening leaves a collection with room for its counts.** Under what
`openDrop_makes_the_collection` assumes, and with Core as modelled: an opening with no royalty
creators that goes through leaves `CollectionFits` of its collection. The lengths of the name and
the URI are the ones the opening checked (`OpenChecked`: at most 32 and 128). -/
theorem openDrop_leaves_room_for_the_counts (r : UInt64) (a0 : AccountView) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s → CoreModelled r s →
        DistinctAccounts s a0 6 →
        o.creators = 0 → CollectionFits s' o.collection) := by
  obtain ⟨o, ho, hmk⟩ := openDrop_makes_the_collection r a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hcm hdist hz => ?_⟩
  have hn := ho.coll_name_fits
  have hu := ho.coll_uri_fits
  exact (hmk hs hcs hsys hcm hdist hz).fits (VerifyNames.readBytes_length ..)
    (by unfold collName; rw [VerifyNames.readBytes_length]; omega)
    (by unfold collUri; rw [VerifyNames.readBytes_length]; omega)

/-- **And so does an opening with royalties.** Under what
`openDrop_makes_the_collection_with_royalties` assumes, and with Core as modelled. -/
theorem openDrop_with_royalties_leaves_room_for_the_counts (r : UInt64) (a0 : AccountView)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s → CoreModelled r s →
        DistinctAccounts s a0 6 →
        o.creators ≠ 0 → CollectionFits s' o.collection) := by
  obtain ⟨o, ho, hmk⟩ := openDrop_makes_the_collection_with_royalties r a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hcm hdist hz => ?_⟩
  have hn := ho.coll_name_fits
  have hu := ho.coll_uri_fits
  exact (hmk hs hcs hsys hcm hdist hz).fits_with_royalties (VerifyNames.readBytes_length ..)
    (by unfold collName; rw [VerifyNames.readBytes_length]; omega)
    (by unfold collUri; rw [VerifyNames.readBytes_length]; omega)

open LeanDrop.VerifyHandBack in
/-- **A handing back keeps the collection's room for its counts, and the counts.** Under what
`handBack_changes_only_the_authority` assumes, and with Core as modelled: if the collection has room
for its counts when a handing back begins (`CollectionFits`), it has when the handing back has gone
through; the counts are where they were; and both are what they were. A handing back changes only
the 32 bytes of the update authority, which are before the name's length. -/
theorem handBack_keeps_room_for_the_counts (r : UInt64) (a0 : AccountView) (progId : Ptr)
    (s s' : SvmState) (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b → CoreModelled r s → CollectionFits s b.collection →
        CollectionFits s' b.collection ∧
        collCounts s' (AccountView.dataPtr b.collection)
          = collCounts s (AccountView.dataPtr b.collection) ∧
        s'.readU32 (collCounts s (AccountView.dataPtr b.collection))
          = s.readU32 (collCounts s (AccountView.dataPtr b.collection)) ∧
        s'.readU32 (collCounts s (AccountView.dataPtr b.collection) + 4)
          = s.readU32 (collCounts s (AccountView.dataPtr b.collection) + 4)) := by
  obtain ⟨b, hc, hrest⟩ := handBack_changes_only_the_authority r a0 progId s s' h
  refine ⟨b, hc, fun hs hcm hfits => ?_⟩
  obtain ⟨-, -, -, -, hframe⟩ := hrest hs hcm
  have L := handBack_layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.collection
  have l4 := L.sysProg
  have hstack := hs.stack
  have hlt := b.sysProg.toNat_lt
  have hdc := dataPtr_toNat (A := b.collection) (by omega)
  obtain ⟨hc1, hc2⟩ := hfits.counts_within (by omega)
  obtain ⟨hfits', hcnt'⟩ := CollectionFits.of_lengths (t := s') hfits (by omega)
    fun x hx => hframe x (by omega) (by omega)
  refine ⟨hfits', hcnt', ?_, ?_⟩
  · exact readU32_congr (by omega) fun x h1 h2 => hframe x (by omega) (by omega)
  · exact readU32_congr (by aw) fun x h1 h2 =>
      hframe x (by revert h1; aw) (by right; revert h1; aw)

end LeanDrop.VerifyCore
