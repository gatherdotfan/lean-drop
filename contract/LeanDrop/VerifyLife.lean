import LeanDrop.VerifyAddress
import LeanDrop.VerifyOwn
import LeanDrop.VerifyNft

/-!
# A drop and its collection, over a whole life, if Core is as modelled

`LeanDrop.VerifyHistory` follows a drop's own account over its whole life, and assumes nothing of
Metaplex Core. `LeanDrop.VerifyCore` takes Core to be as `LeanDrop.CoreModel` says, and proves what
each instruction then leaves, one instruction at a time. This file puts the two together: a drop and
its collection, after any sequence of instructions that went through on them, with Core as modelled
at every one.

## What a world is here, and what a life is

A `World` is what the two accounts hold at one moment: the 560 bytes of the drop's account, as in
`LeanDrop.VerifyHistory`, and the data of the collection's account, all of it, as a list of bytes
whose length is how long that data is. What is read from a collection's data is defined on the list:
its update authority (`updateAuthority`, bytes 1 to 33), its name and its URI (`nameOf`, `uriOf`), its
two counts, of the assets ever minted into it and of those it holds now (`everMinted`, `nowHeld`, the
two 32-bit numbers after the name and the URI), and what follows them (`pluginsOf`).
`reads_in_memory` and `counts_in_memory` are that these are what the model of Core reads in memory.

A step is a run of the real instruction on lean-svm's machine that went through, on a machine with
everything the theorems about that one instruction assume, written out as a structure:

* `OpenRun`: an opening, leaving a world. It carries `OpenSetting`, `OpenCallSetting`,
  `CollectionSetting`, the instruction's data after the last account, `SystemModelled`,
  `CoreModelled r` and `DistinctAccounts` of its six accounts: what
  `openDrop_makes_the_collection`, `openDrop_leaves_text_prefixes` and
  `openDrop_leaves_its_own_collection` take.
* `ClaimRun`: a claim, from a world to a world, making one to five NFTs. It carries `Setting`,
  `SystemModelled`, `CoreModelled r` and `DistinctAccounts` of its eight accounts. The state
  it begins in has the world's drop bytes in the drop's account, and exactly the world's collection
  data in the account its checks found as the collection.
* `HandBackRun`: a handing back, from a world to a world. It carries `HandBackSetting`,
  `CoreModelled r` and `DistinctAccounts` of its six accounts.

`DistinctAccounts` (`LeanDrop.VerifyChecks.DistinctAccounts`) is one assumption, the same of all
three: no two full entries of the instruction's input hold the same address. It is so of every input
Solana gives a program, which writes an account an instruction names twice in full only once;
lean-svm's memory does not enforce it, and the model of Core, which finds an account by its address,
needs it. What each kind of step uses of it follows from it and the step's checks: that the
authority account's address is not the payer's (an opening), not the buyer's (a claim), and not
Core's own or the creator's (a handing back).

`Opening`, `Claiming` and `HandingBack` are that there is such a run, at some rent `r`, which may
differ from step to step. `Life w0 handedBack nfts w` is an opening that left `w0` and then any
number of claims and handings back, in any order, each beginning with the world the one before it
left, the last of which left `w`; `nfts` is the NFTs the claims made, in order, and `handedBack` is
whether a handing back was among the steps.

What the theorems about one claim take of what the accounts hold is not assumed of any step. That the
lengths a drop records fit (`LeanDrop.VerifyNames.Lengths`) and that the collection has room for its
counts (`LeanDrop.VerifyCore.CollectionFits`) are derived, from the opening on (`Life.fits`,
`Life.room`). Nor is it assumed that the collection's account is Core's.

## What is taken from outside the proofs

Three things, and the third is the largest.

**(a) That Metaplex Core is as modelled.** `CoreModelled r` is in every step. The model is our
reading of the three instructions this program sends Core; it is compared with the real program by
test (`make diff`), and is not proven of it. Where the real Core refuses a call the model may let it
through, so a life may have steps in it that the real Core would have refused. Everything here is
about Core as modelled.

**(b) That the drop's account is, when a step begins, as the step before left it.** This is Solana's
rule, and it is the assumption `LeanDrop.VerifyHistory.History` makes: an account's data stays as it
is between instructions, and only the program that owns it can change it. The drop's account is this
program's, and the three instructions are all it has.

**(c) That the collection's account is, when a step begins, as the step before left it.** This is
not Solana's rule alone. The collection's account is Core's, not this program's, and Core changes it
whenever Core's own rules let someone ask it to. So (c) is an assumption about every instruction Core
has, of which three are modelled here, and nothing in this file proves it. What can be said for it:

* While the collection's update authority is the drop's authority, which is the program's address
  for the seeds "auth" and the drop's address (`OpenRun.authority_is_the_drop's`; an address the
  program signs for and, if it is not a point of Solana's curve, no key does: see "What these do not
  say" in `LeanDrop.VerifyAddress`), whatever Core does only at the update authority's word is done
  only by this program's instructions on this drop; and those are the steps of a life.
* But Core does not change a collection only at its update authority's word. An owner who burns an
  NFT has Core take one from the collection's count of the assets it holds, as
  `LeanDrop.VerifyCore.claim_counts_with_the_collection` already notes. So `nowHeld` equals the
  drop's count only while no NFT of the drop has been burnt, and a life as defined here has no such
  burn in it. (That a burn leaves `everMinted` and the rest of the collection alone, and whether any
  other instruction of Core's lets someone other than the update authority change a collection, are
  questions about Core that nothing here answers.)
* After a handing back the update authority is the creator's address (`Life.authority_after`), and
  the creator can have Core change the collection as they please: its name, its URI, its plugins, a
  new authority, more assets minted into it. A life says nothing true of a collection its creator
  has changed since the handing back, nor of one anyone has changed by an instruction that is not a
  step.

So read every theorem here as: of a drop and a collection that nothing but the opening, the claims
and the handings back of this program has changed, with Core as modelled. (c) comes in as the
definition of `Life`, in the constructors `claimed` and `handedBack`, and nowhere else.

As in `LeanDrop.VerifyHistory`: only instructions that went through are steps; and a life is a chain
of contents, not of addresses. Nothing in `Life` says the steps were on the same two accounts. (Each
claim and each handing back does check that the collection account it is given is at the address the
drop records, and `OpenRun.own_collection` is which address that is.)

## What is proven

Of every `Life w0 handedBack nfts w`:

* (a) `Life.history`: the drop's bytes went through a `LeanDrop.VerifyHistory.History`, so
  everything proven there of histories is true of lives.
* (b) `Life.counts`: the collection's two counts both equal the drop's `minted`. `Life.room`: the
  collection always has room for them.
* (c) `Life.collection`, `Life.collection_fixed`: the collection's data is what the opening made but
  for its update authority and its two counts: as long, and the same at every other byte.
  `Life.name`, `Life.uri`, `Life.plugins`, and `OpenRun.stays`: the name, the URI and the royalties
  are those in the opening's data.
* (d) `Life.authority_before`: with no handing back yet, the update authority is the one the opening
  gave. `Life.authority_after`: after one, it is the creator the drop records, whatever went through
  since. `Life.authority`: so it is always one of the two. `Life.hands_back_once`: and there is at
  most one handing back in a life: once the collection is the creator's no handing back goes
  through. `HandBackRun.first`: so the handing back of a life, if it has one, was given the account
  at the address the opening made the update authority, and that address is not the creator's.
* (e) `Life.text`, `Life.nfts_are_text`: the drop's prefixes are text, and so are the name and the
  URI of the next NFT. `OpenRun.own_collection`, `Life.own_collection`: the collection the drop
  records is the program's address for "coll" and the drop's address, with the addresses the opening
  had. These are `History.text`, `History.nfts_are_text` and `History.own_collection` with the
  hypothesis each takes of the opening met, a life's opening being on the machine that takes.
* (f) `ClaimRun.nft`: the NFT a claim of a life makes is Core's and is the asset `nftOf` says, owned
  by the buyer, with the number the drop has minted when the claim ends. `Life.nfts`: the NFTs of a
  life, in order, are numbers 1, 2, 3, …, as many as the drop has minted and no more than its cap.
  (That the asset's account is Core's and holds that asset is no longer the model's to say: a claim
  checks it after its call, and `claim_leaves_nftOf` is that, of one claim, with nothing assumed of
  Core. A life's steps still carry the model, which the collection's counts are known by.)
* (g) `opening_can_hold`, `claim_step_can_hold`, `handBack_step_can_hold`: what each kind of step
  assumes of the machine can hold all at once. These are not runs that go through, and no life is
  exhibited: see there.

## What these rest on

Lean's own three axioms at most. The counts go through `claim_is_the_model's` and so through
`LeanDrop.Bytes`'s lemmas about reading back an 8-byte write, which are proved without `bv_decide`.
-/

namespace LeanDrop.VerifyLife

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWrites LeanDrop.VerifyFrame LeanDrop.VerifyHandBack LeanDrop.VerifyHistory
open LeanDrop.VerifyNames (Lengths decimal dotJson readBytes_length toNat_add_ofNat)
open LeanDrop.VerifyPayment (OpenSetting claimChecked_unique)
open LeanDrop.VerifyCore (CoreModelled CollectionFits collCounts Minted assetV1 collectionV1
  collectionWithRoyalties royaltiesSection OpenCallSetting nftName nftUri)
open LeanDrop.VerifyCollection (CollectionSetting collTag authTag pdaMarker)
open LeanDrop.VerifyText (TextPrefixes)
open LeanDrop.VerifyChecks (openChecked_unique)
open LeanDrop.VerifyAddress (recordedCollection)
open LeanDrop.VerifyUtf8 (Text)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat',
    UInt32.toNat_toUInt64]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## A collection's data, and what is read from it -/

/-- The 32-bit number in the four bytes at `off` of `b`, the lowest byte first, as Metaplex Core keeps
one (0 for a byte past the end). -/
def u32At (b : List UInt8) (off : Nat) : Nat :=
  byteAt b off + byteAt b (off + 1) * 256 + byteAt b (off + 2) * 65536
    + byteAt b (off + 3) * 16777216

/-- The length a collection's data records for its name: the 32-bit number at byte 33, after the `5`
that marks a collection and the 32 bytes of its update authority. -/
def nameLength (d : List UInt8) : Nat := u32At d 33

/-- The length it records for its URI: the 32-bit number after the name. -/
def uriLength (d : List UInt8) : Nat := u32At d (37 + nameLength d)

/-- Where it keeps its two counts: after the name and the URI. This is
`LeanDrop.VerifyCore.collCounts`, as an offset into the data (`reads_in_memory`). -/
def countsOffset (d : List UInt8) : Nat := 41 + nameLength d + uriLength d

/-- The collection's count of the assets ever minted into it: the first of its two counts. -/
def everMinted (d : List UInt8) : Nat := u32At d (countsOffset d)

/-- Its count of the assets it holds now: the second. -/
def nowHeld (d : List UInt8) : Nat := u32At d (countsOffset d + 4)

/-- Its update authority's address: bytes 1 to 33. -/
def updateAuthority (d : List UInt8) : List UInt8 := (d.drop 1).take 32

/-- Its name: the bytes after the name's length, as many as that length says. -/
def nameOf (d : List UInt8) : List UInt8 := (d.drop 37).take (nameLength d)

/-- Its URI: the bytes after the URI's length, as many as that length says. -/
def uriOf (d : List UInt8) : List UInt8 := (d.drop (41 + nameLength d)).take (uriLength d)

/-- Everything after its two counts, which is where Core keeps a collection's plugins: nothing, or the
royalties an opening asked for (`LeanDrop.VerifyCore.royaltiesSection`). -/
def pluginsOf (d : List UInt8) : List UInt8 := d.drop (countsOffset d + 8)

/-- The data has room for what every collection has: the 49 bytes, the name and the URI, by the
lengths it records for them, the two counts being the last 8 of those. This is
`LeanDrop.VerifyCore.CollectionFits`, said of the data (`hasRoom_iff_collectionFits`). -/
def HasRoom (d : List UInt8) : Prop := countsOffset d + 8 ≤ d.length

/-- Everything in a collection's data but its update authority (bytes 1 to 33) and its two counts
(the 8 bytes at `countsOffset`): the byte before the authority; the bytes from 33 up to the counts,
which are the name and the URI, each with its length; and every byte after the counts, which is the
plugins. -/
def fixedPart (d : List UInt8) : List UInt8 × List UInt8 × List UInt8 :=
  (d.take 1, (d.drop 33).take (countsOffset d - 33), d.drop (countsOffset d + 8))

/-- `d'` is `d` but for the bytes from `lo` up to `hi`: it is as long, and has the same byte at every
other place. -/
def SameOutside (lo hi : Nat) (d' d : List UInt8) : Prop :=
  d'.length = d.length ∧ ∀ i, (i < lo ∨ hi ≤ i) → d'[i]? = d[i]?

/-- `d'` is the collection `d` but for its update authority and its two counts: it is as long, and
has the same byte at every place outside bytes 1 to 33 and outside the 8 bytes of `d`'s counts. -/
def SameBut (d' d : List UInt8) : Prop :=
  d'.length = d.length ∧
    ∀ i, (i < 1 ∨ 33 ≤ i) → (i < countsOffset d ∨ countsOffset d + 8 ≤ i) → d'[i]? = d[i]?

theorem u32At_congr {d d' : List UInt8} {off : Nat}
    (h : ∀ i, off ≤ i → i < off + 4 → d'[i]? = d[i]?) : u32At d' off = u32At d off := by
  unfold u32At byteAt
  rw [h off (by omega) (by omega), h (off + 1) (by omega) (by omega),
    h (off + 2) (by omega) (by omega), h (off + 3) (by omega) (by omega)]

theorem byteAt_append_right (xs ys : List UInt8) (i : Nat) :
    byteAt (xs ++ ys) (xs.length + i) = byteAt ys i := by
  unfold byteAt
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem u32At_append_right (xs ys : List UInt8) (off : Nat) :
    u32At (xs ++ ys) (xs.length + off) = u32At ys off := by
  unfold u32At
  rw [Nat.add_assoc xs.length off 1, Nat.add_assoc xs.length off 2, Nat.add_assoc xs.length off 3,
    byteAt_append_right, byteAt_append_right, byteAt_append_right, byteAt_append_right]

/-- A 32-bit number written the lowest byte first reads back as itself. -/
theorem u32At_le32 (n : Nat) (hn : n < 2 ^ 32) (ys : List UInt8) :
    u32At (VerifyNames.le32 n ++ ys) 0 = n := by
  simp only [u32At, byteAt, VerifyNames.le32, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Nat.toUInt8_eq,
    UInt8.toNat_ofNat', Nat.zero_add]
  omega

/-! ### What does not depend on the update authority, or on the counts -/

/-- Where the counts are does not depend on the update authority or on the counts themselves. -/
theorem SameBut.lengths {d' d : List UInt8} (h : SameBut d' d) :
    nameLength d' = nameLength d ∧ uriLength d' = uriLength d ∧ countsOffset d' = countsOffset d := by
  have e1 : nameLength d' = nameLength d :=
    u32At_congr fun i h1 h2 => h.2 i (by omega) (by unfold countsOffset; omega)
  have e2 : uriLength d' = uriLength d := by
    unfold uriLength
    rw [e1]
    exact u32At_congr fun i h1 h2 => h.2 i (by omega) (by unfold countsOffset uriLength; omega)
  exact ⟨e1, e2, by unfold countsOffset; rw [e1, e2]⟩

theorem SameBut.refl (d : List UInt8) : SameBut d d := ⟨rfl, fun _ _ _ => rfl⟩

theorem SameBut.trans {d'' d' d : List UInt8} (h : SameBut d'' d') (h' : SameBut d' d) :
    SameBut d'' d := by
  have e := h'.lengths.2.2
  exact ⟨h.1.trans h'.1, fun i h1 h2 => (h.2 i h1 (by rw [e]; exact h2)).trans (h'.2 i h1 h2)⟩

theorem SameBut.hasRoom {d' d : List UInt8} (h : SameBut d' d) (hr : HasRoom d) : HasRoom d' := by
  unfold HasRoom
  rw [h.lengths.2.2, h.1]
  exact hr

/-- Data with room for its counts has the 33 bytes that hold an update authority. -/
theorem HasRoom.authority_within {d : List UInt8} (h : HasRoom d) : 33 ≤ d.length := by
  unfold HasRoom countsOffset at h
  omega

/-- Data that differs only in the update authority is the same collection but for that. -/
theorem SameOutside.of_authority {d' d : List UInt8} (h : SameOutside 1 33 d' d) : SameBut d' d :=
  ⟨h.1, fun i h1 _ => h.2 i h1⟩

/-- And so is data that differs only in the two counts. -/
theorem SameOutside.of_counts {d' d : List UInt8}
    (h : SameOutside (countsOffset d) (countsOffset d + 8) d' d) : SameBut d' d :=
  ⟨h.1, fun i _ h2 => h.2 i h2⟩

/-- Data that differs only in the update authority has the same two counts. -/
theorem SameOutside.counts {d' d : List UInt8} (h : SameOutside 1 33 d' d) :
    everMinted d' = everMinted d ∧ nowHeld d' = nowHeld d := by
  have e := h.of_authority.lengths.2.2
  have h41 : 41 ≤ countsOffset d := by unfold countsOffset; omega
  unfold everMinted nowHeld
  rw [e]
  exact ⟨u32At_congr fun i h1 _ => h.2 i (Or.inr (by omega)),
    u32At_congr fun i h1 _ => h.2 i (Or.inr (by omega))⟩

/-- Data that differs only in the two counts has the same update authority. -/
theorem SameOutside.authority {d' d : List UInt8}
    (h : SameOutside (countsOffset d) (countsOffset d + 8) d' d) :
    updateAuthority d' = updateAuthority d := by
  have h41 : 41 ≤ countsOffset d := by unfold countsOffset; omega
  apply List.ext_getElem?
  intro i
  simp only [updateAuthority, List.getElem?_take, List.getElem?_drop]
  split
  · exact h.2 _ (Or.inl (by omega))
  · rfl

/-- **Everything but the update authority and the counts is the same**: the byte before the
authority, the name and the URI with their lengths, and everything after the counts. -/
theorem SameBut.fixedPart {d' d : List UInt8} (h : SameBut d' d) : fixedPart d' = fixedPart d := by
  have e := h.lengths.2.2
  unfold VerifyLife.fixedPart
  rw [e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take]
    split
    · exact h.2 i (Or.inl (by omega)) (Or.inl (by unfold countsOffset; omega))
    · rfl
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · exact h.2 _ (Or.inr (by omega)) (Or.inl (by omega))
    · rfl
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_drop]
    exact h.2 _ (Or.inr (by unfold countsOffset; omega)) (Or.inr (by omega))

/-- The name is the same. -/
theorem SameBut.nameOf {d' d : List UInt8} (h : SameBut d' d) : nameOf d' = nameOf d := by
  obtain ⟨e1, e2, e3⟩ := h.lengths
  unfold VerifyLife.nameOf
  rw [e1]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h.2 _ (Or.inr (by omega)) (Or.inl (by unfold countsOffset; omega))
  · rfl

/-- The URI is the same. -/
theorem SameBut.uriOf {d' d : List UInt8} (h : SameBut d' d) : uriOf d' = uriOf d := by
  obtain ⟨e1, e2, e3⟩ := h.lengths
  unfold VerifyLife.uriOf
  rw [e1, e2]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact h.2 _ (Or.inr (by omega)) (Or.inl (by unfold countsOffset; omega))
  · rfl

/-- And so is everything after the counts: the plugins. -/
theorem SameBut.pluginsOf {d' d : List UInt8} (h : SameBut d' d) : pluginsOf d' = pluginsOf d :=
  congrArg (fun p => p.2.2) h.fixedPart

/-! ### The data Core makes, read -/

/-- **What is read from a collection as the model makes one.** Of `collectionV1 auth name uri` and
then anything (`tail`: nothing, or Core's plugins), with an address of 32 bytes and a name and a URI
shorter than `2^32` bytes: the update authority is `auth`, the name `name`, the URI `uri`, what
follows the counts `tail`; both counts are 0; and the data has room for them. -/
theorem reads_collectionV1 {auth name uri : List UInt8} (tail : List UInt8)
    (ha : auth.length = 32) (hn : name.length < 2 ^ 32) (hu : uri.length < 2 ^ 32) :
    updateAuthority (collectionV1 auth name uri ++ tail) = auth ∧
    nameOf (collectionV1 auth name uri ++ tail) = name ∧
    uriOf (collectionV1 auth name uri ++ tail) = uri ∧
    pluginsOf (collectionV1 auth name uri ++ tail) = tail ∧
    everMinted (collectionV1 auth name uri ++ tail) = 0 ∧
    nowHeld (collectionV1 auth name uri ++ tail) = 0 ∧
    HasRoom (collectionV1 auth name uri ++ tail) := by
  obtain ⟨d, hd⟩ : ∃ d, d = collectionV1 auth name uri ++ tail := ⟨_, rfl⟩
  rw [← hd]
  -- the same bytes, split at each place something is read from
  have s1 : d = [5] ++ (auth ++ (VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length
      ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail)))))) := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have s33 : d = ([5] ++ auth) ++ (VerifyNames.le32 name.length ++ (name
      ++ (VerifyNames.le32 uri.length ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail))))) := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have s37 : d = ([5] ++ auth ++ VerifyNames.le32 name.length) ++ (name
      ++ (VerifyNames.le32 uri.length ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail)))) := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have s37n : d = ([5] ++ auth ++ VerifyNames.le32 name.length ++ name)
      ++ (VerifyNames.le32 uri.length ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail))) := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have s41n : d = ([5] ++ auth ++ VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length)
      ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail)) := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have sc : d = ([5] ++ auth ++ VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length
      ++ uri) ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail) := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have sp : d = ([5] ++ auth ++ VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length
      ++ uri ++ [0, 0, 0, 0, 0, 0, 0, 0]) ++ tail := by
    rw [hd]; simp [collectionV1, List.append_assoc]
  have l33 : ([5] ++ auth).length = 33 := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha]
  have l37 : ([5] ++ auth ++ VerifyNames.le32 name.length).length = 37 := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha, VerifyNames.le32]
  have l37n : ([5] ++ auth ++ VerifyNames.le32 name.length ++ name).length = 37 + name.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha, VerifyNames.le32]
  have l41n : ([5] ++ auth ++ VerifyNames.le32 name.length ++ name
      ++ VerifyNames.le32 uri.length).length = 41 + name.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha, VerifyNames.le32]
    omega
  have lc : ([5] ++ auth ++ VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length
      ++ uri).length = 41 + name.length + uri.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha, VerifyNames.le32]
    omega
  have lp : ([5] ++ auth ++ VerifyNames.le32 name.length ++ name ++ VerifyNames.le32 uri.length
      ++ uri ++ [0, 0, 0, 0, 0, 0, 0, 0]).length = 41 + name.length + uri.length + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil, ha, VerifyNames.le32]
    omega
  have en : nameLength d = name.length := by
    have := u32At_append_right ([5] ++ auth) (VerifyNames.le32 name.length ++ (name
      ++ (VerifyNames.le32 uri.length ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail))))) 0
    rw [← s33, l33, u32At_le32 _ hn] at this
    exact this
  have eu : uriLength d = uri.length := by
    have := u32At_append_right ([5] ++ auth ++ VerifyNames.le32 name.length ++ name)
      (VerifyNames.le32 uri.length ++ (uri ++ ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail))) 0
    rw [← s37n, l37n, u32At_le32 _ hu] at this
    unfold uriLength
    rw [en]
    exact this
  have ec : countsOffset d = 41 + name.length + uri.length := by
    unfold countsOffset
    rw [en, eu]
  have z0 : u32At ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail) 0 = 0 := by
    simp [u32At, byteAt]
  have z4 : u32At ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail) 4 = 0 := by
    simp [u32At, byteAt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold updateAuthority
    rw [s1, List.drop_left' (by rfl), List.take_left' ha]
  · unfold VerifyLife.nameOf
    rw [en, s37, List.drop_left' l37, List.take_left' rfl]
  · unfold VerifyLife.uriOf
    rw [en, eu, s41n, List.drop_left' l41n, List.take_left' rfl]
  · unfold VerifyLife.pluginsOf
    rw [ec, sp, List.drop_left' lp]
  · unfold everMinted
    have := u32At_append_right ([5] ++ auth ++ VerifyNames.le32 name.length ++ name
      ++ VerifyNames.le32 uri.length ++ uri) ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail) 0
    rw [← sc, lc, z0] at this
    rw [ec]
    exact this
  · unfold nowHeld
    have := u32At_append_right ([5] ++ auth ++ VerifyNames.le32 name.length ++ name
      ++ VerifyNames.le32 uri.length ++ uri) ([0, 0, 0, 0, 0, 0, 0, 0] ++ tail) 4
    rw [← sc, lc, z4] at this
    rw [ec]
    exact this
  · unfold HasRoom
    rw [ec, sp, List.length_append, lp]
    omega

/-! ## From the machine's memory to the data -/

/-- An account's data, all of it: as many bytes as its entry in the instruction's input says it has,
from where the entry keeps them. -/
def dataOf (s : SvmState) (A : AccountView) : List UInt8 :=
  s.readBytes (AccountView.dataPtr A) (s.readU64 (A + ABI.accDataLenOffset)).toNat

theorem dataOf_length (s : SvmState) (A : AccountView) : (dataOf s A).length = lenOf s A :=
  readBytes_length ..

/-- A 32-bit number in what was read is the word `readU32` reads there. -/
theorem u32At_readBytes (s : SvmState) (p : UInt64) (n off : Nat) (h : off + 4 ≤ n) :
    u32At (s.readBytes p n) off = (s.readU32 (p + UInt64.ofNat off)).toNat := by
  have e1 : p + UInt64.ofNat (off + 1) = p + UInt64.ofNat off + 1 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  have e2 : p + UInt64.ofNat (off + 2) = p + UInt64.ofNat off + 2 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  have e3 : p + UInt64.ofNat (off + 3) = p + UInt64.ofNat off + 3 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  unfold u32At
  rw [byteAt_readBytes s p n off (by omega), byteAt_readBytes s p n (off + 1) (by omega),
    byteAt_readBytes s p n (off + 2) (by omega), byteAt_readBytes s p n (off + 3) (by omega),
    e1, e2, e3, readU32_toNat]

/-- The length a collection's data records for its name is the word Core's model reads there. -/
theorem nameLength_dataOf {s : SvmState} {C : AccountView} (h : 37 ≤ lenOf s C) :
    nameLength (dataOf s C) = (s.readU32 (AccountView.dataPtr C + 33)).toNat :=
  u32At_readBytes s _ _ 33 (by omega)

/-- **The offsets read from the data are the ones Core's model reads from memory.** Of an account
whose entry does not wrap around `2^64`, and whose data is long enough to hold the length of a URI
after its name: the two lengths are the words the model reads, and the counts are where
`LeanDrop.VerifyCore.collCounts` says. -/
theorem reads_in_memory {s : SvmState} {C : AccountView}
    (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64)
    (h : 41 + nameLength (dataOf s C) ≤ lenOf s C) :
    (s.readU32 (AccountView.dataPtr C + 33)).toNat = nameLength (dataOf s C) ∧
    (s.readU32 (AccountView.dataPtr C + 37
      + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat = uriLength (dataOf s C) ∧
    collCounts s (AccountView.dataPtr C)
      = AccountView.dataPtr C + UInt64.ofNat (countsOffset (dataOf s C)) := by
  have hdp := dataPtr_toNat (A := C) (by omega)
  have en : (s.readU32 (AccountView.dataPtr C + 33)).toNat = nameLength (dataOf s C) :=
    (nameLength_dataOf (by omega)).symm
  have haddr : AccountView.dataPtr C + 37 + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64
      = AccountView.dataPtr C + UInt64.ofNat (37 + nameLength (dataOf s C)) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', UInt32.toNat_toUInt64, en]
    omega
  have eu : (s.readU32 (AccountView.dataPtr C + 37
      + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat = uriLength (dataOf s C) := by
    rw [haddr]
    exact (u32At_readBytes s _ _ (37 + nameLength (dataOf s C)) (by omega)).symm
  refine ⟨en, eu, ?_⟩
  have hlt := (s.readU32 (AccountView.dataPtr C + 37
      + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat_lt
  unfold collCounts countsOffset
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', UInt32.toNat_toUInt64, en, eu]
  rw [eu] at hlt
  omega

/-- **`HasRoom` of a collection's data is `LeanDrop.VerifyCore.CollectionFits` of the state it was
read in**, for an account whose entry does not wrap around `2^64`. -/
theorem hasRoom_iff_collectionFits {s : SvmState} {C : AccountView}
    (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64) : HasRoom (dataOf s C) ↔ CollectionFits s C := by
  constructor
  · intro h
    have h' : 41 + nameLength (dataOf s C) + uriLength (dataOf s C) + 8 ≤ lenOf s C := by
      have := h
      unfold HasRoom countsOffset at this
      rwa [dataOf_length] at this
    obtain ⟨en, eu, -⟩ := reads_in_memory hnw (by omega)
    unfold CollectionFits
    rw [en, eu]
    omega
  · intro h
    have h' : 49 + (s.readU32 (AccountView.dataPtr C + 33)).toNat
        + (s.readU32 (AccountView.dataPtr C + 37
            + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)).toNat ≤ lenOf s C := h
    have e0 := nameLength_dataOf (s := s) (C := C) (by omega)
    obtain ⟨en, eu, -⟩ := reads_in_memory hnw (by omega)
    unfold HasRoom countsOffset
    rw [dataOf_length, ← en, ← eu]
    omega

/-- **The two counts read from the data are the two the model keeps**: the 32-bit words at
`LeanDrop.VerifyCore.collCounts` and 4 bytes on. -/
theorem counts_in_memory {s : SvmState} {C : AccountView}
    (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64) (h : HasRoom (dataOf s C)) :
    everMinted (dataOf s C) = (s.readU32 (collCounts s (AccountView.dataPtr C))).toNat ∧
    nowHeld (dataOf s C) = (s.readU32 (collCounts s (AccountView.dataPtr C) + 4)).toNat := by
  have h' : 41 + nameLength (dataOf s C) + uriLength (dataOf s C) + 8 ≤ lenOf s C := by
    have := h
    unfold HasRoom countsOffset at this
    rwa [dataOf_length] at this
  obtain ⟨-, -, ec⟩ := reads_in_memory hnw (by omega)
  have e4 : AccountView.dataPtr C + UInt64.ofNat (countsOffset (dataOf s C) + 4)
      = AccountView.dataPtr C + UInt64.ofNat (countsOffset (dataOf s C)) + 4 := by
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
  rw [ec, ← e4]
  exact ⟨u32At_readBytes s _ _ _ (by unfold countsOffset; omega),
    u32At_readBytes s _ _ _ (by unfold countsOffset; omega)⟩

/-- The update authority read from the data is the 32 bytes of memory after the account's first. -/
theorem updateAuthority_dataOf {s : SvmState} {C : AccountView} (h : 33 ≤ lenOf s C) :
    updateAuthority (dataOf s C) = s.readBytes (AccountView.dataPtr C + 1) 32 := by
  show ((s.readBytes (AccountView.dataPtr C) (lenOf s C)).drop 1).take 32
    = s.readBytes (AccountView.dataPtr C + UInt64.ofNat 1) 32
  rw [drop_readBytes s _ (by omega), take_readBytes _ _ (by omega)]

/-- **Memory that is the same outside some bytes of an account's data is data that is the same
outside those bytes.** `s'` has, of the account `A`, the same length of data as `s` and the same
bytes of data but for those from `lo` up to `hi`. -/
theorem sameOutside_of_frame {s s' : SvmState} {A : AccountView} {lo hi : Nat}
    (hnw : A.toNat + 88 + lenOf s A < 2 ^ 64)
    (hfr : ∀ x : UInt64, A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 + lenOf s A →
      (x.toNat < A.toNat + 88 + lo ∨ A.toNat + 88 + hi ≤ x.toNat) → s'.mem x = s.mem x) :
    SameOutside lo hi (dataOf s' A) (dataOf s A) := by
  have hdp := dataPtr_toNat (A := A) (by omega)
  have e80 : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by show (A + 80).toNat = _; aw
  have elen : s'.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    readU64_congr (by omega) fun x h1 h2 => hfr x (by omega) (by omega) (Or.inl (by omega))
  refine ⟨by rw [dataOf_length, dataOf_length, elen], fun i hi => ?_⟩
  unfold dataOf
  rw [elen]
  by_cases hlt : i < lenOf s A
  · rw [getElem?_readBytes s' _ _ i hlt, getElem?_readBytes s _ _ i hlt]
    have e : (AccountView.dataPtr A + UInt64.ofNat i).toNat = A.toNat + 88 + i := by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    exact congrArg some (hfr _ (by omega) (by omega) (by omega))
  · rw [List.getElem?_eq_none (by rw [readBytes_length]; omega),
      List.getElem?_eq_none (by rw [readBytes_length]; omega)]

/-! ## A drop and its collection -/

/-- **A drop together with its collection**: what the two accounts hold at one moment. `drop` is the
560 bytes of the drop's account, as in `LeanDrop.VerifyHistory`; `coll` is all of the data of the
collection's account, however long that is. -/
structure World where
  /-- the 560 bytes of the drop's account -/
  drop : List UInt8
  /-- the data of the collection's account, all of it -/
  coll : List UInt8

/-- An NFT a claim made: the buyer's address, and the data of the asset's account as the claim left
it. -/
structure Nft where
  /-- the address of the account that claimed it -/
  buyer : List UInt8
  /-- all of the data of the asset's account -/
  data : List UInt8

/-- The creator a drop's 560 bytes record: bytes 288 to 320 (`offCreator`). -/
def creatorOf (b : List UInt8) : List UInt8 := (b.drop 288).take 32

/-- The name prefix a drop's bytes record: the bytes from 112 (`offName`), as many as byte 9
(`offNameLen`) says. -/
def namePrefix (b : List UInt8) : List UInt8 := (b.drop 112).take (byteAt b 9)

/-- The URI prefix a drop's bytes record: the bytes from 144 (`offUri`), as many as byte 10
(`offUriLen`) says. -/
def uriPrefix (b : List UInt8) : List UInt8 := (b.drop 144).take (byteAt b 10)

/-- The URI of the NFT with the number `number` of the drop whose account holds `b`: the drop's URI
prefix, the number and `.json`; or, on a drop of packs (byte 554, `offCards`, not 0), the URI prefix
and `pack.json`. -/
def uriOfBytes (b : List UInt8) (number : Nat) : List UInt8 :=
  if byteAt b 554 = 0 then uriPrefix b ++ decimal number ++ dotJson
  else uriPrefix b ++ VerifyNames.packJson

/-- **The NFT with the number `number` of the drop whose account holds `b`, owned by `owner`**, as
Core's model makes an asset (`LeanDrop.VerifyCore.assetV1`): owned by `owner`, in the collection the
drop records, named the drop's name prefix and the number in decimal, with the URI `uriOfBytes` says:
the drop's URI prefix, the number and `.json`, or on a drop of packs the prefix and `pack.json`. -/
def nftOf (b owner : List UInt8) (number : Nat) : List UInt8 :=
  assetV1 owner (recordedCollection b) (namePrefix b ++ decimal number) (uriOfBytes b number)

/-! ## The three kinds of step -/

/-- **An opening went through, on the machine the theorems about an opening are about, and left the
world `w`.** `openDrop` ran from `s` and ended in `.ok`, in `s'`; `o` is what its checks found; `w`
is what `s'` holds: the 560 bytes of the drop's account, and all of the data of the collection's.

What is assumed of the machine is what `LeanDrop.VerifyCore.openDrop_makes_the_collection`,
`LeanDrop.VerifyText.openDrop_leaves_text_prefixes` and
`LeanDrop.VerifyAddress.openDrop_leaves_its_own_collection` take between them, and no more. -/
structure OpenRun (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (o : OpenArgs) (w : World) : Prop where
  /-- the opening went through -/
  ran : openDrop a0 n progId ixPtr ixLen s = .ok () s'
  /-- with the checks it passed (`openChecks_ok`) -/
  checked : OpenChecked s a0 progId ixPtr ixLen o
  /-- where the stack, the input and the instruction's data are, and how long the accounts' data may
  be (`LeanDrop.VerifyPayment.OpenSetting`) -/
  setting : OpenSetting s o ixPtr
  /-- and room on the stack for the call to Metaplex Core (`LeanDrop.VerifyCore.OpenCallSetting`) -/
  call_setting : OpenCallSetting s o ixPtr
  /-- the addresses the check of the collection's address hashes are off the stack it takes
  (`LeanDrop.VerifyCollection.CollectionSetting`) -/
  collection_setting : CollectionSetting s o progId ixPtr
  /-- the instruction's data is after the whole entry of the last account, as Solana lays it out: Core's
  program's, or on a drop of pictures the pictures account's (`LeanDrop.VerifyText.openEnd`) -/
  data_after : VerifyText.openEnd s o ≤ ixPtr.toNat
  /-- the System program is as lean-svm models it -/
  system : SystemModelled s
  /-- Metaplex Core is as `LeanDrop.CoreModel` models it, at `r` lamports of rent a byte -/
  core : CoreModelled r s
  /-- no two full entries of the opening's input, which has six accounts, hold the same address:
  Solana's layout of an instruction's accounts, which lean-svm's memory does not enforce
  (`LeanDrop.VerifyChecks.DistinctAccounts`). So the authority's address is not the payer's
  (`OpenChecked.authority_is_not_the_payer`) -/
  distinct : DistinctAccounts s a0 6
  /-- the drop's account holds `w.drop` when the opening ends -/
  drop : w.drop = s'.readBytes (AccountView.dataPtr o.drop) 560
  /-- and the collection's account holds `w.coll` -/
  coll : w.coll = dataOf s' o.collection

/-- **An opening went through and left `w`**: there is such a run, at some rent. -/
def Opening (w : World) : Prop :=
  ∃ (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (o : OpenArgs), OpenRun r a0 n progId ixPtr ixLen s s' o w

/-- **A claim went through, on the machine `LeanDrop.VerifyCore.claim_mints` is about, from the world
`w` to the world `w'`, and made `nft`.** `claim` ran from `s` and ended in `.ok`, in `s'`; `c` is the
accounts its checks found. In `s` the drop's account (`c.drop`) holds `w.drop` and the collection's
account (`c.collection`, which the checks found to be at the address the drop records) holds exactly
`w.coll`: its data is that long and is those bytes. `w'` is what the two hold in `s'`, and `nft` is
the buyer's address and what the asset's account (`c.asset`) holds in `s'`.

Two things `claim_mints` takes are not here, and are derived of every claim in a life
(`ClaimRun.mints`): that the lengths the drop records fit (`LeanDrop.VerifyNames.Lengths`), and that
the collection has room for its counts (`LeanDrop.VerifyCore.CollectionFits`). Nor is it assumed that
the collection's account is Core's: the model does not go through otherwise
(`ClaimRun.collection_was_cores`). -/
structure ClaimRun (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (c : ClaimAccounts) (sp : Splits) (w : World)
    (nfts : List Nft) (w' : World) : Prop where
  /-- the claim went through -/
  ran : claim a0 n progId ixPtr ixLen s = .ok () s'
  /-- with the checks it passed (`claimAccounts_ok`) -/
  checked : ClaimChecked s a0 progId c
  /-- and the drop's other treasuries its checks found (`splitAccounts`) -/
  split : SplitChecked s c sp
  /-- where the stack and the input are, and how long the accounts' data may be
  (`LeanDrop.VerifyFrame.Setting`) -/
  setting : Setting s c sp
  /-- the drop has no pictures (byte 553 of its data, `offPictures`, is 0): what this file proves is
  of the NFTs of a drop with none -/
  no_pictures : NoPictures s c
  /-- the System program is as lean-svm models it -/
  system : SystemModelled s
  /-- Metaplex Core is as `LeanDrop.CoreModel` models it, at `r` lamports of rent a byte -/
  core : CoreModelled r s
  /-- no two full entries of the claim's input, of its eight accounts, hold the same address:
  Solana's layout of an instruction's accounts, which lean-svm's memory does not enforce
  (`LeanDrop.VerifyChecks.DistinctAccounts`). So the authority's address is not the buyer's
  (`ClaimChecked.authority_is_not_the_buyer`). A treasury that is the buyer is no exception: its
  entry is a reference back to the buyer's, and not a full one -/
  distinct : DistinctAccounts s a0 8
  /-- the drop's account holds `w.drop` when the claim begins -/
  drop_before : w.drop = s.readBytes (AccountView.dataPtr c.drop) 560
  /-- and the collection's account holds `w.coll`, and no more -/
  coll_before : w.coll = dataOf s c.collection
  /-- the drop's account holds `w'.drop` when it ends -/
  drop_after : w'.drop = s'.readBytes (AccountView.dataPtr c.drop) 560
  /-- and the collection's account holds `w'.coll` -/
  coll_after : w'.coll = dataOf s' c.collection
  /-- and the NFTs it made, one to five: one at its sixth account and one at each new asset its checks
  found past all its other accounts (`LeanDrop.VerifyWrites.ExtrasChecked`), as many as it was given
  accounts past those of a claim of one (`LeanDrop.VerifyWrites.fixedOf`), in order; each the buyer's
  address and what the asset's account holds when the claim ends -/
  made : ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧
    (xs ≠ [] → ExtrasChecked s c n xs) ∧
    nfts = (c.asset :: xs).map (fun A =>
      ({ buyer := s.readBytes (AccountView.keyPtr c.buyer) 32, data := dataOf s' A } : Nft))

/-- **A claim went through from `w` to `w'` and made `nfts`**: there is such a run, at some rent. -/
def Claiming (w : World) (nfts : List Nft) (w' : World) : Prop :=
  ∃ (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (c : ClaimAccounts) (sp : Splits),
    ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w'

/-- **A handing back went through, on the machine
`LeanDrop.VerifyCore.handBack_changes_only_the_authority` is about, from the world `w` to the world
`w'`.** `handBack` ran from `s` and ended in `.ok`, in `s'`; `b` is the accounts its checks found. In
`s` the drop's account holds `w.drop` and the collection's account exactly `w.coll`; `w'` is what the
two hold in `s'`.

`distinct` is what `LeanDrop.VerifyCore.handBack_takes_the_collection_from_its_authority` takes
beside those. What a handing back does to the two accounts (`HandBackRun.step`) is proven without
it; what it found of them (`HandBackRun.found`), and so that a life has one handing back at most
(`Life.hands_back_once`), is proven from it. -/
structure HandBackRun (r : UInt64) (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (b : HandBackAccounts) (w w' : World) : Prop where
  /-- the handing back went through -/
  ran : handBack a0 progId s = .ok () s'
  /-- with the checks it passed (`handBackAccounts_ok`) -/
  checked : HandBackChecked s a0 progId b
  /-- where the stack and the input are, and how long the accounts' data may be
  (`LeanDrop.VerifyHandBack.HandBackSetting`) -/
  setting : HandBackSetting s b
  /-- Metaplex Core is as `LeanDrop.CoreModel` models it, at `r` lamports of rent a byte -/
  core : CoreModelled r s
  /-- no two full entries of the handing back's input, which has six accounts, hold the same
  address: Solana's layout of an instruction's accounts, which lean-svm's memory does not enforce
  (`LeanDrop.VerifyChecks.DistinctAccounts`). So the authority's address is not Core's own, nor the
  creator's (`HandBackChecked.authority_is_not_core`, `HandBackChecked.authority_is_not_the_creator`) -/
  distinct : DistinctAccounts s a0 6
  /-- the drop's account holds `w.drop` when the handing back begins -/
  drop_before : w.drop = s.readBytes (AccountView.dataPtr b.drop) 560
  /-- and the collection's account holds `w.coll`, and no more -/
  coll_before : w.coll = dataOf s b.collection
  /-- the drop's account holds `w'.drop` when it ends -/
  drop_after : w'.drop = s'.readBytes (AccountView.dataPtr b.drop) 560
  /-- and the collection's account holds `w'.coll` -/
  coll_after : w'.coll = dataOf s' b.collection

/-- **A handing back went through from `w` to `w'`**: there is such a run, at some rent. -/
def HandingBack (w w' : World) : Prop :=
  ∃ (r : UInt64) (a0 : AccountView) (progId : Ptr) (s s' : SvmState) (b : HandBackAccounts),
    HandBackRun r a0 progId s s' b w w'

/-! ## A life -/

/-- **The life of a drop and its collection.** `Life w0 handedBack nfts w`: an opening went through
and left the drop's account and the collection's holding `w0`; after it some claims and handings back
went through, any number of them in any order, each beginning with what the one before it left, the
last of which left the two accounts holding `w`. `nfts` is the NFTs the claims among them made, in
order, and `handedBack` is whether there was a handing back among them.

**What is assumed**, beside what each step assumes of the machine it ran on (`OpenRun`, `ClaimRun`,
`HandBackRun`: Core as modelled, among it), is that the world a step begins with is the world the
life before it ended with. For the drop's account that is Solana's rule, as in
`LeanDrop.VerifyHistory.History`. For the collection's account it is more than Solana's rule: see
the head of this file. -/
inductive Life (w0 : World) : Bool → List Nft → World → Prop
  /-- an opening went through, and left `w0` -/
  | opened : Opening w0 → Life w0 false [] w0
  /-- and then, the two accounts holding `w`, a claim went through, made `nfts` (one to five) and left
  `w'` -/
  | claimed {k : Bool} {ns : List Nft} {w w' : World} {nfts : List Nft} :
      Life w0 k ns w → Claiming w nfts w' → Life w0 k (ns ++ nfts) w'
  /-- or a handing back went through and left `w'` -/
  | handedBack {k : Bool} {ns : List Nft} {w w' : World} :
      Life w0 k ns w → HandingBack w w' → Life w0 true ns w'

/-- A life begins with an opening. -/
theorem Life.opening {w0 w : World} {k : Bool} {ns : List Nft} (h : Life w0 k ns w) :
    Opening w0 := by
  induction h with
  | opened ho => exact ho
  | claimed _ _ ih => exact ih
  | handedBack _ _ ih => exact ih

/-! ## What an opening leaves -/

section opening

variable {r : UInt64} {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
  {s s' : SvmState} {o : OpenArgs} {w : World}

/-- **It is the opening of a history, and leaves prefixes that are text**
(`LeanDrop.VerifyText.openDrop_leaves_text_prefixes`). -/
theorem OpenRun.opens (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    Opens w.drop ∧ TextPrefixes w.drop := by
  obtain ⟨o', ho', hk⟩ := VerifyText.openDrop_leaves_text_prefixes a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  rw [h.drop]
  exact hk h.setting h.call_setting h.system h.data_after

/-- **The collection it records is the drop's own**: the program's address for the seeds "coll", the
drop's address and the bump the opening gave, with the drop's address and the program's as they were
in `s` (`LeanDrop.VerifyAddress.openDrop_leaves_its_own_collection`). -/
theorem OpenRun.records_its_own_collection (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    recordedCollection w.drop =
      Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
        ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker) := by
  obtain ⟨o', ho', hk⟩ :=
    VerifyAddress.openDrop_leaves_its_own_collection a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  rw [h.drop]
  exact (hk h.setting h.call_setting h.system h.data_after h.collection_setting).2

/-- **The collection it makes, with no royalty creators**
(`LeanDrop.VerifyCore.openDrop_makes_the_collection`). -/
theorem OpenRun.collection (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) (hz : o.creators = 0) :
    w.coll = collectionV1 (s.readBytes (AccountView.keyPtr o.authority) 32)
      (VerifyCore.collName s o ixPtr) (VerifyCore.collUri s o ixPtr) := by
  obtain ⟨o', ho', hmk⟩ :=
    VerifyCore.openDrop_makes_the_collection r a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  have O := hmk h.setting h.call_setting h.system h.core h.distinct hz
  rw [h.coll]
  unfold dataOf
  rw [O.len]
  exact O.data

/-- **The collection it makes, with royalty creators**
(`LeanDrop.VerifyCore.openDrop_makes_the_collection_with_royalties`). -/
theorem OpenRun.collection_with_royalties (h : OpenRun r a0 n progId ixPtr ixLen s s' o w)
    (hz : o.creators ≠ 0) :
    w.coll = collectionWithRoyalties (s.readBytes (AccountView.keyPtr o.authority) 32)
      (VerifyCore.collName s o ixPtr) (VerifyCore.collUri s o ixPtr)
      (s.readU16 (ixPtr + ixRoyalty)).toNat (VerifyCore.collCreators s o ixPtr) := by
  obtain ⟨o', ho', hmk⟩ :=
    VerifyCore.openDrop_makes_the_collection_with_royalties r a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  have O := hmk h.setting h.call_setting h.system h.core h.distinct hz
  rw [h.coll]
  unfold dataOf
  rw [O.len]
  exact O.data

/-- Either way it is a collection as the model makes one with no plugins, and then the plugins:
nothing, or the royalties. -/
theorem OpenRun.made (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    ∃ tail : List UInt8,
      w.coll = collectionV1 (s.readBytes (AccountView.keyPtr o.authority) 32)
        (VerifyCore.collName s o ixPtr) (VerifyCore.collUri s o ixPtr) ++ tail ∧
      (o.creators = 0 → tail = []) ∧
      (o.creators ≠ 0 → tail = royaltiesSection
        (collectionV1 (s.readBytes (AccountView.keyPtr o.authority) 32)
          (VerifyCore.collName s o ixPtr) (VerifyCore.collUri s o ixPtr)).length
        (s.readU16 (ixPtr + ixRoyalty)).toNat (VerifyCore.collCreators s o ixPtr)) := by
  by_cases hz : o.creators = 0
  · exact ⟨[], by rw [List.append_nil]; exact h.collection hz, fun _ => rfl, fun hn => absurd hz hn⟩
  · exact ⟨_, h.collection_with_royalties hz, fun hn => absurd hn hz, fun _ => rfl⟩

/-- **What is read from the collection an opening leaves.** Its update authority is the address of
the account the opening was given as the drop's authority; its name and its URI are the ones in the
opening's data; both its counts are 0; and it has room for them. -/
theorem OpenRun.reads (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    updateAuthority w.coll = s.readBytes (AccountView.keyPtr o.authority) 32 ∧
    nameOf w.coll = VerifyCore.collName s o ixPtr ∧
    uriOf w.coll = VerifyCore.collUri s o ixPtr ∧
    everMinted w.coll = 0 ∧ nowHeld w.coll = 0 ∧ HasRoom w.coll := by
  obtain ⟨tail, e, -, -⟩ := h.made
  have hn := h.checked.coll_name_fits
  have hu := h.checked.coll_uri_fits
  obtain ⟨r1, r2, r3, -, r5, r6, r7⟩ := reads_collectionV1 tail
    (auth := s.readBytes (AccountView.keyPtr o.authority) 32)
    (name := VerifyCore.collName s o ixPtr) (uri := VerifyCore.collUri s o ixPtr)
    (readBytes_length ..)
    (by unfold VerifyCore.collName; rw [readBytes_length]; omega)
    (by unfold VerifyCore.collUri; rw [readBytes_length]; omega)
  rw [e]
  exact ⟨r1, r2, r3, r5, r6, r7⟩

/-- **And its plugins**: none if the opening named no royalty creators, and otherwise the royalties
as the model writes them (`LeanDrop.VerifyCore.royaltiesSection`), of the royalty and the creators in
the opening's data. -/
theorem OpenRun.plugins (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    (o.creators = 0 → pluginsOf w.coll = []) ∧
    (o.creators ≠ 0 → pluginsOf w.coll = royaltiesSection
      (49 + (VerifyCore.collName s o ixPtr).length + (VerifyCore.collUri s o ixPtr).length)
      (s.readU16 (ixPtr + ixRoyalty)).toNat (VerifyCore.collCreators s o ixPtr)) := by
  obtain ⟨tail, e, t0, t1⟩ := h.made
  have hn := h.checked.coll_name_fits
  have hu := h.checked.coll_uri_fits
  obtain ⟨-, -, -, r4, -⟩ := reads_collectionV1 tail
    (auth := s.readBytes (AccountView.keyPtr o.authority) 32)
    (name := VerifyCore.collName s o ixPtr) (uri := VerifyCore.collUri s o ixPtr)
    (readBytes_length ..)
    (by unfold VerifyCore.collName; rw [readBytes_length]; omega)
    (by unfold VerifyCore.collUri; rw [readBytes_length]; omega)
  rw [e, r4]
  refine ⟨t0, fun hz => ?_⟩
  rw [t1 hz, VerifyCore.collectionV1_length _ _ _ (readBytes_length ..)]

/-- **The update authority an opening gives the collection is the drop's own authority**: the
program's address for the seeds "auth", the drop's address and the bump the opening gave: the
SHA-256 of "auth", the drop's address, that bump, the program's address and "ProgramDerivedAddress",
with the addresses as they were in `s` (`LeanDrop.VerifyCollection.openDrop_checks_what_it_made`,
whose `AuthoritySetting` follows from what an `OpenRun` carries). -/
theorem OpenRun.authority_is_the_drop's (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    updateAuthority w.coll =
      Sha256.hash (authTag ++ s.readBytes (AccountView.keyPtr o.drop) 32 ++ [s.readU8 (ixPtr + 1)]
        ++ s.readBytes progId 32 ++ pdaMarker) := by
  obtain ⟨o', ho', hk, -⟩ :=
    VerifyCollection.openDrop_checks_what_it_made a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  rw [h.reads.1]
  have hs := h.setting
  have ho := h.checked
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have z1 := hs.sizes o.collection (by simp)
  have hlow := hs.low
  have hroom := hs.room
  have hstack := hs.stack
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have ed : (AccountView.keyPtr o.drop).toNat = o.drop.toNat + 8 := by
    show (o.drop + 8).toNat = _; aw
  have ea : (AccountView.keyPtr o.authority).toNat = o.authority.toNat + 8 := by
    show (o.authority + 8).toNat = _; aw
  obtain ⟨p1, p2⟩ := h.collection_setting.program
  have hdl := hs.data_low
  have hda := hs.data_above
  have e1 : (ixPtr + 1).toNat = ixPtr.toNat + 1 := by show (ixPtr + 1).toNat = _; aw
  exact hk ⟨by omega, ⟨by omega, Or.inr (by omega)⟩, ⟨by omega, Or.inr (by omega)⟩,
    ⟨p1, by omega⟩, ⟨by omega, Or.inr (by omega)⟩⟩

/-- **A drop an opening leaves has one to four treasuries**: the count at byte 452 of its data
(`offTreasuries`), of the split it records, which is one it can pay
(`LeanDrop.VerifyText.openDrop_records_a_split`). -/
theorem OpenRun.treasuries (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) :
    1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4 := by
  obtain ⟨o', ho', hk⟩ := VerifyText.openDrop_records_a_split a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  have hsplit := hk h.setting h.call_setting h.system h.data_after
  rw [h.drop, byteAt_readBytes s' _ 560 452 (by omega)]
  exact ⟨hsplit.split.1, hsplit.split.2.1⟩

/-- **A drop an opening leaves has phases it can sell in** (`PhasesValid`): one to three, each
starting after the one before, the stop (if any) after the last one's start, and each one's price
times the cap fitting in 64 bits (`LeanDrop.VerifyText.openDrop_records_valid_phases`). -/
theorem OpenRun.phases (h : OpenRun r a0 n progId ixPtr ixLen s s' o w) : PhasesValid w.drop := by
  obtain ⟨o', ho', hk⟩ := VerifyText.openDrop_records_valid_phases a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := openChecked_unique h.checked ho'
  rw [h.drop]
  exact hk h.setting h.call_setting h.system h.data_after

end opening

/-! ## What a claim does -/

/-- The name a claim gives its NFT (`LeanDrop.VerifyCore.nftName`), said of the drop's bytes: the
name prefix they record and the number after the count they hold, in decimal. -/
theorem nftName_readBytes (s : SvmState) (d : UInt64) (hl : Lengths s d) :
    nftName s d
      = namePrefix (s.readBytes d 560) ++ decimal (minted (s.readBytes d 560) + 1) := by
  have hn : (s.mem (d + UInt64.ofNat 9)).toNat ≤ 32 := hl.name
  have e9 := byteAt_readBytes s d 560 9 (by omega)
  have en : ((s.readBytes d 560).drop 112).take (s.mem (d + UInt64.ofNat 9)).toNat
      = s.readBytes (d + UInt64.ofNat 112) (s.mem (d + UInt64.ofNat 9)).toNat := by
    rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]
  unfold namePrefix
  rw [e9, en, minted_readBytes]
  rfl

/-- Whether a drop is of packs, read from its account or from its bytes. -/
theorem cards_readBytes (s : SvmState) (d : UInt64) :
    (s.readU8 (d + offCards)).toUInt64 = 0 ↔ byteAt (s.readBytes d 560) 554 = 0 := by
  rw [byteAt_readBytes s d 560 554 (by omega)]
  show (s.mem (d + UInt64.ofNat 554)).toUInt64 = 0 ↔ (s.mem (d + UInt64.ofNat 554)).toNat = 0
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [UInt8.toNat_toUInt64] at this
    exact this
  · intro h
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64]
    exact h

/-- And its URI (`LeanDrop.VerifyCore.nftUri`): the URI prefix, that number and `.json`, or on a drop
of packs the URI prefix and `pack.json` (`uriOfBytes`). -/
theorem nftUri_readBytes (s : SvmState) (d : UInt64) (hl : Lengths s d) :
    nftUri s d = uriOfBytes (s.readBytes d 560) (minted (s.readBytes d 560) + 1) := by
  have hu : (s.mem (d + UInt64.ofNat 10)).toNat ≤ 128 := hl.uri
  have e10 := byteAt_readBytes s d 560 10 (by omega)
  have eu : ((s.readBytes d 560).drop 144).take (s.mem (d + UInt64.ofNat 10)).toNat
      = s.readBytes (d + UInt64.ofNat 144) (s.mem (d + UInt64.ofNat 10)).toNat := by
    rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]
  have hc := cards_readBytes s d
  unfold nftUri uriOfBytes uriPrefix
  rw [e10, eu, minted_readBytes]
  by_cases h0 : (s.readU8 (d + offCards)).toUInt64 = 0
  · rw [if_pos h0, if_pos (hc.mp h0)]; rfl
  · rw [if_neg h0, if_neg (fun h => h0 (hc.mpr h))]; rfl

/-- The NFT of a number depends on a drop's terms only: on the collection and the two prefixes it
records, none of which is among the counts. -/
theorem nftOf_of_terms {b b' : List UInt8} (h : terms b = terms b') (owner : List UInt8)
    (number : Nat) : nftOf b owner number = nftOf b' owner number := by
  have e1 : recordedCollection b = recordedCollection b' :=
    slice_of_terms h 80 32 (Or.inr (by omega))
  have e2 : namePrefix b = namePrefix b' := by
    unfold namePrefix
    rw [byteAt_of_terms h 9 (by omega), slice_of_terms h 112 _ (Or.inr (by omega))]
  have e3 : uriPrefix b = uriPrefix b' := by
    unfold uriPrefix
    rw [byteAt_of_terms h 10 (by omega), slice_of_terms h 144 _ (Or.inr (by omega))]
  have e4 : uriOfBytes b number = uriOfBytes b' number := by
    unfold uriOfBytes
    rw [byteAt_of_terms h 554 (by omega), e3]
  unfold nftOf
  rw [e1, e2, e4]

section claim

variable {r : UInt64} {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
  {s s' : SvmState} {c : ClaimAccounts} {sp : Splits} {w w' : World} {nfts : List Nft}

/-- The name of the drop's NFT numbered `k` (`LeanDrop.VerifyNft.nameOf`), said of the drop's bytes:
the name prefix they record and `k` in decimal. -/
theorem nameOf_readBytes (s : SvmState) (d : UInt64) (hl : Lengths s d) (k : Nat) :
    VerifyNft.nameOf s d k = namePrefix (s.readBytes d 560) ++ decimal k := by
  have hn : (s.mem (d + UInt64.ofNat 9)).toNat ≤ 32 := hl.name
  have e9 := byteAt_readBytes s d 560 9 (by omega)
  have en : ((s.readBytes d 560).drop 112).take (s.mem (d + UInt64.ofNat 9)).toNat
      = s.readBytes (d + UInt64.ofNat 112) (s.mem (d + UInt64.ofNat 9)).toNat := by
    rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]
  unfold namePrefix
  rw [e9, en]
  rfl

/-- And its URI (`LeanDrop.VerifyNft.uriOf`): the URI prefix, `k` and `.json`, or on a drop of packs
the URI prefix and `pack.json` (`uriOfBytes`). -/
theorem uriOf_readBytes (s : SvmState) (d : UInt64) (hl : Lengths s d) (k : Nat) :
    VerifyNft.uriOf s d k = uriOfBytes (s.readBytes d 560) k := by
  have hu : (s.mem (d + UInt64.ofNat 10)).toNat ≤ 128 := hl.uri
  have e10 := byteAt_readBytes s d 560 10 (by omega)
  have eu : ((s.readBytes d 560).drop 144).take (s.mem (d + UInt64.ofNat 10)).toNat
      = s.readBytes (d + UInt64.ofNat 144) (s.mem (d + UInt64.ofNat 10)).toNat := by
    rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]
  have hc := cards_readBytes s d
  unfold VerifyNft.uriOf uriOfBytes uriPrefix
  rw [e10, eu]
  by_cases h0 : (s.readU8 (d + offCards)).toUInt64 = 0
  · rw [if_pos h0, if_pos (hc.mp h0)]; rfl
  · rw [if_neg h0, if_neg (fun h => h0 (hc.mpr h))]; rfl

/-- The count of a drop's treasuries, in a claim's input, as its bytes have it. -/
theorem treasuries_readBytes (s : SvmState) (c : ClaimAccounts) :
    byteAt (s.readBytes (AccountView.dataPtr c.drop) 560) 452
      = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat :=
  byteAt_readBytes s _ 560 452 (by omega)

/-- The new assets a claim's checks found are one list: of two with as many as the claim's accounts
past those of a claim of one, each found so when there are any, they are the same. -/
theorem extras_eq {s : SvmState} {c : ClaimAccounts} {n : UInt64} {xs ys : List AccountView}
    (hx : xs.length = (n - fixedOf s c).toNat) (hy : ys.length = (n - fixedOf s c).toNat)
    (ex : xs ≠ [] → ExtrasChecked s c n xs) (ey : ys ≠ [] → ExtrasChecked s c n ys) : xs = ys := by
  by_cases h0 : xs = []
  · subst h0
    exact (List.length_eq_zero_iff.mp (by rw [hy, ← hx]; rfl)).symm
  · have h1 : ys ≠ [] := fun e => h0 (List.length_eq_zero_iff.mp (by rw [hx, ← hy, e]; rfl))
    exact (ex h0).unique (ey h1)

/-- The collection's entry, in a claim's input, does not run off the end of the address space. -/
theorem ClaimRun.collection_in_range (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w') :
    c.collection.toNat + 88 + lenOf s c.collection < 2 ^ 64 := by
  have L := layout h.checked h.split h.setting
  have l5 := L.asset
  have hlt := c.asset.toNat_lt
  omega

/-- **What a claim leaves, with Core as modelled** (`LeanDrop.VerifyCore.Minted`, of the NFTs it
made), of a claim on a drop whose lengths fit, with one to four treasuries, and a collection whose
data has room for its counts: what `LeanDrop.VerifyCore.claim_mints` proves, its hypotheses about
what the accounts hold being met by the world the claim begins with. Every claim of a life is such a
claim (`Life.fits`, `Life.treasuries`, `Life.room`). -/
theorem ClaimRun.mints (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w')
    (hf : Fits w.drop) (htr : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4) (hr : HasRoom w.coll) :
    ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧
      (xs ≠ [] → ExtrasChecked s c n xs) ∧
      nfts = (c.asset :: xs).map (fun A =>
        ({ buyer := s.readBytes (AccountView.keyPtr c.buyer) 32, data := dataOf s' A } : Nft)) ∧
      Minted r s s' c sp xs := by
  obtain ⟨xs, hlen, hEC, hnfts⟩ := h.made
  obtain ⟨c', hc', hm⟩ := VerifyCore.claim_mints r a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := claimChecked_unique h.checked hc'
  rw [h.drop_before, treasuries_readBytes] at htr
  obtain ⟨ys, hys, hEC', M⟩ := hm sp h.split h.setting ((fits_readBytes s _).mp (by
      rw [← h.drop_before]; exact hf)) h.no_pictures (Or.inr htr) h.system h.core h.distinct
    ((hasRoom_iff_collectionFits h.collection_in_range).mp (by rw [← h.coll_before]; exact hr))
  obtain rfl := extras_eq hys hlen hEC' hEC
  exact ⟨ys, hys, hEC', hnfts, M⟩

/-- **A claim of a life mints as many as it made NFTs**: one more than the new assets its checks
found past its first, and the drop counts them (`LeanDrop.VerifyFrame.claim_is_k_steps`). -/
theorem ClaimRun.counts (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w')
    (hf : Fits w.drop) (htr : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4) (hr : HasRoom w.coll) :
    minted w'.drop = minted w.drop + nfts.length := by
  obtain ⟨xs, hlen, -, hnfts, -⟩ := h.mints hf htr hr
  obtain ⟨c', hc', hk⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' h.ran
  obtain rfl := claimChecked_unique h.checked hc'
  have hl : Lengths s (AccountView.dataPtr c.drop) :=
    (fits_readBytes s _).mp (by rw [← h.drop_before]; exact hf)
  rw [h.drop_before, treasuries_readBytes] at htr
  have hMS := VerifyMany.manySetting_of_model (n := n) (Or.inr htr) h.core
    (h.checked.authority_is_not_the_buyer h.distinct)
    ((hasRoom_iff_collectionFits h.collection_in_range).mp (by rw [← h.coll_before]; exact hr))
  obtain ⟨-, -, -, h2, -, -⟩ := hk sp h.split h.setting hl h.no_pictures hMS (Or.inl h.system)
  rw [hnfts, List.length_map, List.length_cons, hlen, h.drop_after, h.drop_before, minted_readBytes,
    minted_readBytes]
  exact h2

/-- A claim of a life that made one NFT mints one more (`ClaimRun.counts`). -/
theorem ClaimRun.counts_one (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w')
    (hf : Fits w.drop) (htr : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4) (hr : HasRoom w.coll)
    (h1 : nfts.length = 1) : minted w'.drop = minted w.drop + 1 := by
  rw [h.counts hf htr hr, h1]

/-- **The collection a claim was given was Core's, and a collection.** This is not assumed of a
step: the model of Core does not go through otherwise. -/
theorem ClaimRun.collection_was_cores (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w')
    (hf : Fits w.drop) (htr : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4) (hr : HasRoom w.coll) :
    IsCore s (AccountView.ownerPtr c.collection) ∧ s.mem (AccountView.dataPtr c.collection) = 5 := by
  obtain ⟨_, -, -, -, M⟩ := h.mints hf htr hr
  exact M.collection_was_cores

/-- **What a claim does to the two accounts.** Of a claim on a drop whose lengths fit, with one to
four treasuries, and a collection whose data has room for its counts: it is a claim of a history
(`LeanDrop.VerifyHistory.Claims`); it changes nothing of the collection's data but its two counts,
nor how long that data is; and each of the two counts is more by the number of NFTs it made. -/
theorem ClaimRun.step (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w')
    (hf : Fits w.drop) (htr : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4) (hr : HasRoom w.coll) :
    Claims w.drop w'.drop ∧
    SameOutside (countsOffset w.coll) (countsOffset w.coll + 8) w'.coll w.coll ∧
    everMinted w'.coll = everMinted w.coll + nfts.length ∧
    nowHeld w'.coll = nowHeld w.coll + nfts.length := by
  obtain ⟨xs, hlen, -, hnfts, M⟩ := h.mints hf htr hr
  have hnw := h.collection_in_range
  have hr' : HasRoom (dataOf s c.collection) := by rw [← h.coll_before]; exact hr
  have hroom : 41 + nameLength (dataOf s c.collection) + uriLength (dataOf s c.collection) + 8
      ≤ lenOf s c.collection := by
    have := hr'
    unfold HasRoom countsOffset at this
    rwa [dataOf_length] at this
  obtain ⟨-, -, ec⟩ := reads_in_memory hnw (by omega)
  have hdp := dataPtr_toNat (A := c.collection) (by omega)
  have ecN : (collCounts s (AccountView.dataPtr c.collection)).toNat
      = c.collection.toNat + 88 + countsOffset (dataOf s c.collection) := by
    rw [ec, toNat_add_ofNat _ _ (by unfold countsOffset; omega)]
    omega
  have hsame : SameOutside (countsOffset (dataOf s c.collection))
      (countsOffset (dataOf s c.collection) + 8) (dataOf s' c.collection)
      (dataOf s c.collection) :=
    sameOutside_of_frame hnw fun x h1 h2 h3 => M.collection_rest x (by omega) h2 (by omega)
  have hlen' : lenOf s' c.collection = lenOf s c.collection := by
    have := hsame.1
    rwa [dataOf_length, dataOf_length] at this
  have hr'' : HasRoom (dataOf s' c.collection) := hsame.of_counts.hasRoom hr'
  have hnw' : c.collection.toNat + 88 + lenOf s' c.collection < 2 ^ 64 := by rw [hlen']; exact hnw
  have eco := hsame.of_counts.lengths
  obtain ⟨m1, m2⟩ := counts_in_memory hnw hr'
  obtain ⟨m1', m2'⟩ := counts_in_memory hnw' hr''
  have ec' : collCounts s' (AccountView.dataPtr c.collection)
      = collCounts s (AccountView.dataPtr c.collection) := by
    obtain ⟨-, -, e⟩ := reads_in_memory hnw' (by rw [eco.1, hlen']; omega)
    rw [e, ec, eco.2.2]
  have hk : nfts.length = xs.length + 1 := by rw [hnfts, List.length_map, List.length_cons]
  rw [h.drop_before, treasuries_readBytes] at htr
  have hMS := VerifyMany.manySetting_of_model (n := n) (Or.inr htr) h.core
    (h.checked.authority_is_not_the_buyer h.distinct)
    ((hasRoom_iff_collectionFits h.collection_in_range).mp (by rw [← h.coll_before]; exact hr))
  rw [h.coll_after, h.coll_before, h.drop_after, h.drop_before, hk]
  refine ⟨⟨a0, n, progId, ixPtr, ixLen, s, s', c, sp, h.ran, h.checked, h.split, h.setting,
    h.no_pictures, hMS, Or.inl h.system, rfl, rfl⟩, hsame, ?_, ?_⟩
  · rw [m1', ec', M.minted, m1]
  · rw [m2', ec', M.held, m2]

/-- **The NFT a claim leaves, in a drop's own bytes, with nothing assumed of Core.** Of a claim that
goes through on the machine a claim runs on, on a drop whose lengths fit, whatever program answers at
Core's address: when it ends the asset's account is owned by Core's address, and its data, all of it,
is the NFT of the drop the claim began with (`nftOf`: owned by the buyer, in the collection the drop
records, named and with a URI by the drop's prefixes) with the number one more than the drop had
minted. This is `LeanDrop.VerifyNft.claim_leaves_the_nft`, said of the drop's 560 bytes; of the System
program it takes what that does. It is what `ClaimRun.makes` says of the asset, without the model of
Core, the room for the collection's counts, or `DistinctAccounts`. -/
theorem claim_leaves_nftOf {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} {c : ClaimAccounts} {sp : Splits} (h : claim a0 n progId ixPtr ixLen s = .ok () s')
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hnp : NoPictures s c) (hmany : ManySetting s c n)
    (hsys : SystemModelled s ∨ (n = fixedOf s c ∧ VerifyNft.NoTransfer s c sp) ∨
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n))
    (hf : Fits (s.readBytes (AccountView.dataPtr c.drop) 560)) :
    IsCore s' (AccountView.ownerPtr c.asset) ∧
    dataOf s' c.asset = nftOf (s.readBytes (AccountView.dataPtr c.drop) 560)
      (s.readBytes (AccountView.keyPtr c.buyer) 32)
      (minted (s.readBytes (AccountView.dataPtr c.drop) 560) + 1) := by
  obtain ⟨c', hc', k⟩ := VerifyNft.claim_leaves_the_nft a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  have hl : Lengths s (AccountView.dataPtr c.drop) := (fits_readBytes s _).mp hf
  obtain ⟨hown, hlen, hdata⟩ := k sp hsp hs hl hnp hmany hsys
  refine ⟨hown, ?_⟩
  unfold dataOf nftOf
  rw [hlen, hdata, VerifyAddress.recordedCollection_readBytes,
    ← sameKey_bytes hc.collection_recorded, nftName_readBytes s _ hl, nftUri_readBytes s _ hl]

/-- **The NFTs a claim makes.** Of a claim on a drop whose lengths fit, with one to four treasuries,
and a collection whose data has room for its counts, with Core as modelled: the first new asset's
account is Core's when the claim ends; the data of each NFT the claim made, all of it, the one in
place `i` counting from 0, is the NFT of the drop the claim began with (`nftOf`: owned by the buyer,
in the collection the drop records, named and with a URI by the drop's prefixes) numbered `i + 1`
past what the drop had minted; the drop counts them all; and the account the claim was given as the
drop's authority is at the address the collection had as its update authority.

(That each account is Core's and what its data is hold without the model:
`LeanDrop.VerifyNft.claim_leaves_the_nfts`. They are derived here from `LeanDrop.VerifyCore.Minted`.) -/
theorem ClaimRun.makes (h : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w')
    (hf : Fits w.drop) (htr : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4) (hr : HasRoom w.coll) :
    IsCore s' (AccountView.ownerPtr c.asset) ∧
    (∀ (i : Nat) (hi : i < nfts.length),
      (nfts[i]'hi).data = nftOf w.drop (nfts[i]'hi).buyer (minted w.drop + 1 + i)) ∧
    minted w'.drop = minted w.drop + nfts.length ∧
    s.readBytes (AccountView.keyPtr c.auth) 32 = updateAuthority w.coll := by
  have hcount := h.counts hf htr hr
  obtain ⟨xs, hlen, -, hnfts, M⟩ := h.mints hf htr hr
  have hl : Lengths s (AccountView.dataPtr c.drop) := by
    refine (fits_readBytes s _).mp ?_
    rw [← h.drop_before]; exact hf
  have ecoll : s.readBytes (AccountView.keyPtr c.collection) 32 = recordedCollection w.drop := by
    rw [h.drop_before, VerifyAddress.recordedCollection_readBytes]
    exact (sameKey_bytes h.checked.collection_recorded).symm
  have hroom : 41 + nameLength (dataOf s c.collection) + uriLength (dataOf s c.collection) + 8
      ≤ lenOf s c.collection := by
    have := hr
    rw [h.coll_before] at this
    unfold HasRoom countsOffset at this
    rwa [dataOf_length] at this
  have hm : minted w.drop = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat := by
    rw [h.drop_before, minted_readBytes]
  refine ⟨M.owner, fun i hi => ?_, hcount, ?_⟩
  · subst hnfts
    simp only [List.getElem_map]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      unfold dataOf nftOf
      rw [M.len, M.data, ecoll, nftName_readBytes s _ hl, nftUri_readBytes s _ hl, ← h.drop_before]
    | succ i =>
      simp only [List.getElem_cons_succ]
      obtain ⟨-, elen, edata⟩ := M.extras i (by simpa using hi)
      unfold dataOf nftOf
      rw [elen, edata, ecoll, nameOf_readBytes s _ hl, uriOf_readBytes s _ hl, ← h.drop_before, hm]
  · rw [h.coll_before, updateAuthority_dataOf (by omega)]
    exact sameKey_bytes M.authority

end claim

/-! ## What a handing back does -/

section handBack

variable {r : UInt64} {a0 : AccountView} {progId : Ptr} {s s' : SvmState} {b : HandBackAccounts}
  {w w' : World}

/-- **The collection a handing back was given was Core's, and a collection.** This is not assumed
of a step: the model of Core does not go through otherwise. -/
theorem HandBackRun.collection_was_cores (h : HandBackRun r a0 progId s s' b w w') :
    IsCore s (AccountView.ownerPtr b.collection) ∧ s.mem (AccountView.dataPtr b.collection) = 5 := by
  obtain ⟨b', hb', hk⟩ :=
    VerifyCore.handBack_changes_only_the_authority r a0 progId s s' h.ran
  obtain rfl := handBackChecked_unique h.checked hb'
  exact (hk h.setting h.core).1

/-- **What a handing back does to the two accounts**, with Core as modelled, of a collection whose
data is at least the 33 bytes that hold an update authority: it is a handing back of a history
(`LeanDrop.VerifyHistory.HandsBack`), which changes nothing of the drop; it changes nothing of the
collection's data but the update authority, nor how long that data is; and the update authority it
leaves is the creator the drop records. This is proven from
`LeanDrop.VerifyCore.handBack_changes_only_the_authority`, whichever of its two cases the model went
through on, and does not use `HandBackRun.distinct`. With that there is the one case
(`HandBackRun.found`), and no second handing back in a life (`Life.hands_back_once`). -/
theorem HandBackRun.step (h : HandBackRun r a0 progId s s' b w w') (hlen : 33 ≤ w.coll.length) :
    HandsBack w.drop w'.drop ∧ SameOutside 1 33 w'.coll w.coll ∧
    updateAuthority w'.coll = creatorOf w.drop := by
  obtain ⟨b', hb', hk⟩ :=
    VerifyCore.handBack_changes_only_the_authority r a0 progId s s' h.ran
  obtain rfl := handBackChecked_unique h.checked hb'
  obtain ⟨-, -, -, hbytes, hframe⟩ := hk h.setting h.core
  have L := handBack_layout h.checked h.setting
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.collection
  have l4 := L.sysProg
  have hstack := h.setting.stack
  have hlt := b.sysProg.toNat_lt
  have hnw : b.collection.toNat + 88 + lenOf s b.collection < 2 ^ 64 := by omega
  have hdp := dataPtr_toNat (A := b.collection) (by omega)
  have hsame : SameOutside 1 33 (dataOf s' b.collection) (dataOf s b.collection) :=
    sameOutside_of_frame hnw fun x h1 h2 h3 => hframe x (by omega) (by omega)
  have hlen0 : 33 ≤ lenOf s b.collection := by
    rw [h.coll_before, dataOf_length] at hlen; exact hlen
  have hlen' : lenOf s' b.collection = lenOf s b.collection := by
    have := hsame.1
    rwa [dataOf_length, dataOf_length] at this
  have ecre : creatorOf (s.readBytes (AccountView.dataPtr b.drop) 560)
      = s.readBytes (AccountView.dataPtr b.drop + offCreator) 32 := by
    show ((s.readBytes (AccountView.dataPtr b.drop) 560).drop 288).take 32
      = s.readBytes (AccountView.dataPtr b.drop + UInt64.ofNat 288) 32
    rw [drop_readBytes s _ (by omega), take_readBytes _ _ (by omega)]
  rw [h.coll_after, h.coll_before, h.drop_after, h.drop_before]
  refine ⟨⟨a0, progId, s, s', b, h.ran, h.checked, h.setting, rfl, rfl⟩, hsame, ?_⟩
  rw [updateAuthority_dataOf (by rw [hlen']; exact hlen0), hbytes, ecre]
  exact (sameKey_bytes h.checked.creator_recorded).symm

/-- **What a handing back found**, with Core as modelled, of a collection whose data is at least the
33 bytes that hold an update authority: the collection's update authority was the address of the
account the handing back was given as the drop's authority; and it was not the creator the drop
records. So a handing back that goes through is of a collection that is not yet the creator's.

This is `LeanDrop.VerifyCore.handBack_takes_the_collection_from_its_authority`, said of the two
accounts' bytes, and it is where `HandBackRun.distinct` is used: the authority's entry, Core's own and
the creator's are three full entries of the input, so the authority account's address is not Core's,
which leaves the model the one way through, and is not the creator's. -/
theorem HandBackRun.found (h : HandBackRun r a0 progId s s' b w w') (hlen : 33 ≤ w.coll.length) :
    updateAuthority w.coll = s.readBytes (AccountView.keyPtr b.auth) 32 ∧
    updateAuthority w.coll ≠ creatorOf w.drop := by
  obtain ⟨b', hb', hk⟩ :=
    VerifyCore.handBack_takes_the_collection_from_its_authority r a0 progId s s' h.ran
  obtain rfl := handBackChecked_unique h.checked hb'
  obtain ⟨-, hauth, hnot, -, -⟩ := hk h.setting h.core h.distinct
  have hlen0 : 33 ≤ lenOf s b.collection := by
    rw [h.coll_before, dataOf_length] at hlen; exact hlen
  have ecre : creatorOf (s.readBytes (AccountView.dataPtr b.drop) 560)
      = s.readBytes (AccountView.dataPtr b.drop + offCreator) 32 := by
    show ((s.readBytes (AccountView.dataPtr b.drop) 560).drop 288).take 32
      = s.readBytes (AccountView.dataPtr b.drop + UInt64.ofNat 288) 32
    rw [drop_readBytes s _ (by omega), take_readBytes _ _ (by omega)]
  rw [h.coll_before, h.drop_before, updateAuthority_dataOf hlen0, ecre]
  refine ⟨(sameKey_bytes hauth).symm, fun e => hnot ?_⟩
  exact sameKey_of_bytes ((sameKey_bytes h.checked.creator_recorded).symm.trans e.symm)

end handBack

/-! ## Over a whole life -/

section life

variable {w0 w : World} {k : Bool} {ns : List Nft}

/-- An opening leaves a drop with one to four treasuries (`OpenRun.treasuries`). -/
theorem Opening.treasuries {w0 : World} (h : Opening w0) :
    1 ≤ byteAt w0.drop 452 ∧ byteAt w0.drop 452 ≤ 4 := by
  obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := h
  exact run.treasuries

/-- And it keeps that count through its history (`History.byte`: byte 452 is not one of the two
counts). -/
theorem treasuries_of_history {w0 w : World} (hh : History w0.drop w.drop) (ho : Opening w0) :
    1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4 := by
  have e : byteAt w.drop 452 = byteAt w0.drop 452 := by
    unfold byteAt; rw [hh.byte 452 (Or.inr (by omega))]
  rw [e]
  exact ho.treasuries

/-- Everything below, by one induction: each needs some of the others to get through a step. -/
theorem Life.invariant (h : Life w0 k ns w) :
    History w0.drop w.drop ∧ HasRoom w.coll ∧ SameBut w.coll w0.coll ∧
    everMinted w.coll = minted w.drop ∧ nowHeld w.coll = minted w.drop ∧
    (k = false → updateAuthority w.coll = updateAuthority w0.coll) ∧
    (k = true → updateAuthority w.coll = creatorOf w0.drop) := by
  induction h with
  | opened ho =>
    obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := ho
    obtain ⟨-, -, -, m1, m2, hroom⟩ := run.reads
    have hopens := run.opens.1
    rw [m1, m2, hopens.spec.1]
    exact ⟨.opened hopens, hroom, SameBut.refl _, rfl, rfl, fun _ => rfl, fun hk => by cases hk⟩
  | claimed hl hc ih =>
    obtain ⟨hist, hroom, hsame, hm, hh, ha0, ha1⟩ := ih
    obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', c, sp, run⟩ := hc
    have htr := treasuries_of_history hist hl.opening
    obtain ⟨hclaims, hout, m1, m2⟩ := run.step hist.fits htr hroom
    have hauth := hout.authority
    rw [m1, m2, hm, hh, run.counts hist.fits htr hroom, hauth]
    exact ⟨hist.claimed hclaims, hout.of_counts.hasRoom hroom, hout.of_counts.trans hsame, rfl, rfl,
      ha0, ha1⟩
  | handedBack hl hb ih =>
    obtain ⟨hist, hroom, hsame, hm, hh, -, -⟩ := ih
    obtain ⟨r, a0, progId, s, s', b, run⟩ := hb
    obtain ⟨hback, hout, hauth⟩ := run.step hroom.authority_within
    obtain ⟨c1, c2⟩ := hout.counts
    have hd := hback.same
    rw [c1, c2, hm, hh, hd, hauth]
    refine ⟨hd ▸ hist.handedBack hback, hout.of_authority.hasRoom hroom,
      hout.of_authority.trans hsame, rfl, rfl, fun hk => (by cases hk), fun _ => ?_⟩
    exact hist.slice 288 32 (Or.inr (by omega))

/-! ### (a) Every life is a history -/

/-- **Every life is a history.** The drop's account, over a life, went through a history in the
sense of `LeanDrop.VerifyHistory`: so everything proven there of every history is true of every life.
Its terms never change (`History.terms`), it counts as collected the sum of the prices it charged
and never mints past its cap (`History.counts`), its claims minted 1, 2, 3, … (`History.numbered`),
and once it has minted its cap it never changes again (`Steps.sold_out`). -/
theorem Life.history (h : Life w0 k ns w) : History w0.drop w.drop := h.invariant.1

/-- So the lengths a drop records for its prefixes fit, at every point of a life: what
`LeanDrop.VerifyCore.claim_mints` takes as `LeanDrop.VerifyNames.Lengths`. -/
theorem Life.fits (h : Life w0 k ns w) : Fits w.drop := h.history.fits

/-- And the drop has one to four treasuries, at every point of a life: what
`LeanDrop.VerifyCore.claim_mints` takes of a claim of more than one NFT. -/
theorem Life.treasuries (h : Life w0 k ns w) : 1 ≤ byteAt w.drop 452 ∧ byteAt w.drop 452 ≤ 4 :=
  treasuries_of_history h.history h.opening

/-- An opening leaves phases it can sell in (`OpenRun.phases`). -/
theorem Opening.phases {w0 : World} (h : Opening w0) : PhasesValid w0.drop := by
  obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := h
  exact run.phases

/-- **The phases are always ones the drop can sell in**, at every point of a life: those the opening
checked, which never change (`LeanDrop.VerifyHistory.phasesValid_of_terms`). -/
theorem Life.phases_valid (h : Life w0 k ns w) : PhasesValid w.drop :=
  (phasesValid_of_terms h.history.terms).mpr h.opening.phases

/-- **What is collected is the sum of the prices charged, and never overflows.** At every point of a
life the drop counts as collected the sum of the prices it charged, one for each NFT minted, each the
price of one of its phases; that is at most the highest phase price times what it has minted; and
for any of its phases' prices and any NFTs more the cap leaves room for, what is collected with them
fits in 64 bits (`History.never_overflows`, its hypothesis met by `Life.phases_valid`). On a drop of one
phase, what is collected is the price times what is minted (`History.collected_one_phase`). -/
theorem Life.sum_collected (h : Life w0 k ns w) :
    (∃ charged : List Nat, charged.length = minted w.drop ∧ collected w.drop = charged.sum ∧
      ∀ p ∈ charged, p ∈ prices w.drop) ∧
    collected w.drop ≤ maxPrice w.drop * minted w.drop ∧
    (∀ p ∈ prices w.drop, ∀ j : Nat, minted w.drop + j ≤ cap w.drop →
      collected w.drop + j * p < 2 ^ 64) ∧
    (phases w.drop ≤ 1 → collected w.drop = price w.drop * minted w.drop) :=
  ⟨h.history.collected_is_sum_of_prices, h.history.collected_le_max,
    (h.history.never_overflows h.opening.phases).2, h.history.collected_one_phase⟩

/-! ### (b) The counts agree -/

/-- **The collection always has room for its counts.** At every point of a life, the collection's
data is long enough for the name and the URI it records and the two counts after them: what
`LeanDrop.VerifyCore.claim_mints` takes as `LeanDrop.VerifyCore.CollectionFits`
(`hasRoom_iff_collectionFits`). The opening leaves it so, and a claim and a handing back keep it;
it is assumed of no step. -/
theorem Life.room (h : Life w0 k ns w) : HasRoom w.coll := h.invariant.2.1

/-- **The collection's counts are the drop's.** At every point of a life, with Core as modelled, the
collection's count of the assets ever minted into it and its count of those it holds now are both
exactly what the drop has minted. (They are the two 32-bit numbers the model keeps at
`LeanDrop.VerifyCore.collCounts`: `counts_in_memory`.) -/
theorem Life.counts (h : Life w0 k ns w) :
    everMinted w.coll = minted w.drop ∧ nowHeld w.coll = minted w.drop :=
  ⟨h.invariant.2.2.2.1, h.invariant.2.2.2.2.1⟩

/-- And so, with what a history says of the drop's count: the collection never counts more than the
drop's cap, which is at most 4,294,967,295; and it has counted as many as there are NFTs in the
life. -/
theorem Life.counts_within_cap (h : Life w0 k ns w) :
    everMinted w.coll ≤ cap w0.drop ∧ nowHeld w.coll ≤ cap w0.drop ∧ cap w0.drop ≤ 4294967295 := by
  obtain ⟨c1, c2⟩ := h.counts
  obtain ⟨hle, -, -, hcap, -⟩ := h.history.counts
  have e := h.history.cap_and_price.1
  rw [c1, c2, ← e]
  exact ⟨hle, hle, hcap⟩

/-! ### (c) The collection is otherwise fixed -/

/-- **The collection is what the opening made, but for its update authority and its two counts.** At
every point of a life, with Core as modelled, the collection's data is as long as the opening left
it, and has the same byte at every place outside bytes 1 to 33 (the update authority) and outside the
8 bytes of the two counts. -/
theorem Life.collection (h : Life w0 k ns w) : SameBut w.coll w0.coll := h.invariant.2.2.1

/-- The same, as an equality of what is outside those two ranges (`fixedPart`): the first byte, the
bytes from 33 up to the counts, and every byte after the counts. -/
theorem Life.collection_fixed (h : Life w0 k ns w) : fixedPart w.coll = fixedPart w0.coll :=
  h.collection.fixedPart

/-- Its first byte is still `5`, Core's mark of a collection. -/
theorem Life.is_a_collection (h : Life w0 k ns w) : w.coll.take 1 = [5] := by
  obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := h.opening
  obtain ⟨tail, e, -, -⟩ := run.made
  have e0 : w0.coll.take 1 = [5] := by
    rw [e]
    simp [collectionV1]
  rw [← e0]
  exact congrArg Prod.fst h.collection_fixed

/-- The collection's data is as long as the opening left it. -/
theorem Life.collection_length (h : Life w0 k ns w) : w.coll.length = w0.coll.length :=
  h.collection.1

/-- The counts are where the opening put them. -/
theorem Life.counts_stay_put (h : Life w0 k ns w) : countsOffset w.coll = countsOffset w0.coll :=
  h.collection.lengths.2.2

/-- **The collection's name never changes.** -/
theorem Life.name (h : Life w0 k ns w) : nameOf w.coll = nameOf w0.coll := h.collection.nameOf

/-- **Nor its URI.** -/
theorem Life.uri (h : Life w0 k ns w) : uriOf w.coll = uriOf w0.coll := h.collection.uriOf

/-- **Nor its plugins**: every byte after the two counts, which is the royalties if the opening
asked for any, and nothing if it did not. -/
theorem Life.plugins (h : Life w0 k ns w) : pluginsOf w.coll = pluginsOf w0.coll :=
  h.collection.pluginsOf

/-- **The name, the URI and the royalties are the opening's.** Of any opening that left the world a
life began with, and at every point of that life: the collection's name and its URI are the ones in
that opening's data; and what follows its counts is nothing, if the opening named no royalty
creators, and otherwise the royalties as the model writes them, of the royalty and the creators in
that opening's data. -/
theorem OpenRun.stays {r : UInt64} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} {o : OpenArgs} (ho : OpenRun r a0 n progId ixPtr ixLen s s' o w0)
    (h : Life w0 k ns w) :
    nameOf w.coll = VerifyCore.collName s o ixPtr ∧
    uriOf w.coll = VerifyCore.collUri s o ixPtr ∧
    (o.creators = 0 → pluginsOf w.coll = []) ∧
    (o.creators ≠ 0 → pluginsOf w.coll = royaltiesSection
      (49 + (VerifyCore.collName s o ixPtr).length + (VerifyCore.collUri s o ixPtr).length)
      (s.readU16 (ixPtr + ixRoyalty)).toNat (VerifyCore.collCreators s o ixPtr)) := by
  obtain ⟨-, r2, r3, -⟩ := ho.reads
  obtain ⟨p0, p1⟩ := ho.plugins
  rw [h.name, h.uri, h.plugins]
  exact ⟨r2, r3, p0, p1⟩

/-! ### (d) Whose the collection is -/

/-- **Until a handing back, the collection's update authority is the one the opening gave it.** In a
life with no handing back in it, with Core as modelled. (That one is the address of the account the
opening was given as the drop's authority, `OpenRun.reads`, which is the program's address for the
seeds "auth" and the drop's address, `OpenRun.authority_is_the_drop's`.) -/
theorem Life.authority_before (h : Life w0 false ns w) :
    updateAuthority w.coll = updateAuthority w0.coll := h.invariant.2.2.2.2.2.1 rfl

/-- **After a handing back, it is the creator the drop records**, and stays so: in a life with a
handing back in it, whatever went through after. (What can go through after is claims: no further
handing back does, `Life.hands_back_once`.) -/
theorem Life.authority_after (h : Life w0 true ns w) :
    updateAuthority w.coll = creatorOf w.drop := by
  rw [h.invariant.2.2.2.2.2.2 rfl]
  exact (h.history.slice 288 32 (Or.inr (by omega))).symm

/-- **So it is always one of the two**: the address the opening gave the collection, or the creator
the drop records, who is the creator the opening recorded. -/
theorem Life.authority (h : Life w0 k ns w) :
    updateAuthority w.coll = updateAuthority w0.coll ∨
    updateAuthority w.coll = creatorOf w0.drop := by
  cases k with
  | false => exact Or.inl (h.invariant.2.2.2.2.2.1 rfl)
  | true => exact Or.inr (h.invariant.2.2.2.2.2.2 rfl)

/-- The creator a drop records never changes: it is among a drop's terms. -/
theorem Life.creator (h : Life w0 k ns w) : creatorOf w.drop = creatorOf w0.drop :=
  h.history.slice 288 32 (Or.inr (by omega))

/-- **A collection is handed back at most once.** In a life with a handing back in it, with Core as
modelled, no further handing back goes through from the world the life has reached: there is no run
of `handBack` that is a step from it (`HandingBack`).

The first handing back left the creator the drop records as the collection's update authority
(`Life.authority_after`). The model of Core goes through for a handing back only if the account it
is given as the authority is at the update authority's address, so a second would need the authority
account at the creator's address. The creator's own account is in the same input, at that address,
and no two full entries of an input hold one address (`HandBackRun.distinct`, `HandBackRun.found`).

Without that assumption there was a second way through, in lean-svm's memory and not on Solana: an
authority entry bearing Core's own address beside Core's own entry, which the model reads as no
authority given (`LeanDrop.VerifyCore.handBack_changes_only_the_authority`). -/
theorem Life.hands_back_once (h : Life w0 true ns w) {w' : World} : ¬ HandingBack w w' := by
  rintro ⟨r, a0, progId, s, s', b, run⟩
  exact (run.found h.room.authority_within).2 h.authority_after

/-- **The handing back of a life.** Of a handing back that went through from the world a life had
reached, with Core as modelled: the life had no handing back in it before; the account the handing
back was given as the drop's authority is at the address the opening gave the collection as its
update authority (the drop's own, `OpenRun.authority_is_the_drop's`); and that address is not the
creator the drop recorded when it opened. (So a drop opened with its own authority's address as its
creator is never handed back in a life.) -/
theorem HandBackRun.first {r : UInt64} {a0 : AccountView} {progId : Ptr} {s s' : SvmState}
    {b : HandBackAccounts} {w' : World} (hb : HandBackRun r a0 progId s s' b w w')
    (h : Life w0 k ns w) :
    k = false ∧ s.readBytes (AccountView.keyPtr b.auth) 32 = updateAuthority w0.coll ∧
    updateAuthority w0.coll ≠ creatorOf w0.drop := by
  obtain ⟨hfound, hnot⟩ := hb.found h.room.authority_within
  cases k with
  | true => exact absurd ⟨r, a0, progId, s, s', b, hb⟩ h.hands_back_once
  | false =>
    rw [h.authority_before] at hfound hnot
    rw [h.creator] at hnot
    exact ⟨rfl, hfound.symm, hnot⟩

/-! ### (e) Text, and the drop's own collection, with nothing more assumed of the opening -/

/-- **The two prefixes a drop records are text**, at every point of a life. This is
`LeanDrop.VerifyHistory.History.text` with its hypothesis met: a life's opening is on the machine
`LeanDrop.VerifyText.openDrop_leaves_text_prefixes` is about. -/
theorem Life.text (h : Life w0 k ns w) : TextPrefixes w.drop := by
  obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := h.opening
  exact h.history.text run.opens.2

/-- **So the name and the URI of the next NFT are text**: in any state `s` in which the drop's
account, at `d`, holds what a life left, the name and the URI a claim beginning there gives its NFT
(`LeanDrop.VerifyCore.nftName`, `nftUri`). This is `History.nfts_are_text` with its hypothesis
met. -/
theorem Life.nfts_are_text (h : Life w0 k ns w) {s : SvmState} {d : UInt64}
    (hb : s.readBytes d 560 = w.drop) : Text (nftName s d) ∧ Text (nftUri s d) := by
  obtain ⟨r, a0, n, progId, ixPtr, ixLen, s0, s', o, run⟩ := h.opening
  exact h.history.nfts_are_text run.opens.2 hb

/-- And of every number: the name and the URI of the NFT with that number (`nftOf`) are text. -/
theorem Life.names_are_text (h : Life w0 k ns w) (number : Nat) :
    Text (namePrefix w.drop ++ decimal number) ∧ Text (uriOfBytes w.drop number) := by
  refine ⟨VerifyText.text_name h.text.name number, ?_⟩
  unfold uriOfBytes
  split
  · exact VerifyText.text_uri h.text.uri number
  · exact VerifyUtf8.text_append h.text.uri VerifyText.text_packJson

/-- **A drop's collection stays its own.** Of any opening that left the world a life began with, and
at every point of that life: the collection the drop records is the program's address for the seeds
"coll", the drop's address and the bump that opening gave, the SHA-256 of "coll", the drop's address,
the bump, the program's address and "ProgramDerivedAddress", with the drop's address and the
program's as they were in the state `s` that opening began in. This is
`LeanDrop.VerifyHistory.History.own_collection` with its hypothesis met by
`LeanDrop.VerifyAddress.openDrop_leaves_its_own_collection`. -/
theorem OpenRun.own_collection {r : UInt64} {a0 : AccountView} {progId ixPtr : Ptr}
    {ixLen : UInt64} {s s' : SvmState} {o : OpenArgs}
    (ho : OpenRun r a0 n progId ixPtr ixLen s s' o w0) (h : Life w0 k ns w) :
    recordedCollection w.drop =
      Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
        ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker) :=
  h.history.own_collection ho.records_its_own_collection

/-- **And a life has such an opening**: its own. At every point of a life there is the opening it
began with, a run of `openDrop` that left `w0`, and the collection the drop records is the program's
address for "coll", the drop's address and the bump, as that opening had them. -/
theorem Life.own_collection (h : Life w0 k ns w) :
    ∃ (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
      (s s' : SvmState) (o : OpenArgs), OpenRun r a0 n progId ixPtr ixLen s s' o w0 ∧
      recordedCollection w.drop =
        Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
          ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker) := by
  obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := h.opening
  exact ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run, run.own_collection h⟩

/-! ### (f) Every NFT -/

/-- **A life has made as many NFTs as its drop has minted.** -/
theorem Life.number_made (h : Life w0 k ns w) : ns.length = minted w.drop := by
  induction h with
  | opened ho =>
    obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', o, run⟩ := ho
    rw [run.opens.1.spec.1]
    rfl
  | claimed hl hc ih =>
    obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', c, sp, run⟩ := hc
    obtain ⟨-, -, h3, -⟩ := run.makes hl.fits hl.treasuries hl.room
    rw [List.length_append, ih, h3]
  | handedBack hl hb ih =>
    obtain ⟨r, a0, progId, s, s', b, run⟩ := hb
    rw [(run.step hl.room.authority_within).1.same]
    exact ih

/-- **The NFTs a claim of a life makes.** Of a claim that went through from the world a life had
reached, with Core as modelled: its first new asset's account is Core's when the claim ends; the data
of each NFT it made, all of it, the one in place `i` counting from 0, is the NFT of the drop as it
opened (`nftOf`: an asset owned by the buyer, in the collection the drop recorded when it opened,
named the name prefix it opened with and the NFT's number, with the URI prefix, the number and
`.json` as its URI) numbered `i + 1` past how many NFTs the life had made; the drop has minted, when
the claim ends, as many more as the claim made, and as many as the life has then made; and the
account the claim was given as the drop's authority is at the address the collection then had as its
update authority.

`LeanDrop.VerifyCore.Minted` says the rest, of the lamports and of every other byte
(`ClaimRun.mints`, with `Life.fits`, `Life.treasuries` and `Life.room`). -/
theorem ClaimRun.nft {r : UInt64} {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr}
    {ixLen : UInt64} {s s' : SvmState} {c : ClaimAccounts} {w' : World} {nfts : List Nft}
    (hc : ClaimRun r a0 n progId ixPtr ixLen s s' c sp w nfts w') (h : Life w0 k ns w) :
    IsCore s' (AccountView.ownerPtr c.asset) ∧
    (∀ (i : Nat) (hi : i < nfts.length),
      (nfts[i]'hi).data = nftOf w0.drop (nfts[i]'hi).buyer (ns.length + 1 + i)) ∧
    minted w'.drop = minted w.drop + nfts.length ∧
    minted w'.drop = ns.length + nfts.length ∧
    s.readBytes (AccountView.keyPtr c.auth) 32 = updateAuthority w.coll := by
  obtain ⟨h1, h2, h3, h4⟩ := hc.makes h.fits h.treasuries h.room
  refine ⟨h1, fun i hi => ?_, h3, ?_, h4⟩
  · rw [h2 i hi, h.number_made]
    exact nftOf_of_terms h.history.terms _ _
  · rw [h3, h.number_made]

/-- **Every NFT of a life.** `ns` is the NFTs the claims of a life made, in order. With Core as
modelled there are as many of them as the drop has minted, which is no more than its cap; and the
one in place `i`, counting from 0, is the NFT number `i + 1` of the drop as it opened (`nftOf`),
owned by whoever claimed it: the numbers are 1, 2, 3, … in the order of the claims, each once. (Their
names and URIs are text: `Life.names_are_text`, of the opening's world.) -/
theorem Life.nfts (h : Life w0 k ns w) :
    ns.length = minted w.drop ∧ ns.length ≤ cap w0.drop ∧
    ∀ (i : Nat) (nft : Nft), ns[i]? = some nft → nft.data = nftOf w0.drop nft.buyer (i + 1) := by
  refine ⟨h.number_made, ?_, ?_⟩
  · rw [h.number_made, ← h.history.cap_and_price.1]
    exact h.history.counts.1
  · induction h with
    | opened ho =>
      intro i nft hi
      simp at hi
    | @claimed k ns w w' nfts hl hc ih =>
      obtain ⟨r, a0, n, progId, ixPtr, ixLen, s, s', c, sp, run⟩ := hc
      obtain ⟨-, hdata, -, -, -⟩ := run.nft hl
      intro i x hi
      by_cases hlt : i < ns.length
      · rw [List.getElem?_append_left hlt] at hi
        exact ih i x hi
      · rw [List.getElem?_append_right (by omega)] at hi
        obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.mp hi
        subst hx
        rw [hdata _ hj]
        have e : ns.length + 1 + (i - ns.length) = i + 1 := by omega
        rw [e]
    | handedBack hl hb ih => exact ih

end life

/-! ## What is assumed of the machine can be so

Each kind of step assumes several things at once of the machine it ran on. They do not contradict
one another: for each kind there is a state of lean-svm's machine, written out below, of which all of
them hold together, and with them the instruction's own checks (`OpenChecked`, `ClaimChecked`,
`HandBackChecked`), which a run that goes through has passed. `DistinctAccounts` is among them, and
is not so of these states for want of full entries: every account of each input is a full entry with
an address of its own, but for the one a claim may name twice, which is there as a reference back.

These are not states in which the instruction goes through. That is a longer run, of the whole of
`openDrop`, `claim` or `handBack` and of the model of Metaplex Core, and no theorem here exhibits one;
nor, so, a life. What is shown is that the hypotheses a step carries are met together by a state of
the machine: the theorems above are not true for want of anything they could be about. Each condition
is computed on the state by Lean's kernel: `decide`, not `native_decide`. -/

/-- A machine whose memory holds the bytes listed and zeros everywhere else, with the stack where
lean-svm puts it, the System program as lean-svm models it and Metaplex Core as `LeanDrop.CoreModel`
models it, at `r` lamports of rent a byte. -/
def machineOf (bytes : List (UInt64 × UInt8)) (r : UInt64) : SvmState :=
  { mem := fun a => (bytes.lookup a).getD 0, cpiHandler := CoreModel.handler r }

theorem machineOf_mem (bytes : List (UInt64 × UInt8)) (r : UInt64) :
    (machineOf bytes r).mem = (machineOf bytes 0).mem := rfl

/-- A statement about the bytes of `machineOf bytes r`, which are the same whatever `r` is: said of
`machineOf bytes 0`, it is a statement about numerals, which Lean's kernel computes. -/
local macro "compute" bytes:term:max r:term:max : tactic =>
  `(tactic| (
    try unfold Full
    try unfold Signed
    try unfold Writable
    try unfold SameKey
    try unfold IsSystem
    try unfold IsCore
    try unfold CollectionFits
    simp only [SvmState.readU8, SvmState.readU64, SvmState.readU32, machineOf_mem $bytes $r]
    decide))

/-- **A claim's.** For any rent `r` there are a state of the machine, accounts and a world of which
all of these hold at once: the claim's checks (`ClaimChecked`); `Setting`; `SystemModelled`;
`CoreModelled`; `DistinctAccounts` of the input's eight entries; the drop's account holding the
world's drop bytes and the collection's exactly the world's collection data; and, of that world, what a life
supplies of every world it reaches: lengths that fit and a collection with room for its counts. Those
are everything `ClaimRun` assumes but that the claim went through, and with them the hypotheses of
`ClaimRun.mints`. (The state is `LeanDrop.VerifyOwn.checked_setting_can_hold`'s, in which the
treasury is the buyer: seven full entries with seven addresses, and in the fourth place a reference
back to the buyer's, which is not a full entry.) -/
theorem claim_step_can_hold (r : UInt64) :
    ∃ (s : SvmState) (a0 : AccountView) (progId : Ptr) (c : ClaimAccounts) (sp : Splits) (w : World),
      ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧ Setting s c sp ∧ SystemModelled s ∧
      CoreModelled r s ∧
      DistinctAccounts s a0 8 ∧
      w.drop = s.readBytes (AccountView.dataPtr c.drop) 560 ∧ w.coll = dataOf s c.collection ∧
      Fits w.drop ∧ HasRoom w.coll := by
  obtain ⟨s, a0, progId, c, sp, hc, -, hsp, hs, hl, hsys, hcm, hd, hfits⟩ :=
    VerifyOwn.checked_setting_can_hold r
  have L := layout hc hsp hs
  have l5 := L.asset
  have hlt := c.asset.toNat_lt
  exact ⟨s, a0, progId, c, sp, ⟨_, _⟩, hc, hsp, hs, hsys, hcm, hd, rfl, rfl,
    (fits_readBytes s _).mpr hl, (hasRoom_iff_collectionFits (by omega)).mpr hfits⟩

/-- The bytes of a handing back's input that are not zero: six full entries, each where the one
before it ends (10336 bytes on from an entry with no data, 10896 from the drop's, which has 560
bytes, and 10392 from the collection's, which has 49). Each has an address of its own: the first
byte of it is 1 for the creator, 2 for the drop, 3 for the authority and 4 for the collection, the
System program's is all zeros, and Metaplex Core's is Core's. -/
def handBackBytes : List (UInt64 × UInt8) :=
  [ -- the creator, at 0x400000008: a full entry, which signed, with an address that begins with 1
    (17179869192, 0xFF), (17179869193, 1), (17179869200, 1),
    -- the drop: a full entry, writable, with an address that begins with 2, of 560 bytes, opened
    -- ("LEANDROP"), and recording the collection's address as its collection's and the creator's as
    -- its creator's
    (17179879528, 0xFF), (17179879530, 1), (17179879536, 2), (17179879608, 0x30),
    (17179879609, 0x02),
    (17179879616, 0x4c), (17179879617, 0x45), (17179879618, 0x41), (17179879619, 0x4e),
    (17179879620, 0x44), (17179879621, 0x52), (17179879622, 0x4f), (17179879623, 0x50),
    (17179879696, 4), (17179879904, 1),
    -- the authority, with an address that begins with 3; the collection, with one that begins with
    -- 4, of 49 bytes; the System program, whose address is zeros
    (17179890424, 0xFF), (17179890432, 3), (17179900760, 0xFF), (17179900768, 4),
    (17179900840, 49), (17179911152, 0xFF),
    -- Metaplex Core, and its address
    (17179921488, 0xFF),
    (17179921496, 0xaf), (17179921497, 0x54), (17179921498, 0xab), (17179921499, 0x10),
    (17179921500, 0xbd), (17179921501, 0x97), (17179921502, 0xa5), (17179921503, 0x42),
    (17179921504, 0xa0), (17179921505, 0x9e), (17179921506, 0xf7), (17179921507, 0xb3),
    (17179921508, 0x98), (17179921509, 0x89), (17179921510, 0xdd), (17179921511, 0x0c),
    (17179921512, 0xd3), (17179921513, 0x94), (17179921514, 0xa4), (17179921515, 0xcc),
    (17179921516, 0xe9), (17179921517, 0xdf), (17179921518, 0xa6), (17179921519, 0xcd),
    (17179921520, 0xc9), (17179921521, 0x7e), (17179921522, 0xbe), (17179921523, 0x2d),
    (17179921524, 0x23), (17179921525, 0x5b), (17179921526, 0xa7), (17179921527, 0x48) ]

/-- The accounts a handing back's checks find in it. -/
def handBackEntries : HandBackAccounts :=
  ⟨17179869192, 17179879528, 17179890424, 17179900760, 17179911152, 17179921488⟩

/-- **A handing back's.** For any rent `r` there are a state of the machine and accounts of which
all of these hold at once: the handing back's checks (`HandBackChecked`); `HandBackSetting`;
`CoreModelled`; `DistinctAccounts` of the input's six entries, all of them full and with six
different addresses; and a collection whose data has room for its counts, as a life supplies. Those
are everything `HandBackRun` assumes but that the handing back went through. -/
theorem handBack_step_can_hold (r : UInt64) :
    ∃ (s : SvmState) (a0 : AccountView) (progId : Ptr) (b : HandBackAccounts) (w : World),
      HandBackChecked s a0 progId b ∧ HandBackSetting s b ∧ CoreModelled r s ∧
      DistinctAccounts s a0 6 ∧
      w.drop = s.readBytes (AccountView.dataPtr b.drop) 560 ∧ w.coll = dataOf s b.collection ∧
      HasRoom w.coll := by
  have hchk : HandBackChecked (machineOf handBackBytes r) 17179869192 0 handBackEntries := by
    refine ⟨⟨rfl, ?_⟩, ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩, ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩,
      ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩, ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩,
      ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals first | decide | compute handBackBytes r
  have hset : HandBackSetting (machineOf handBackBytes r) handBackEntries := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> compute handBackBytes r
    · decide
    · show 576 ≤ (0x200001000 : UInt64).toNat
      decide
    · show (0x200001000 : UInt64).toNat ≤ (17179869192 : UInt64).toNat
      decide
  have hdist : DistinctAccounts (machineOf handBackBytes r) 17179869192 6 := by
    refine distinctAccounts_of_entries (l := [17179879528, 17179890424, 17179900760, 17179911152,
      17179921488]) ?_ ?_
    · refine ⟨VerifyOwn.follows_full ?_ ?_, VerifyOwn.follows_full ?_ ?_,
        VerifyOwn.follows_full ?_ ?_, VerifyOwn.follows_full ?_ ?_, VerifyOwn.follows_full ?_ ?_,
        trivial⟩
      all_goals first | decide | compute handBackBytes r
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      and_intros
      all_goals (intro _ _ hk; exact absurd hk.1 (by compute handBackBytes r))
  refine ⟨machineOf handBackBytes r, 17179869192, 0, handBackEntries, ⟨_, _⟩, hchk, hset,
    (VerifyCore.modelled_with_handler r (machineOf handBackBytes 0)).2, hdist, rfl, rfl, ?_⟩
  refine (hasRoom_iff_collectionFits ?_).mpr ?_
  · compute handBackBytes r
  · compute handBackBytes r

/-- The bytes of an opening's input that are not zero: six full entries, each where the one before
it ends, and after them the instruction's data, at 17179931768, of which only the cap, one
treasury's share of 100 and the count of treasuries, 1, are not zero.
It asks for a drop of one NFT, free, with no prefixes, no limit, no window, and a collection with no
name, no URI and no royalty creators: 352 bytes. Each entry has an address of its own: the first
byte of it is 2 for the drop, 3 for the collection, 4 for the authority and 1 for the payer, the
System program's is all zeros, and Metaplex Core's is Core's. -/
def openBytes : List (UInt64 × UInt8) :=
  [ -- the drop, at 0x400000008: a full entry, which signed, writable, with an address that begins
    -- with 2, of 560 bytes, all zeros
    (17179869192, 0xFF), (17179869193, 1), (17179869194, 1), (17179869200, 2),
    (17179869272, 0x30), (17179869273, 0x02),
    -- the collection, with an address that begins with 3, and the authority, with one that begins
    -- with 4
    (17179880088, 0xFF), (17179880096, 3), (17179890424, 0xFF), (17179890432, 4),
    -- the payer: a full entry, which signed, with an address that begins with 1
    (17179900760, 0xFF), (17179900761, 1), (17179900768, 1),
    -- the System program, whose address is zeros
    (17179911096, 0xFF),
    -- Metaplex Core, and its address
    (17179921432, 0xFF),
    (17179921440, 0xaf), (17179921441, 0x54), (17179921442, 0xab), (17179921443, 0x10),
    (17179921444, 0xbd), (17179921445, 0x97), (17179921446, 0xa5), (17179921447, 0x42),
    (17179921448, 0xa0), (17179921449, 0x9e), (17179921450, 0xf7), (17179921451, 0xb3),
    (17179921452, 0x98), (17179921453, 0x89), (17179921454, 0xdd), (17179921455, 0x0c),
    (17179921456, 0xd3), (17179921457, 0x94), (17179921458, 0xa4), (17179921459, 0xcc),
    (17179921460, 0xe9), (17179921461, 0xdf), (17179921462, 0xa6), (17179921463, 0xcd),
    (17179921464, 0xc9), (17179921465, 0x7e), (17179921466, 0xbe), (17179921467, 0x2d),
    (17179921468, 0x23), (17179921469, 0x5b), (17179921470, 0xa7), (17179921471, 0x48),
    -- the instruction's data: a cap of 1, the first treasury's share, 100, one treasury and one
    -- phase
    (17179931772, 1), (17179932008, 100), (17179932012, 1), (17179932112, 1) ]

/-- What an opening's checks find in it. -/
def openEntries : OpenArgs :=
  ⟨17179869192, 17179880088, 17179890424, 17179900760, 17179911096, 17179921432,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 17179921432, 0⟩

/-- **An opening's.** For any rent `r` there are a state of the machine, an instruction's data and
arguments of which all of these hold at once: the opening's checks (`OpenChecked`); `OpenSetting`;
`OpenCallSetting`; `CollectionSetting`; the instruction's data after the whole entry of the last
account; `SystemModelled`; `CoreModelled`; and `DistinctAccounts` of the input's six entries, all of
them full and with six different addresses. Those are everything `OpenRun` assumes but that the
opening went through. -/
theorem opening_can_hold (r : UInt64) :
    ∃ (s : SvmState) (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (o : OpenArgs),
      OpenChecked s a0 progId ixPtr ixLen o ∧ OpenSetting s o ixPtr ∧ OpenCallSetting s o ixPtr ∧
      CollectionSetting s o progId ixPtr ∧
      VerifyText.openEnd s o ≤ ixPtr.toNat ∧
      SystemModelled s ∧ CoreModelled r s ∧
      DistinctAccounts s a0 6 := by
  have hchk : OpenChecked (machineOf openBytes r) 17179869192 0 17179931768 352 openEntries := by
    refine ⟨⟨rfl, ?_⟩, ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩, ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩,
      ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩, ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩,
      ⟨VerifyOwn.follows_full ?_ ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, VerifyUtf8.text_nil, VerifyUtf8.text_nil, ?_, ?_, ?_,
      ?_, ⟨?_, ?_⟩, ?_, ?_, Or.inl ⟨rfl, rfl⟩, ⟨?_, Or.inl ?_⟩⟩
    all_goals first
      | decide
      | compute openBytes r
      | (unfold Math.Split; compute openBytes r)
      | (have e1 : (machineOf openBytes r).readU8 (17179931768 + ixPhases) = 1 := by
           compute openBytes r
         have e2 : (machineOf openBytes r).readU64 (17179931768 + ixPhase2) = 0 := by
           compute openBytes r
         have e3 : (machineOf openBytes r).readU64 (17179931768 + ixPhase3) = 0 := by
           compute openBytes r
         have e4 : (machineOf openBytes r).readU64 (17179931768 + (ixPhase2 + 8)) = 0 := by
           compute openBytes r
         have e5 : (machineOf openBytes r).readU64 (17179931768 + (ixPhase3 + 8)) = 0 := by
           compute openBytes r
         rw [e1, e2, e3, e4, e5]
         unfold Math.PhasesValid Math.lastStart
         decide)
      | (have e : (machineOf openBytes r).readU8 (17179931768 + ixTreasuries) = 1 := by
           compute openBytes r
         rw [e]; simp [ixTreasuryKeys])
  have hset : OpenSetting (machineOf openBytes r) openEntries 17179931768 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl <;> compute openBytes r
    · decide
    · decide
    · show 1040 ≤ (0x200001000 : UInt64).toNat
      decide
    · show (0x200001000 : UInt64).toNat ≤ (17179869192 : UInt64).toNat
      decide
    · show (0x200001000 : UInt64).toNat ≤ (17179931768 : UInt64).toNat
      decide
  have hcall : OpenCallSetting (machineOf openBytes r) openEntries 17179931768 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 1496 ≤ (0x200001000 : UInt64).toNat
      decide
    · compute openBytes r
    · decide
    · compute openBytes r
  have hcoll : CollectionSetting (machineOf openBytes r) openEntries 0 17179931768 := by
    refine ⟨?_, ⟨?_, Or.inr ?_⟩, ⟨?_, Or.inr ?_⟩, ⟨?_, Or.inl ?_⟩, ⟨?_, Or.inr ?_⟩⟩
    · show 376 ≤ (0x200001000 : UInt64).toNat
      decide
    · decide
    · show (0x200001000 : UInt64).toNat ≤ (AccountView.keyPtr (17179880088 : UInt64)).toNat
      decide
    · decide
    · show (0x200001000 : UInt64).toNat ≤ (AccountView.keyPtr (17179869192 : UInt64)).toNat
      decide
    · decide
    · show (0 : UInt64).toNat + 32 ≤ (0x200001000 : UInt64).toNat - 376
      decide
    · decide
    · show (0x200001000 : UInt64).toNat ≤ ((17179931768 : UInt64) + ixCollBump).toNat
      decide
  have hdist : DistinctAccounts (machineOf openBytes r) 17179869192 6 := by
    refine distinctAccounts_of_entries (l := [17179880088, 17179890424, 17179900760, 17179911096,
      17179921432]) ?_ ?_
    · refine ⟨VerifyOwn.follows_full ?_ ?_, VerifyOwn.follows_full ?_ ?_,
        VerifyOwn.follows_full ?_ ?_, VerifyOwn.follows_full ?_ ?_, VerifyOwn.follows_full ?_ ?_,
        trivial⟩
      all_goals first | decide | compute openBytes r
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      and_intros
      all_goals (intro _ _ hk; exact absurd hk.1 (by compute openBytes r))
  refine ⟨machineOf openBytes r, 17179869192, 0, 17179931768, 352, openEntries, hchk, hset, hcall,
    hcoll, ?_, (VerifyCore.modelled_with_handler r (machineOf openBytes 0)).1,
    (VerifyCore.modelled_with_handler r (machineOf openBytes 0)).2, hdist⟩
  unfold VerifyText.openEnd
  rw [if_pos (show openEntries.count = 0 from rfl)]
  compute openBytes r

end LeanDrop.VerifyLife
