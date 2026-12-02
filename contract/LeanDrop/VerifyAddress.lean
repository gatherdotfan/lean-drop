import LeanDrop.VerifyText

/-!
# The collection a drop records is its own

An opening has Metaplex Core make the drop's collection at an address only the program can sign for:
the program's address for the seeds "coll", the drop's address and a bump. It signs its call to Core
with those seeds. That alone does not put the collection there. On Solana a program passes on, with
its call, every signature the transaction already has; so an opening given, as its collection, an
account at a keypair's address, with that keypair signing the transaction, would have Core make the
collection at that address, and the drop would record it. Whoever kept the key could not then be
told from the program by anything that looks at who signs.

So an opening checks the address itself (`LeanDrop.Program.isDropAddress`, with the tag "coll"),
before it calls anyone. `LeanDrop.VerifyCollection.openDrop_checks_its_collection` is that check, of
the collection account's address as it is when the opening begins. This file follows that address to
where it is kept: the drop's own account.

* `openDrop_keeps_what_no_callee_may_write`: on the machine an opening runs on, an opening that goes
  through leaves as it was every byte, from the stack pointer up, that is outside the drop's data and
  outside what the runtime lets a called program write of the five accounts the opening hands to
  Core (of each, the bytes from 40 of its entry on: owner, lamports, the length of its data, its
  data and the 10240 bytes that may grow by). An account's address is bytes 8 to 40 of its entry, so
  it is among what is kept: `openDrop_keeps_the_collection's_address`,
  `openDrop_keeps_the_drop's_address`.
* `openDrop_records_its_own_collection`: so the address an opening leaves in the drop's account, at
  `offCollection`, is the SHA-256 of "coll", the drop's address, the bump the opening gave, the
  program's address and "ProgramDerivedAddress". It is the address the opening checked before its
  calls; it copied it from the collection's entry after them
  (`LeanDrop.VerifyWrites.openDrop_records_collection`); and the entry held the same address then.
* Over a drop's life (`LeanDrop.VerifyHistory.History`): `recordedCollection` is the address a drop's
  560 bytes record as its collection's. `openDrop_leaves_its_own_collection`: an opening on the
  machine an opening runs on is a first step of a history, and leaves that address the hash.
  `History.collection`: no later step changes it. `History.own_collection`: so after any sequence of
  claims and handings back it is still the hash. A claim and a handing back each require the
  collection account they are given to be at the address the drop records when they begin
  (`ClaimChecked.collection_recorded`, `HandBackChecked.collection_recorded`).

## What is assumed

What `LeanDrop.VerifyText.openDrop_keeps_its_data` assumes, which is what follows an opening through
its two calls: `LeanDrop.VerifyPayment.OpenSetting`, `LeanDrop.VerifyCore.OpenCallSetting`,
`LeanDrop.VerifyFrame.SystemModelled` for the sweep of the collection's address, and the
instruction's data after the whole entry of the last account. And for the check itself,
`LeanDrop.VerifyCollection.CollectionSetting`, which on that machine adds only that the program's
own address is in none of the 288 bytes of stack the two checks of an address take
(`LeanDrop.VerifyPayment.OpenSetting.collection_setting`). Of Metaplex Core nothing is assumed.

`SystemModelled` is not there for convenience alone. The sweep hands the System program the
collection's account as writable, and lean-svm lets a called program write the length of such an
account's data; and lean-svm's bound on what Core may then write of that account goes by the length
the opening finds there. So on a machine whose System program wrote some huge length, that bound
need not keep Core from the account's address. (No such machine is exhibited here.)

## What these do not say

That the address is not a point of Solana's curve. For an address derived from seeds that is one, the
runtime lets no program sign, and an opening naming it goes through only with a signature for it in
the transaction, which takes the private key of a point that is the output of SHA-256.
`isDropAddress` does not check this, and lean-svm does not model the curve.

That the runtime checks signatures at all: lean-svm does not model it. What is proven is which
address the collection's is, by the program's own hashing.

`History.own_collection` takes that the opening left the hash as a hypothesis, as
`LeanDrop.VerifyHistory.History.text` does of the prefixes, and for the same reason:
`LeanDrop.VerifyHistory.Opens` assumes of the machine only that the drop's 560 bytes do not wrap,
which is less than following an address through an opening's calls takes.
`openDrop_leaves_its_own_collection` is the hypothesis, of an opening on the machine an opening runs
on. And a history is a chain of contents, not of addresses (`LeanDrop.VerifyHistory`): the drop's
address and the program's in the hash are the ones the opening saw.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyAddress

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyWrites LeanDrop.VerifyFrame LeanDrop.VerifyHandBack
  LeanDrop.VerifyHistory
open LeanDrop.VerifyNames (readBytes_length readBytes_eq_of_mem_eq)
open LeanDrop.VerifyPayment (OpenSetting)
open LeanDrop.VerifyCore (OpenCallSetting openDrop_around_its_call)
open LeanDrop.VerifyCollection (collTag pdaMarker CollectionSetting openDrop_checks_its_collection)
open LeanDrop.VerifyText (coreCreateCollectionSigned_keeps openEnd openEnd_facts openEnd_apart)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## What an opening leaves alone -/

/-- **An opening changes, of the input, only the drop's data and what a called program may write.**
On the machine an opening runs on (`OpenSetting`, `OpenCallSetting`), with the System program as
lean-svm models it, and with the instruction's data after the whole entry of the last account, Core's
program (Solana puts it after all the accounts): an opening that goes through leaves a byte `x` as it
was when it began, if `x` is

* from the stack pointer up, which is where the six accounts and the instruction's data are;
* outside the 560 bytes of the drop's data, which the opening writes;
* and, for each of the five accounts the opening hands to Metaplex Core (the collection, the
  authority, the payer, the System program and Core's own), either before byte 40 of its entry or
  after its data and the 10240 bytes that may grow by: outside what lean-svm's bound on a called
  program lets Core write of it. (The sweep of the collection's address is given two of those five.)

Nothing is assumed of what Core does. `LeanDrop.VerifyText.openDrop_keeps_its_data` is this for the
bytes from `ixPtr` on. -/
theorem openDrop_keeps_what_no_callee_may_write (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
          (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) →
          (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
            (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) →
          (∀ A ∈ [o.collection, o.authority, o.payer, o.sysProg, o.coreProg],
            x.toNat < A.toNat + 40 ∨ A.toNat + 88 + lenOf s A + 10240 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  obtain ⟨o, ho, hrun⟩ := openDrop_around_its_call a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hend x hx hdrop hpx hout => ?_⟩
  obtain ⟨hafter, hpicsF⟩ := openEnd_facts hs hcs ho hend
  have hpx' : o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
      (x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat)) := by
    rcases hpx with h0 | hx'
    · exact Or.inl h0
    · rcases hpicsF with h0 | ⟨-, h2, -⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h2, hx'⟩
  have o1 := hout o.collection (by simp)
  have o2 := hout o.authority (by simp)
  have o3 := hout o.payer (by simp)
  have o4 := hout o.sysProg (by simp)
  have o5 := hout o.coreProg (by simp)
  clear hout
  -- where the accounts are: one after another, each ending before the next begins
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hdl := hs.data_low
  have hstack := hs.stack
  have hroom := hcs.room
  have hlt := s.stackSp.toNat_lt
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  obtain ⟨t, t', accs, data, dataLen, hcall, -, ⟨hsp1, hsp2, hsp3⟩, ⟨r0, r1, r2, r3, r4⟩, -, -, -, -, hfr,
    -, -, -, hlast⟩ := hrun hs hsys (by omega)
  -- the length of an account's data is, at the call, what it was: the sweep changed lamports only
  have hclear : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat →
      (A.toNat + 16 ≤ o.collection.toNat ∨ o.collection.toNat ≤ A.toNat) →
      (A.toNat + 16 ≤ o.payer.toNat ∨ o.payer.toNat ≤ A.toNat) →
      A.toNat + 88 + lenOf s A + 10240 ≤ 2 ^ 64 →
      (x.toNat < A.toNat + 40 ∨ A.toNat + 88 + lenOf s A + 10240 ≤ x.toNat) →
      Clear t (t.stackSp.toNat - 456) t.stackSp.toNat A x := by
    intro A h1 hc hp h2 h3
    have e80 : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by show (A + 80).toNat = _; aw
    have e : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
      readU64_congr (by omega) fun y y1 y2 => hfr y (by omega) (by omega) (by omega)
    exact ⟨by rw [e]; omega, Or.inl (by omega), by rw [e]; exact h3⟩
  calc s'.mem x = t'.mem x := hlast x hdrop hpx'
    _ = t.mem x := by
        refine coreCreateCollectionSigned_keeps hcall (by omega) x (Or.inr (by omega)) ?_
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · rw [r0]; exact hclear _ (by omega) (by omega) (by omega) (by omega) o5
        · rw [r1]; exact hclear _ (by omega) (by omega) (by omega) (by omega) o1
        · rw [r2]; exact hclear _ (by omega) (by omega) (by omega) (by omega) o2
        · rw [r3]; exact hclear _ (by omega) (by omega) (by omega) (by omega) o3
        · rw [r4]; exact hclear _ (by omega) (by omega) (by omega) (by omega) o4
    _ = s.mem x := hfr x hx (by omega) (by omega)

/-- **An opening leaves the collection account's address as it was**: the 32 bytes of it in the
collection's entry of the instruction's input, in the state the opening ends in, are the 32 bytes that
were there when it began. They are before byte 40 of that entry, and of every entry after it; no
called program may write them, and the opening does not. What is assumed is what
`openDrop_keeps_what_no_callee_may_write` assumes. -/
theorem openDrop_keeps_the_collection's_address (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        s'.readBytes (AccountView.keyPtr o.collection) 32
          = s.readBytes (AccountView.keyPtr o.collection) 32) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_what_no_callee_may_write a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hend => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hstack := hs.stack
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  have ek : (AccountView.keyPtr o.collection).toNat = o.collection.toNat + 8 := by
    show (o.collection + 8).toNat = _; aw
  have hpk : ∀ x : UInt64, (AccountView.keyPtr o.collection).toNat ≤ x.toNat →
      x.toNat < (AccountView.keyPtr o.collection).toNat + 32 →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) := by
    intro x x1 x2
    rcases ho.pics with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact Or.inl h0
    · have he := hend
      unfold openEnd at he
      rw [if_neg h0] at he
      have := ixPtr.toNat_lt
      have b6 := hcs.pics_after hs ho h0
      have hdp := dataPtr_toNat (A := o.pics) (by omega)
      exact Or.inr (Or.inl (by omega))
  refine readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
    hkeep hs hcs hsys hend x (by omega) (Or.inr (by omega)) (hpk x x1 x2) ?_
  intro A hA
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by omega)

/-- **And the drop account's address**: the 32 bytes of it in the drop's entry, the instruction's
first, are in the state the opening ends in the 32 bytes that were there when it began. -/
theorem openDrop_keeps_the_drop's_address (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        s'.readBytes (AccountView.keyPtr o.drop) 32
          = s.readBytes (AccountView.keyPtr o.drop) 32) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_what_no_callee_may_write a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hend => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hstack := hs.stack
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  have ek : (AccountView.keyPtr o.drop).toNat = o.drop.toNat + 8 := by
    show (o.drop + 8).toNat = _; aw
  have hpk : ∀ x : UInt64, (AccountView.keyPtr o.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.keyPtr o.drop).toNat + 32 →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) := by
    intro x x1 x2
    rcases ho.pics with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact Or.inl h0
    · have he := hend
      unfold openEnd at he
      rw [if_neg h0] at he
      have := ixPtr.toNat_lt
      have b6 := hcs.pics_after hs ho h0
      have hdp := dataPtr_toNat (A := o.pics) (by omega)
      exact Or.inr (Or.inl (by omega))
  refine readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
    hkeep hs hcs hsys hend x (by omega) (Or.inl (by omega)) (hpk x x1 x2) ?_
  intro A hA
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by omega)

/-! ## The collection a drop records -/

/-- **The collection an opening records is the drop's own.** On the machine an opening runs on (what
`openDrop_keeps_what_no_callee_may_write` assumes, and `CollectionSetting` for the check of the
address), an opening that goes through leaves in the drop's account, at `offCollection`, the SHA-256
of "coll", the drop's address, the byte at `ixCollBump` of the instruction's data, the program's
address and "ProgramDerivedAddress": the program's address for the seeds "coll", the drop's address
and that bump. The drop's address, the bump and the program's address are as they were in `s`, the
state the opening began in.

That is the address every claim on the drop, and a handing back of it, then requires of the
collection account it is given (`LeanDrop.VerifyChecks.ClaimChecked.collection_recorded`,
`LeanDrop.VerifyChecks.HandBackChecked.collection_recorded`), and the one the opening asked Metaplex
Core to make the collection at (`LeanDrop.VerifySends.openDrop_asks_for_its_collection`).

It is three facts joined. The opening checked the collection account's address to be that hash,
before its calls (`LeanDrop.VerifyCollection.openDrop_checks_its_collection`). It copied the address
into the drop's account from the collection's entry after its calls
(`LeanDrop.VerifyWrites.openDrop_records_collection`). And the entry held the same address then
(`openDrop_keeps_the_collection's_address`). -/
theorem openDrop_records_its_own_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        CollectionSetting s o progId ixPtr →
        s'.readBytes (AccountView.dataPtr o.drop + offCollection) 32 =
          Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
            ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker)) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_the_collection's_address a0 n progId ixPtr ixLen s s' h
  obtain ⟨o1, s0, t0, t, accs, data, dataLen, ho1, -, hrec⟩ :=
    openDrop_records_collection a0 n progId ixPtr ixLen s s' h
  obtain ⟨o2, ho2, hchk⟩ := openDrop_checks_its_collection a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho1
  obtain rfl := openChecked_unique ho ho2
  refine ⟨o, ho, fun hs hcs hsys hend hc => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  have ek : (AccountView.keyPtr o.collection).toNat = o.collection.toNat + 8 := by
    show (o.collection + 8).toNat = _; aw
  have hpk : PicsApartFrom o (AccountView.keyPtr o.collection).toNat 32 := by
    rcases ho.pics with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact Or.inl h0
    · have he := hend
      unfold openEnd at he
      rw [if_neg h0] at he
      have := ixPtr.toNat_lt
      have b6 := hcs.pics_after hs ho h0
      have hdp := dataPtr_toNat (A := o.pics) (by omega)
      exact Or.inr (Or.inr (by omega))
  obtain ⟨-, e⟩ := hrec (by omega) (openEnd_apart hs hcs ho hend) (by omega) (Or.inr (by omega)) hpk
  rw [e, hkeep hs hcs hsys hend]
  exact hchk hc

/-! ## Over a drop's whole life -/

/-- The address a drop's 560 bytes record as its collection's: bytes 80 to 112 (`offCollection`). -/
def recordedCollection (b : List UInt8) : List UInt8 := (b.drop 80).take 32

/-- `recordedCollection` of a drop's bytes is the 32 bytes at `offCollection` of its data, read from
the state they were read in. -/
theorem recordedCollection_readBytes (s : SvmState) (d : UInt64) :
    recordedCollection (s.readBytes d 560) = s.readBytes (d + offCollection) 32 := by
  show ((s.readBytes d 560).drop 80).take 32 = s.readBytes (d + UInt64.ofNat 80) 32
  rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]

/-- **An opening leaves its own collection.** On the machine an opening runs on (what
`openDrop_records_its_own_collection` assumes), an opening that goes through is a first step of a
history (`LeanDrop.VerifyHistory.Opens`), and the bytes it leaves in the drop's account record, as
the collection's address, the program's address for the seeds "coll", the drop's address and the bump
the opening gave. -/
theorem openDrop_leaves_its_own_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        CollectionSetting s o progId ixPtr →
        Opens (s'.readBytes (AccountView.dataPtr o.drop) 560) ∧
        recordedCollection (s'.readBytes (AccountView.dataPtr o.drop) 560) =
          Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
            ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker)) := by
  obtain ⟨o, ho, hown⟩ := openDrop_records_its_own_collection a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hend hc => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have z1 := hs.sizes o.collection (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  have hd560 : (AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 := by omega
  exact ⟨⟨a0, n, progId, ixPtr, ixLen, s, s', o, h, ho, hd560, openEnd_apart hs hcs ho hend, rfl⟩,
    (recordedCollection_readBytes s' _).trans (hown hs hcs hsys hend hc)⟩

/-- **The collection a drop records never changes**: after any sequence of claims and handings back
it is the address the opening left. (It is among a drop's terms:
`LeanDrop.VerifyHistory.History.slice`.) -/
theorem _root_.LeanDrop.VerifyHistory.History.collection {b0 b : List UInt8} (h : History b0 b) :
    recordedCollection b = recordedCollection b0 :=
  h.slice 80 32 (Or.inr (by omega))

/-- **A drop's collection stays its own.** If the opening of a drop left, as its collection's
address, the program's address for the seeds "coll", the drop's address and a bump (the SHA-256 of
"coll", `key`, `bump`, `prog` and "ProgramDerivedAddress"), then after any sequence of claims and
handings back the drop records that same address. A claim and a handing back each require the
collection account they are given to be at the address the drop records when they begin
(`ClaimChecked.collection_recorded`, `HandBackChecked.collection_recorded`), and in a history that is
what the step before left.

That the opening left it so is a hypothesis here, and `openDrop_leaves_its_own_collection` is where
it comes from, with `key` the drop's address and `prog` the program's as the opening had them. It is
not derived from `History b0 b` alone: `LeanDrop.VerifyHistory.Opens` assumes of the machine only
that the drop's 560 bytes do not wrap around `2^64`, which says nothing of where the stack and the
accounts are, and following an address through an opening's two calls takes that. -/
theorem _root_.LeanDrop.VerifyHistory.History.own_collection {b0 b : List UInt8}
    (h : History b0 b) {key prog : List UInt8} {bump : UInt8}
    (h0 : recordedCollection b0 = Sha256.hash (collTag ++ key ++ [bump] ++ prog ++ pdaMarker)) :
    recordedCollection b = Sha256.hash (collTag ++ key ++ [bump] ++ prog ++ pdaMarker) :=
  h.collection.trans h0

end LeanDrop.VerifyAddress
