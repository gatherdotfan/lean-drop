import LeanDrop.Verify
import LeanDrop.VerifyUtf8

/-!
# The account checks, verified

Each instruction of `LeanDrop.Program` begins with checks that only read: `claimAccounts` for a claim,
`openChecks` for an opening and `handBackAccounts` for a handing back. These theorems are about those
functions as lean-svm runs them on its machine state.

`claimAccounts_ok`, `openChecks_ok` and `handBackAccounts_ok`: the checks change nothing, and if they
pass then every one of the conditions listed in `ClaimChecked`, `OpenChecked` and `HandBackChecked`
held of the accounts the instruction was given. An instruction goes on to do anything only after its
checks pass, so a claim, an opening or a handing back that goes through had all of them.

One account of a claim may be named twice: the treasury may be the buyer, who then pays the price to
no one. Solana writes an account that an instruction names a second time not as an entry of its own
but as 8 bytes, the first of them the place of its first naming (`Repeats`). `ClaimChecked` says which
of the two the fourth entry of a claim was, and where the collection's entry begins in each case.
`ClaimChecked.paid` is the first case, of a claim whose treasury is not its buyer, and
`LeanDrop.VerifyFrame.own_iff_repeats` that the treasury is the buyer exactly in the second.

`checkPlain_ok`: the check an opening makes of the collection it has had Metaplex Core create, when no
royalties were asked for, changes nothing, and a collection that passes it is `Plain`: it has no
plugins. (An opening makes that check after its call to Core, not among `openChecks`:
`LeanDrop.VerifyCollection`.)

What these do not say is that the conditions are enough: that no misuse gets past them. That is a claim
about every possible misuse, and it needs a definition of one. Each check is proven to do what it says.
-/

namespace LeanDrop.VerifyChecks

open LeanSVM LeanSVM.CPI LeanDrop.Verify

/-! ## What the checks establish, in words -/

/-- `acc` is a full account entry of the instruction's input, not a reference back to an earlier one:
Solana writes an account that an instruction names twice only once, and marks the repeats. -/
def Full (s : SvmState) (acc : AccountView) : Prop := s.mem acc = ABI.nonDupMarker

/-- `next` is the entry that follows `acc` in the instruction's input. -/
def Follows (s : SvmState) (acc next : AccountView) : Prop := AccountView.nextCursor acc s = .ok next s

/-- `acc` is not a full entry but a reference back to the instruction's account number `i`, counting
from 0, which was named before it: the 8 bytes Solana writes for an account that an instruction names
again, of which the first is `i`. (And `i` is not 255, which is the mark of a full entry and is no
account's number.) -/
def Repeats (s : SvmState) (acc : AccountView) (i : UInt8) : Prop :=
  s.mem acc = i ∧ i ≠ ABI.nonDupMarker

/-- The addresses at `p` and `q` are the same: their four 64-bit words are. -/
def SameKey (s : SvmState) (p q : Ptr) : Prop :=
  s.readU64 p = s.readU64 q ∧ s.readU64 (p + 8) = s.readU64 (q + 8) ∧
  s.readU64 (p + 16) = s.readU64 (q + 16) ∧ s.readU64 (p + 24) = s.readU64 (q + 24)

/-- The address at `k` is the system program's (all zeros). -/
def IsSystem (s : SvmState) (k : Ptr) : Prop :=
  s.readU64 (k + 0) = 0 ∧ s.readU64 (k + 8) = 0 ∧ s.readU64 (k + 16) = 0 ∧ s.readU64 (k + 24) = 0

/-- The address at `k` is Metaplex Core's. -/
def IsCore (s : SvmState) (k : Ptr) : Prop :=
  s.readU64 (k + 0) = CORE_W0 ∧ s.readU64 (k + 8) = CORE_W1 ∧
  s.readU64 (k + 16) = CORE_W2 ∧ s.readU64 (k + 24) = CORE_W3

def Signed (s : SvmState) (acc : AccountView) : Prop := s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0
def Writable (s : SvmState) (acc : AccountView) : Prop := s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0

/-- `drop` is an open drop of the program at `progId`. -/
structure OpenDrop (s : SvmState) (drop : AccountView) (progId : Ptr) : Prop where
  writable : Writable s drop
  owned : SameKey s (AccountView.ownerPtr drop) progId
  size : s.readU64 (drop + ABI.accDataLenOffset) = dropSize
  opened : s.readU64 (AccountView.dataPtr drop + offMagic) = magic

/-! ## Reading changes nothing -/

/-! The lemmas below say `s = s'`, the state before first, so that taking one apart with `rfl` removes
the new state's name and keeps the old one's. -/

theorem require_ok' {c : Bool} {e : UInt64} {s s' : SvmState} {u : Unit}
    (h : SolanaM.require c e s = .ok u s') : c = true ∧ s = s' := by
  obtain ⟨hc, hs⟩ := require_ok h; exact ⟨hc, hs.symm⟩

theorem pure_ok' {α : Type} {a b : α} {s s' : SvmState} (h : (pure a : SolanaM α) s = .ok b s') :
    a = b ∧ s = s' := by
  obtain ⟨ha, hs⟩ := pure_ok h; exact ⟨ha, hs.symm⟩

theorem requireNonDup_ok {acc : AccountView} {err : UInt64} {s s' : SvmState} {u : Unit}
    (h : AccountView.requireNonDup acc err s = .ok u s') : Full s acc ∧ s = s' := by
  cases u
  obtain ⟨hf, hs⟩ := (AccountView.requireNonDup_ok_iff _ _ _ _).mp h
  exact ⟨hf, hs.symm⟩

theorem checkSystemProg_ok {sysProg : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkSystemProg sysProg s = .ok u s') : s = s' ∧ IsSystem s (AccountView.keyPtr sysProg) := by
  cases u
  obtain ⟨hs, h0, h1, h2, h3⟩ := checkSystemProg_sound _ _ _ h
  exact ⟨hs.symm, h0, h1, h2, h3⟩

theorem loadU8_ok {p o : UInt64} {v : UInt8} {s s' : SvmState} (h : loadU8 p o s = .ok v s') :
    v = s.readU8 (p + o) ∧ s = s' := by
  unfold loadU8 rawLoadU8 at h; cases h; exact ⟨rfl, rfl⟩

theorem loadU64_ok {p o v : UInt64} {s s' : SvmState} (h : loadU64 p o s = .ok v s') :
    v = s.readU64 (p + o) ∧ s = s' := by
  unfold loadU64 rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

theorem loadU32_ok {p o : UInt64} {v : UInt32} {s s' : SvmState} (h : loadU32 p o s = .ok v s') :
    v = s.readU32 (p + o) ∧ s = s' := by
  unfold loadU32 rawLoadU32 at h; cases h; exact ⟨rfl, rfl⟩

theorem loadU16_ok {p o : UInt64} {v : UInt16} {s s' : SvmState} (h : loadU16 p o s = .ok v s') :
    v = s.readU16 (p + o) ∧ s = s' := by
  unfold loadU16 rawLoadU16 at h; cases h; exact ⟨rfl, rfl⟩

theorem isSigner_ok {acc : AccountView} {b : Bool} {s s' : SvmState}
    (h : AccountView.isSigner acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsSignerOffset) != 0) ∧ s = s' := by
  unfold AccountView.isSigner rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem isWritable_ok {acc : AccountView} {b : Bool} {s s' : SvmState}
    (h : AccountView.isWritable acc s = .ok b s') :
    b = (s.readU8 (acc + ABI.accIsWritableOffset) != 0) ∧ s = s' := by
  unfold AccountView.isWritable rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

theorem dataLen_ok {acc : AccountView} {v : UInt64} {s s' : SvmState}
    (h : AccountView.dataLen acc s = .ok v s') :
    v = s.readU64 (acc + ABI.accDataLenOffset) ∧ s = s' := by
  unfold AccountView.dataLen rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

theorem readDataU8_ok {acc : AccountView} {off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : AccountView.readDataU8 acc off s = .ok v s') :
    v = s.readU8 (acc + (ABI.accDataOffset + off)) ∧ s = s' := by
  unfold AccountView.readDataU8 rawLoadU8 at h; cases h; exact ⟨rfl, rfl⟩

/-- Comparing two addresses changes nothing, and says they are equal only if they are. -/
theorem pubkeyEq_ok {p q : Ptr} {b : Bool} {s s' : SvmState} (h : pubkeyEq p q s = .ok b s') :
    s = s' ∧ (b = true → SameKey s p q) := by
  unfold pubkeyEq rawLoadU64 at h
  unfold SameKey
  by_cases h0 : s.readU64 p = s.readU64 q
  · by_cases h1 : s.readU64 (p + 8) = s.readU64 (q + 8)
    · by_cases h2 : s.readU64 (p + 16) = s.readU64 (q + 16)
      · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, fun hb => ⟨h0, h1, h2, by simpa using hb⟩⟩
      · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, fun hb => by cases hb⟩
    · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun hb => by cases hb⟩
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun hb => by cases hb⟩

theorem isCoreKey_ok {k : Ptr} {b : Bool} {s s' : SvmState} (h : isCoreKey k s = .ok b s') :
    s = s' ∧ (b = true → IsCore s k) := by
  unfold isCoreKey loadU64 rawLoadU64 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h
  cases h
  refine ⟨rfl, fun hb => ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

theorem nextDistinct_ok {acc next : AccountView} {s s' : SvmState}
    (h : nextDistinct acc s = .ok next s') : s = s' ∧ Follows s acc next ∧ Full s next := by
  unfold nextDistinct at h
  obtain ⟨n, s1, h1, k1⟩ := bind_ok h
  have hc := AccountView.nextCursor_exact acc s
  have hs1 : s = s1 := by rw [hc] at h1; cases h1; rfl
  subst hs1
  obtain ⟨_, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hfull, rfl⟩ := requireNonDup_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok' k2
  exact ⟨rfl, h1, hfull⟩

/-- The entry after a reference back begins 8 bytes on. -/
theorem follows_repeat {s : SvmState} {acc : AccountView} {i : UInt8} (h : Repeats s acc i) :
    Follows s acc (acc + 8) := by
  unfold Follows
  rw [AccountView.nextCursor_exact, ite_eq_right (by rw [h.1]; exact h.2)]

/-- What follows an entry is one thing. -/
theorem Follows.unique {s : SvmState} {p q q' : AccountView} (f : Follows s p q)
    (f' : Follows s p q') : q = q' := by
  unfold Follows at f f'
  rw [f] at f'
  injection f'

/-- An entry that may be a reference back to account number `i`, which is `prev`: it is a full entry
and is itself the account, or it is that reference and the account is `prev`. -/
theorem resolveDup_ok {acc prev res : AccountView} {i : UInt8} {err : UInt64} {s s' : SvmState}
    (h : AccountView.resolveDup acc i prev err s = .ok res s') :
    s = s' ∧ ((Full s acc ∧ res = acc) ∨ (Repeats s acc i ∧ res = prev)) := by
  obtain ⟨hs, hcase⟩ := (AccountView.resolveDup_ok_iff _ _ _ _ _ _ _).mp h
  refine ⟨hs.symm, ?_⟩
  rcases hcase with ⟨hf, hr⟩ | ⟨hne, hi, hr⟩
  · exact Or.inl ⟨hf, hr⟩
  · exact Or.inr ⟨⟨hi, by rw [← hi]; exact hne⟩, hr⟩

theorem nextCursor_ok {acc next : AccountView} {s s' : SvmState}
    (h : AccountView.nextCursor acc s = .ok next s') : s = s' ∧ Follows s acc next := by
  have hc := AccountView.nextCursor_exact acc s
  have hs1 : s = s' := by rw [hc] at h; cases h; rfl
  subst hs1
  exact ⟨rfl, h⟩

theorem checkDrop_ok {drop : AccountView} {progId : Ptr} {s s' : SvmState}
    (h : checkDrop drop progId s = .ok () s') : s = s' ∧ OpenDrop s drop progId := by
  unfold checkDrop at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isWritable_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hw, rfl⟩ := require_ok' h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨ho, rfl⟩ := require_ok' h1
  obtain ⟨len, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlen, rfl⟩ := require_ok' h1
  obtain ⟨m, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨hm, rfl⟩ := require_ok' h
  exact ⟨rfl, ⟨by simpa [Writable] using hw, hown ho, by simpa using hlen, by simpa using hm⟩⟩

theorem requireRecorded_ok {drop acc : AccountView} {off : UInt64} {s s' : SvmState}
    (h : requireRecorded drop acc off s = .ok () s') :
    s = s' ∧ SameKey s (AccountView.dataPtr drop + off) (AccountView.keyPtr acc) := by
  unfold requireRecorded at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hk⟩ := pubkeyEq_ok h1
  obtain ⟨hb, rfl⟩ := require_ok' h
  exact ⟨rfl, hk hb⟩

/-! ## The checks of a claim -/

/-- Everything a claim's accounts were checked for. -/
structure ClaimChecked (s : SvmState) (a0 : AccountView) (progId : Ptr) (c : ClaimAccounts) : Prop where
  /-- the first three accounts are the instruction's first three, in order, each a full entry -/
  buyer : c.buyer = a0 ∧ Full s c.buyer
  drop : Follows s c.buyer c.drop ∧ Full s c.drop
  auth : Follows s c.drop c.auth ∧ Full s c.auth
  /-- The fourth entry names the treasury, in one of two ways. Either it is the treasury's own, a
  full entry, and the collection's entry is the one that follows it. Or it is a reference back to the
  instruction's first account (`Repeats`, of account 0), which is the buyer: then the treasury is the
  buyer, named a second time, and the collection's entry begins 8 bytes after that reference. A
  reference back to any other account is refused, and so is one in any other place: no other account
  of a claim is named twice. -/
  treasury :
    (Follows s c.auth c.treasury ∧ Full s c.treasury ∧ Follows s c.treasury c.collection) ∨
    (c.treasury = c.buyer ∧ ∃ fourth : AccountView,
      Follows s c.auth fourth ∧ Repeats s fourth 0 ∧ c.collection = fourth + 8)
  /-- the other four are the entries after the fourth, in order, each a full entry -/
  collection : Full s c.collection
  asset : Follows s c.collection c.asset ∧ Full s c.asset
  sysProg : Follows s c.asset c.sysProg ∧ Full s c.sysProg
  coreProg : Follows s c.sysProg c.coreProg ∧ Full s c.coreProg
  /-- the buyer signed -/
  signed : Signed s c.buyer
  /-- the drop is an open drop of this program -/
  open_drop : OpenDrop s c.drop progId
  /-- the two programs are the system program and Metaplex Core -/
  system : IsSystem s (AccountView.keyPtr c.sysProg)
  core : IsCore s (AccountView.keyPtr c.coreProg)
  /-- the treasury and the collection are the ones the drop recorded when it opened. (When the
  treasury is the buyer, this is that the buyer's address is the one recorded.) -/
  treasury_recorded : SameKey s (AccountView.dataPtr c.drop + offTreasury) (AccountView.keyPtr c.treasury)
  collection_recorded : SameKey s (AccountView.dataPtr c.drop + offCollection) (AccountView.keyPtr c.collection)

/-- A claim whose treasury is not the buyer was given the treasury as its fourth account, a full
entry of its own, with the collection's entry after it: all eight of its accounts are full entries,
one after another, and none is named twice. -/
theorem ClaimChecked.paid {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    (hc : ClaimChecked s a0 progId c) (hne : c.treasury ≠ c.buyer) :
    Follows s c.auth c.treasury ∧ Full s c.treasury ∧ Follows s c.treasury c.collection := by
  rcases hc.treasury with h | ⟨h, -⟩
  · exact h
  · exact absurd h hne

/-- In the second case the collection's entry is the one that follows the reference back, as in the
first it is the one that follows the treasury's. -/
theorem ClaimChecked.fourth {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    (hc : ClaimChecked s a0 progId c) :
    ∃ fourth : AccountView, Follows s c.auth fourth ∧ Follows s fourth c.collection ∧
      ((Full s fourth ∧ c.treasury = fourth) ∨ (Repeats s fourth 0 ∧ c.treasury = c.buyer)) := by
  rcases hc.treasury with ⟨h1, h2, h3⟩ | ⟨h, fourth, h1, h2, h3⟩
  · exact ⟨c.treasury, h1, h3, Or.inl ⟨h2, rfl⟩⟩
  · exact ⟨fourth, h1, by rw [h3]; exact follows_repeat h2, Or.inr ⟨h2, h⟩⟩

theorem claimAccounts_ok (a0 : AccountView) (progId : Ptr) (s s' : SvmState) (c : ClaimAccounts)
    (h : claimAccounts a0 progId s = .ok c s') : s = s' ∧ ClaimChecked s a0 progId c := by
  unfold claimAccounts at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hbuyer, rfl⟩ := requireNonDup_ok h1
  obtain ⟨drop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hdrop⟩ := nextDistinct_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hauth⟩ := nextDistinct_ok h1
  obtain ⟨fourth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hfourth⟩ := nextCursor_ok h1
  obtain ⟨treasury, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, htreasury⟩ := resolveDup_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcollection⟩ := nextDistinct_ok h1
  obtain ⟨asset, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hasset⟩ := nextDistinct_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsys⟩ := nextDistinct_ok h1
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcore⟩ := nextDistinct_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isSigner_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hsig, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hopen⟩ := checkDrop_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsysk⟩ := checkSystemProg_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, htr⟩ := requireRecorded_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcr⟩ := requireRecorded_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  have hfour : (Follows s auth treasury ∧ Full s treasury ∧ Follows s treasury collection) ∨
      (treasury = a0 ∧ ∃ fourth : AccountView,
        Follows s auth fourth ∧ Repeats s fourth 0 ∧ collection = fourth + 8) := by
    rcases htreasury with ⟨hfull, rfl⟩ | ⟨hrep, rfl⟩
    · exact Or.inl ⟨hfourth, hfull, hcollection.1⟩
    · exact Or.inr ⟨rfl, fourth, hfourth, hrep, hcollection.1.unique (follows_repeat hrep)⟩
  exact ⟨rfl, ⟨⟨rfl, hbuyer⟩, hdrop, hauth, hfour, hcollection.2, hasset, hsys, hcore,
    by simpa [Signed] using hsig, hopen, hsysk, hck hcb, htr, hcr⟩⟩

/-! ## The checks of a handing back -/

/-- Everything a handing back's accounts were checked for. -/
structure HandBackChecked (s : SvmState) (a0 : AccountView) (progId : Ptr) (h : HandBackAccounts) :
    Prop where
  /-- the six accounts are the instruction's first six, in order, each a full entry: none is named
  twice -/
  creator : h.creator = a0 ∧ Full s h.creator
  drop : Follows s h.creator h.drop ∧ Full s h.drop
  auth : Follows s h.drop h.auth ∧ Full s h.auth
  collection : Follows s h.auth h.collection ∧ Full s h.collection
  sysProg : Follows s h.collection h.sysProg ∧ Full s h.sysProg
  coreProg : Follows s h.sysProg h.coreProg ∧ Full s h.coreProg
  /-- the creator signed -/
  signed : Signed s h.creator
  /-- the drop is an open drop of this program -/
  open_drop : OpenDrop s h.drop progId
  /-- the two programs are the system program and Metaplex Core -/
  system : IsSystem s (AccountView.keyPtr h.sysProg)
  core : IsCore s (AccountView.keyPtr h.coreProg)
  /-- the creator and the collection are the ones the drop recorded when it opened -/
  creator_recorded : SameKey s (AccountView.dataPtr h.drop + offCreator) (AccountView.keyPtr h.creator)
  collection_recorded :
    SameKey s (AccountView.dataPtr h.drop + offCollection) (AccountView.keyPtr h.collection)

theorem handBackAccounts_ok (a0 : AccountView) (progId : Ptr) (s s' : SvmState) (b : HandBackAccounts)
    (h : handBackAccounts a0 progId s = .ok b s') : s = s' ∧ HandBackChecked s a0 progId b := by
  unfold handBackAccounts at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcreator, rfl⟩ := requireNonDup_ok h1
  obtain ⟨drop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hdrop⟩ := nextDistinct_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hauth⟩ := nextDistinct_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcollection⟩ := nextDistinct_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsys⟩ := nextDistinct_ok h1
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcore⟩ := nextDistinct_ok h1
  obtain ⟨sg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isSigner_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hsig, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hopen⟩ := checkDrop_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsysk⟩ := checkSystemProg_ok h1
  obtain ⟨ck, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcr⟩ := requireRecorded_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcol⟩ := requireRecorded_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨rfl, ⟨⟨rfl, hcreator⟩, hdrop, hauth, hcollection, hsys, hcore,
    by simpa [Signed] using hsig, hopen, hsysk, hck hcb, hcr, hcol⟩⟩

/-! ## A collection with no plugins -/

/-- `collection` is a Core collection with no plugins: its account is the 49 bytes every collection
has and its two strings, the name and the URI, and nothing after them, which is where Core keeps a
collection's plugins. -/
structure Plain (s : SvmState) (collection : AccountView) : Prop where
  /-- it has the 49 bytes -/
  room : (49 : UInt64) ≤ s.readU64 (collection + ABI.accDataLenOffset)
  /-- its name ends inside it -/
  name : (s.readU32 (AccountView.dataPtr collection + 33)).toUInt64 ≤
    s.readU64 (collection + ABI.accDataLenOffset) - 49
  /-- and it ends with its URI and its two counts -/
  ends : s.readU64 (collection + ABI.accDataLenOffset) =
    49 + (s.readU32 (AccountView.dataPtr collection + 33)).toUInt64 +
      (s.readU32 (AccountView.dataPtr collection +
        (37 + (s.readU32 (AccountView.dataPtr collection + 33)).toUInt64))).toUInt64

theorem checkPlain_ok {collection : AccountView} {s s' : SvmState} {u : Unit}
    (h : checkPlain collection s = .ok u s') : s = s' ∧ Plain s collection := by
  unfold checkPlain at h
  obtain ⟨len, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hroom, rfl⟩ := require_ok' h1
  obtain ⟨n, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hname, rfl⟩ := require_ok' h1
  obtain ⟨m, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h1
  obtain ⟨hends, rfl⟩ := require_ok' h
  exact ⟨rfl, ⟨by simpa using hroom, by simpa using hname, by simpa using hends⟩⟩

/-! ## The checks of an opening -/

/-- Everything an opening was checked for. (That the collection is Metaplex Core's, a collection,
with the drop's authority as its update authority and, where no royalties were asked for, `Plain`, is
not among these: the collection does not exist until the opening has had Core create it, and is looked
at after that. Those are `LeanDrop.VerifyCollection`'s.) -/
structure OpenChecked (s : SvmState) (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (o : OpenArgs) : Prop where
  /-- the six accounts are the instruction's first six, in order, each a full entry: none is named
  twice. (The treasury is not one of them: an opening is given its address, and the creator's, in its
  data.) -/
  drop : o.drop = a0 ∧ Full s o.drop
  collection : Follows s o.drop o.collection ∧ Full s o.collection
  authority : Follows s o.collection o.authority ∧ Full s o.authority
  payer : Follows s o.authority o.payer ∧ Full s o.payer
  sysProg : Follows s o.payer o.sysProg ∧ Full s o.sysProg
  coreProg : Follows s o.sysProg o.coreProg ∧ Full s o.coreProg
  /-- the drop's own account signed: no one can open a drop at an address they do not hold the key of -/
  signed : Signed s o.drop
  writable : Writable s o.drop
  /-- it is this program's, of a drop's size, and not opened before -/
  owned : SameKey s (AccountView.ownerPtr o.drop) progId
  size : s.readU64 (o.drop + ABI.accDataLenOffset) = dropSize
  fresh : s.readU64 (AccountView.dataPtr o.drop + offMagic) = 0
  /-- whoever pays for the collection signed -/
  payer_signed : Signed s o.payer
  /-- the two programs are the system program and Metaplex Core -/
  system : IsSystem s (AccountView.keyPtr o.sysProg)
  core : IsCore s (AccountView.keyPtr o.coreProg)
  /-- what was asked for is what the instruction's data says -/
  nameLen : o.nameLen = (s.readU8 (ixPtr + 2)).toUInt64
  uriLen : o.uriLen = (s.readU8 (ixPtr + 3)).toUInt64
  cap : o.cap = s.readU64 (ixPtr + 4)
  price : o.price = s.readU64 (ixPtr + 12)
  /-- how many one wallet may claim, 0 for as many as it likes: a 32-bit number -/
  limit : o.limit = (s.readU32 (ixPtr + 20)).toUInt64
  /-- when claims start and when they stop, in seconds since 1970, 0 for no such time -/
  start : o.start = s.readU64 (ixPtr + 24)
  stop : o.stop = s.readU64 (ixPtr + 32)
  /-- the lengths of the collection's name and URI, and how many royalty creators there are -/
  collNameLen : o.collNameLen = (s.readU8 (ixPtr + ixCollNameLen)).toUInt64
  collUriLen : o.collUriLen = (s.readU8 (ixPtr + ixCollUriLen)).toUInt64
  creators : o.creators = (s.readU8 (ixPtr + ixCreators)).toUInt64
  /-- the prefixes fit, and so do the collection's name, its URI and its creators -/
  name_fits : o.nameLen.toNat ≤ 32
  uri_fits : o.uriLen.toNat ≤ 128
  coll_name_fits : o.collNameLen.toNat ≤ 32
  coll_uri_fits : o.collUriLen.toNat ≤ 128
  creators_fit : o.creators.toNat ≤ 5
  /-- and the data is exactly as long as they say: the 144 bytes before the strings, the two prefixes,
  the collection's name and URI, and 33 bytes for each creator -/
  length : ixLen = ixHeader + o.nameLen + o.uriLen + o.collNameLen + o.collUriLen + o.creators * 33
  /-- the two prefixes are text, which is well-formed UTF-8 (`utf8Loop`): the bytes of the instruction's
  data after the 144 it begins with, as many as each length says. `LeanDrop.VerifyUtf8.Text` is Lean's
  own `ByteArray.IsValidUTF8` of those bytes -/
  name_text : VerifyUtf8.Text (s.readBytes (ixPtr + ixHeader) o.nameLen.toNat)
  uri_text : VerifyUtf8.Text (s.readBytes (ixPtr + ixHeader + o.nameLen) o.uriLen.toNat)
  /-- at least one NFT, and a whole sale that fits in 64 bits (`openStep`) -/
  some : 0 < o.cap.toNat
  sale_fits : o.price.toNat * o.cap.toNat < 18446744073709551616
  /-- and no more NFTs than Metaplex Core can count in a collection -/
  cap_fits : o.cap.toNat ≤ 4294967295
  /-- if the drop stops at all, it starts before it stops (`openWindow`), so there is some time at
  which it can be claimed from -/
  window : o.stop = 0 ∨ o.start.toNat < o.stop.toNat

theorem openChecks_ok (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (o : OpenArgs) (h : openChecks a0 progId ixPtr ixLen s = .ok o s') :
    s = s' ∧ OpenChecked s a0 progId ixPtr ixLen o := by
  unfold openChecks at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hdrop, rfl⟩ := requireNonDup_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcollection⟩ := nextDistinct_ok h1
  obtain ⟨authority, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hauthority⟩ := nextDistinct_ok h1
  obtain ⟨payer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hpayer⟩ := nextDistinct_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsys⟩ := nextDistinct_ok h1
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcore⟩ := nextDistinct_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isSigner_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hsig, rfl⟩ := require_ok' h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isWritable_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hw, rfl⟩ := require_ok' h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨ho, rfl⟩ := require_ok' h1
  obtain ⟨len, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlen, rfl⟩ := require_ok' h1
  obtain ⟨m, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hm, rfl⟩ := require_ok' h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isSigner_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hpsig, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsysk⟩ := checkSystemProg_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨nl, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨ul, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨price, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨limit, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h1
  obtain ⟨start, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨stop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cnl, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨cul, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨cr, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hfits, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcfits, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hixlen, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, hname⟩ := VerifyUtf8.utf8Loop_sound h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, huri⟩ := VerifyUtf8.utf8Loop_sound h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  have hcapfits := openStep_fits_core _ _ _ _ h1
  obtain ⟨hsome, hsale, hst⟩ := openStep_ok _ _ _ _ h1
  obtain rfl := hst.symm
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hwindow, hst⟩ := openWindow_ok _ _ _ _ h1
  obtain rfl := hst.symm
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits hcfits
  have hn : ((s.readU8 (ixPtr + 2)).toUInt64).toNat ≤ 32 := UInt64.le_iff_toNat_le.mp hfits.1
  have hu : ((s.readU8 (ixPtr + 3)).toUInt64).toNat ≤ 128 := UInt64.le_iff_toNat_le.mp hfits.2
  have hcn : ((s.readU8 (ixPtr + ixCollNameLen)).toUInt64).toNat ≤ 32 :=
    UInt64.le_iff_toNat_le.mp hcfits.1.1
  have hcu : ((s.readU8 (ixPtr + ixCollUriLen)).toUInt64).toNat ≤ 128 :=
    UInt64.le_iff_toNat_le.mp hcfits.1.2
  have hcc : ((s.readU8 (ixPtr + ixCreators)).toUInt64).toNat ≤ 5 :=
    UInt64.le_iff_toNat_le.mp hcfits.2
  exact ⟨rfl, ⟨⟨rfl, hdrop⟩, hcollection, hauthority, hpayer, hsys, hcore,
    by simpa [Signed] using hsig, by simpa [Writable] using hw, hown ho, by simpa using hlen,
    by simpa using hm, by simpa [Signed] using hpsig, hsysk, hck hcb,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn, hu, hcn, hcu, hcc, by simpa using hixlen,
    hname, huri, hsome, hsale, hcapfits, hwindow⟩⟩

end LeanDrop.VerifyChecks
