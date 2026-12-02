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

/-- The entry after `acc`: past a full entry's header, its data and the room it may grow by, or past
the 8 bytes of a reference back (`AccountView.nextCursor`). -/
def nextOf (s : SvmState) (acc : AccountView) : AccountView :=
  if s.mem acc = ABI.nonDupMarker then
    acc + ((s.readU64 (acc + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
  else acc + 8

theorem follows_nextOf (s : SvmState) (acc : AccountView) : Follows s acc (nextOf s acc) :=
  AccountView.nextCursor_exact acc s

theorem Follows.eq_nextOf {s : SvmState} {p q : AccountView} (f : Follows s p q) : q = nextOf s p := by
  unfold Follows at f
  rw [AccountView.nextCursor_exact] at f
  injection f with h
  exact h.symm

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

/-! ## A claim's other treasuries

A drop may split its price among up to four treasuries. A claim names the first fourth, as above
(`ClaimChecked.treasury`), and the others last: after Metaplex Core's entry, or after the buyer's
receipt on a drop with a limit per wallet, one entry each, in order (`splitAccounts`). Each of those
may be the buyer named again, and then is a reference back to the buyer, as the fourth may be. -/

/-- The entry `e` names the treasury `t`: it is `t`'s own, a full entry, or it is a reference back to
the instruction's first account (`Repeats`, of account 0), and `t` is the buyer. -/
def Names (s : SvmState) (c : ClaimAccounts) (e t : AccountView) : Prop :=
  (Full s e ∧ t = e) ∨ (Repeats s e 0 ∧ t = c.buyer)

/-- After the entry `prev`, the entries that follow name the treasuries `ts`, one each and in order,
and each is the one the drop recorded at its offset (`requireRecorded`). -/
def Walk (s : SvmState) (c : ClaimAccounts) : AccountView → List (UInt64 × AccountView) → Prop
  | _, [] => True
  | prev, (off, t) :: rest => ∃ e : AccountView, Follows s prev e ∧ Names s c e t ∧
      SameKey s (AccountView.dataPtr c.drop + off) (AccountView.keyPtr t) ∧ Walk s c e rest

/-- The treasuries past the first that a claim on a drop with `count` of them walks, each with where
the drop records it: none for one treasury, and the second, the third and the fourth for four. -/
def others (count : UInt64) (sp : Splits) : List (UInt64 × AccountView) :=
  if count ≥ 2 then
    (offTreasury2, sp.t2) ::
      (if count ≥ 3 then (offTreasury3, sp.t3) :: (if count ≥ 4 then [(offTreasury4, sp.t4)] else [])
        else [])
  else []

/-- What `splitAccounts` checked, after the entry `last`, of a drop with `count` treasuries: the
entries after `last` name the other treasuries (`others`) and they are the ones the drop recorded;
and where the drop has fewer than four, the rest are the buyer. -/
structure SplitFrom (s : SvmState) (c : ClaimAccounts) (last : AccountView) (count : UInt64)
    (sp : Splits) : Prop where
  walk : Walk s c last (others count sp)
  t2 : ¬ count ≥ 2 → sp.t2 = c.buyer
  t3 : ¬ count ≥ 3 → sp.t3 = c.buyer
  t4 : ¬ count ≥ 4 → sp.t4 = c.buyer

theorem nextTreasury_ok {c : ClaimAccounts} {prev : AccountView} {off : UInt64}
    {r : AccountView × AccountView} {s s' : SvmState} (h : nextTreasury c prev off s = .ok r s') :
    s = s' ∧ Follows s prev r.1 ∧ Names s c r.1 r.2 ∧
      SameKey s (AccountView.dataPtr c.drop + off) (AccountView.keyPtr r.2) := by
  unfold nextTreasury at h
  obtain ⟨e, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hf⟩ := nextCursor_ok h1
  obtain ⟨t, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hn⟩ := resolveDup_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hk⟩ := requireRecorded_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨rfl, hf, hn, hk⟩

/-- **The checks of a claim's other treasuries.** `splitAccounts` changes nothing, and if it passes,
the entries after `last` name the drop's other treasuries, each the one the drop recorded, and the
treasuries a drop with fewer than four does not have are the buyer (`SplitFrom`). -/
theorem splitAccounts_ok {c : ClaimAccounts} {last : AccountView} {count : UInt64} {sp : Splits}
    {s s' : SvmState} (h : splitAccounts c last count s = .ok sp s') :
    s = s' ∧ SplitFrom s c last count sp := by
  unfold splitAccounts at h
  by_cases c2 : count ≥ 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)] at h
    obtain ⟨⟨e2, t2⟩, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, f2, n2, k2⟩ := nextTreasury_ok h1
    dsimp only at h
    by_cases c3 : count ≥ 3
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)] at h
      obtain ⟨⟨e3, t3⟩, s1, h1, h⟩ := bind_ok h
      obtain ⟨rfl, f3, n3, k3⟩ := nextTreasury_ok h1
      dsimp only at h
      by_cases c4 : count ≥ 4
      · rw [ite_eq_left_of_eq_true _ _ (eq_true c4)] at h
        obtain ⟨⟨e4, t4⟩, s1, h1, h⟩ := bind_ok h
        obtain ⟨rfl, f4, n4, k4⟩ := nextTreasury_ok h1
        dsimp only at h
        obtain ⟨rfl, rfl⟩ := pure_ok' h
        refine ⟨rfl, ⟨?_, fun h => absurd c2 h, fun h => absurd c3 h, fun h => absurd c4 h⟩⟩
        simp only [others, c2, c3, c4, ↓reduceIte]
        exact ⟨e2, f2, n2, k2, e3, f3, n3, k3, e4, f4, n4, k4, trivial⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false c4)] at h
        obtain ⟨rfl, rfl⟩ := pure_ok' h
        refine ⟨rfl, ⟨?_, fun h => absurd c2 h, fun h => absurd c3 h, fun _ => rfl⟩⟩
        simp only [others, c2, c3, c4, ↓reduceIte]
        exact ⟨e2, f2, n2, k2, e3, f3, n3, k3, trivial⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c3)] at h
      obtain ⟨rfl, rfl⟩ := pure_ok' h
      refine ⟨rfl, ⟨?_, fun h => absurd c2 h, fun _ => rfl, fun _ => rfl⟩⟩
      simp only [others, c2, c3, ↓reduceIte]
      exact ⟨e2, f2, n2, k2, trivial⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c2)] at h
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    refine ⟨rfl, ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
    simp only [others, c2, ↓reduceIte]
    trivial

/-- The entry a claim's receipt, or else its other treasuries, follow, before any of them: Metaplex
Core's program on a drop with no pictures, and on a drop of pictures the third entry after it (the
Instructions sysvar's, after the pictures account and SlotHashes: `LeanDrop.pictureRule`). -/
def fixedEntry (s : SvmState) (c : ClaimAccounts) : AccountView :=
  if (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0 then c.coreProg
  else if (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 then
    nextOf s (nextOf s (nextOf s c.coreProg))
  else nextOf s c.coreProg

/-- On a drop of pictures, the three entries after Core's program (the pictures account, SlotHashes
and Instructions: `LeanDrop.pictureRule`) are full entries. -/
def PicEntries (s : SvmState) (c : ClaimAccounts) : Prop :=
  (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0 ∨
    ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 ∧
      Full s (nextOf s c.coreProg) ∧ Full s (nextOf s (nextOf s c.coreProg)) ∧
      Full s (nextOf s (nextOf s (nextOf s c.coreProg)))) ∨
    ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 ≠ 0 ∧ Full s (nextOf s c.coreProg))

/-- **What a claim's checks found of the drop's other treasuries.** The entry the others follow is
`fixedEntry` (Metaplex Core's, or on a drop of pictures the Instructions sysvar's) on a drop with no
limit per wallet, and on a drop with one the buyer's receipt, a full entry after that one, of a
receipt's 8 bytes; and after it, the entries name the drop's other
treasuries, each the one the drop recorded, as many as the drop says it has (`SplitFrom`, of the count
at `offTreasuries`). -/
structure SplitChecked (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop where
  after : ∃ last : AccountView,
    (((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧ last = fixedEntry s c) ∨
      ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
        Follows s (fixedEntry s c) last ∧ Full s last ∧
        s.readU64 (last + ABI.accDataLenOffset) = receiptSize)) ∧
    SplitFrom s c last (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp
  /-- and on a drop of pictures, the three entries after Core's are full ones -/
  pictures : PicEntries s c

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

/-! ## A split of the price -/

/-- Comparing two addresses changes nothing, and says they are equal exactly when they are. -/
theorem pubkeyEq_iff {p q : Ptr} {b : Bool} {s s' : SvmState} (h : pubkeyEq p q s = .ok b s') :
    s = s' ∧ (b = true ↔ SameKey s p q) := by
  obtain ⟨rfl, himp⟩ := pubkeyEq_ok h
  refine ⟨rfl, himp, fun hk => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hk
  unfold pubkeyEq rawLoadU64 at h
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3] at h
  first | exact h | exact h.symm | exact h.1.symm

/-- `count` treasuries, at the addresses `keys` (the first four of them), and the four shares at
`shares` and the three bytes after it: a split the program accepts (`Math.Split`: one to four
treasuries, the shares of those in use at least one percent and the others' 0, adding up to 100),
and no two of the first `count` of the addresses the same. The count is the byte at `count`. -/
structure SplitAt (s : SvmState) (keys : List Ptr) (shares count : Ptr) : Prop where
  split : Math.Split (s.readU8 count).toNat (s.readU8 shares).toNat (s.readU8 (shares + 1)).toNat
    (s.readU8 (shares + 2)).toNat (s.readU8 (shares + 3)).toNat
  apart : (keys.take (s.readU8 count).toNat).Pairwise fun p q => ¬ SameKey s p q

/-- The four treasuries' addresses an opening's data has: the first at `ixTreasury`, the other three
one after another from `ixTreasury2`. -/
def ixTreasuryKeys (ixPtr : Ptr) : List Ptr :=
  [ixPtr + ixTreasury, ixPtr + ixTreasury2, ixPtr + ixTreasury2 + 32, ixPtr + ixTreasury2 + 64]

/-- The four a drop records, its data being at `d`. -/
def dropTreasuryKeys (d : Ptr) : List Ptr :=
  [d + offTreasury, d + offTreasury2, d + offTreasury3, d + offTreasury4]

/-- **The split a drop records is one it can pay** (`SplitAt` of its four treasuries, its shares and
its count). An opening that goes through leaves it so
(`LeanDrop.VerifyWrites.openDrop_records_the_split`), and nothing else the program does writes those
bytes. -/
def DropSplit (s : SvmState) (d : Ptr) : Prop :=
  SplitAt s (dropTreasuryKeys d) (d + offShares) (d + offTreasuries)

/-- The share the drop whose data is at `d` records, in `s`, for its treasury `k`, counting from 0 (so
1, 2 and 3 are the second, third and fourth): the byte at `offShares + k`, in whole percent. -/
def shareIn (s : SvmState) (d : Ptr) (k : UInt64) : UInt64 :=
  (s.readU8 (d + (offShares + k))).toUInt64

/-- What a claim at `price` pays the drop's treasury `k` (1, 2 or 3: the second, the third or the
fourth), as the program works it out (`LeanDrop.payAndMint`): its share of the price, rounded down
(`shareOf`). -/
def cutIn (s : SvmState) (d : Ptr) (price k : UInt64) : UInt64 :=
  shareOf price (shareIn s d k)

/-- And what it pays the first: what the other three's leave of the price. -/
def restIn (s : SvmState) (d : Ptr) (price : UInt64) : UInt64 :=
  price - cutIn s d price 1 - cutIn s d price 2 - cutIn s d price 3

/-- What the buyer pays the treasury `A` of an amount `a`: `a`, or nothing when `A` is the buyer, who
would be paying itself (`LeanDrop.payAndMint` makes no transfer then). -/
def paidTo (c : ClaimAccounts) (A : AccountView) (a : UInt64) : Nat :=
  if A = c.buyer then 0 else a.toNat

/-- What the buyer pays the drop's treasuries between them, at `price`, by the shares the drop records
in `s`: each treasury its amount, but a treasury that is the buyer nothing. -/
def paidAll (s : SvmState) (c : ClaimAccounts) (sp : Splits) (price : UInt64) : Nat :=
  paidTo c c.treasury (restIn s (AccountView.dataPtr c.drop) price) +
    paidTo c sp.t2 (cutIn s (AccountView.dataPtr c.drop) price 1) +
    paidTo c sp.t3 (cutIn s (AccountView.dataPtr c.drop) price 2) +
    paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop) price 3)

/-- **What a claim pays a drop whose split is one it can pay** (`DropSplit`): the second, third and
fourth treasuries each their share of the price rounded down (`Math.cut`), the first what is left
(`Math.rest`), and the four amounts adding up to the price, with nothing wrapped. A treasury the drop
does not have is paid 0. -/
theorem DropSplit.amounts {s : SvmState} {d : Ptr} (h : DropSplit s d) (price : UInt64) :
    (cutIn s d price 1).toNat = Math.cut price.toNat (shareIn s d 1).toNat ∧
    (cutIn s d price 2).toNat = Math.cut price.toNat (shareIn s d 2).toNat ∧
    (cutIn s d price 3).toNat = Math.cut price.toNat (shareIn s d 3).toNat ∧
    (restIn s d price).toNat
      = Math.rest price.toNat (shareIn s d 1).toNat (shareIn s d 2).toNat (shareIn s d 3).toNat ∧
    (restIn s d price).toNat + (cutIn s d price 1).toNat + (cutIn s d price 2).toNat
      + (cutIn s d price 3).toNat = price.toNat ∧
    ((s.readU8 (d + offTreasuries)).toNat < 2 → cutIn s d price 1 = 0) ∧
    ((s.readU8 (d + offTreasuries)).toNat < 3 → cutIn s d price 2 = 0) ∧
    ((s.readU8 (d + offTreasuries)).toNat < 4 → cutIn s d price 3 = 0) := by
  have hsp := h.split
  have a : ∀ k : UInt64, d + offShares + k = d + (offShares + k) := fun k => UInt64.add_assoc _ _ _
  have e0 : d + offShares = d + (offShares + 0) := by rw [UInt64.add_zero]
  rw [a, a, a, e0] at hsp
  have hsp' : Math.Split (s.readU8 (d + offTreasuries)).toNat (shareIn s d 0).toNat
      (shareIn s d 1).toNat (shareIn s d 2).toNat (shareIn s d 3).toNat := by
    simpa only [shareIn, UInt8.toNat_toUInt64] using hsp
  obtain ⟨e2, e3, e4, e1⟩ := split_amounts (count := (s.readU8 (d + offTreasuries)).toUInt64)
    (s1 := shareIn s d 0) price (by simpa only [UInt8.toNat_toUInt64] using hsp')
  have hsum := Math.split_adds_up hsp' price.toNat
  obtain ⟨u2, u3, u4⟩ := Math.unused_cuts hsp' price.toNat
  have z : ∀ x : UInt64, x.toNat = 0 → x = 0 := fun x hx => UInt64.toNat_inj.mp hx
  refine ⟨e2, e3, e4, e1, ?_, fun hc => z _ (by rw [cutIn, e2]; exact u2 hc),
    fun hc => z _ (by rw [cutIn, e3]; exact u3 hc), fun hc => z _ (by rw [cutIn, e4]; exact u4 hc)⟩
  unfold restIn cutIn
  rw [e1, e2, e3, e4]
  exact hsum

/-- **The check of an opening's split.** It changes nothing, and if it passes, the count and the four
shares in the opening's data are a split the program can pay (`Math.Split`), and no two of the first
`count` treasuries' addresses there are the same. -/
theorem checkSplit_ok {ixPtr : Ptr} {s s' : SvmState} {u : Unit} (h : checkSplit ixPtr s = .ok u s') :
    s = s' ∧ SplitAt s (ixTreasuryKeys ixPtr) (ixPtr + ixShares) (ixPtr + ixTreasuries) := by
  cases u
  unfold checkSplit at h
  obtain ⟨c0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨b1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨b2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨b3, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨b4, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, hk⟩ := bind_ok h
  clear h
  have hb : ∀ b : UInt8, b.toUInt64.toNat < 256 := fun b => by
    rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt_size b
  obtain ⟨hsplit, hs1⟩ := splitStep_ok _ _ _ _ _ _ _ (hb _) (hb _) (hb _) (hb _) h1
  subst s1
  simp only [UInt8.toNat_toUInt64] at hsplit
  -- the addresses, as the program names them
  have a1 : ∀ k : UInt64, ixPtr + (ixShares + k) = ixPtr + ixShares + k := fun k =>
    (UInt64.add_assoc _ _ _).symm
  rw [a1, a1, a1] at hsplit
  -- the three comparisons
  have l : ∀ a b : UInt64, a ≤ b ↔ a.toNat ≤ b.toNat := fun a b => UInt64.le_iff_toNat_le
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have c8 := UInt8.toNat_toUInt64 (s.readU8 (ixPtr + ixTreasuries))
  have hhi := hsplit.2.1
  -- the three comparisons: each changes nothing, and if it is made it says the addresses differ
  have L2 : ∀ {c : Prop} [Decidable c] {p q : Ptr} {k : SolanaM Unit} {t t' : SvmState},
      (if c then (pubkeyEq p q >>= fun b => SolanaM.require (!b) Err.invalidArgument >>= fun _ => k)
        else k) t = .ok () t' →
      (c → ¬ SameKey t p q) ∧ k t = .ok () t' := by
    intro c _ p q k t t' h
    by_cases hc : c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      obtain ⟨b, t2, h1, h⟩ := bind_ok h
      obtain ⟨rfl, hb⟩ := pubkeyEq_iff h1
      obtain ⟨_, t2, h1, h⟩ := bind_ok h
      obtain ⟨hnb, rfl⟩ := require_ok' h1
      refine ⟨fun _ hk => ?_, h⟩
      rw [hb.mpr hk] at hnb; cases hnb
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      exact ⟨fun h' => absurd h' hc, h⟩
  have L3 : ∀ {c : Prop} [Decidable c] {p q r : Ptr} {k : SolanaM Unit} {t t' : SvmState},
      (if c then (pubkeyEq p r >>= fun b1 => pubkeyEq q r >>= fun b2 =>
          SolanaM.require (!b1 && !b2) Err.invalidArgument >>= fun _ => k)
        else k) t = .ok () t' →
      (c → ¬ SameKey t p r ∧ ¬ SameKey t q r) ∧ k t = .ok () t' := by
    intro c _ p q r k t t' h
    by_cases hc : c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      obtain ⟨b1, t2, h1, h⟩ := bind_ok h
      obtain ⟨rfl, hb1⟩ := pubkeyEq_iff h1
      obtain ⟨b2, t2, h1, h⟩ := bind_ok h
      obtain ⟨rfl, hb2⟩ := pubkeyEq_iff h1
      obtain ⟨_, t2, h1, h⟩ := bind_ok h
      obtain ⟨hnb, rfl⟩ := require_ok' h1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnb
      refine ⟨fun _ => ⟨fun hk => ?_, fun hk => ?_⟩, h⟩
      · rw [hb1.mpr hk] at hnb; cases hnb.1
      · rw [hb2.mpr hk] at hnb; cases hnb.2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      exact ⟨fun h' => absurd h' hc, h⟩
  have L4 : ∀ {c : Prop} [Decidable c] {p q r w : Ptr} {t t' : SvmState},
      (if c then (pubkeyEq p w >>= fun b1 => pubkeyEq q w >>= fun b2 => pubkeyEq r w >>= fun b3 =>
          SolanaM.require (!b1 && !b2 && !b3) Err.invalidArgument)
        else pure ()) t = .ok () t' →
      (c → ¬ SameKey t p w ∧ ¬ SameKey t q w ∧ ¬ SameKey t r w) ∧ t = t' := by
    intro c _ p q r w t t' h
    by_cases hc : c
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      obtain ⟨b1, t2, h1, h⟩ := bind_ok h
      obtain ⟨rfl, hb1⟩ := pubkeyEq_iff h1
      obtain ⟨b2, t2, h1, h⟩ := bind_ok h
      obtain ⟨rfl, hb2⟩ := pubkeyEq_iff h1
      obtain ⟨b3, t2, h1, h⟩ := bind_ok h
      obtain ⟨rfl, hb3⟩ := pubkeyEq_iff h1
      obtain ⟨hnb, rfl⟩ := require_ok' h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnb
      refine ⟨fun _ => ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩, rfl⟩
      · rw [hb1.mpr hk] at hnb; cases hnb.1.1
      · rw [hb2.mpr hk] at hnb; cases hnb.1.2
      · rw [hb3.mpr hk] at hnb; cases hnb.2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
      exact ⟨fun h' => absurd h' hc, (pure_ok' h).2⟩
  dsimp only at hk
  obtain ⟨hc2, hk⟩ := L2 hk
  obtain ⟨hc3, hk⟩ := L3 hk
  obtain ⟨hc4, hs'⟩ := L4 hk
  refine ⟨hs', hsplit, ?_⟩
  -- the first `count` addresses, no two the same
  have d2 : 2 ≤ (s.readU8 (ixPtr + ixTreasuries)).toNat →
      ¬ SameKey s (ixPtr + ixTreasury) (ixPtr + ixTreasury2) := fun hc =>
    hc2 (by rw [ge_iff_le, l, e2, c8]; exact hc)
  have d3 : 3 ≤ (s.readU8 (ixPtr + ixTreasuries)).toNat →
      ¬ SameKey s (ixPtr + ixTreasury) (ixPtr + ixTreasury2 + 32) ∧
      ¬ SameKey s (ixPtr + ixTreasury2) (ixPtr + ixTreasury2 + 32) := fun hc =>
    hc3 (by rw [ge_iff_le, l, e3, c8]; exact hc)
  have d4 : 4 ≤ (s.readU8 (ixPtr + ixTreasuries)).toNat →
      ¬ SameKey s (ixPtr + ixTreasury) (ixPtr + ixTreasury2 + 64) ∧
      ¬ SameKey s (ixPtr + ixTreasury2) (ixPtr + ixTreasury2 + 64) ∧
      ¬ SameKey s (ixPtr + ixTreasury2 + 32) (ixPtr + ixTreasury2 + 64) := fun hc =>
    hc4 (by rw [ge_iff_le, l, e4, c8]; exact hc)
  unfold ixTreasuryKeys
  have hlo := hsplit.1
  have hcases : (s.readU8 (ixPtr + ixTreasuries)).toNat = 1 ∨
      (s.readU8 (ixPtr + ixTreasuries)).toNat = 2 ∨ (s.readU8 (ixPtr + ixTreasuries)).toNat = 3 ∨
      (s.readU8 (ixPtr + ixTreasuries)).toNat = 4 := by omega
  rcases hcases with e | e | e | e <;> rw [e]
  · simp
  · have h12 := d2 (by omega)
    simp [List.pairwise_cons, h12]
  · obtain ⟨h13, h23⟩ := d3 (by omega)
    have h12 := d2 (by omega)
    simp [List.pairwise_cons, h12, h13, h23]
  · obtain ⟨h14, h24, h34⟩ := d4 (by omega)
    obtain ⟨h13, h23⟩ := d3 (by omega)
    have h12 := d2 (by omega)
    simp [List.pairwise_cons, h12, h13, h14, h23, h24, h34]

/-! ## The checks of an opening -/

/-- **What an opening's check of its phases finds** (`checkPhases`), of the phases in its data: one to
three, each starting after the one before, its stop after the last one's start (`phaseStep`), and
the price of each phase past the first, times the cap, fitting in 64 bits (`openStep`). It reads only. -/
theorem checkPhases_ok {ixPtr : Ptr} {cap start stop : UInt64} {s s' : SvmState} {u : Unit}
    (h : checkPhases ixPtr cap start stop s = .ok u s') :
    let count := (s.readU8 (ixPtr + ixPhases)).toUInt64
    let s2 := s.readU64 (ixPtr + ixPhase2)
    let s3 := s.readU64 (ixPtr + ixPhase3)
    s' = s ∧ 1 ≤ count.toNat ∧ count.toNat ≤ 3 ∧ (2 ≤ count.toNat → start.toNat < s2.toNat) ∧
      (3 ≤ count.toNat → s2.toNat < s3.toNat) ∧
      (stop.toNat = 0 ∨ Math.lastStart count.toNat start.toNat s2.toNat s3.toNat < stop.toNat) ∧
      (2 ≤ count.toNat → (s.readU64 (ixPtr + (ixPhase2 + 8))).toNat * cap.toNat < 2 ^ 64) ∧
      (3 ≤ count.toNat → (s.readU64 (ixPtr + (ixPhase3 + 8))).toNat * cap.toNat < 2 ^ 64) := by
  cases u
  unfold checkPhases at h
  obtain ⟨c0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨x2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x3, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨a1, a2, a3, a4, a5, rfl⟩ := phaseStep_ok _ _ _ _ _ _ _ h1
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have i2 : ∀ c : UInt64, c ≥ 2 ↔ 2 ≤ c.toNat := fun c => by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, e2]
  have i3 : ∀ c : UInt64, c ≥ 3 ↔ 3 ≤ c.toNat := fun c => by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, e3]
  dsimp only at h ⊢
  have third : ∀ t' : SvmState,
      (if (s1.readU8 (ixPtr + ixPhases)).toUInt64 ≥ 3 then
        (loadU64 ixPtr (ixPhase3 + 8) >>= fun p => openStep cap p) else pure ()) s1 = .ok () t' →
      t' = s1 ∧ (3 ≤ (s1.readU8 (ixPtr + ixPhases)).toUInt64.toNat →
        (s1.readU64 (ixPtr + (ixPhase3 + 8))).toNat * cap.toNat < 2 ^ 64) := by
    intro t' h
    by_cases c3 : (s1.readU8 (ixPtr + ixPhases)).toUInt64 ≥ 3
    · rw [if_pos c3] at h
      obtain ⟨p, t1, h1, h⟩ := bind_ok h
      obtain ⟨rfl, rfl⟩ := loadU64_ok h1
      obtain ⟨-, hf, rfl⟩ := openStep_ok _ _ _ _ h
      exact ⟨rfl, fun _ => hf⟩
    · rw [if_neg c3] at h
      obtain ⟨-, rfl⟩ := pure_ok h
      exact ⟨rfl, fun h3 => absurd ((i3 _).mpr h3) c3⟩
  by_cases c2 : (s1.readU8 (ixPtr + ixPhases)).toUInt64 ≥ 2
  · rw [if_pos c2] at h
    obtain ⟨p, t1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU64_ok h1
    obtain ⟨_, t1, h1, h⟩ := bind_ok h
    obtain ⟨-, hf, rfl⟩ := openStep_ok _ _ _ _ h1
    obtain ⟨rfl, h3⟩ := third _ h
    exact ⟨rfl, a1, a2, a3, a4, a5, fun _ => hf, h3⟩
  · rw [if_neg c2] at h
    obtain ⟨rfl, h3⟩ := third _ h
    exact ⟨rfl, a1, a2, a3, a4, a5, fun h2' => absurd ((i2 _).mpr h2') c2, h3⟩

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
  /-- and the data is exactly as long as they say: the 352 bytes before the strings, the two prefixes,
  the collection's name and URI, and 33 bytes for each creator -/
  length : ixLen = ixHeader + o.nameLen + o.uriLen + o.collNameLen + o.collUriLen + o.creators * 33
  /-- the two prefixes are text, which is well-formed UTF-8 (`utf8Loop`): the bytes of the instruction's
  data after the 352 it begins with, as many as each length says. `LeanDrop.VerifyUtf8.Text` is Lean's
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
  /-- the price is split among one to four treasuries by shares that add up to 100, and no two of
  those treasuries are the same address (`checkSplit`): the count at `ixTreasuries`, the shares at
  `ixShares`, the first treasury at `ixTreasury` and the other three from `ixTreasury2` -/
  split : SplitAt s (ixTreasuryKeys ixPtr) (ixPtr + ixShares) (ixPtr + ixTreasuries)
  /-- and it sells in one to three phases (`checkPhases`): the first at its own start and price, and
  the others at the starts and prices in its data at `ixPhase2` and `ixPhase3`, as many as the count at
  `ixPhases` says; each starts after the one before, the stop, if there is one, after the last one's
  start, and selling every NFT at any phase's price fits in 64 bits (`Math.PhasesValid`) -/
  phases : Math.PhasesValid (s.readU8 (ixPtr + ixPhases)).toUInt64.toNat o.start.toNat
    (s.readU64 (ixPtr + ixPhase2)).toNat (s.readU64 (ixPtr + ixPhase3)).toNat o.stop.toNat
    o.cap.toNat o.price.toNat (s.readU64 (ixPtr + (ixPhase2 + 8))).toNat
    (s.readU64 (ixPtr + (ixPhase3 + 8))).toNat
  /-- how many pictures, 0 for none (`ixPictures`) -/
  count : o.count = (s.readU8 (ixPtr + ixPictures)).toUInt64
  /-- on a drop with none, Core's program stands for the pictures account; on a drop of pictures
  (`openPictures`) there are at most 100 and no more than the cap, and the seventh account follows
  Core's, a full entry, writable, this program's, of the size for that many pictures, and not opened
  before. (That its address is the one derived from the drop's is what the opening checks next, with
  `isPicturesKey`: `openChecks_ok`.) -/
  pics : (o.count = 0 ∧ o.pics = o.coreProg) ∨
    (o.count ≠ 0 ∧ o.count.toNat ≤ 100 ∧
      o.count.toNat ≤ (if (s.readU8 (ixPtr + ixCards)).toUInt64 == 0 then o.cap
        else o.cap * (s.readU8 (ixPtr + ixCards)).toUInt64).toNat ∧
      Follows s o.coreProg o.pics ∧ Full s o.pics ∧ Writable s o.pics ∧
      SameKey s (AccountView.ownerPtr o.pics) progId ∧
      s.readU64 (o.pics + ABI.accDataLenOffset) = picHeader + picEntry * o.count ∧
      s.readU64 (AccountView.dataPtr o.pics) = 0)
  /-- the cards per pack: at most 5; and on a drop of packs, some pictures (its designs), room in
  Core's 32-bit counts for every pack and every card (`cap ≤ maxCap / (cards + 1)`), and no creator:
  the 32 bytes at `ixCreator` all zero -/
  cards : (s.readU8 (ixPtr + ixCards)).toUInt64 ≤ maxCards ∧
    ((s.readU8 (ixPtr + ixCards)).toUInt64 = 0 ∨
      (o.count ≠ 0 ∧ o.cap ≤ maxCap / ((s.readU8 (ixPtr + ixCards)).toUInt64 + 1) ∧
        s.readU64 (ixPtr + ixCreator) = 0 ∧ s.readU64 (ixPtr + (ixCreator + 8)) = 0 ∧
        s.readU64 (ixPtr + (ixCreator + 16)) = 0 ∧ s.readU64 (ixPtr + (ixCreator + 24)) = 0))

/-- `openPictures`, but for its last check of the address: with no pictures, there are six accounts
and nothing changes; with some, seven, and the checks `OpenChecked.pics` lists passed, after which
only `isPicturesKey` ran, and said yes. -/
theorem openPictures_checks {drop coreProg pics : AccountView} {n count cap : UInt64} {progId : Ptr}
    {s s' : SvmState} (h : openPictures drop coreProg n count cap progId s = .ok pics s') :
    (count = 0 ∧ n = 6 ∧ pics = coreProg ∧ s' = s) ∨
    (count ≠ 0 ∧ n = 7 ∧ count.toNat ≤ 100 ∧ count.toNat ≤ cap.toNat ∧
      Follows s coreProg pics ∧ Full s pics ∧ Writable s pics ∧
      SameKey s (AccountView.ownerPtr pics) progId ∧
      s.readU64 (pics + ABI.accDataLenOffset) = picHeader + picEntry * count ∧
      s.readU64 (AccountView.dataPtr pics) = 0 ∧
      isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr drop) progId s = .ok true s') := by
  unfold openPictures at h
  by_cases hc : (count == 0) = true
  · rw [if_pos hc] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hn, rfl⟩ := require_ok' h1
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    exact Or.inl ⟨by simpa using hc, by simpa using hn, rfl, rfl⟩
  · rw [if_neg hc] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hn, rfl⟩ := require_ok' h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hcap, rfl⟩ := require_ok' h1
    obtain ⟨p, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hf, hfull⟩ := nextDistinct_ok h1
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
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨hb, rfl⟩ := require_ok' h2
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    subst hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    have e100 : (100 : UInt64).toNat = 100 := rfl
    refine Or.inr ⟨by simpa using hc, by simpa using hn, ?_, UInt64.le_iff_toNat_le.mp hcap.2,
      hf, hfull, by simpa [Writable] using hw, hown ho, by simpa using hlen, ?_, h1⟩
    · have := UInt64.le_iff_toNat_le.mp hcap.1; rw [e100] at this; exact this
    · have := hm; simp only [beq_iff_eq] at this; rw [UInt64.add_zero] at this; exact this

theorem openChecks_ok (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (o : OpenArgs) (h : openChecks a0 n progId ixPtr ixLen s = .ok o s') :
    ((o.count = 0 ∧ n = 6 ∧ s' = s) ∨
      (o.count ≠ 0 ∧ n = 7 ∧
        isPicturesKey (AccountView.keyPtr o.pics) (AccountView.keyPtr o.drop) progId s = .ok true s'))
    ∧ OpenChecked s a0 progId ixPtr ixLen o := by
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
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsplit⟩ := checkSplit_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs1, p1, p2, p3, p4, p5, p6, p7⟩ := checkPhases_ok h1
  subst s1
  obtain ⟨cnt, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨kb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨c0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨c1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨c2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨c3, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcards, rfl⟩ := require_ok' h1
  obtain ⟨pics, s1, h1, h⟩ := bind_ok h
  have hpics := openPictures_checks h1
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
  refine ⟨?_, ⟨⟨rfl, hdrop⟩, hcollection, hauthority, hpayer, hsys, hcore,
    by simpa [Signed] using hsig, by simpa [Writable] using hw, hown ho, by simpa using hlen,
    by simpa using hm, by simpa [Signed] using hpsig, hsysk, hck hcb,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hn, hu, hcn, hcu, hcc, by simpa using hixlen,
    hname, huri, hsome, hsale, hcapfits, hwindow, hsplit,
    ⟨p1, p2, p3, p4, p5, hsale, p6, p7⟩, rfl, ?_, ?_⟩⟩
  · rcases hpics with ⟨h0, hn6, -, rfl⟩ | ⟨h0, hn7, -, -, -, -, -, -, -, -, hk⟩
    · exact Or.inl ⟨h0, hn6, rfl⟩
    · exact Or.inr ⟨h0, hn7, hk⟩
  · rcases hpics with ⟨h0, -, rfl, -⟩ | ⟨h0, -, a1, a2, a3, a4, a5, a6, a7, a8, -⟩
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr ⟨h0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
      UInt64.or_eq_zero_iff] at hcards
    obtain ⟨hk5, hk⟩ := hcards
    refine ⟨hk5, ?_⟩
    rcases hk with hk | ⟨⟨⟨hc, hcap'⟩, ⟨⟨h0, h1⟩, h2⟩, h3⟩⟩
    · exact Or.inl hk
    · rcases hpics with ⟨h0', -⟩ | ⟨h0', -⟩
      · exact absurd h0' hc
      · exact Or.inr ⟨hc, hcap', h0, h1, h2, h3⟩

/-- An opening's checks find one set of arguments: the six accounts are the instruction's first six,
and the numbers are those in its data. -/
theorem openChecked_unique {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o o' : OpenArgs} (h : OpenChecked s a0 progId ixPtr ixLen o)
    (h' : OpenChecked s a0 progId ixPtr ixLen o') : o = o' := by
  obtain ⟨d, c, a, p, y, z, n, u, cap, pr, l, st, sp, cn, cu, cr, pics, cnt⟩ := o
  obtain ⟨d', c', a', p', y', z', n', u', cap', pr', l', st', sp', cn', cu', cr', pics', cnt'⟩ := o'
  have next : ∀ {p q q' : AccountView}, Follows s p q → Follows s p q' → q = q' := by
    intro p q q' f f'
    unfold Follows at f f'
    rw [f] at f'
    injection f'
  have ed : d = d' := h.drop.1.trans h'.drop.1.symm
  subst ed
  have ec : c = c' := next h.collection.1 h'.collection.1
  subst ec
  have ea : a = a' := next h.authority.1 h'.authority.1
  subst ea
  have ep : p = p' := next h.payer.1 h'.payer.1
  subst ep
  have ey : y = y' := next h.sysProg.1 h'.sysProg.1
  subst ey
  have ez : z = z' := next h.coreProg.1 h'.coreProg.1
  subst ez
  have en : n = n' := h.nameLen.trans h'.nameLen.symm
  have eu : u = u' := h.uriLen.trans h'.uriLen.symm
  have ecap : cap = cap' := h.cap.trans h'.cap.symm
  have epr : pr = pr' := h.price.trans h'.price.symm
  have el : l = l' := h.limit.trans h'.limit.symm
  have est : st = st' := h.start.trans h'.start.symm
  have esp : sp = sp' := h.stop.trans h'.stop.symm
  have ecn : cn = cn' := h.collNameLen.trans h'.collNameLen.symm
  have ecu : cu = cu' := h.collUriLen.trans h'.collUriLen.symm
  have ecr : cr = cr' := h.creators.trans h'.creators.symm
  have ecnt : cnt = cnt' := h.count.trans h'.count.symm
  subst en eu ecap epr el est esp ecn ecu ecr ecnt
  have epics : pics = pics' := by
    rcases h.pics with ⟨h0, e⟩ | ⟨h0, -, -, f, -⟩ <;> rcases h'.pics with ⟨h0', e'⟩ | ⟨h0', -, -, f', -⟩
    · exact e.trans e'.symm
    · exact absurd h0 h0'
    · exact absurd h0' h0
    · exact next f f'
  subst epics
  rfl

/-! ## No two full entries hold one address

What Solana keeps of every instruction's input and lean-svm's memory does not: `DistinctAccounts`.
It is assumed where it is needed, which is where Metaplex Core is taken to be as modelled, and
nowhere else; nothing above this section uses it. Below it are the cases that follow from it and an
instruction's checks: no two of the instruction's own accounts hold the same address. -/

/-- `acc` is entry number `k`, counting from 0, of the instruction's input whose first entry is `a0`.
The first entry is `a0`, and each one after it is the entry that follows the one before (`Follows`,
which is `AccountView.nextCursor`: past a full entry's header, its data and the room it may grow by,
or past the 8 bytes of a reference back). This is the walk an instruction's checks make of their
accounts, and it reads nothing but the input. -/
inductive EntryAt (s : SvmState) (a0 : AccountView) : Nat → AccountView → Prop
  /-- the first entry is `a0` -/
  | first : EntryAt s a0 0 a0
  /-- and after entry `k` comes the entry that follows it -/
  | next {k : Nat} {acc nxt : AccountView} :
      EntryAt s a0 k acc → Follows s acc nxt → EntryAt s a0 (k + 1) nxt

/-- **No two full entries of an instruction's input hold the same address.** Of the input whose first
entry is `a0`, in the state `s`, and of its first `n` entries as the checks walk them (`EntryAt`): any
two of them, in different places, that are both full entries (`Full`: the first byte is the mark of an
account not named before) hold different addresses (`SameKey` of the 32 bytes each keeps its address
in).

**This is an assumption about the input, and it is true of every input Solana gives a program.** The
runtime writes an instruction's accounts one after another, and it writes an account in full only the
first time the instruction names it: for an account named again it writes 8 bytes in its place, the
first of them the number of the entry where the account already is (`Repeats`). So an account has at
most one full entry. And two accounts are two addresses: an instruction names its accounts out of
the transaction's list of them, in which no address is twice. So two full entries never hold one
address. With `n` the number of accounts the instruction was given this is all of its input; a
smaller `n` says less (`DistinctAccounts.mono`).

**lean-svm's memory does not enforce it.** A state of lean-svm's machine is any memory at all
(`SvmState.mem`), and a memory can hold two full entries with the same 32 bytes where their addresses
are. The program's own checks cannot rule that out either: they refuse a reference back where none is
allowed (`requireNonDup`), which on Solana is all it takes, and they do not compare one account's
address with another's.

Nothing the program itself does depends on this, and no theorem about the program alone takes it. The
model of Metaplex Core (`LeanDrop.CoreModel`) does depend on it: like Core, it finds an account among
those it was handed by its address, and of two entries with one address it would find the first. So
the theorems about Core as modelled take `DistinctAccounts` of the instruction's accounts (six for an
opening and for a handing back, eight for a claim), and get from it and the instruction's checks each
case they need: `ClaimChecked.authority_is_not_the_buyer`, `OpenChecked.authority_is_not_the_payer`,
`HandBackChecked.authority_is_not_core`, `HandBackChecked.authority_is_not_the_creator`; and, of all
of an instruction's accounts at once, `ClaimChecked.distinct`, `OpenChecked.distinct` and
`HandBackChecked.distinct`.

A reference back is not a full entry, so this says nothing of one: a claim whose treasury is its
buyer has such a reference as its fourth entry, and that is no two entries with one address. -/
def DistinctAccounts (s : SvmState) (a0 : AccountView) (n : Nat) : Prop :=
  ∀ (i j : Nat) (p q : AccountView), i < j → j < n → EntryAt s a0 i p → EntryAt s a0 j q →
    Full s p → Full s q → ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)

theorem SameKey.symm {s : SvmState} {p q : Ptr} (h : SameKey s p q) : SameKey s q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem SameKey.trans {s : SvmState} {p q r : Ptr} (h : SameKey s p q) (h' : SameKey s q r) :
    SameKey s p r :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

/-- Two addresses that are both Metaplex Core's are the same address. -/
theorem IsCore.sameKey {s : SvmState} {p q : Ptr} (hp : IsCore s p) (hq : IsCore s q) :
    SameKey s p q := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  obtain ⟨q0, q1, q2, q3⟩ := hq
  rw [UInt64.add_zero] at p0 q0
  exact ⟨p0.trans q0.symm, p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm⟩

/-- And an address that is the same as Core's is Core's. -/
theorem IsCore.of_sameKey {s : SvmState} {p q : Ptr} (hq : IsCore s q) (h : SameKey s p q) :
    IsCore s p := by
  obtain ⟨q0, q1, q2, q3⟩ := hq
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [UInt64.add_zero] at q0
  exact ⟨by rw [UInt64.add_zero]; exact h0.trans q0, h1.trans q1, h2.trans q2, h3.trans q3⟩

/-- Likewise two addresses that are both the System program's. -/
theorem IsSystem.sameKey {s : SvmState} {p q : Ptr} (hp : IsSystem s p) (hq : IsSystem s q) :
    SameKey s p q := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  obtain ⟨q0, q1, q2, q3⟩ := hq
  rw [UInt64.add_zero] at p0 q0
  exact ⟨p0.trans q0.symm, p1.trans q1.symm, p2.trans q2.symm, p3.trans q3.symm⟩

/-- Each place of the input has one entry. -/
theorem EntryAt.unique {s : SvmState} {a0 : AccountView} {k : Nat} {p q : AccountView}
    (hp : EntryAt s a0 k p) (hq : EntryAt s a0 k q) : p = q := by
  induction hp generalizing q with
  | first => cases hq; rfl
  | next _ f ih =>
    cases hq with
    | next hq' f' =>
      obtain rfl := ih hq'
      exact f.unique f'

/-- What is so of an instruction's first `n` entries is so of fewer of them. -/
theorem DistinctAccounts.mono {s : SvmState} {a0 : AccountView} {m n : Nat}
    (h : DistinctAccounts s a0 n) (hmn : m ≤ n) : DistinctAccounts s a0 m :=
  fun i j p q hij hj => h i j p q hij (Nat.lt_of_lt_of_le hj hmn)

/-- **The entries in two different places, both full, hold different addresses**: whichever of the
two comes first. -/
theorem DistinctAccounts.apart {s : SvmState} {a0 : AccountView} {n i j : Nat} {p q : AccountView}
    (h : DistinctAccounts s a0 n) (hp : EntryAt s a0 i p) (hq : EntryAt s a0 j q) (hi : i < n)
    (hj : j < n) (hne : i ≠ j) (fp : Full s p) (fq : Full s q) :
    ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h i j p q hlt hj hp hq fp fq
  · exact fun hk => h j i q p hgt hi hq hp fq fp hk.symm

/-- **Full entries in places that go up hold addresses no two of which are the same.** `l` lists
some of the first `n` entries, each with its place, the places going up and every one a full entry. -/
theorem DistinctAccounts.pairwise {s : SvmState} {a0 : AccountView} {n : Nat}
    (h : DistinctAccounts s a0 n) :
    ∀ {l : List (Nat × AccountView)},
      (∀ x ∈ l, x.1 < n ∧ EntryAt s a0 x.1 x.2 ∧ Full s x.2) →
      l.Pairwise (fun x y => x.1 < y.1) →
      (l.map Prod.snd).Pairwise
        fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q) := by
  intro l
  induction l with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons x l ih =>
    intro hall hsorted
    obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hsorted
    rw [List.map_cons]
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hrest⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    obtain ⟨-, ex, fx⟩ := hall x List.mem_cons_self
    obtain ⟨ny, ey, fy⟩ := hall y (List.mem_cons_of_mem _ hy)
    exact h x.1 y.1 x.2 y.2 (hx y hy) ny ex ey fx fy

/-! ### The entries a claim's checks found, and that they are apart -/

/-- **Where a claim's accounts are in its input**: the buyer is entry 0, the drop 1, the authority 2,
the collection 4, the asset 5, the System program 6 and Metaplex Core 7. Entry 3 is the treasury's
own, when the treasury is not the buyer, and otherwise the reference back to the buyer. -/
theorem ClaimChecked.entries {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    (hc : ClaimChecked s a0 progId c) :
    EntryAt s a0 0 c.buyer ∧ EntryAt s a0 1 c.drop ∧ EntryAt s a0 2 c.auth ∧
    (∃ fourth : AccountView, EntryAt s a0 3 fourth ∧
      ((Full s fourth ∧ c.treasury = fourth) ∨ (Repeats s fourth 0 ∧ c.treasury = c.buyer))) ∧
    EntryAt s a0 4 c.collection ∧ EntryAt s a0 5 c.asset ∧ EntryAt s a0 6 c.sysProg ∧
    EntryAt s a0 7 c.coreProg := by
  have e0 : EntryAt s a0 0 c.buyer := by rw [hc.buyer.1]; exact .first
  have e1 := e0.next hc.drop.1
  have e2 := e1.next hc.auth.1
  obtain ⟨fourth, f3, f4, hcase⟩ := hc.fourth
  have e3 := e2.next f3
  have e4 := e3.next f4
  have e5 := e4.next hc.asset.1
  have e6 := e5.next hc.sysProg.1
  exact ⟨e0, e1, e2, ⟨fourth, e3, hcase⟩, e4, e5, e6, e6.next hc.coreProg.1⟩

/-- **No two of a claim's accounts hold the same address**, if no two full entries of its input do:
the seven that are full entries in every claim, the buyer, the drop, the authority, the collection,
the asset, the System program and Metaplex Core. -/
theorem ClaimChecked.distinct {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    (hc : ClaimChecked s a0 progId c) (hd : DistinctAccounts s a0 8) :
    [c.buyer, c.drop, c.auth, c.collection, c.asset, c.sysProg, c.coreProg].Pairwise
      fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q) := by
  obtain ⟨e0, e1, e2, -, e4, e5, e6, e7⟩ := hc.entries
  refine hd.pairwise (l := [(0, c.buyer), (1, c.drop), (2, c.auth), (4, c.collection), (5, c.asset),
    (6, c.sysProg), (7, c.coreProg)]) (fun x hx => ?_) (by simp [List.pairwise_cons])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, e0, hc.buyer.2⟩
  · exact ⟨by omega, e1, hc.drop.2⟩
  · exact ⟨by omega, e2, hc.auth.2⟩
  · exact ⟨by omega, e4, hc.collection⟩
  · exact ⟨by omega, e5, hc.asset.2⟩
  · exact ⟨by omega, e6, hc.sysProg.2⟩
  · exact ⟨by omega, e7, hc.coreProg.2⟩

/-- And when the treasury is not the buyer, so that it has an entry of its own, no two of all eight
do. -/
theorem ClaimChecked.distinct_paid {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {c : ClaimAccounts} (hc : ClaimChecked s a0 progId c) (hd : DistinctAccounts s a0 8)
    (hne : c.treasury ≠ c.buyer) :
    [c.buyer, c.drop, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg].Pairwise
      fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q) := by
  obtain ⟨e0, e1, e2, ⟨fourth, e3, hcase⟩, e4, e5, e6, e7⟩ := hc.entries
  have h3 : EntryAt s a0 3 c.treasury ∧ Full s c.treasury := by
    rcases hcase with ⟨hf, ht⟩ | ⟨-, ht⟩
    · rw [ht]; exact ⟨e3, hf⟩
    · exact absurd ht hne
  refine hd.pairwise (l := [(0, c.buyer), (1, c.drop), (2, c.auth), (3, c.treasury),
    (4, c.collection), (5, c.asset), (6, c.sysProg), (7, c.coreProg)]) (fun x hx => ?_)
    (by simp [List.pairwise_cons])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, e0, hc.buyer.2⟩
  · exact ⟨by omega, e1, hc.drop.2⟩
  · exact ⟨by omega, e2, hc.auth.2⟩
  · exact ⟨by omega, h3.1, h3.2⟩
  · exact ⟨by omega, e4, hc.collection⟩
  · exact ⟨by omega, e5, hc.asset.2⟩
  · exact ⟨by omega, e6, hc.sysProg.2⟩
  · exact ⟨by omega, e7, hc.coreProg.2⟩

/-- **The authority account's address is not the buyer's**: the case the theorems about a claim with
Core as modelled need. The model finds the payer, who is the buyer, by its address among the accounts
it is handed, and the authority's entry is handed to it before the buyer's. -/
theorem ClaimChecked.authority_is_not_the_buyer {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {c : ClaimAccounts} (hc : ClaimChecked s a0 progId c) (hd : DistinctAccounts s a0 8) :
    ¬ SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) := by
  obtain ⟨e0, -, e2, -⟩ := hc.entries
  exact hd.apart e2 e0 (by omega) (by omega) (by omega) hc.auth.2 hc.buyer.2

/-! ### An opening's -/

/-- **Where an opening's accounts are in its input**: the drop is entry 0, the collection 1, the
authority 2, the payer 3, the System program 4 and Metaplex Core 5. -/
theorem OpenChecked.entries {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o : OpenArgs} (ho : OpenChecked s a0 progId ixPtr ixLen o) :
    EntryAt s a0 0 o.drop ∧ EntryAt s a0 1 o.collection ∧ EntryAt s a0 2 o.authority ∧
    EntryAt s a0 3 o.payer ∧ EntryAt s a0 4 o.sysProg ∧ EntryAt s a0 5 o.coreProg := by
  have e0 : EntryAt s a0 0 o.drop := by rw [ho.drop.1]; exact .first
  have e1 := e0.next ho.collection.1
  have e2 := e1.next ho.authority.1
  have e3 := e2.next ho.payer.1
  have e4 := e3.next ho.sysProg.1
  exact ⟨e0, e1, e2, e3, e4, e4.next ho.coreProg.1⟩

/-- **No two of an opening's six accounts hold the same address**, if no two full entries of its
input do. -/
theorem OpenChecked.distinct {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o : OpenArgs} (ho : OpenChecked s a0 progId ixPtr ixLen o) (hd : DistinctAccounts s a0 6) :
    [o.drop, o.collection, o.authority, o.payer, o.sysProg, o.coreProg].Pairwise
      fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ho.entries
  refine hd.pairwise (l := [(0, o.drop), (1, o.collection), (2, o.authority), (3, o.payer),
    (4, o.sysProg), (5, o.coreProg)]) (fun x hx => ?_) (by simp [List.pairwise_cons])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, e0, ho.drop.2⟩
  · exact ⟨by omega, e1, ho.collection.2⟩
  · exact ⟨by omega, e2, ho.authority.2⟩
  · exact ⟨by omega, e3, ho.payer.2⟩
  · exact ⟨by omega, e4, ho.sysProg.2⟩
  · exact ⟨by omega, e5, ho.coreProg.2⟩

/-- **The authority account's address is not the payer's**: the case the theorems about an opening
with Core as modelled need. The model finds the payer by its address among the accounts it is handed,
and the authority's entry is handed to it before the payer's. -/
theorem OpenChecked.authority_is_not_the_payer {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr}
    {ixLen : UInt64} {o : OpenArgs} (ho : OpenChecked s a0 progId ixPtr ixLen o)
    (hd : DistinctAccounts s a0 6) :
    ¬ SameKey s (AccountView.keyPtr o.authority) (AccountView.keyPtr o.payer) := by
  obtain ⟨-, -, e2, e3, -⟩ := ho.entries
  exact hd.apart e2 e3 (by omega) (by omega) (by omega) ho.authority.2 ho.payer.2

/-! ### A handing back's -/

/-- **Where a handing back's accounts are in its input**: the creator is entry 0, the drop 1, the
authority 2, the collection 3, the System program 4 and Metaplex Core 5. -/
theorem HandBackChecked.entries {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {b : HandBackAccounts} (hb : HandBackChecked s a0 progId b) :
    EntryAt s a0 0 b.creator ∧ EntryAt s a0 1 b.drop ∧ EntryAt s a0 2 b.auth ∧
    EntryAt s a0 3 b.collection ∧ EntryAt s a0 4 b.sysProg ∧ EntryAt s a0 5 b.coreProg := by
  have e0 : EntryAt s a0 0 b.creator := by rw [hb.creator.1]; exact .first
  have e1 := e0.next hb.drop.1
  have e2 := e1.next hb.auth.1
  have e3 := e2.next hb.collection.1
  have e4 := e3.next hb.sysProg.1
  exact ⟨e0, e1, e2, e3, e4, e4.next hb.coreProg.1⟩

/-- **No two of a handing back's six accounts hold the same address**, if no two full entries of its
input do. -/
theorem HandBackChecked.distinct {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {b : HandBackAccounts} (hb : HandBackChecked s a0 progId b) (hd : DistinctAccounts s a0 6) :
    [b.creator, b.drop, b.auth, b.collection, b.sysProg, b.coreProg].Pairwise
      fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hb.entries
  refine hd.pairwise (l := [(0, b.creator), (1, b.drop), (2, b.auth), (3, b.collection),
    (4, b.sysProg), (5, b.coreProg)]) (fun x hx => ?_) (by simp [List.pairwise_cons])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, e0, hb.creator.2⟩
  · exact ⟨by omega, e1, hb.drop.2⟩
  · exact ⟨by omega, e2, hb.auth.2⟩
  · exact ⟨by omega, e3, hb.collection.2⟩
  · exact ⟨by omega, e4, hb.sysProg.2⟩
  · exact ⟨by omega, e5, hb.coreProg.2⟩

/-- **The authority account's address is not Metaplex Core's.** Core's own entry is another full
entry of the input, the sixth, and its address is Core's (`HandBackChecked.core`); so no other full
entry holds that address, the authority's among them. This is what leaves the model of Core one way
through a handing back and not two (`LeanDrop.VerifyCore.handBack_changes_only_the_authority`). -/
theorem HandBackChecked.authority_is_not_core {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {b : HandBackAccounts} (hb : HandBackChecked s a0 progId b) (hd : DistinctAccounts s a0 6) :
    ¬ IsCore s (AccountView.keyPtr b.auth) := by
  obtain ⟨-, -, e2, -, -, e5⟩ := hb.entries
  exact fun hk => hd.apart e2 e5 (by omega) (by omega) (by omega) hb.auth.2 hb.coreProg.2
    (hk.sameKey hb.core)

/-- **Nor is it the creator's.** The creator's entry is the first, and the authority's the third. -/
theorem HandBackChecked.authority_is_not_the_creator {s : SvmState} {a0 : AccountView}
    {progId : Ptr} {b : HandBackAccounts} (hb : HandBackChecked s a0 progId b)
    (hd : DistinctAccounts s a0 6) :
    ¬ SameKey s (AccountView.keyPtr b.auth) (AccountView.keyPtr b.creator) := by
  obtain ⟨e0, -, e2, -⟩ := hb.entries
  exact hd.apart e2 e0 (by omega) (by omega) (by omega) hb.auth.2 hb.creator.2

/-- **And the creator's address is not the System program's**, which is all zeros: the System
program's own entry is the fifth. So the creator a handing back was given is not "no one". -/
theorem HandBackChecked.creator_is_not_system {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {b : HandBackAccounts} (hb : HandBackChecked s a0 progId b) (hd : DistinctAccounts s a0 6) :
    ¬ IsSystem s (AccountView.keyPtr b.creator) := by
  obtain ⟨e0, -, -, -, e4, -⟩ := hb.entries
  exact fun hk => hd.apart e0 e4 (by omega) (by omega) (by omega) hb.creator.2 hb.sysProg.2
    (hk.sameKey hb.system)

/-! ### That it can be so of a state -/

/-- The entries listed are one after another in the input. -/
def InOrder (s : SvmState) : List AccountView → Prop
  | p :: q :: l => Follows s p q ∧ InOrder s (q :: l)
  | _ => True

theorem InOrder.follows {s : SvmState} : ∀ {l : List AccountView}, InOrder s l →
    ∀ (k : Nat) (hk : k + 1 < l.length), Follows s l[k] l[k + 1]
  | _ :: _ :: _, h, 0, _ => h.1
  | _ :: q :: l, h, k + 1, hk => InOrder.follows (l := q :: l) h.2 k (by simpa using hk)

/-- Entries listed one after another from the first are the input's entries 0, 1, 2, … -/
theorem InOrder.entryAt {s : SvmState} {a0 : AccountView} {l : List AccountView}
    (h : InOrder s (a0 :: l)) :
    ∀ (k : Nat) (hk : k < (a0 :: l).length), EntryAt s a0 k (a0 :: l)[k]
  | 0, _ => .first
  | k + 1, hk => (InOrder.entryAt h k (by omega)).next (h.follows k hk)

/-- **A way to see `DistinctAccounts` of a state**: list the entries from the first, one after
another (`InOrder`), and see that no two of them are both full and hold the same address. It is then
so of as many entries as were listed. -/
theorem distinctAccounts_of_entries {s : SvmState} {a0 : AccountView} {l : List AccountView}
    (h : InOrder s (a0 :: l))
    (hp : (a0 :: l).Pairwise fun p q =>
      Full s p → Full s q → ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) :
    DistinctAccounts s a0 (l.length + 1) := by
  intro i j p q hij hj ei ej fp fq
  have hj' : j < (a0 :: l).length := by simpa using hj
  have hi' : i < (a0 :: l).length := by omega
  obtain rfl := ei.unique (h.entryAt i hi')
  obtain rfl := ej.unique (h.entryAt j hj')
  exact List.pairwise_iff_getElem.mp hp i j hi' hj' hij fp fq

/-- And it is so of any input with no full entry at all, for want of two. -/
theorem distinctAccounts_of_none {s : SvmState} {a0 : AccountView} {n : Nat}
    (h : ∀ p : AccountView, ¬ Full s p) : DistinctAccounts s a0 n :=
  fun _ _ p _ _ _ _ _ fp _ => absurd fp (h p)

end LeanDrop.VerifyChecks
