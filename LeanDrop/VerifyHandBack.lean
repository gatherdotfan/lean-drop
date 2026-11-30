import LeanDrop.VerifyFrame

/-!
# Handing the collection back, verified

Once a drop is over, whoever its opening named as its creator can take its collection: `handBack` in
`LeanDrop.Program` has Metaplex Core make the creator the collection's update authority, and then
looks at the collection to see that it is so. `LeanDrop.Verify` is about `handBackStep`, the check
that a drop is over, on its own; `LeanDrop.VerifyChecks` about `handBackAccounts`, the checks of the
accounts; `LeanDrop.VerifyWindow` about `handBackRule`, which applies `handBackStep` to the drop's
account and Solana's clock. These theorems are about `handBack` itself, as lean-svm runs it over its
machine state `SvmState`.

* `handBack_ok`: a handing back that goes through at a state `s` passed its checks
  (`HandBackChecked`: the creator signed and is the one the drop recorded, the collection is the one
  the drop recorded, the drop is an open drop of this program); the drop was over at the time of `s`,
  for the count, the cap and the stop in its account in `s` (`LeanDrop.Math.Over`); and in the state
  it ends in, the 32 bytes of the collection's data after the first, which is where Core keeps a
  collection's update authority, are the creator account's address.
* `coreUpdateCollectionSigned_keeps`: the call to Metaplex Core changes no byte that is outside its
  own 496 bytes of stack and clear of the five accounts it passes. Nothing is assumed of what Core
  does: the theorem is about every `cpiHandler`.
* `handBack_keeps_the_drop`: a handing back that goes through changes no byte of the drop's 352 bytes
  of data. The program itself writes nothing there, and the drop's account is not given to Core.
* `handBack_keeps_lengths`: so it keeps the lengths the drop records for its two prefixes within what
  a drop opens with (`LeanDrop.VerifyNames.Lengths`), as a claim does
  (`LeanDrop.VerifyFrame.claim_keeps_lengths`).
* `handBack_gives_the_collection_to_the_recorded_creator`: and what the collection has as its update
  authority after is the 32 bytes the drop recorded as its creator before, which are the creator
  account's address before.

`LeanDrop.Verify.over_mints_no_more` is what makes this harmless to the drop: on a drop that is over,
no claim goes through, then or later.

## What is assumed

For `handBack_ok`, that there are 40 bytes of stack for the clock. For the last two, `HandBackSetting`:
no account's data is longer than Solana's 10 MiB; the input is below `2^48` and the stack below the
input, with 576 bytes to take (40 for the clock, 40 for the five accounts and 496 for the call).
Nothing is assumed of Metaplex Core, nor of any other program.

## What these do not say

What Metaplex Core does. lean-svm models a call to another program as any change at all to what the
call may write, so that the collection is the creator's after a handing back is known only because
the program looks, after the call, and refuses otherwise. Nothing here says what else Core did to the
collection, nor that a hand-back that Core would accept goes through.

That the time lean-svm's machine gives is the time, as in `LeanDrop.VerifyWindow`.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyHandBack

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyWrites LeanDrop.VerifyFrame
open LeanDrop.VerifyNames (readBytes_eq_of_mem_eq Lengths)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## The call to Metaplex Core -/

/-- A byte that none of five accounts makes writable is not writable. -/
theorem five_not_writable (pm mem : UInt64 → UInt8) (q x : UInt64)
    (h0 : cpiAccountWritable pm (infoOf mem q) x = false)
    (h1 : cpiAccountWritable pm (infoOf mem (q + 56)) x = false)
    (h2 : cpiAccountWritable pm (infoOf mem (q + 56 + 56)) x = false)
    (h3 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56)) x = false)
    (h4 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56 + 56)) x = false) :
    cpiAddrWritable pm (decodeCpiInfos mem q 5) x = false := by
  show cpiAddrWritable pm (infoOf mem q :: infoOf mem (q + 56) :: infoOf mem (q + 56 + 56) ::
    infoOf mem (q + 56 + 56 + 56) :: infoOf mem (q + 56 + 56 + 56 + 56) :: []) x = false
  simp only [cpiAddrWritable_cons, h0, h1, h2, h3, h4, Bool.false_or]
  rfl

/-- The `SolAccountInfo` written in the buffer `[b, e)` for an account clear of `x` does not make `x`
writable. (`LeanDrop.VerifyFrame.info_clear` is this for a buffer of 576 bytes.) -/
theorem info_clear_in {s s1 t t' : SvmState} {q A x : UInt64} {n b e : Nat}
    (hI : InfoAt t' q n A (t.readU64 (A + ABI.accDataLenOffset)))
    (hmem : s1.mem = s.mem) (R : Touch s1 t b e)
    (hc : Clear s b e A x) (hn : b ≤ n ∧ n + 56 ≤ e ∧ e ≤ 2 ^ 64)
    (hx : x.toNat < b ∨ e ≤ x.toNat) (pm : UInt64 → UInt8) :
    cpiAccountWritable pm (infoOf t'.mem q) x = false := by
  have hnw := hc.nowrap
  have hen := hc.entry
  have hout := hc.out
  have hlen : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    (R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _)
  rw [hlen] at hI
  exact hI.not_writable pm x (by omega) (by omega) hnw hout

/-- **The call to Metaplex Core changes no byte that is outside its own 496 bytes of stack and clear
of the five accounts it passes**, whatever Core does: this is for any model of the programs called.
The five accounts are the ones whose addresses are at `accs`. -/
theorem coreUpdateCollectionSigned_keeps {accs dropKey : UInt64} {bump : UInt8} {s s' : SvmState}
    (h : coreUpdateCollectionSigned accs dropKey bump s = .ok () s')
    (hsp : 496 ≤ s.stackSp.toNat) (x : UInt64)
    (hx : x.toNat < s.stackSp.toNat - 496 ∨ s.stackSp.toNat ≤ x.toNat)
    (hclear : ∀ k ∈ [0, 8, 16, 24, 32],
      Clear s (s.stackSp.toNat - 496) s.stackSp.toNat (s.readU64 (accs + k)) x) :
    s'.mem x = s.mem x := by
  have c0 := hclear 0 (by simp)
  have c8 := hclear 8 (by simp)
  have c16 := hclear 16 (by simp)
  have c24 := hclear 24 (by simp)
  have c32 := hclear 32 (by simp)
  clear hclear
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
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, -, hmem, -⟩ := stackAlloc_ok (k := 496) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : s.stackSp.toNat - 496 = buf.toNat ∧ s.stackSp.toNat = buf.toNat + 496 ∧
      buf.toNat + 496 ≤ 2 ^ 64 := by omega
  obtain ⟨hB1, hB2, hB3⟩ := hB
  rw [hB1, hB2] at c0 c8 c16 c24 c32 hx
  clear hB1 hB2 hb hlt hsp
  -- the three bytes of the instruction's data
  obtain ⟨_, d1, x1, h⟩ := bind_ok h
  obtain ⟨_, d2, x2, h⟩ := bind_ok h
  obtain ⟨_, d3, x3, h⟩ := bind_ok h
  have D : Touch s1 d3 buf.toNat (buf.toNat + 496) :=
    ((storeU8_touch x1 (by aw) (by aw)).trans (storeU8_touch x2 (by aw) (by aw))).trans
      (storeU8_touch x3 (by aw) (by aw))
  clear x1 x2 x3
  -- the six account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  have M : Touch s1 t6 buf.toNat (buf.toNat + 496) :=
    (((((D.trans
      (writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m3 (n := buf.toNat + 72) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m5 (n := buf.toNat + 104) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m6 (n := buf.toNat + 120) (by aw) (by omega) (by omega) hB3)
  clear m1 m2 m3 m4 m5 m6 D
  -- the five account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_run i0 (n := buf.toNat + 136) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, I1⟩ := writeAccountInfo_run i1 (n := buf.toNat + 192) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, I2⟩ := writeAccountInfo_run i2 (n := buf.toNat + 248) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, I3⟩ := writeAccountInfo_run i3 (n := buf.toNat + 304) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, I4⟩ := writeAccountInfo_run i4 (n := buf.toNat + 360) (by aw) (by omega)
  clear i0 i1 i2 i3 i4
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, -, -⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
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
  -- every byte outside the buffer is as it was, up to the call
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 496) := M.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 496) := R1.trans (X1.mono (by omega) (by omega))
  have R3 : Touch s1 u3 buf.toNat (buf.toNat + 496) := R2.trans (X2.mono (by omega) (by omega))
  have R4 : Touch s1 u4 buf.toNat (buf.toNat + 496) := R3.trans (X3.mono (by omega) (by omega))
  have R5 : Touch s1 u5 buf.toNat (buf.toNat + 496) := R4.trans (X4.mono (by omega) (by omega))
  have R : Touch s1 v11 buf.toNat (buf.toNat + 496) :=
    (R5.trans (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  -- each info is still there at the call
  replace I0 := (((((I0.push X1 (by omega) (by omega)).push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I1 := ((((I1.push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I2 := (((I2.push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I3 := ((I3.push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I4 := (I4.push XI (by omega) (by omega)).push XS (by omega) (by omega)
  clear X0 X1 X2 X3 X4 XI XS
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h
  have hpre : v11.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  refine Eq.trans ?_ hpre
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hinv).2 x ?_
  have e2 : buf + 136 + 56 + 56 = buf + 136 + 112 := by rw [UInt64.add_assoc (buf + 136)]; rfl
  have e3 : buf + 136 + 56 + 56 + 56 = buf + 136 + 168 := by
    rw [e2, UInt64.add_assoc (buf + 136)]; rfl
  have e4 : buf + 136 + 56 + 56 + 56 + 56 = buf + 136 + 224 := by
    rw [e3, UInt64.add_assoc (buf + 136)]; rfl
  apply five_not_writable
  · exact info_clear_in I0 hmem M c8 (by omega) hx _
  · exact info_clear_in I1 hmem R1 c16 (by omega) hx _
  · rw [e2]; exact info_clear_in I2 hmem R2 c24 (by omega) hx _
  · rw [e3]; exact info_clear_in I3 hmem R3 c32 (by omega) hx _
  · rw [e4]; exact info_clear_in I4 hmem R4 c0 (by omega) hx _

/-! ## A handing back -/

/-- A handing back, step by step. It passed its checks (`HandBackChecked`); `handBackRule` passed on
the drop's account, from the state it began in to some state `s1`; it had Metaplex Core update the
collection (`coreUpdateCollectionSigned`, signed for the seeds "auth", the drop's address and the bump
in the drop's account, from some state `t0` to the state it ends in); and in that state it found the
32 bytes of the collection's data after the first to be the creator account's address.

The part before the last is what it leaves alone: given 576 bytes of stack to take, every byte above
the stack that is clear of the five accounts Core is given (`LeanDrop.VerifyFrame.Clear`) is after it
as it was before, whatever Core does. The last is the state `t0` the call to Core begins in: the
model of the other programs is as it was, 80 bytes of stack are taken, everything above the stack is
as it was, and the five accounts' addresses are at `accs`, which is where the stack pointer is. -/
theorem handBack_run (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ (b : HandBackAccounts) (s1 t0 : SvmState) (accs : UInt64),
      HandBackChecked s a0 progId b ∧
      handBackRule (AccountView.dataPtr b.drop) s = .ok () s1 ∧
      coreUpdateCollectionSigned accs (AccountView.keyPtr b.drop)
        (s1.readU8 (AccountView.dataPtr b.drop + offBump)) t0 = .ok () s' ∧
      SameKey s' (AccountView.dataPtr b.collection + 1) (AccountView.keyPtr b.creator) ∧
      (576 ≤ s.stackSp.toNat → ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (∀ A ∈ [b.coreProg, b.collection, b.creator, b.auth, b.sysProg],
          Clear s 0 s.stackSp.toNat A x) → s'.mem x = s.mem x) ∧
      (576 ≤ s.stackSp.toNat →
        t0.cpiHandler = s.cpiHandler ∧ t0.stackSp.toNat + 80 = s.stackSp.toNat ∧
        accs.toNat = t0.stackSp.toNat ∧
        (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t0.mem y = s.mem y) ∧
        t0.readU64 (accs + 0) = b.coreProg ∧ t0.readU64 (accs + 8) = b.collection ∧
        t0.readU64 (accs + 16) = b.creator ∧ t0.readU64 (accs + 24) = b.auth ∧
        t0.readU64 (accs + 32) = b.sysProg) := by
  unfold handBack at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := handBackAccounts_ok _ _ _ _ _ h1
  clear h1
  -- the drop is over
  obtain ⟨_, s1, hrule, h⟩ := bind_ok h
  obtain ⟨bump, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h2
  clear h2
  -- the five accounts
  obtain ⟨accs, s2, ha, h⟩ := bind_ok h
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, u5, w4, h⟩ := bind_ok h
  -- the call, and what it left
  obtain ⟨_, t, hcall, h⟩ := bind_ok h
  obtain ⟨yes, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsame⟩ := pubkeyEq_ok h1
  obtain ⟨hyes, rfl⟩ := require_ok' h
  clear h1 h
  refine ⟨b, s1, u5, accs, hc, hrule, hcall, hsame hyes, ?_⟩
  -- up to the call: the check that the drop is over writes only the clock, to the stack, and the
  -- five accounts' addresses are written below it
  have key : 576 ≤ s.stackSp.toNat →
      u5.cpiHandler = s.cpiHandler ∧ u5.stackSp.toNat + 80 = s.stackSp.toNat ∧
      accs.toNat = u5.stackSp.toNat ∧
      (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → u5.mem y = s.mem y) ∧
      u5.readU64 (accs + 0) = b.coreProg ∧ u5.readU64 (accs + 8) = b.collection ∧
      u5.readU64 (accs + 16) = b.creator ∧ u5.readU64 (accs + 24) = b.auth ∧
      u5.readU64 (accs + 32) = b.sysProg := by
    intro hroom
    have hlt := s.stackSp.toNat_lt
    obtain ⟨-, -, hsp1, W⟩ := handBackRule_ok hrule (by omega)
    obtain ⟨haccs, hsp2, hmem2, hh2⟩ := stackAlloc_ok (k := 40) ha (by decide) rfl (by omega)
    have hA2 : accs.toNat + 40 ≤ 2 ^ 64 := by omega
    have T4 : Touch u4 u5 (accs.toNat + 32) (accs.toNat + 40) := storeU64_touch w4 (by aw) (by aw) hA2
    have T3 : Touch u3 u5 (accs.toNat + 24) (accs.toNat + 40) :=
      (storeU64_touch w3 (by aw) (by aw) hA2).trans (T4.mono (by omega) (by omega))
    have T2 : Touch u2 u5 (accs.toNat + 16) (accs.toNat + 40) :=
      (storeU64_touch w2 (by aw) (by aw) hA2).trans (T3.mono (by omega) (by omega))
    have T1 : Touch u1 u5 (accs.toNat + 8) (accs.toNat + 40) :=
      (storeU64_touch w1 (by aw) (by aw) hA2).trans (T2.mono (by omega) (by omega))
    have T0 : Touch s2 u5 accs.toNat (accs.toNat + 40) :=
      (storeU64_touch w0 (by aw) (by aw) hA2).trans (T1.mono (by omega) (by omega))
    have r0 : u5.readU64 (accs + 0) = b.coreProg :=
      (T1.readU64 (a := accs + 0) (by aw) (by aw)).trans (storeU64_read w0 (by aw))
    have r1 : u5.readU64 (accs + 8) = b.collection :=
      (T2.readU64 (a := accs + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
    have r2 : u5.readU64 (accs + 16) = b.creator :=
      (T3.readU64 (a := accs + 16) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
    have r3 : u5.readU64 (accs + 24) = b.auth :=
      (T4.readU64 (a := accs + 24) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
    have r4 : u5.readU64 (accs + 32) = b.sysProg := storeU64_read w4 (by aw)
    have hup : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → u5.mem y = s.mem y := by
      intro y hy
      rw [T0.frame y (by omega), hmem2]
      exact W.frame y (Or.inr hy)
    have hsp5 : u5.stackSp.toNat = accs.toNat := by rw [T0.sp, hsp2]
    exact ⟨T0.handler.trans (hh2.trans W.handler), by omega, hsp5.symm, hup, r0, r1, r2, r3, r4⟩
  refine ⟨fun hroom x hx hclear => ?_, key⟩
  obtain ⟨-, hsp80, hsp5, hup, r0, r1, r2, r3, r4⟩ := key hroom
  replace hsp5 := hsp5.symm
  have k0 := hclear b.coreProg (by simp)
  have k1 := hclear b.collection (by simp)
  have k2 := hclear b.creator (by simp)
  have k3 := hclear b.auth (by simp)
  have k4 := hclear b.sysProg (by simp)
  clear hclear
  have hlt := s.stackSp.toNat_lt
  have hlen : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat + 80 → A.toNat + 88 ≤ 2 ^ 64 →
      u5.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A g1 g2
    exact readU64_congr (by aw) fun y hy1 _ => hup y (by revert hy1; aw)
  -- the call
  refine (coreUpdateCollectionSigned_keeps hcall (by rw [hsp5]; omega) x (by rw [hsp5]; omega)
    ?_).trans (hup x hx)
  intro k hk
  rw [hsp5]
  have key : ∀ A : UInt64, Clear s 0 s.stackSp.toNat A x →
      Clear u5 (accs.toNat - 496) accs.toNat A x := by
    intro A hA'
    have g1 := hA'.entry
    have g2 := hA'.nowrap
    exact hA'.of_len (hlen A (by omega) (by omega)) (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [r0]; exact key _ k0
  · rw [r1]; exact key _ k1
  · rw [r2]; exact key _ k2
  · rw [r3]; exact key _ k3
  · rw [r4]; exact key _ k4

/-- **A handing back.** A handing back that goes through at a state `s`:

* passed every check (`HandBackChecked`): its six accounts are the instruction's first six, none named
  twice; the creator signed; the drop is an open drop of this program; the creator account's address
  is the one the drop recorded as its creator, and the collection's the one it recorded as its
  collection; and the two programs are the system program and Metaplex Core;
* found the drop over at the time of `s`: with `minted`, `cap` and `stop` the count, the cap and the
  stop in the drop's account in `s`, and the time `s.unixTimestamp`, which is what lean-svm's clock
  says in `s`, the drop is sold out, or it has a stop and the time is at or past it
  (`LeanDrop.Math.Over`);
* and left the collection the creator's: in the state it ends in, the 32 bytes of the collection's
  data after the first, where Metaplex Core keeps a collection's update authority, are the creator
  account's address. This is the program's own look at the collection after its call to Core, so it
  assumes nothing of what Core does.

The one assumption, for the second part, is that there are 40 bytes of stack for the clock to be
written to. -/
theorem handBack_ok (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (40 ≤ s.stackSp.toNat →
        let minted := s.readU64 (AccountView.dataPtr b.drop + offMinted)
        let cap := s.readU64 (AccountView.dataPtr b.drop + offCap)
        let stop := s.readU64 (AccountView.dataPtr b.drop + offStop)
        Math.Over minted.toNat cap.toNat stop.toNat s.unixTimestamp.toNat ∧
        (minted = cap ∨ (stop ≠ 0 ∧ stop.toNat ≤ s.unixTimestamp.toNat))) ∧
      SameKey s' (AccountView.dataPtr b.collection + 1) (AccountView.keyPtr b.creator) ∧
      s'.readBytes (AccountView.dataPtr b.collection + 1) 32
        = s'.readBytes (AccountView.keyPtr b.creator) 32 := by
  obtain ⟨b, s1, t0, accs, hc, hrule, -, hsame, -⟩ := handBack_run a0 progId s s' h
  refine ⟨b, hc, fun hsp => ?_, hsame, sameKey_bytes hsame⟩
  obtain ⟨hover, hcond, -, -⟩ := handBackRule_ok hrule hsp
  exact ⟨hover, hcond⟩

/-! ## Where the accounts are -/

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- What is assumed of the machine a handing back runs on, beyond what its checks establish. -/
structure HandBackSetting (s : SvmState) (b : HandBackAccounts) : Prop where
  /-- no account's data is longer than 10 MiB, which is Solana's limit (the drop's own is 352
  bytes, which a handing back checks) -/
  sizes : ∀ A ∈ [b.creator, b.auth, b.collection, b.sysProg, b.coreProg],
    (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760
  /-- the instruction's input is low in the address space (Solana puts it at `0x400000000`) -/
  low : b.creator.toNat ≤ 2 ^ 48
  /-- the stack is below the input (Solana puts it at `0x200000000`), with room for the 576 bytes a
  handing back takes of it: 40 for the clock, 40 for the five accounts and 496 for the call to
  Metaplex Core -/
  room : 576 ≤ s.stackSp.toNat
  stack : s.stackSp.toNat ≤ b.creator.toNat

/-- The six accounts of a handing back one after another, each entry (its 88 bytes of header, its
data and the 10240 bytes the data may grow by) ending before the next begins, and none wrapping
around `2^64`. -/
structure HandBackLayout (s : SvmState) (b : HandBackAccounts) : Prop where
  drop : b.creator.toNat + lenOf s b.creator + 10336 ≤ b.drop.toNat
  auth : b.drop.toNat + 352 + 10336 ≤ b.auth.toNat
  collection : b.auth.toNat + lenOf s b.auth + 10336 ≤ b.collection.toNat
  sysProg : b.collection.toNat + lenOf s b.collection + 10336 ≤ b.sysProg.toNat
  coreProg : b.sysProg.toNat + lenOf s b.sysProg + 10336 ≤ b.coreProg.toNat
  top : b.coreProg.toNat + lenOf s b.coreProg + 10336 ≤ 2 ^ 64

/-- A handing back's checks walk the six accounts in order, so they are laid out so. -/
theorem handBack_layout {s : SvmState} {a0 : AccountView} {progId : Ptr} {b : HandBackAccounts}
    (hc : HandBackChecked s a0 progId b) (hs : HandBackSetting s b) : HandBackLayout s b := by
  have z1 := hs.sizes b.creator (by simp)
  have z3 := hs.sizes b.auth (by simp)
  have z4 := hs.sizes b.collection (by simp)
  have z5 := hs.sizes b.sysProg (by simp)
  have z6 := hs.sizes b.coreProg (by simp)
  have z2 : lenOf s b.drop = 352 := by rw [hc.open_drop.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds hc.drop.1 hc.creator.2 (by omega)
  have b2 := follows_bounds hc.auth.1 hc.drop.2 (by omega)
  have b3 := follows_bounds hc.collection.1 hc.auth.2 (by omega)
  have b4 := follows_bounds hc.sysProg.1 hc.collection.2 (by omega)
  have b5 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- So a byte of the creator's address, or of the drop's data, is clear of each of the five accounts
Core is given: the drop's is not one of them, and an account's address is not among what a callee may
write of it. -/
theorem HandBackLayout.clear {s : SvmState} {b : HandBackAccounts} (L : HandBackLayout s b) {sp : Nat}
    (hstack : sp ≤ b.creator.toNat) {x : UInt64}
    (hx : (b.creator.toNat + 8 ≤ x.toNat ∧ x.toNat < b.creator.toNat + 40) ∨
      (b.drop.toNat + 88 ≤ x.toNat ∧ x.toNat < b.drop.toNat + 440)) :
    ∀ A ∈ [b.coreProg, b.collection, b.creator, b.auth, b.sysProg], Clear s 0 sp A x := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := L
  intro A hA
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩

/-! ## What a handing back leaves alone, and whose the collection is after -/

/-- **A handing back changes nothing of the drop.** A handing back that goes through passed its
checks, and every byte of the drop's 352 bytes of data is after it as it was before: the program
itself writes nothing there, the check that the drop is over writes only the clock to the stack, and
the drop's account is not among the five given to Metaplex Core, which the runtime keeps inside the
accounts it was given. This is for any model of Core. -/
theorem handBack_keeps_the_drop (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b →
        ∀ x : UInt64, (AccountView.dataPtr b.drop).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr b.drop).toNat + 352 → s'.mem x = s.mem x) := by
  obtain ⟨b, s1, t0, accs, hc, -, -, -, hkeep, -⟩ := handBack_run a0 progId s s' h
  refine ⟨b, hc, fun hs x hx1 hx2 => ?_⟩
  have L := handBack_layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have hstack := hs.stack
  have hlt := b.auth.toNat_lt
  have hd := dataPtr_toNat (A := b.drop) (by omega)
  rw [hd] at hx1 hx2
  exact hkeep hs.room x (by omega) (L.clear hstack (Or.inr ⟨hx1, hx2⟩))

/-- **A handing back keeps the drop's lengths.** If the lengths the drop records are no more than a
drop opens with (`Lengths`) when a handing back begins, they are no more when it has gone through: it
changes no byte of the drop's data (`handBack_keeps_the_drop`). This is for any model of Metaplex Core,
on the machine a handing back runs on (`HandBackSetting`).

With `LeanDrop.VerifyWrites.openDrop_lengths` and `LeanDrop.VerifyFrame.claim_keeps_lengths` it covers
every instruction the program has. Like them it is about an instruction that goes through: one that
fails changes nothing on Solana, which discards what it wrote, and is not covered here. -/
theorem handBack_keeps_lengths (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b → Lengths s (AccountView.dataPtr b.drop) →
        Lengths s' (AccountView.dataPtr b.drop)) := by
  obtain ⟨b, hc, hkeep⟩ := handBack_keeps_the_drop a0 progId s s' h
  refine ⟨b, hc, fun hs hl => ?_⟩
  have L := handBack_layout hc hs
  have l2 := L.auth
  have hlt := b.auth.toNat_lt
  have hd := dataPtr_toNat (A := b.drop) (by omega)
  have e9 : (AccountView.dataPtr b.drop + offNameLen).toNat
      = (AccountView.dataPtr b.drop).toNat + 9 := by
    show (AccountView.dataPtr b.drop + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr b.drop + offUriLen).toNat
      = (AccountView.dataPtr b.drop).toNat + 10 := by
    show (AccountView.dataPtr b.drop + 10).toNat = _; aw
  exact hl.of_frame (hkeep hs _ (by omega) (by omega)) (hkeep hs _ (by omega) (by omega))

/-- **A handing back gives the collection to the creator the drop recorded.** A handing back that goes
through at a state `s` passed its checks, and in the state it ends in the 32 bytes of the collection's
data after the first, where Metaplex Core keeps a collection's update authority, are the 32 bytes the
drop's account held at `offCreator` in `s`, which are the creator account's address in `s`. So after a
handing back the collection's update authority is whoever the drop's opening named as its creator, and
they signed for it.

The program compares the collection with the creator account's address as it is after the call to
Core; that the address is then what it was before is because an account's address is not among what
the runtime lets a callee write. This is for any model of Core, on the machine a handing back runs on
(`HandBackSetting`). -/
theorem handBack_gives_the_collection_to_the_recorded_creator (a0 : AccountView) (progId : Ptr)
    (s s' : SvmState) (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b →
        s'.readBytes (AccountView.dataPtr b.collection + 1) 32
          = s.readBytes (AccountView.dataPtr b.drop + offCreator) 32 ∧
        s'.readBytes (AccountView.dataPtr b.collection + 1) 32
          = s.readBytes (AccountView.keyPtr b.creator) 32) := by
  obtain ⟨b, s1, t0, accs, hc, -, -, hsame, hkeep, -⟩ := handBack_run a0 progId s s' h
  refine ⟨b, hc, fun hs => ?_⟩
  have L := handBack_layout hc hs
  have l1 := L.drop
  have hstack := hs.stack
  have hlt := b.drop.toNat_lt
  have hk : (AccountView.keyPtr b.creator).toNat = b.creator.toNat + 8 := by
    show (b.creator + 8).toNat = _
    aw
  have hkey : s'.readBytes (AccountView.keyPtr b.creator) 32
      = s.readBytes (AccountView.keyPtr b.creator) 32 :=
    readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
      hkeep hs.room x (by omega) (L.clear hstack (Or.inl ⟨by omega, by omega⟩))
  have hnow := (sameKey_bytes hsame).trans hkey
  exact ⟨hnow.trans (sameKey_bytes hc.creator_recorded).symm, hnow⟩

end LeanDrop.VerifyHandBack
