import LeanDrop.VerifyWrites

/-!
# The collection an opening makes, verified

An opening has Metaplex Core create the drop's collection, with the drop's authority as its update
authority, and then looks at what Core made. `LeanDrop.Program` checks that the authority account an
opening is given is the drop's own, and that the collection account is, with `isDropAddress` (for
the authority, as `isDropAuthority`), and writes what it asks Core for with `collectionData`. These
theorems are about those functions and about `openDrop` themselves, as lean-svm runs them over its
machine state `SvmState`.

* `isDropAddress_ok`: if `isDropAddress tag key dropKey progId bump` says yes, the 32 bytes at `key`
  are the SHA-256 of the four bytes of `tag`, the 32 bytes at `dropKey`, `bump`, the 32 bytes at
  `progId` and "ProgramDerivedAddress", one after the other (`pdaMarker`). That is the address Solana
  derives for the program at `progId` from the seeds `tag`, the drop's address and the bump. The
  SHA-256 is lean-svm's `LeanSVM.Sha256.hash`, which its `sol_sha256` is defined by.
  `isDropAddress_frame`: whatever it says, it changes only the 144 bytes of stack it takes.
* `isDropAuthority_ok`, `isDropAuthority_frame`: that, of `isDropAuthority`, whose tag is "auth"
  (`authTag`).
* `openDrop_checks_what_it_made`: an opening that goes through passed its checks; the authority
  account it was given is at that address, for the drop it opens and the bump in its data; and in the
  state its call to Core left, the collection is an account of Core's, a collection, with that
  account's address where Core keeps a collection's update authority, and, if no royalty creators
  were asked for, with no plugins (`LeanDrop.VerifyChecks.Plain`).
* `openDrop_checks_its_collection`: and the collection account it was given is at the program's
  address for the seeds "coll" (`collTag`), the address of the drop it opens, and the collection's
  bump in its data. Those are the seeds the opening then signs its call to Core with. Signing with
  them does not by itself show the account to be at that address: Solana lets a program pass on a
  signature the transaction already has, so an opening that did not make this check would also go
  through for a collection at a keypair's address, the keypair signing.
* `createCollectionV1` is the specification of what Core is asked for. `collectionData_spec`: the
  bytes `collectionData` leaves at `data`, and the length it returns, are exactly
  `createCollectionV1` of the name, the URI and the creators it is given and of the royalty; nothing
  outside the 352 bytes at `data` changes. `collectionData_ok`: it always runs.

An address is checked by hashing, in a buffer on the stack. So the theorems about it assume that what
is hashed (the drop's address, the program's) and what it is compared with (the authority account's,
the collection account's) are not in the 144 bytes of stack the check takes, and that none of them
wraps around `2^64`: `OffStackOf s 144`, gathered in `AuthoritySetting`. The collection's address is
checked second, in the 144 bytes below those; so of the state an opening begins in, what that check
assumes is `OffStackOf s 288`, gathered in `CollectionSetting`. Solana puts the stack at `0x200000000`
and everything an instruction is given at `0x400000000`.

## What these do not say

That Solana requires a program's address not to be a point of its curve, which `isDropAddress` does
not check and nothing here needs: for one that is, the runtime lets no program sign. (An opening
whose collection's address, derived from the seeds, is such a point would then go through only with
a signature for that address in the transaction: with the private key of a point that is an output
of SHA-256.)

What Metaplex Core does. lean-svm models a call to another program as any change at all to what the
call may write, so of the state after the call these theorems say what the opening then read in it and
nothing more. In particular, what `openDrop_checks_what_it_made` finds equal to the collection's
update authority is the authority account's address as it is after the call, and what it proves to be
the drop's authority is that account's address as it was before the call. That a call leaves an
account's address alone is true of Solana, and is not proven here.

That the bytes `collectionData` writes are the ones the call to Core is made with:
`collectionData_spec` is about that function alone, as `LeanDrop.VerifyNames.createData_spec` is for a
claim.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyCollection

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyWrites
open LeanDrop.VerifyNames (readBytes_length readBytes_congr readBytes_append readBytes_eq_of_mem_eq
  mem_writeU8 toNat_add_ofNat add_ofNat_zero Wrote Built u32Bytes le32 wrote_writeU32 wrote_writeU8
  storeU8_wrote storeU32_wrote memcpy_ok Hide)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## The seeds of a program's address -/

/-- "auth", the first seed of a drop's authority. -/
def authTag : List UInt8 := [0x61, 0x75, 0x74, 0x68]

/-- "coll", the first seed of a drop's collection. -/
def collTag : List UInt8 := [0x63, 0x6f, 0x6c, 0x6c]

/-- "ProgramDerivedAddress", which Solana hashes last into a program's address. -/
def pdaMarker : List UInt8 :=
  [0x50, 0x72, 0x6f, 0x67, 0x72, 0x61, 0x6d, 0x44, 0x65, 0x72, 0x69, 0x76, 0x65, 0x64, 0x41, 0x64,
   0x64, 0x72, 0x65, 0x73, 0x73]

/-- They are those strings, as Lean itself encodes them. -/
theorem authTag_eq : authTag = "auth".toUTF8.data.toList := by decide

theorem collTag_eq : collTag = "coll".toUTF8.data.toList := by decide

theorem pdaMarker_eq : pdaMarker = "ProgramDerivedAddress".toUTF8.data.toList := by decide

/-! ## Writing a 64-bit word -/

/-- The eight bytes `writeU64` writes, in order. -/
def u64Bytes (v : UInt64) : List UInt8 := u32Bytes v.toUInt32 ++ u32Bytes (v >>> 32).toUInt32

theorem u32Bytes_length (v : UInt32) : (u32Bytes v).length = 4 := rfl

theorem u64Bytes_length (v : UInt64) : (u64Bytes v).length = 8 := rfl

theorem wrote_writeU64 (s : SvmState) (a v : UInt64) (h : a.toNat + 8 ≤ 2 ^ 64) :
    Wrote s (s.writeU64 a v) a (u64Bytes v) := by
  have W1 := wrote_writeU32 s a v.toUInt32 (by omega)
  have W2 := wrote_writeU32 (s.writeU32 a v.toUInt32) (a + 4) (v >>> 32).toUInt32 (by aw)
  have B := ((Built.start s a 8).extend W1 (by simp) (by simp [u32Bytes_length])).extend W2
    (by simp only [List.nil_append, u32Bytes_length]; aw) (by simp [u32Bytes_length])
  rw [List.nil_append] at B
  exact ⟨B.sp, B.bytes, fun x hx => B.frame x (by rw [u64Bytes_length] at hx; exact hx)⟩

theorem storeU64_wrote {p off v : UInt64} {u : Unit} {s s' : SvmState}
    (h : storeU64 p off v s = .ok u s') (hnw : (p + off).toNat + 8 ≤ 2 ^ 64) :
    Wrote s s' (p + off) (u64Bytes v) := by
  rw [storeU64_ok h]; exact wrote_writeU64 _ _ _ hnw

/-- What `isDropAuthority` writes for its first seed is "auth". -/
theorem u32Bytes_auth : u32Bytes tagAuth = authTag := by decide

/-- What the program writes for the first seed of a collection is "coll". -/
theorem u32Bytes_coll : u32Bytes tagColl = collTag := by decide

/-- And its four writes of the marker are "ProgramDerivedAddress". -/
theorem marker_bytes :
    [] ++ u64Bytes pdaMarker0 ++ u64Bytes pdaMarker1 ++ u32Bytes pdaMarker2 ++ [pdaMarker3]
      = pdaMarker := by decide

/-! ## `isDropAddress` -/

/-- Everything `isDropAddress` does, whatever the tag: it takes 144 bytes of stack and changes nothing
else; and if it says yes, the address at `key` is the hash. -/
theorem isDropAddress_run {tag : UInt32} {key dropKey progId : Ptr} {bump : UInt8} {b : Bool}
    {s s' : SvmState}
    (h : isDropAddress tag key dropKey progId bump s = .ok b s') (hsp : 144 ≤ s.stackSp.toNat) :
    (s'.stackSp.toNat + 144 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
      ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
        s'.mem x = s.mem x) ∧
    (OffStackOf s 144 key 32 → OffStackOf s 144 dropKey 32 → OffStackOf s 144 progId 32 → b = true →
      s.readBytes key 32 =
        Sha256.hash (u32Bytes tag ++ s.readBytes dropKey 32 ++ [bump] ++ s.readBytes progId 32
          ++ pdaMarker)) := by
  unfold isDropAddress at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 144) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : buf.toNat + 144 ≤ 2 ^ 64 := by omega
  -- the tag and the bump
  obtain ⟨_, a1, w0, h⟩ := bind_ok h
  obtain ⟨_, a2, w1, h⟩ := bind_ok h
  -- the marker
  obtain ⟨_, a3, w2, h⟩ := bind_ok h
  obtain ⟨_, a4, w3, h⟩ := bind_ok h
  obtain ⟨_, a5, w4, h⟩ := bind_ok h
  obtain ⟨_, a6, w5, h⟩ := bind_ok h
  -- the five slices
  obtain ⟨_, t1, v0, h⟩ := bind_ok h
  obtain ⟨_, t2, v1, h⟩ := bind_ok h
  obtain ⟨_, t3, v2, h⟩ := bind_ok h
  obtain ⟨_, t4, v3, h⟩ := bind_ok h
  obtain ⟨_, t5, v4, h⟩ := bind_ok h
  obtain ⟨_, t6, v5, h⟩ := bind_ok h
  obtain ⟨_, t7, v6, h⟩ := bind_ok h
  obtain ⟨_, t8, v7, h⟩ := bind_ok h
  obtain ⟨_, t9, v8, h⟩ := bind_ok h
  obtain ⟨_, t10, v9, h⟩ := bind_ok h
  have T9 : Touch t9 t10 (buf.toNat + 136) (buf.toNat + 144) := storeU64_touch v9 (by aw) (by aw) hB
  have T8 : Touch t8 t10 (buf.toNat + 128) (buf.toNat + 144) :=
    (storeU64_touch v8 (by aw) (by aw) hB).trans (T9.mono (by omega) (by omega))
  have T7 : Touch t7 t10 (buf.toNat + 120) (buf.toNat + 144) :=
    (storeU64_touch v7 (by aw) (by aw) hB).trans (T8.mono (by omega) (by omega))
  have T6 : Touch t6 t10 (buf.toNat + 112) (buf.toNat + 144) :=
    (storeU64_touch v6 (by aw) (by aw) hB).trans (T7.mono (by omega) (by omega))
  have T5 : Touch t5 t10 (buf.toNat + 104) (buf.toNat + 144) :=
    (storeU64_touch v5 (by aw) (by aw) hB).trans (T6.mono (by omega) (by omega))
  have T4 : Touch t4 t10 (buf.toNat + 96) (buf.toNat + 144) :=
    (storeU64_touch v4 (by aw) (by aw) hB).trans (T5.mono (by omega) (by omega))
  have T3 : Touch t3 t10 (buf.toNat + 88) (buf.toNat + 144) :=
    (storeU64_touch v3 (by aw) (by aw) hB).trans (T4.mono (by omega) (by omega))
  have T2 : Touch t2 t10 (buf.toNat + 80) (buf.toNat + 144) :=
    (storeU64_touch v2 (by aw) (by aw) hB).trans (T3.mono (by omega) (by omega))
  have T1 : Touch t1 t10 (buf.toNat + 72) (buf.toNat + 144) :=
    (storeU64_touch v1 (by aw) (by aw) hB).trans (T2.mono (by omega) (by omega))
  have T0 : Touch a6 t10 (buf.toNat + 64) (buf.toNat + 144) :=
    (storeU64_touch v0 (by aw) (by aw) hB).trans (T1.mono (by omega) (by omega))
  have r0 : t10.readU64 (buf + 64 + 0) = buf :=
    (T1.readU64 (a := buf + 64 + 0) (by aw) (by aw)).trans (storeU64_read v0 (by aw))
  have r1 : t10.readU64 (buf + 64 + 8) = 4 :=
    (T2.readU64 (a := buf + 64 + 8) (by aw) (by aw)).trans (storeU64_read v1 (by aw))
  have r2 : t10.readU64 (buf + 64 + 16) = dropKey :=
    (T3.readU64 (a := buf + 64 + 16) (by aw) (by aw)).trans (storeU64_read v2 (by aw))
  have r3 : t10.readU64 (buf + 64 + 24) = 32 :=
    (T4.readU64 (a := buf + 64 + 24) (by aw) (by aw)).trans (storeU64_read v3 (by aw))
  have r4 : t10.readU64 (buf + 64 + 32) = buf + 4 :=
    (T5.readU64 (a := buf + 64 + 32) (by aw) (by aw)).trans (storeU64_read v4 (by aw))
  have r5 : t10.readU64 (buf + 64 + 40) = 1 :=
    (T6.readU64 (a := buf + 64 + 40) (by aw) (by aw)).trans (storeU64_read v5 (by aw))
  have r6 : t10.readU64 (buf + 64 + 48) = progId :=
    (T7.readU64 (a := buf + 64 + 48) (by aw) (by aw)).trans (storeU64_read v6 (by aw))
  have r7 : t10.readU64 (buf + 64 + 56) = 32 :=
    (T8.readU64 (a := buf + 64 + 56) (by aw) (by aw)).trans (storeU64_read v7 (by aw))
  have r8 : t10.readU64 (buf + 64 + 64) = buf + 8 :=
    (T9.readU64 (a := buf + 64 + 64) (by aw) (by aw)).trans (storeU64_read v8 (by aw))
  have r9 : t10.readU64 (buf + 64 + 72) = 21 := storeU64_read v9 (by aw)
  clear v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 T1 T2 T3 T4 T5 T6 T7 T8 T9
  -- what the first six writes leave, and where
  have W0 := storeU32_wrote w0 (by aw)
  have W1 := storeU8_wrote w1
  have M := ((((Built.start a2 (buf + 8) 21).extend (storeU64_wrote w2 (by aw))
    (by simp only [List.length_nil]; aw)
    (by simp [u64Bytes_length])).extend (storeU64_wrote w3 (by aw))
    (by simp only [List.nil_append, u64Bytes_length]; aw) (by simp [u64Bytes_length])).extend
    (storeU32_wrote w4 (by aw))
    (by simp only [List.nil_append, List.length_append, u64Bytes_length]; aw)
    (by simp [u64Bytes_length, u32Bytes_length])).extend (storeU8_wrote w5)
    (by simp only [List.nil_append, List.length_append, u64Bytes_length, u32Bytes_length]; aw)
    (by simp [u64Bytes_length, u32Bytes_length])
  rw [marker_bytes] at M
  have X0 : Touch s1 a1 buf.toNat (buf.toNat + 4) := storeU32_touch w0 (by aw) (by aw) (by omega)
  have X1 : Touch a1 a2 (buf.toNat + 4) (buf.toNat + 5) := storeU8_touch w1 (by aw) (by aw)
  have X2 : Touch a2 a3 (buf.toNat + 8) (buf.toNat + 16) := storeU64_touch w2 (by aw) (by aw) (by omega)
  have X3 : Touch a3 a4 (buf.toNat + 16) (buf.toNat + 24) :=
    storeU64_touch w3 (by aw) (by aw) (by omega)
  have X4 : Touch a4 a5 (buf.toNat + 24) (buf.toNat + 28) :=
    storeU32_touch w4 (by aw) (by aw) (by omega)
  have X5 : Touch a5 a6 (buf.toNat + 28) (buf.toNat + 29) := storeU8_touch w5 (by aw) (by aw)
  clear w0 w1 w2 w3 w4 w5
  have XM : Touch a2 a6 (buf.toNat + 8) (buf.toNat + 29) :=
    (((X2.mono (by omega) (by omega)).trans (X3.mono (by omega) (by omega))).trans
      (X4.mono (by omega) (by omega))).trans (X5.mono (by omega) (by omega))
  have Y2 : Touch a2 t10 (buf.toNat + 8) (buf.toNat + 144) :=
    (XM.mono (by omega) (by omega)).trans (T0.mono (by omega) (by omega))
  have Y1 : Touch a1 t10 (buf.toNat + 4) (buf.toNat + 144) :=
    (X1.mono (by omega) (by omega)).trans (Y2.mono (by omega) (by omega))
  have Y0 : Touch s1 t10 buf.toNat (buf.toNat + 144) :=
    (X0.mono (by omega) (by omega)).trans (Y1.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4 X5 XM
  -- the hash
  obtain ⟨rc, s3, hsha, h⟩ := bind_ok h
  obtain ⟨_, s4, hreq, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' hreq
  obtain ⟨H, hdigest⟩ := sha256_ok hsha (by simpa using hrc) (by aw)
  clear hsha hreq
  -- the comparison
  obtain ⟨rfl, hsame⟩ := pubkeyEq_ok h
  have e32 : (buf + 32).toNat = buf.toNat + 32 := by aw
  rw [e32] at H
  have R : Touch s1 s3 buf.toNat (buf.toNat + 144) := Y0.trans (H.mono (by omega) (by omega))
  have F : ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
      s3.mem x = s.mem x := fun x hx => (R.frame x (by omega)).trans (by rw [hmem1])
  refine ⟨⟨by rw [R.sp, hsp1]; exact hb, R.handler.trans hh1, F⟩, fun hk hdrop hprog hyes => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hd1, hd2⟩ := hdrop
  obtain ⟨hp1, hp2⟩ := hprog
  -- what was hashed
  have hpre : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 144 ≤ x.toNat) → t10.mem x = s.mem x :=
    fun x hx => (Y0.frame x hx).trans (by rw [hmem1])
  have hauthb : t10.readBytes buf 4 = u32Bytes tag := by
    have e := W0.bytes
    rw [UInt64.add_zero] at e
    exact (readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => Y1.frame x (by omega)).trans e
  have hbumpb : t10.readBytes (buf + 4) 1 = [bump] :=
    (readBytes_eq_of_mem_eq (by aw) fun x h1 h2 => Y2.frame x (by revert h2; aw)).trans W1.bytes
  have hmarkb : t10.readBytes (buf + 8) 21 = pdaMarker :=
    (readBytes_eq_of_mem_eq (by aw) fun x h1 h2 => T0.frame x (by revert h2; aw)).trans M.bytes
  have hdropb : t10.readBytes dropKey 32 = s.readBytes dropKey 32 :=
    readBytes_eq_of_mem_eq hd1 fun x h1 h2 => hpre x (by omega)
  have hprogb : t10.readBytes progId 32 = s.readBytes progId 32 :=
    readBytes_eq_of_mem_eq hp1 fun x h1 h2 => hpre x (by omega)
  have c1 : buf + 64 + 16 + 8 = buf + 64 + 24 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c2 : buf + 64 + 16 + 16 = buf + 64 + 32 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c3 : buf + 64 + 32 + 8 = buf + 64 + 40 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c4 : buf + 64 + 32 + 16 = buf + 64 + 48 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c5 : buf + 64 + 48 + 8 = buf + 64 + 56 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c6 : buf + 64 + 48 + 16 = buf + 64 + 64 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c7 : buf + 64 + 64 + 8 = buf + 64 + 72 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have c0 : buf + 64 + 0 = buf + 64 := UInt64.add_zero _
  have n4 : (4 : UInt64).toNat = 4 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have n1 : (1 : UInt64).toNat = 1 := rfl
  have n21 : (21 : UInt64).toNat = 21 := rfl
  have hmsg : t10.readSliceVec (buf + 64) (5 : UInt64).toNat
      = u32Bytes tag ++ s.readBytes dropKey 32 ++ [bump] ++ s.readBytes progId 32 ++ pdaMarker := by
    rw [c0] at r0
    show t10.readSliceVec (buf + 64) 5 = _
    simp only [SvmState.readSliceVec, c1, c2, c3, c4, c5, c6, c7, r0, r1, r2, r3, r4, r5, r6, r7, r8,
      r9, n4, n32, n1, n21, hauthb, hdropb, hbumpb, hprogb, hmarkb, List.append_nil,
      List.append_assoc]
  rw [hmsg] at hdigest
  rw [← hdigest, sameKey_bytes (hsame hyes)]
  exact (readBytes_eq_of_mem_eq hk1 fun x h1 h2 => F x (by omega)).symm

/-- **`isDropAddress` changes only its own stack**: the 144 bytes below the stack pointer, whatever
it is asked and whatever it answers. -/
theorem isDropAddress_frame {tag : UInt32} {key dropKey progId : Ptr} {bump : UInt8} {b : Bool}
    {s s' : SvmState}
    (h : isDropAddress tag key dropKey progId bump s = .ok b s') (hsp : 144 ≤ s.stackSp.toNat) :
    s'.stackSp.toNat + 144 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
      s'.mem x = s.mem x) :=
  (isDropAddress_run h hsp).1

/-- **`isDropAddress`.** If it says yes, the 32 bytes at `key` are the SHA-256 of the four bytes of
`tag` (as the program writes them: the low byte first), the 32 bytes at `dropKey`, the byte `bump`,
the 32 bytes at `progId` and "ProgramDerivedAddress", one after the other: the address Solana derives
for the program at `progId` from the seeds `tag`, the address at `dropKey` and `bump`. Only the 144
bytes of stack it takes change, the stack pointer goes down by 144, and the model of the other
programs is as it was.

The program calls it with two tags: `tagAuth`, whose bytes are "auth" (`u32Bytes_auth`), for a drop's
authority, and `tagColl`, whose bytes are "coll" (`u32Bytes_coll`), for its collection.

The hypotheses: there are 144 bytes of stack to take, and the three regions do not wrap around `2^64`
and are outside those 144 bytes (`OffStackOf s 144`). -/
theorem isDropAddress_ok {tag : UInt32} {key dropKey progId : Ptr} {bump : UInt8} {b : Bool}
    {s s' : SvmState}
    (h : isDropAddress tag key dropKey progId bump s = .ok b s') (hsp : 144 ≤ s.stackSp.toNat)
    (hkey : OffStackOf s 144 key 32) (hdrop : OffStackOf s 144 dropKey 32)
    (hprog : OffStackOf s 144 progId 32) (hb : b = true) :
    s.readBytes key 32 =
      Sha256.hash (u32Bytes tag ++ s.readBytes dropKey 32 ++ [bump] ++ s.readBytes progId 32
        ++ pdaMarker) ∧
    s'.stackSp.toNat + 144 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
      s'.mem x = s.mem x) := by
  obtain ⟨T, hhash⟩ := isDropAddress_run h hsp
  exact ⟨hhash hkey hdrop hprog hb, T⟩

/-- **Two checks of an address, one after the other, change only the 288 bytes of stack they take**:
the second takes the 144 bytes below the first's. An opening makes two, of its authority's address and
then of its collection's. -/
theorem isDropAddress_twice_frame {tag tag' : UInt32} {key key' dropKey dropKey' progId progId' : Ptr}
    {bump bump' : UInt8} {b b' : Bool} {s s1 s2 : SvmState}
    (h : isDropAddress tag key dropKey progId bump s = .ok b s1)
    (h' : isDropAddress tag' key' dropKey' progId' bump' s1 = .ok b' s2)
    (hsp : 288 ≤ s.stackSp.toNat) :
    s2.stackSp.toNat + 288 = s.stackSp.toNat ∧ s2.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 288 ∨ s.stackSp.toNat ≤ x.toNat) →
      s2.mem x = s.mem x) := by
  obtain ⟨a1, a2, a3⟩ := isDropAddress_frame h (by omega)
  obtain ⟨b1, b2, b3⟩ := isDropAddress_frame h' (by omega)
  exact ⟨by omega, b2.trans a2, fun x hx => (b3 x (by omega)).trans (a3 x (by omega))⟩

/-! ## `isDropAuthority`

`isDropAuthority` is `isDropAddress` with the tag "auth". -/

/-- Everything `isDropAuthority` does: it takes 144 bytes of stack and changes nothing else; and if it
says yes, the address at `key` is the hash. -/
theorem isDropAuthority_run {key dropKey progId : Ptr} {bump : UInt8} {b : Bool} {s s' : SvmState}
    (h : isDropAuthority key dropKey progId bump s = .ok b s') (hsp : 144 ≤ s.stackSp.toNat) :
    (s'.stackSp.toNat + 144 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
      ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
        s'.mem x = s.mem x) ∧
    (OffStackOf s 144 key 32 → OffStackOf s 144 dropKey 32 → OffStackOf s 144 progId 32 → b = true →
      s.readBytes key 32 =
        Sha256.hash (authTag ++ s.readBytes dropKey 32 ++ [bump] ++ s.readBytes progId 32
          ++ pdaMarker)) := by
  have k := isDropAddress_run (tag := tagAuth) h hsp
  rw [u32Bytes_auth] at k
  exact k

/-- **`isDropAuthority` changes only its own stack**: the 144 bytes below the stack pointer, whatever
it is asked and whatever it answers. -/
theorem isDropAuthority_frame {key dropKey progId : Ptr} {bump : UInt8} {b : Bool} {s s' : SvmState}
    (h : isDropAuthority key dropKey progId bump s = .ok b s') (hsp : 144 ≤ s.stackSp.toNat) :
    s'.stackSp.toNat + 144 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
      s'.mem x = s.mem x) :=
  (isDropAuthority_run h hsp).1

/-- **`isDropAuthority`.** If it says yes, the 32 bytes at `key` are the SHA-256 of "auth", the 32
bytes at `dropKey`, the byte `bump`, the 32 bytes at `progId` and "ProgramDerivedAddress", one after
the other: the address Solana derives for the program at `progId` from the seeds "auth", the address
at `dropKey` and `bump`. Only the 144 bytes of stack it takes change, the stack pointer goes down by
144, and the model of the other programs is as it was.

The hypotheses: there are 144 bytes of stack to take, and the three regions do not wrap around `2^64`
and are outside those 144 bytes (`OffStackOf s 144`). -/
theorem isDropAuthority_ok {key dropKey progId : Ptr} {bump : UInt8} {b : Bool} {s s' : SvmState}
    (h : isDropAuthority key dropKey progId bump s = .ok b s') (hsp : 144 ≤ s.stackSp.toNat)
    (hkey : OffStackOf s 144 key 32) (hdrop : OffStackOf s 144 dropKey 32)
    (hprog : OffStackOf s 144 progId 32) (hb : b = true) :
    s.readBytes key 32 =
      Sha256.hash (authTag ++ s.readBytes dropKey 32 ++ [bump] ++ s.readBytes progId 32 ++ pdaMarker) ∧
    s'.stackSp.toNat + 144 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 144 ∨ s.stackSp.toNat ≤ x.toNat) →
      s'.mem x = s.mem x) := by
  obtain ⟨T, hhash⟩ := isDropAuthority_run h hsp
  exact ⟨hhash hkey hdrop hprog hb, T⟩

/-! ## What an opening checks of the collection it has made -/

/-- What is assumed of the machine an opening runs on, for the check of the authority's address: there
are 144 bytes of stack to take below the 88 a drop of pictures' checks take, and the addresses that
are hashed and compared (the authority account's, the drop's and the program's) and the bump are in
none of them. Solana puts the stack at `0x200000000`
and everything an instruction is given at `0x400000000`. -/
structure AuthoritySetting (s : SvmState) (o : OpenArgs) (progId ixPtr : Ptr) : Prop where
  room : 232 ≤ s.stackSp.toNat
  authority : OffStackOf s 232 (AccountView.keyPtr o.authority) 32
  drop : OffStackOf s 232 (AccountView.keyPtr o.drop) 32
  program : OffStackOf s 232 progId 32
  bump : OffStackOf s 232 (ixPtr + 1) 1

/-- **An opening checks what it made.** An opening that goes through at a state `s` passed its checks
(`OpenChecked`), and:

* The address of the authority account it was given, in `s`, is the SHA-256 of "auth", the drop's
  address, the bump in the instruction's data, the program's address and "ProgramDerivedAddress": the
  program's address for the seeds "auth", the drop's address and that bump, which is the drop's own
  authority. (`AuthoritySetting` is what this assumes of where things are.)
* It called Metaplex Core (`coreCreateCollectionSigned`, signed for the seeds "coll", the drop's
  address and the collection's bump in the instruction's data), and in the state `t` that call left,
  the collection account is owned by Core, its data is at least 33 bytes, the first of them is Core's
  mark of a collection, the 32 after it, where Core keeps a collection's update authority, are the
  address of the authority account as it is in `t`, and, if the opening named no royalty creators, the
  collection is `Plain`: it has no plugins.

`t` is the state right after the call to Core returned; `t0` is the one it was made in. Nothing is said
here of how `t` relates to `s` beyond that: in particular not that the authority account's address in
`t` is the one in `s`, which would be a statement about what the call to Core can write. -/
theorem openDrop_checks_what_it_made (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (AuthoritySetting s o progId ixPtr →
        s.readBytes (AccountView.keyPtr o.authority) 32 =
          Sha256.hash (authTag ++ s.readBytes (AccountView.keyPtr o.drop) 32 ++ [s.readU8 (ixPtr + 1)]
            ++ s.readBytes progId 32 ++ pdaMarker)) ∧
      ∃ (s0 t0 t : SvmState) (accs data dataLen : UInt64),
        coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
          (s0.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
        IsCore t (AccountView.ownerPtr o.collection) ∧
        (33 : UInt64) ≤ t.readU64 (o.collection + ABI.accDataLenOffset) ∧
        t.readU8 (AccountView.dataPtr o.collection) = coreKeyCollection ∧
        SameKey t (AccountView.dataPtr o.collection + 1) (AccountView.keyPtr o.authority) ∧
        (o.creators = 0 → Plain t o.collection) := by
  obtain ⟨o, s0, s1, s2, t0, t, accs, data, dataLen, ho, hT0, -, hauth, -, hcall, hcore, hlen, hkind,
    hsame, hplain, -⟩ := openDrop_run a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs => ?_, s0, t0, t, accs, data, dataLen, hcall, hcore, hlen, hkind, hsame, hplain⟩
  have hroom := hs.room
  have T := (hT0 (by omega)).took
  have hsp0 := T.sp_ge
  have k := (isDropAuthority_run hauth (by omega)).2 (VerifyAllowlist.OffStackOf.after (n := 88) hs.authority T)
    (VerifyAllowlist.OffStackOf.after (n := 88) hs.drop T) (VerifyAllowlist.OffStackOf.after (n := 88) hs.program T) rfl
  rwa [T.readBytes hs.authority (by omega), T.readBytes hs.drop (by omega),
    T.readBytes hs.program (by omega), T.readU8 hs.bump (by omega)] at k

/-! ## The collection an opening is given is the drop's own -/

/-- What is assumed of the machine an opening runs on, for the check of the collection's address. It
is made after a drop of pictures' checks, which take 88 bytes of stack, and the check of the
authority's, which took 144, and takes the 144 below them: so there are 376 bytes of stack to take,
and the addresses that are hashed and compared (the collection account's, the drop's and the
program's) and the collection's bump are in none of them. Solana puts the stack at
`0x200000000` and everything an instruction is given at `0x400000000`. -/
structure CollectionSetting (s : SvmState) (o : OpenArgs) (progId ixPtr : Ptr) : Prop where
  room : 376 ≤ s.stackSp.toNat
  collection : OffStackOf s 376 (AccountView.keyPtr o.collection) 32
  drop : OffStackOf s 376 (AccountView.keyPtr o.drop) 32
  program : OffStackOf s 376 progId 32
  bump : OffStackOf s 376 (ixPtr + ixCollBump) 1

/-- **An opening checks its collection's address.** An opening that goes through at a state `s`
passed its checks (`OpenChecked`), and the address of the collection account it was given, in `s`, is
the SHA-256 of "coll", the drop's address, the byte at `ixCollBump` of the instruction's data, the
program's address and "ProgramDerivedAddress": the program's address for the seeds "coll", the drop's
address and that bump, which is the drop's own collection. (`CollectionSetting` is what this assumes
of where things are.) Solana lets the program, and no key, sign for that address, if it is not a
point of its curve; that it is not is not checked, and nothing here needs it (see "What these do not
say" above).

Those are the seeds the opening then signs its call to Metaplex Core with
(`LeanDrop.VerifySends.openDrop_asks_for_its_collection`). The signing alone would not show this: an
account that signed the transaction itself is signed for in the call as well, whatever seeds are
given.

This is about the collection account's address as it is in `s`, the state the opening began in. The
address the drop records as its collection's is copied after the call to Core
(`LeanDrop.VerifyWrites.openDrop_records_collection`); that it is this one is
`LeanDrop.VerifyAddress.openDrop_records_its_own_collection`. -/
theorem openDrop_checks_its_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (CollectionSetting s o progId ixPtr →
        s.readBytes (AccountView.keyPtr o.collection) 32 =
          Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
            ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker)) := by
  obtain ⟨o, s0, s1, s2, t0, t, accs, data, dataLen, ho, hT0, -, hauth, hcoll, -⟩ :=
    openDrop_run a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs => ?_⟩
  have hroom := hs.room
  -- a drop of pictures' checks took 88 bytes of stack, and the check of the authority's address the
  -- 144 below them, above the ones this check takes
  have T := (hT0 (by omega)).took
  have hsp0 := T.sp_ge
  obtain ⟨asp, -, afr⟩ := isDropAuthority_frame hauth (by omega)
  have m : ∀ {p : Ptr} {k : Nat}, OffStackOf s 376 p k →
      OffStackOf s1 144 p k ∧ s1.readBytes p k = s.readBytes p k := by
    intro p k hp
    have h0 := VerifyAllowlist.OffStackOf.after (n := 88) (m := 288) hp T
    obtain ⟨h1, h2⟩ := h0
    exact ⟨⟨h1, by omega⟩, (readBytes_eq_of_mem_eq h1 fun x x1 x2 => afr x (by omega)).trans
      (T.readBytes hp (by omega))⟩
  obtain ⟨ck, ce⟩ := m hs.collection
  obtain ⟨dk, de⟩ := m hs.drop
  obtain ⟨pk, pe⟩ := m hs.program
  have be : s0.readU8 (ixPtr + ixCollBump) = s.readU8 (ixPtr + ixCollBump) :=
    T.readU8 hs.bump (by omega)
  have k := (isDropAddress_run hcoll (by omega)).2 ck dk pk rfl
  rw [u32Bytes_coll, ce, de, pe, be] at k
  exact k

/-! ## The data of Core's `CreateCollectionV1` -/

/-- A 16-bit number, little-endian. -/
def le16 (n : Nat) : List UInt8 := [n.toUInt8, (n / 256).toUInt8]

/-- Metaplex Core's CreateCollectionV1 instruction data: CreateCollectionV1 (1), the name and the URI
each as a 32-bit length and its bytes, and the plugins. With no royalty creators that is `0`: none.
With some (`creators` is their bytes, 33 for each: an address and a percentage) it is `1` and a 32-bit
count of one plugin, and that plugin: `0` (Royalties), the royalty in hundredths of a percent as 16
bits, the creators as a 32-bit count and their bytes, `0` for no rule set, and `[1, 0]` for an
authority that is no one. -/
def createCollectionV1 (name uri : List UInt8) (royalty : Nat) (creators : List UInt8) : List UInt8 :=
  [1] ++ le32 name.length ++ name ++ le32 uri.length ++ uri ++
    (if creators = [] then [0]
     else [1, 1, 0, 0, 0, 0] ++ le16 royalty ++ le32 (creators.length / 33) ++ creators ++ [0, 1, 0])

/-- A collection "A" at "BC", with no royalties. -/
example : createCollectionV1 [0x41] [0x42, 0x43] 500 [] =
    [1, 1, 0, 0, 0, 0x41, 2, 0, 0, 0, 0x42, 0x43, 0] := by decide

/-- The same with royalties of 5% (500 hundredths of a percent, `0x01f4`), all of them to one creator. -/
example : createCollectionV1 [0x41] [0x42, 0x43] 500 (List.replicate 32 7 ++ [100]) =
    [1, 1, 0, 0, 0, 0x41, 2, 0, 0, 0, 0x42, 0x43, 1, 1, 0, 0, 0, 0, 0xf4, 0x01, 1, 0, 0, 0]
      ++ List.replicate 32 7 ++ [100, 0, 1, 0] := by decide

theorem wrote_writeU16 (s : SvmState) (a : UInt64) (v : UInt16) (h : a.toNat + 2 ≤ 2 ^ 64) :
    Wrote s (s.writeU16 a v) a [v.toUInt8, (v >>> 8).toUInt8] := by
  have B := ((Built.start s a 2).extend (wrote_writeU8 s a v.toUInt8) (by simp) (by simp)).extend
    (wrote_writeU8 (s.writeU8 a v.toUInt8) (a + 1) (v >>> 8).toUInt8)
    (by simp only [List.nil_append, List.length_cons, List.length_nil]; aw) (by simp)
  exact ⟨B.sp, B.bytes, fun x hx => B.frame x hx⟩

/-- A 16-bit number, as `writeU16` writes it, is that number little-endian. -/
theorem u16Bytes_eq (v : UInt16) : [v.toUInt8, (v >>> 8).toUInt8] = le16 v.toNat := by
  simp [le16, ← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow]

theorem storeU16_wrote {p off : UInt64} {v : UInt16} {u : Unit} {s s' : SvmState}
    (h : storeU16 p off v s = .ok u s') (hnw : (p + off).toNat + 2 ≤ 2 ^ 64) :
    Wrote s s' (p + off) (le16 v.toNat) := by
  simp only [storeU16, rawStoreU16] at h
  cases h
  rw [← u16Bytes_eq]
  exact wrote_writeU16 _ _ _ hnw

theorem u32Bytes_one : u32Bytes 1 = [1, 0, 0, 0] := by decide

/-- `omega`, with the hidden facts named. -/
local syntax "ow" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| ow) => `(tactic| omega)
  | `(tactic| ow $h $hs*) => `(tactic| (have := Hide.out $h; ow $hs*))

/-- Address arithmetic: sums read as natural numbers. -/
local syntax "ah" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| ah) =>
    `(tactic| (show _ = _; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat]; omega))
  | `(tactic| ah $h $hs*) => `(tactic| (have := Hide.out $h; ah $hs*))

/-- Lengths of the lists built here. -/
local syntax "lw" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| lw) =>
    `(tactic| ((try simp only [List.length_append, List.length_cons, List.length_nil, le32, le16,
        readBytes_length]); omega))
  | `(tactic| lw $h $hs*) => `(tactic| (have := Hide.out $h; lw $hs*))

/-- What `collectionData` writes with no royalty creators, piece by piece, is `createCollectionV1`. -/
theorem createCollectionV1_plain (nb ub : List UInt8) (r : Nat) :
    [] ++ [(1 : UInt8)] ++ le32 nb.length ++ nb ++ le32 ub.length ++ ub ++ [0]
      = createCollectionV1 nb ub r [] := by
  simp [createCollectionV1]

/-- And so is what it writes with some. -/
theorem createCollectionV1_royalties (nb ub cb : List UInt8) (r c : Nat) (hc : 0 < c)
    (hlen : cb.length = c * 33) :
    [] ++ [(1 : UInt8)] ++ le32 nb.length ++ nb ++ le32 ub.length ++ ub ++ [1] ++ [1, 0, 0, 0] ++ [0]
        ++ le16 r ++ le32 c ++ cb ++ [0] ++ [1] ++ [0]
      = createCollectionV1 nb ub r cb := by
  have hne : cb ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hdiv : cb.length / 33 = c := by rw [hlen]; omega
  simp [createCollectionV1, hne, hdiv]

theorem createCollectionV1_length (nb ub cb : List UInt8) (r : Nat) :
    (createCollectionV1 nb ub r cb).length
      = nb.length + ub.length + 10 + (if cb = [] then 0 else cb.length + 14) := by
  unfold createCollectionV1
  by_cases h : cb = []
  · simp [h, le32]; omega
  · simp [h, le32, le16]; omega

/-- Everything `collectionData` does. -/
theorem collectionData_run (data src nameLen uriLen creators len : UInt64) (royalty : UInt16)
    (s s' : SvmState)
    (hname : nameLen.toNat ≤ 32) (huri : uriLen.toNat ≤ 128) (hcr : creators.toNat ≤ 5)
    (hdata : data.toNat + 352 ≤ 2 ^ 64)
    (hsrc : src.toNat + (nameLen.toNat + uriLen.toNat + creators.toNat * 33) ≤ 2 ^ 64)
    (hdis : src.toNat + (nameLen.toNat + uriLen.toNat + creators.toNat * 33) ≤ data.toNat ∨
      data.toNat + 352 ≤ src.toNat)
    (h : collectionData data src nameLen uriLen creators royalty s = .ok len s') :
    s'.readBytes data len.toNat =
      createCollectionV1 (s.readBytes src nameLen.toNat) (s.readBytes (src + nameLen) uriLen.toNat)
        royalty.toNat (s.readBytes (src + nameLen + uriLen) (creators.toNat * 33)) ∧
    len.toNat =
      (createCollectionV1 (s.readBytes src nameLen.toNat) (s.readBytes (src + nameLen) uriLen.toNat)
        royalty.toNat (s.readBytes (src + nameLen + uriLen) (creators.toNat * 33))).length ∧
    len.toNat ≤ 349 ∧
    s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 352 ≤ x.toNat) → s'.mem x = s.mem x) := by
  unfold collectionData at h
  obtain ⟨_, s1, h1, k⟩ := bind_ok h
  obtain ⟨_, s2, h2, k⟩ := bind_ok k
  obtain ⟨_, s3, h3, k⟩ := bind_ok k
  clear h
  generalize hudef : data + 5 + nameLen = u at k
  obtain ⟨_, s4, h4, k⟩ := bind_ok k
  obtain ⟨_, s5, h5, k⟩ := bind_ok k
  generalize hpdef : u + 4 + uriLen = p at k
  replace hsrc : Hide (src.toNat + (nameLen.toNat + uriLen.toNat + creators.toNat * 33) ≤ 2 ^ 64) :=
    hsrc
  replace hdis : Hide (src.toNat + (nameLen.toNat + uriLen.toNat + creators.toNat * 33) ≤ data.toNat ∨
      data.toNat + 352 ≤ src.toNat) := hdis
  -- where everything is
  have a0 : Hide ((data + 0).toNat = data.toNat) := by show _ = _; rw [UInt64.add_zero]
  have a1 : Hide ((data + 1).toNat = data.toNat + 1) := by ah
  have a5 : Hide ((data + 5).toNat = data.toNat + 5) := by ah
  have hu : Hide (u.toNat = data.toNat + 5 + nameLen.toNat) := by rw [← hudef]; ah
  have u0 : Hide ((u + 0).toNat = data.toNat + 5 + nameLen.toNat) := by ah hu
  have u4 : Hide ((u + 4).toNat = data.toNat + 9 + nameLen.toNat) := by ah hu
  have hp : Hide (p.toNat = data.toNat + 9 + nameLen.toNat + uriLen.toNat) := by
    rw [← hpdef]; ah hu
  have p0 : Hide ((p + 0).toNat = data.toNat + 9 + nameLen.toNat + uriLen.toNat) := by ah hp
  have hs1 : Hide ((src + nameLen).toNat = (src.toNat + nameLen.toNat) % 2 ^ 64) :=
    UInt64.toNat_add _ _
  have hs2 : Hide ((src + nameLen + uriLen).toNat
      = (src.toNat + nameLen.toNat + uriLen.toNat) % 2 ^ 64) := by ah
  clear hudef hpdef
  -- the name and the URI
  have B0 := Built.start s data 352
  have B1 := B0.extend (storeU8_wrote h1) (by lw a0) (by lw)
  have W2 := storeU32_wrote h2 (by ow a1)
  rw [VerifyNames.u32Bytes_toUInt32] at W2
  have B2 := B1.extend W2 (by lw a1) (by lw)
  have W3 := memcpy_ok h3 (by ow a5) (by ow hsrc) (by ow a5 hsrc hdis)
  rw [readBytes_eq_of_mem_eq (by ow hsrc) fun x _ _ => B2.frame x (by ow hsrc hdis)] at W3
  have B3 := B2.extend W3 (by lw a5) (by lw)
  have W4 := storeU32_wrote h4 (by ow u0)
  rw [VerifyNames.u32Bytes_toUInt32] at W4
  have B4 := B3.extend W4 (by lw u0) (by lw)
  have W5 := memcpy_ok h5 (by ow u4) (by ow hs1 hsrc) (by ow u4 hs1 hsrc hdis)
  rw [readBytes_eq_of_mem_eq (by ow hs1 hsrc) fun x _ _ => B4.frame x (by ow hs1 hsrc hdis)] at W5
  have B5 := B4.extend W5 (by lw u4) (by lw)
  clear h1 h2 h3 h4 h5 B0 B1 B2 B3 B4 W2 W3 W4 W5
  dsimp only at k
  by_cases hc : creators = 0
  · -- no royalty creators: no plugins
    have hc' : (creators == 0) = true := by simpa using hc
    rw [ite_eq_left hc'] at k
    obtain ⟨_, s6, h6, k⟩ := bind_ok k
    obtain ⟨hlen, rfl⟩ := pure_ok k
    have B6 := B5.extend (storeU8_wrote h6) (by lw p0) (by lw)
    have hcr0 : s.readBytes (src + nameLen + uriLen) (creators.toNat * 33) = [] := by rw [hc]; rfl
    have key := createCollectionV1_plain (s.readBytes src nameLen.toNat)
      (s.readBytes (src + nameLen) uriLen.toNat) royalty.toNat
    rw [readBytes_length, readBytes_length] at key
    rw [key] at B6
    rw [hcr0]
    have hlenN : len.toNat = nameLen.toNat + uriLen.toNat + 10 := by rw [← hlen]; ah
    have hcl : len.toNat = (createCollectionV1 (s.readBytes src nameLen.toNat)
        (s.readBytes (src + nameLen) uriLen.toNat) royalty.toNat []).length := by
      rw [createCollectionV1_length, readBytes_length, readBytes_length, hlenN]; simp
    refine ⟨?_, hcl, by omega, B6.sp, B6.frame⟩
    rw [hcl]; exact B6.bytes
  · -- some: one plugin, Royalties
    have hc' : ¬ (creators == 0) = true := by simpa using hc
    rw [ite_eq_right hc'] at k
    have hcpos : 0 < creators.toNat :=
      Nat.pos_of_ne_zero fun hz => hc ((toNat_eq_zero_iff creators).mp hz)
    obtain ⟨_, g1s, g1, k⟩ := bind_ok k
    obtain ⟨_, g2s, g2, k⟩ := bind_ok k
    obtain ⟨_, g3s, g3, k⟩ := bind_ok k
    obtain ⟨_, g4s, g4, k⟩ := bind_ok k
    obtain ⟨_, g5s, g5, k⟩ := bind_ok k
    obtain ⟨_, g6s, g6, k⟩ := bind_ok k
    generalize htdef : p + 12 + creators * 33 = t at k
    obtain ⟨_, g7s, g7, k⟩ := bind_ok k
    obtain ⟨_, g8s, g8, k⟩ := bind_ok k
    obtain ⟨_, g9s, g9, k⟩ := bind_ok k
    obtain ⟨hlen, rfl⟩ := pure_ok k
    have p1 : Hide ((p + 1).toNat = data.toNat + 10 + nameLen.toNat + uriLen.toNat) := by ah hp
    have p5 : Hide ((p + 5).toNat = data.toNat + 14 + nameLen.toNat + uriLen.toNat) := by ah hp
    have p6 : Hide ((p + 6).toNat = data.toNat + 15 + nameLen.toNat + uriLen.toNat) := by ah hp
    have p8 : Hide ((p + 8).toNat = data.toNat + 17 + nameLen.toNat + uriLen.toNat) := by ah hp
    have p12 : Hide ((p + 12).toNat = data.toNat + 21 + nameLen.toNat + uriLen.toNat) := by ah hp
    have hC : (creators * 33).toNat = creators.toNat * 33 := by ah
    have ht : Hide (t.toNat = data.toNat + 21 + nameLen.toNat + uriLen.toNat + creators.toNat * 33) := by
      rw [← htdef]; ah hp
    have t0 : Hide ((t + 0).toNat
        = data.toNat + 21 + nameLen.toNat + uriLen.toNat + creators.toNat * 33) := by ah ht
    have t1 : Hide ((t + 1).toNat
        = data.toNat + 22 + nameLen.toNat + uriLen.toNat + creators.toNat * 33) := by ah ht
    have t2 : Hide ((t + 2).toNat
        = data.toNat + 23 + nameLen.toNat + uriLen.toNat + creators.toNat * 33) := by ah ht
    clear htdef
    have G1 := B5.extend (storeU8_wrote g1) (by lw p0) (by lw)
    have V2 := storeU32_wrote g2 (by ow p1)
    rw [u32Bytes_one] at V2
    have G2 := G1.extend V2 (by lw p1) (by lw)
    have G3 := G2.extend (storeU8_wrote g3) (by lw p5) (by lw)
    have G4 := G3.extend (storeU16_wrote g4 (by ow p6)) (by lw p6) (by lw)
    have V5 := storeU32_wrote g5 (by ow p8)
    rw [VerifyNames.u32Bytes_toUInt32] at V5
    have G5 := G4.extend V5 (by lw p8) (by lw)
    have V6 := memcpy_ok g6 (by rw [hC]; ow p12) (by rw [hC]; ow hs2 hsrc)
      (by rw [hC]; ow p12 hs2 hsrc hdis)
    rw [hC, readBytes_eq_of_mem_eq (by ow hs2 hsrc) fun x _ _ => G5.frame x (by ow hs2 hsrc hdis)]
      at V6
    have G6 := G5.extend V6 (by lw p12) (by lw)
    have G7 := G6.extend (storeU8_wrote g7) (by lw t0) (by lw)
    have G8 := G7.extend (storeU8_wrote g8) (by lw t1) (by lw)
    have G9 := G8.extend (storeU8_wrote g9) (by lw t2) (by lw)
    have key := createCollectionV1_royalties (s.readBytes src nameLen.toNat)
      (s.readBytes (src + nameLen) uriLen.toNat)
      (s.readBytes (src + nameLen + uriLen) (creators.toNat * 33)) royalty.toNat creators.toNat hcpos
      (readBytes_length _ _ _)
    rw [readBytes_length, readBytes_length] at key
    rw [key] at G9
    have hlenN : len.toNat = nameLen.toNat + uriLen.toNat + creators.toNat * 33 + 24 := by
      rw [← hlen]; ah
    have hne : s.readBytes (src + nameLen + uriLen) (creators.toNat * 33) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [readBytes_length] at this
      simp only [List.length_nil] at this
      omega
    have hcl : len.toNat = (createCollectionV1 (s.readBytes src nameLen.toNat)
        (s.readBytes (src + nameLen) uriLen.toNat) royalty.toNat
        (s.readBytes (src + nameLen + uriLen) (creators.toNat * 33))).length := by
      rw [createCollectionV1_length, readBytes_length, readBytes_length, readBytes_length, hlenN,
        ite_eq_right hne]
      omega
    refine ⟨?_, hcl, by omega, G9.sp, G9.frame⟩
    rw [hcl]; exact G9.bytes

/-- **`collectionData`.** Given the lengths of the collection's name and URI and the number of
royalty creators, within the limits an opening checks (32, 128 and 5), the `len ≤ 349` bytes written at
`data` are exactly Metaplex Core's `CreateCollectionV1` for the name, the URI and the creators that
are at `src`, one after the other, and the royalty given: with no creators, no plugins; with some, the
one plugin Royalties, whose authority is no one. Nothing outside the 352 bytes at `data` changes.

The hypotheses: neither the 352 bytes at `data` nor what is read at `src` wraps around `2^64`, and
the two do not overlap. In the program `data` is on the stack and `src` in the instruction's data. -/
theorem collectionData_spec (data src nameLen uriLen creators len : UInt64) (royalty : UInt16)
    (s s' : SvmState)
    (hname : nameLen.toNat ≤ 32) (huri : uriLen.toNat ≤ 128) (hcr : creators.toNat ≤ 5)
    (hdata : data.toNat + 352 ≤ 2 ^ 64)
    (hsrc : src.toNat + (nameLen.toNat + uriLen.toNat + creators.toNat * 33) ≤ 2 ^ 64)
    (hdis : src.toNat + (nameLen.toNat + uriLen.toNat + creators.toNat * 33) ≤ data.toNat ∨
      data.toNat + 352 ≤ src.toNat)
    (h : collectionData data src nameLen uriLen creators royalty s = .ok len s') :
    let name := s.readBytes src nameLen.toNat
    let uri := s.readBytes (src + nameLen) uriLen.toNat
    let creatorBytes := s.readBytes (src + nameLen + uriLen) (creators.toNat * 33)
    s'.readBytes data len.toNat = createCollectionV1 name uri royalty.toNat creatorBytes ∧
    len.toNat = (createCollectionV1 name uri royalty.toNat creatorBytes).length ∧
    len.toNat ≤ 349 ∧
    s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 352 ≤ x.toNat) → s'.mem x = s.mem x) :=
  collectionData_run data src nameLen uriLen creators len royalty s s' hname huri hcr hdata hsrc hdis h

/-! ## It always runs

`collectionData` has no failing path, so the theorem above is never about nothing. -/

theorem collectionData_ok (data src nameLen uriLen creators : UInt64) (royalty : UInt16)
    (s : SvmState) : ∃ len s', collectionData data src nameLen uriLen creators royalty s = .ok len s' := by
  by_cases hc : (creators == 0) = true
  · apply Exists.intro
    apply Exists.intro
    unfold collectionData
    iterate 5 (apply VerifyNames.ok_bind; exact rfl)
    dsimp only
    rw [ite_eq_left hc]
    apply VerifyNames.ok_bind; exact rfl
    rfl
  · apply Exists.intro
    apply Exists.intro
    unfold collectionData
    iterate 5 (apply VerifyNames.ok_bind; exact rfl)
    dsimp only
    rw [ite_eq_right hc]
    iterate 9 (apply VerifyNames.ok_bind; exact rfl)
    rfl

end LeanDrop.VerifyCollection
