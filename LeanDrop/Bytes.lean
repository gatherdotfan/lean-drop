import LeanDrop.VerifyReceipts

/-!
# Reading back an 8-byte write

lean-svm has two lemmas about `SvmState.writeU64` and `SvmState.readU64`: a word just written is read
back as it was written (`SvmState.readU64_writeU64_same`), and a write leaves a word that does not
overlap it as it was (`SvmState.readU64_writeU64_disjoint`). lean-svm proved both with `bv_decide`, a
SAT solver whose certificates Lean checks by running compiled code, so a theorem that uses them rests on
more than Lean's own three axioms.

This file proves the same two statements again, word for word, in the kernel alone:
`readU64_writeU64_same` and `readU64_writeU64_disjoint`. `LeanDrop.VerifyWrites` uses these and not
lean-svm's, and so nothing in this library rests on `bv_decide`.

`mem_writeU64` is the byte at any address after a 64-bit write: one of the eight written, or what was
there. It assumes nothing of the address, so it holds also when the eight bytes wrap around `2^64`, as
lean-svm's `readU64_writeU64_same` does. The first lemma reads the eight bytes back by it (they are at
eight different addresses, wrapped or not, because adding to an address is injective) and joins them
with `LeanDrop.VerifyReceipts.u32_parts` and `u64_parts`. The second turns its hypotheses, which are
about 64-bit addresses, into ones about natural numbers and is then
`LeanDrop.VerifyReceipts.readU64_congr` and `writeU64_frame`.

## Comparing two ranges

lean-svm's `sysMemcmp` (Solana's `sol_memcmp_`) writes what `SvmState.memcmpLoop` returns, and
lean-svm proves that this is 0 exactly when the two ranges hold the same bytes
(`SvmState.memcmpLoop_eq_zero_iff`), again with `bv_decide`. A claim compares the NFT's account with
what it asked Core for (`LeanDrop.checkMinted`), so the direction that check goes by is proven here in
the kernel alone: `memcmpLoop_zero`, "the loop gave 0, so the bytes are the same". And
`readU32_writeU32_same`, the 32-bit word just written read back, wherever it was written, which is
how the program reads that answer.
-/

namespace LeanDrop.Bytes

open LeanSVM
open LeanDrop.VerifyNames (mem_writeU32)
open LeanDrop.VerifyReceipts (u32_parts u64_parts readU64_congr writeU64_frame)

/-- The byte at any address after a 64-bit write: the eight written, last write first, or what was
there. Nothing is assumed of the address, so the eight may wrap around `2^64`. -/
theorem mem_writeU64 (s : SvmState) (a x v : UInt64) :
    (s.writeU64 a v).mem x =
      if x = a + 7 then (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8
      else if x = a + 6 then ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8
      else if x = a + 5 then ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8
      else if x = a + 4 then (v >>> 32).toUInt32.toUInt16.toUInt8
      else if x = a + 3 then ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8
      else if x = a + 2 then (v.toUInt32 >>> 16).toUInt16.toUInt8
      else if x = a + 1 then (v.toUInt32.toUInt16 >>> 8).toUInt8
      else if x = a then v.toUInt32.toUInt16.toUInt8
      else s.mem x := by
  have e6 : a + 4 + 2 = a + 6 := by rw [UInt64.add_assoc]; rfl
  have e7 : a + 6 + 1 = a + 7 := by rw [UInt64.add_assoc]; rfl
  have e5 : a + 4 + 1 = a + 5 := by rw [UInt64.add_assoc]; rfl
  have e3 : a + 2 + 1 = a + 3 := by rw [UInt64.add_assoc]; rfl
  simp only [SvmState.writeU64, mem_writeU32, e6, e7, e5, e3]

/-- Reading back a 64-bit word just written, wherever it was written: lean-svm's
`SvmState.readU64_writeU64_same`, without the solver. -/
theorem readU64_writeU64_same (s : SvmState) (addr v : UInt64) :
    (s.writeU64 addr v).readU64 addr = v := by
  have e5 : addr + 4 + 1 = addr + 5 := by rw [UInt64.add_assoc]; rfl
  have e6 : addr + 4 + 2 = addr + 6 := by rw [UInt64.add_assoc]; rfl
  have e7 : addr + 4 + 3 = addr + 7 := by rw [UInt64.add_assoc]; rfl
  have b0 : (s.writeU64 addr v).mem addr = v.toUInt32.toUInt16.toUInt8 := by
    rw [mem_writeU64]; simp
  have b1 : (s.writeU64 addr v).mem (addr + 1) = (v.toUInt32.toUInt16 >>> 8).toUInt8 := by
    rw [mem_writeU64]; simp
  have b2 : (s.writeU64 addr v).mem (addr + 2) = (v.toUInt32 >>> 16).toUInt16.toUInt8 := by
    rw [mem_writeU64]; simp
  have b3 : (s.writeU64 addr v).mem (addr + 3) = ((v.toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 := by
    rw [mem_writeU64]; simp
  have b4 : (s.writeU64 addr v).mem (addr + 4) = (v >>> 32).toUInt32.toUInt16.toUInt8 := by
    rw [mem_writeU64]; simp
  have b5 : (s.writeU64 addr v).mem (addr + 5) = ((v >>> 32).toUInt32.toUInt16 >>> 8).toUInt8 := by
    rw [mem_writeU64]; simp
  have b6 : (s.writeU64 addr v).mem (addr + 6) = ((v >>> 32).toUInt32 >>> 16).toUInt16.toUInt8 := by
    rw [mem_writeU64]; simp
  have b7 : (s.writeU64 addr v).mem (addr + 7) =
      (((v >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8 := by
    rw [mem_writeU64]; simp
  simp only [SvmState.readU64, SvmState.readU32, e5, e6, e7, b0, b1, b2, b3, b4, b5, b6, b7]
  rw [u32_parts, u32_parts]
  exact u64_parts v

/-- A 64-bit write leaves a word that does not overlap it as it was: lean-svm's
`SvmState.readU64_writeU64_disjoint`, without the solver. -/
theorem readU64_writeU64_disjoint (s : SvmState) (a b v : UInt64)
    (h : a + 8 ≤ b ∨ b + 8 ≤ a)
    (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 18446744073709551607 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ha' := UInt64.le_iff_toNat_le.mp ha
  have hb' := UInt64.le_iff_toNat_le.mp hb
  rw [hmax] at ha' hb'
  have h' : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat := by
    rcases h with h | h
    · left
      have := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · right
      have := UInt64.le_iff_toNat_le.mp h
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)] at this
      exact this
  exact readU64_congr (by omega) fun x h1 h2 => writeU64_frame s a x v (by omega) (by omega)

/-! ## Comparing two ranges -/

/-- Reading back a 32-bit word just written, wherever it was written: the four bytes are at four
different addresses, wrapped around `2^64` or not. -/
theorem readU32_writeU32_same (s : SvmState) (addr : UInt64) (v : UInt32) :
    (s.writeU32 addr v).readU32 addr = v := by
  have e3 : addr + 2 + 1 = addr + 3 := by rw [UInt64.add_assoc]; rfl
  have b0 : (s.writeU32 addr v).mem addr = v.toUInt16.toUInt8 := by
    rw [mem_writeU32, e3]; simp
  have b1 : (s.writeU32 addr v).mem (addr + 1) = (v.toUInt16 >>> 8).toUInt8 := by
    rw [mem_writeU32, e3]; simp
  have b2 : (s.writeU32 addr v).mem (addr + 2) = (v >>> 16).toUInt16.toUInt8 := by
    rw [mem_writeU32, e3]; simp
  have b3 : (s.writeU32 addr v).mem (addr + 3) = ((v >>> 16).toUInt16 >>> 8).toUInt8 := by
    rw [mem_writeU32, e3]; simp
  simp only [SvmState.readU32, b0, b1, b2, b3]
  exact u32_parts v

/-- Two bytes whose difference as 32-bit words is 0 are the same byte. (lean-svm has this inside
`SvmState.memcmpLoop_eq_zero_iff`, by `bv_decide`.) -/
theorem sub32_zero (x y : UInt8) (h : x.toUInt32 - y.toUInt32 = 0) : x = y := by
  have h' := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at h'
  simp only [UInt8.toNat_toUInt32] at h'
  have := x.toNat_lt
  have := y.toNat_lt
  have e : (0 : UInt32).toNat = 0 := rfl
  rw [e] at h'
  exact UInt8.toNat_inj.mp (by omega)

/-- **A comparison that gave 0 compared equal bytes.** lean-svm's `SvmState.memcmpLoop`, which is what
`sysMemcmp` writes, goes through `n` bytes from `a + off` and from `b + off` and returns the difference
of the first two that differ, or 0. If it returned 0, the `n` bytes at `a + off` are the `n` bytes at
`b + off`. Nothing is assumed of the addresses: `readBytes` steps from one address to the next as the
loop does, so the two wrap around `2^64` together, if they wrap.

This is one direction of lean-svm's `SvmState.memcmpLoop_eq_zero_iff`, proven without `bv_decide`. -/
theorem memcmpLoop_zero (s : SvmState) (a b : UInt64) :
    ∀ (n : Nat) (off : UInt64), s.memcmpLoop a b n off = 0 →
      s.readBytes (a + off) n = s.readBytes (b + off) n := by
  intro n
  induction n with
  | zero => intro off _; rfl
  | succ k ih =>
    intro off h
    unfold SvmState.memcmpLoop at h
    dsimp only at h
    by_cases heq : s.readU8 (a + off) = s.readU8 (b + off)
    · rw [ite_eq_left (beq_iff_eq.mpr heq)] at h
      have := ih (off + 1) h
      simp only [SvmState.readBytes]
      rw [heq, UInt64.add_assoc, UInt64.add_assoc, this]
    · rw [ite_eq_right (by simpa using heq)] at h
      exact absurd (sub32_zero _ _ h) heq

end LeanDrop.Bytes
