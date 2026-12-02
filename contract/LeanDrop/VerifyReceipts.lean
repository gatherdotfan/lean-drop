import LeanDrop.VerifyChecks
import LeanDrop.VerifyNames

/-!
# The limit per wallet, verified

A drop can say how many NFTs one wallet may claim. The wallet's count is kept in a receipt: an account
of this program's whose address is derived from the buyer and the drop. `LeanDrop.Program` checks a
receipt with `receiptCount`, which uses `isReceiptKey` to check its address and `writeHex` to write the
seed that address is derived with, and applies the limit with `walletRule`. These theorems are about
those functions themselves, as lean-svm runs them over its machine state `SvmState`.

* `hex` is the specification of the seed: each byte as two hexadecimal digits in lower case, the high
  one first. `hex_length`, `hex_injective`: twice as long, and different bytes never give the same
  digits. `hexChar_eq_digitChar`: the digits are the ones Lean itself prints.
* `writeHex_spec`: `writeHex dst src n` leaves `hex` of the `n` bytes at `src` in the `2 * n` bytes at
  `dst`, and changes nothing else. `writeHex_runs`: it always runs.
* `isReceiptKey_ok`: if `isReceiptKey key base drop owner` says yes, the 32 bytes at `key` are the
  SHA-256 of the 32 at `base`, `hex` of the 16 at `drop`, and the 32 at `owner`, one after the other.
  That is the address Solana's System program derives from a base, a seed and an owner
  (`create_with_seed`). The SHA-256 is lean-svm's `LeanSVM.Sha256.hash`, which its `sol_sha256` is
  defined by. `isReceiptKey_frame`: whatever it says, it changes only the 112 bytes of stack it takes.
* `receiptCount_ok`: a receipt that passes is `ReceiptChecked`: writable, owned by this program, 8
  bytes, at that address; and the count returned is the one its data holds.
* `walletRule_ok`: the rule as a claim applies it. On a drop with no limit the claim has eight
  accounts and one for each treasury past the first, nothing is read and nothing changes. On a drop
  with one it has nine and one for each treasury past the first, the ninth is a full entry of the input
  that is `ReceiptChecked`, its count is below the limit, and what the claim is told to write to it is
  that count and one more. Either way it returns the entry the drop's other treasuries follow: Core's,
  or the receipt's.

The address is checked by hashing, in a buffer on the stack. So the theorems about the address assume
that what is hashed (the buyer's address, the drop's, the program's) and what it is compared with (the
receipt's) are not in the 112 bytes of stack the check takes, and that none of them wraps around
`2^64`: `OffStack`. Solana puts the stack at `0x200000000` and everything an instruction is given at
`0x400000000`.

## What these do not say

That the address is one only the buyer can create an account at, and only one per drop: that is a
property of SHA-256 and of the System program, not of this program. And they say what a receipt that
passes is, not that one exists: a claim on a drop with a limit, by a wallet that has not created its
receipt, is refused.

The words-and-bytes lemmas at the start, and `Touch`, were in `LeanDrop.VerifyFrame`; they are here so
that both files can use them. No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyReceipts

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks
open LeanDrop.VerifyNames (readBytes_length readBytes_congr readBytes_append readBytes_eq_of_mem_eq
  mem_writeU8 toNat_add_ofNat add_ofNat_zero)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## Words and bytes -/

/-- A 32-bit word is its four bytes, as `writeU32` splits it and `readU32` joins them. -/
theorem u32_parts (w : UInt32) :
    w.toUInt16.toUInt8.toUInt32 ||| ((w.toUInt16 >>> 8).toUInt8.toUInt32 <<< 8) |||
      ((w >>> 16).toUInt16.toUInt8.toUInt32 <<< 16) |||
      (((w >>> 16).toUInt16 >>> 8).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt16.toBitVec_toUInt8, UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight,
    UInt16.toBitVec_shiftRight]
  have e8 : (UInt32.toBitVec 8 % 32) = 8#32 := rfl
  have e16 : (UInt32.toBitVec 16 % 32) = 16#32 := rfl
  have e24 : (UInt32.toBitVec 24 % 32) = 24#32 := rfl
  have f8 : (UInt16.toBitVec 8 % 16) = 8#16 := rfl
  rw [e8, e16, e24, f8]
  ext i hi
  simp
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨
      i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨
      i = 31 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

theorem shift32 : (UInt64.toBitVec 32 % 64) = 32#64 := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- A 64-bit word is its two halves, as `writeU64` splits it and `readU64` joins them. -/
theorem u64_parts (v : UInt64) :
    v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32) = v := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32,
    UInt64.toBitVec_shiftRight, shift32]
  have e : (32#64).toNat = 32 := by simp
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', e]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, BitVec.getLsbD_eq_getElem hi]
  · have h1 : i - 32 < 32 := by omega
    have h2 : 32 + (i - 32) = i := by omega
    simp [h, h1, h2, BitVec.getLsbD_eq_getElem hi]

/-- Reading a 32-bit word depends only on its four bytes. -/
theorem readU32_congr {s t : SvmState} {a : UInt64} (ha : a.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 4 → s.mem x = t.mem x) :
    s.readU32 a = t.readU32 a := by
  have e0 := h a (by omega) (by omega)
  have e1 := h (a + 1) (by aw) (by aw)
  have e2 := h (a + 2) (by aw) (by aw)
  have e3 := h (a + 3) (by aw) (by aw)
  simp only [SvmState.readU32, e0, e1, e2, e3]

/-- Reading a 64-bit word depends only on its eight bytes. -/
theorem readU64_congr {s t : SvmState} {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s.mem x = t.mem x) :
    s.readU64 a = t.readU64 a := by
  have e0 : s.readU32 a = t.readU32 a :=
    readU32_congr (by omega) fun x h1 h2 => h x h1 (by omega)
  have e1 : s.readU32 (a + 4) = t.readU32 (a + 4) :=
    readU32_congr (by aw) fun x h1 h2 => h x (by revert h1; aw) (by revert h2; aw)
  simp only [SvmState.readU64, e0, e1]

theorem writeU32_frame (s : SvmState) (a x : UInt64) (v : UInt32) (ha : a.toNat + 4 ≤ 2 ^ 64)
    (hx : x.toNat < a.toNat ∨ a.toNat + 4 ≤ x.toNat) : (s.writeU32 a v).mem x = s.mem x :=
  (VerifyNames.wrote_writeU32 s a v ha).frame x hx

theorem readU32_writeU32 (s : SvmState) (a : UInt64) (v : UInt32) (ha : a.toNat + 4 ≤ 2 ^ 64) :
    (s.writeU32 a v).readU32 a = v := by
  have hb := (VerifyNames.wrote_writeU32 s a v ha).bytes
  simp only [VerifyNames.u32Bytes, List.length_cons, List.length_nil, SvmState.readBytes,
    SvmState.readU8, List.cons.injEq, and_true] at hb
  obtain ⟨h0, h1, h2, h3⟩ := hb
  have e2 : a + 2 = a + 1 + 1 := by rw [UInt64.add_assoc]; rfl
  have e3 : a + 3 = a + 1 + 1 + 1 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  simp only [SvmState.readU32, e2, e3, h0, h1, h2, h3]
  exact u32_parts v

theorem writeU64_frame (s : SvmState) (a x v : UInt64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hx : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : (s.writeU64 a v).mem x = s.mem x := by
  show ((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).mem x = s.mem x
  rw [writeU32_frame _ (a + 4) x _ (by aw) (by revert hx; aw),
    writeU32_frame _ a x _ (by omega) (by omega)]

/-- Reading back a 64-bit word just written. -/
theorem readU64_writeU64 (s : SvmState) (a v : UInt64) (ha : a.toNat + 8 ≤ 2 ^ 64) :
    (s.writeU64 a v).readU64 a = v := by
  have e1 : ((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).readU32 (a + 4)
      = (v >>> 32).toUInt32 := readU32_writeU32 _ _ _ (by aw)
  have e0 : ((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).readU32 a
      = v.toUInt32 :=
    (readU32_congr (by omega) fun x h1 h2 =>
      writeU32_frame _ (a + 4) x _ (by aw) (by left; aw)).trans
      (readU32_writeU32 s a v.toUInt32 (by omega))
  show (((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).readU32 a).toUInt64 |||
    ((((s.writeU32 a v.toUInt32).writeU32 (a + 4) (v >>> 32).toUInt32).readU32 (a + 4)).toUInt64
      <<< 32) = v
  rw [e0, e1]
  exact u64_parts v

/-! ## Steps that write only inside a range -/

/-- From `s` to `s'` only bytes in `[lo, hi)` changed; the stack pointer and the model of the other
programs did not. -/
structure Touch (s s' : SvmState) (lo hi : Nat) : Prop where
  sp : s'.stackSp = s.stackSp
  handler : s'.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < lo ∨ hi ≤ x.toNat) → s'.mem x = s.mem x

theorem Touch.trans {s s1 s2 : SvmState} {lo hi : Nat} (h1 : Touch s s1 lo hi)
    (h2 : Touch s1 s2 lo hi) : Touch s s2 lo hi :=
  ⟨h2.sp.trans h1.sp, h2.handler.trans h1.handler,
    fun x hx => (h2.frame x hx).trans (h1.frame x hx)⟩

theorem Touch.mono {s s' : SvmState} {lo hi lo' hi' : Nat} (h : Touch s s' lo hi) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : Touch s s' lo' hi' :=
  ⟨h.sp, h.handler, fun x hx => h.frame x (by omega)⟩

/-- A word outside the range is read the same after. -/
theorem Touch.readU64 {s s' : SvmState} {lo hi : Nat} (h : Touch s s' lo hi) {a : UInt64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hd : a.toNat + 8 ≤ lo ∨ hi ≤ a.toNat) :
    s'.readU64 a = s.readU64 a :=
  readU64_congr ha fun x _ _ => h.frame x (by omega)

theorem Touch.readU32 {s s' : SvmState} {lo hi : Nat} (h : Touch s s' lo hi) {a : UInt64}
    (ha : a.toNat + 4 ≤ 2 ^ 64) (hd : a.toNat + 4 ≤ lo ∨ hi ≤ a.toNat) :
    s'.readU32 a = s.readU32 a :=
  readU32_congr ha fun x _ _ => h.frame x (by omega)

theorem storeU64_ok {p o v : UInt64} {s s' : SvmState} {u : Unit} (h : storeU64 p o v s = .ok u s') :
    s' = s.writeU64 (p + o) v := by
  unfold storeU64 rawStoreU64 at h; cases h; rfl

theorem storeU64_touch {p o v : UInt64} {s s' : SvmState} {u : Unit}
    (h : storeU64 p o v s = .ok u s') {lo hi : Nat} (h1 : lo ≤ (p + o).toNat)
    (h2 : (p + o).toNat + 8 ≤ hi) (h3 : hi ≤ 2 ^ 64) : Touch s s' lo hi := by
  rw [storeU64_ok h]
  exact ⟨rfl, rfl, fun x hx => writeU64_frame _ _ _ _ (by omega) (by omega)⟩

theorem storeU64_read {p o v : UInt64} {s s' : SvmState} {u : Unit}
    (h : storeU64 p o v s = .ok u s') (h3 : (p + o).toNat + 8 ≤ 2 ^ 64) :
    s'.readU64 (p + o) = v := by
  rw [storeU64_ok h]
  exact readU64_writeU64 _ _ _ h3

theorem storeU32_touch {p o : UInt64} {v : UInt32} {s s' : SvmState} {u : Unit}
    (h : storeU32 p o v s = .ok u s') {lo hi : Nat} (h1 : lo ≤ (p + o).toNat)
    (h2 : (p + o).toNat + 4 ≤ hi) (h3 : hi ≤ 2 ^ 64) : Touch s s' lo hi := by
  rw [VerifyNames.storeU32_ok h]
  exact ⟨rfl, rfl, fun x hx => writeU32_frame _ _ _ _ (by omega) (by omega)⟩

theorem storeU32_read {p o : UInt64} {v : UInt32} {s s' : SvmState} {u : Unit}
    (h : storeU32 p o v s = .ok u s') (h3 : (p + o).toNat + 4 ≤ 2 ^ 64) :
    s'.readU32 (p + o) = v := by
  rw [VerifyNames.storeU32_ok h]
  exact readU32_writeU32 _ _ _ h3

theorem storeU8_touch {p o : UInt64} {v : UInt8} {s s' : SvmState} {u : Unit}
    (h : storeU8 p o v s = .ok u s') {lo hi : Nat} (h1 : lo ≤ (p + o).toNat)
    (h2 : (p + o).toNat + 1 ≤ hi) : Touch s s' lo hi := by
  rw [VerifyNames.storeU8_ok h]
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  rw [VerifyNames.mem_writeU8, ite_eq_right]
  rintro rfl
  omega

theorem rawLoadU8_ok {p : UInt64} {v : UInt8} {s s' : SvmState} (h : rawLoadU8 p s = .ok v s') :
    v = s.readU8 p ∧ s = s' := by
  unfold rawLoadU8 at h; cases h; exact ⟨rfl, rfl⟩

/-- Taking `k` bytes of stack, `k` a multiple of 8: the buffer is the `k` bytes below the old stack
pointer, and nothing else changes. -/
theorem stackAlloc_ok {size p : UInt64} {s s' : SvmState} {k : Nat}
    (h : stackAlloc size s = .ok p s') (hs : (size + 7) &&& 0xFFFFFFFFFFFFFFF8 = size)
    (hk : size.toNat = k) (hsp : k ≤ s.stackSp.toNat) :
    p.toNat + k = s.stackSp.toNat ∧ s'.stackSp = p ∧ s'.mem = s.mem ∧
      s'.cpiHandler = s.cpiHandler := by
  simp only [stackAlloc, rawStackAlloc, hs] at h
  cases h
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hk]
  omega
/-! ## A word is its bytes -/

theorem u32_toNat (b0 b1 b2 b3 : UInt8) :
    (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toNat
      = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have e8 : UInt32.toNat 8 % 32 = 8 := rfl
  have e16 : UInt32.toNat 16 % 32 = 16 := rfl
  have e24 : UInt32.toNat 24 % 32 = 24 := rfl
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, e8, e16, e24]
  have s1 : b1.toNat <<< 8 % 2 ^ 32 = b1.toNat <<< 8 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have s2 : b2.toNat <<< 16 % 2 ^ 32 = b2.toNat <<< 16 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have s3 : b3.toNat <<< 24 % 2 ^ 32 = b3.toNat <<< 24 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have o1 : b0.toNat ||| b1.toNat <<< 8 = b1.toNat <<< 8 + b0.toNat := by
    rw [Nat.or_comm]; exact (Nat.shiftLeft_add_eq_or_of_lt (by omega) _).symm
  have o2 : (b1.toNat <<< 8 + b0.toNat) ||| b2.toNat <<< 16
      = b2.toNat <<< 16 + (b1.toNat <<< 8 + b0.toNat) := by
    rw [Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega) _).symm
  have o3 : (b2.toNat <<< 16 + (b1.toNat <<< 8 + b0.toNat)) ||| b3.toNat <<< 24
      = b3.toNat <<< 24 + (b2.toNat <<< 16 + (b1.toNat <<< 8 + b0.toNat)) := by
    rw [Nat.or_comm]
    exact (Nat.shiftLeft_add_eq_or_of_lt (by simp only [Nat.shiftLeft_eq]; omega) _).symm
  rw [s1, s2, s3, o1, o2, o3]
  simp only [Nat.shiftLeft_eq]
  omega

/-- A 32-bit word read from memory, as a number: its four bytes, the lowest first. -/
theorem readU32_toNat (s : SvmState) (a : UInt64) :
    (s.readU32 a).toNat = (s.mem a).toNat + (s.mem (a + 1)).toNat * 256
      + (s.mem (a + 2)).toNat * 65536 + (s.mem (a + 3)).toNat * 16777216 :=
  u32_toNat _ _ _ _

/-- A 64-bit word read from memory, as a number: its two halves, the lower first. -/
theorem readU64_toNat (s : SvmState) (a : UInt64) :
    (s.readU64 a).toNat = (s.readU32 a).toNat + (s.readU32 (a + 4)).toNat * 4294967296 := by
  have h0 := (s.readU32 a).toNat_lt
  have h1 := (s.readU32 (a + 4)).toNat_lt
  have e32 : UInt64.toNat 32 % 64 = 32 := rfl
  simp only [SvmState.readU64, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, e32]
  have s1 : (s.readU32 (a + 4)).toNat <<< 32 % 2 ^ 64 = (s.readU32 (a + 4)).toNat <<< 32 :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have o1 : (s.readU32 a).toNat ||| (s.readU32 (a + 4)).toNat <<< 32
      = (s.readU32 (a + 4)).toNat <<< 32 + (s.readU32 a).toNat := by
    rw [Nat.or_comm]; exact (Nat.shiftLeft_add_eq_or_of_lt (by omega) _).symm
  rw [s1, o1]
  simp only [Nat.shiftLeft_eq]
  omega

/-- Two 32-bit words read from memory are equal only if their bytes are. -/
theorem readU32_inj {s t : SvmState} {a b : UInt64} (h : s.readU32 a = t.readU32 b) :
    s.mem a = t.mem b ∧ s.mem (a + 1) = t.mem (b + 1) ∧ s.mem (a + 2) = t.mem (b + 2) ∧
      s.mem (a + 3) = t.mem (b + 3) := by
  have h' := congrArg UInt32.toNat h
  rw [readU32_toNat, readU32_toNat] at h'
  have := (s.mem a).toNat_lt
  have := (s.mem (a + 1)).toNat_lt
  have := (s.mem (a + 2)).toNat_lt
  have := (s.mem (a + 3)).toNat_lt
  have := (t.mem b).toNat_lt
  have := (t.mem (b + 1)).toNat_lt
  have := (t.mem (b + 2)).toNat_lt
  have := (t.mem (b + 3)).toNat_lt
  exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
    UInt8.toNat_inj.mp (by omega)⟩

/-- Two 64-bit words read from memory are equal only if their eight bytes are. -/
theorem readU64_bytes {s t : SvmState} {a b : UInt64} (h : s.readU64 a = t.readU64 b) :
    s.readBytes a 8 = t.readBytes b 8 := by
  have h' := congrArg UInt64.toNat h
  rw [readU64_toNat, readU64_toNat] at h'
  have := (s.readU32 a).toNat_lt
  have := (s.readU32 (a + 4)).toNat_lt
  have := (t.readU32 b).toNat_lt
  have := (t.readU32 (b + 4)).toNat_lt
  obtain ⟨l0, l1, l2, l3⟩ := readU32_inj (UInt32.toNat_inj.mp (by omega) : s.readU32 a = t.readU32 b)
  obtain ⟨u0, u1, u2, u3⟩ :=
    readU32_inj (UInt32.toNat_inj.mp (by omega) : s.readU32 (a + 4) = t.readU32 (b + 4))
  have e2 : ∀ x : UInt64, x + 1 + 1 = x + 2 := fun x => by rw [UInt64.add_assoc]; rfl
  have e3 : ∀ x : UInt64, x + 2 + 1 = x + 3 := fun x => by rw [UInt64.add_assoc]; rfl
  have e4 : ∀ x : UInt64, x + 3 + 1 = x + 4 := fun x => by rw [UInt64.add_assoc]; rfl
  simp only [SvmState.readBytes, SvmState.readU8, e2, e3, e4, l0, l1, l2, l3, u0, u1, u2, u3]

/-- Two addresses that `pubkeyEq` finds the same are the same 32 bytes. -/
theorem sameKey_bytes {s : SvmState} {p q : Ptr} (h : SameKey s p q) :
    s.readBytes p 32 = s.readBytes q 32 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e16 : ∀ x : UInt64, x + UInt64.ofNat 8 + UInt64.ofNat 8 = x + 16 := fun x => by
    rw [UInt64.add_assoc]; rfl
  have e24 : ∀ x : UInt64, x + 16 + UInt64.ofNat 8 = x + 24 := fun x => by
    rw [UInt64.add_assoc]; rfl
  show s.readBytes p (8 + (8 + (8 + 8))) = s.readBytes q (8 + (8 + (8 + 8)))
  rw [readBytes_append, readBytes_append, readBytes_append, readBytes_append, readBytes_append,
    readBytes_append, e16, e16, e24, e24]
  rw [readU64_bytes h0, readU64_bytes (a := p + UInt64.ofNat 8) (b := q + UInt64.ofNat 8) h1,
    readU64_bytes h2, readU64_bytes h3]

/-- Two 64-bit words read from memory are equal if their eight bytes are: `readU64_bytes`, the other
way. -/
theorem readU64_of_bytes {s t : SvmState} {a b : UInt64} (h : s.readBytes a 8 = t.readBytes b 8) :
    s.readU64 a = t.readU64 b := by
  have e2 : ∀ x : UInt64, x + 1 + 1 = x + 2 := fun x => by rw [UInt64.add_assoc]; rfl
  have e3 : ∀ x : UInt64, x + 2 + 1 = x + 3 := fun x => by rw [UInt64.add_assoc]; rfl
  have e4 : ∀ x : UInt64, x + 3 + 1 = x + 4 := fun x => by rw [UInt64.add_assoc]; rfl
  simp only [SvmState.readBytes, SvmState.readU8, e2, e3, e4, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]

/-- And two addresses that are the same 32 bytes are ones `pubkeyEq` finds the same: `sameKey_bytes`,
the other way. -/
theorem sameKey_of_bytes {s : SvmState} {p q : Ptr} (h : s.readBytes p 32 = s.readBytes q 32) :
    SameKey s p q := by
  have e16 : ∀ x : UInt64, x + UInt64.ofNat 8 + UInt64.ofNat 8 = x + 16 := fun x => by
    rw [UInt64.add_assoc]; rfl
  have e24 : ∀ x : UInt64, x + 16 + UInt64.ofNat 8 = x + 24 := fun x => by
    rw [UInt64.add_assoc]; rfl
  replace h : s.readBytes p (8 + (8 + (8 + 8))) = s.readBytes q (8 + (8 + (8 + 8))) := h
  rw [readBytes_append, readBytes_append, readBytes_append, readBytes_append, readBytes_append,
    readBytes_append, e16, e16, e24, e24] at h
  obtain ⟨h0, h⟩ := List.append_inj h (by rw [readBytes_length, readBytes_length])
  obtain ⟨h1, h⟩ := List.append_inj h (by rw [readBytes_length, readBytes_length])
  obtain ⟨h2, h3⟩ := List.append_inj h (by rw [readBytes_length, readBytes_length])
  exact ⟨readU64_of_bytes h0,
    readU64_of_bytes (a := p + UInt64.ofNat 8) (b := q + UInt64.ofNat 8) h1,
    readU64_of_bytes h2, readU64_of_bytes h3⟩

/-! ## Hexadecimal -/

/-- A number below 16 as its hexadecimal digit, in lower case: `'0'` to `'9'`, then `'a'` to `'f'`. -/
def hexChar (x : Nat) : UInt8 := if x < 10 then (48 + x).toUInt8 else (87 + x).toUInt8

/-- Bytes in hexadecimal: each as two digits in lower case, the high one first. -/
def hex : List UInt8 → List UInt8
  | [] => []
  | b :: bs => hexChar (b.toNat / 16) :: hexChar (b.toNat % 16) :: hex bs

example : hex [0x00, 0x1a, 0xff] = [0x30, 0x30, 0x31, 0x61, 0x66, 0x66] := by decide

theorem hex_length (l : List UInt8) : (hex l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp only [hex, List.length_cons, ih]; omega

/-- The digits are the ones Lean itself prints a number in base 16 with. -/
theorem hexChar_eq_digitChar : ∀ x, x < 16 → Char.ofNat (hexChar x).toNat = Nat.digitChar x := by
  decide

theorem hexChar_injective : ∀ x, x < 16 → ∀ y, y < 16 → hexChar x = hexChar y → x = y := by decide

/-- Different bytes never get the same digits. -/
theorem hex_injective {l m : List UInt8} (h : hex l = hex m) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons c cs => simp [hex] at h
  | cons b bs ih =>
    cases m with
    | nil => simp [hex] at h
    | cons c cs =>
      simp only [hex, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hb := b.toNat_lt
      have hc := c.toNat_lt
      have e1 := hexChar_injective _ (by omega) _ (by omega) h1
      have e2 := hexChar_injective _ (by omega) _ (by omega) h2
      rw [ih h3, UInt8.toNat_inj.mp (by omega : b.toNat = c.toNat)]

/-- The program's digit is the specification's. -/
theorem hexDigit_eq (x : UInt64) : hexDigit x = hexChar x.toNat := by
  have h10 : (10 : UInt64).toNat = 10 := rfl
  unfold hexDigit hexChar
  by_cases h : x < 10
  · have hN := UInt64.lt_iff_toNat_lt.mp h
    rw [h10] at hN
    rw [ite_eq_left h, ite_eq_left hN]
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.toUInt8_eq,
      UInt8.toNat_ofNat']
    omega
  · have hN : ¬ x.toNat < 10 := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr (by rw [h10]; exact hlt))
    rw [ite_eq_right h, ite_eq_right hN]
    apply UInt8.toNat_inj.mp
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_add, UInt64.toNat_ofNat, Nat.toUInt8_eq,
      UInt8.toNat_ofNat']
    omega

theorem hexDigit_hi (b : UInt8) : hexDigit (b.toUInt64 >>> 4) = hexChar (b.toNat / 16) := by
  have e : (b.toUInt64 >>> 4).toNat = b.toNat / 16 := by
    have e4 : UInt64.toNat 4 % 64 = 4 := rfl
    rw [UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, e4, Nat.shiftRight_eq_div_pow]
  rw [hexDigit_eq, e]

theorem hexDigit_lo (b : UInt8) : hexDigit (b.toUInt64 &&& 15) = hexChar (b.toNat % 16) := by
  have e : (b.toUInt64 &&& 15).toNat = b.toNat % 16 := by
    have e15 : UInt64.toNat 15 = 2 ^ 4 - 1 := rfl
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64, e15, Nat.and_two_pow_sub_one_eq_mod]
  rw [hexDigit_eq, e]

/-! ## `writeHex` -/

/-- `writeHex` for any length: it writes only the `2 * k` bytes at `dst`, and, when they are clear of
the `k` bytes at `src`, leaves there `hex` of those. -/
theorem writeHex_gen : ∀ (k : Nat) (dst src n : UInt64) (s s' : SvmState), n.toNat = k →
    dst.toNat + 2 * k ≤ 2 ^ 64 → writeHex dst src n s = .ok () s' →
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, (x.toNat < dst.toNat ∨ dst.toNat + 2 * k ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (src.toNat + k ≤ 2 ^ 64 → (src.toNat + k ≤ dst.toNat ∨ dst.toNat + 2 * k ≤ src.toNat) →
      s'.readBytes dst (2 * k) = hex (s.readBytes src k)) := by
  intro k
  induction k with
  | zero =>
    intro dst src n s s' hk _ h
    have hn : n = 0 := UInt64.toNat_inj.mp hk
    rw [writeHex] at h
    simp only [hn, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := pure_ok' h
    exact ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro dst src n s s' hk hd h
    have hn : n ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hn1 : (n - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [writeHex] at h
    simp only [hn, ↓reduceDIte] at h
    obtain ⟨b, s0, hl, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU8_ok hl
    obtain ⟨_, s1, w1, h⟩ := bind_ok h
    obtain ⟨_, s2, w2, h⟩ := bind_ok h
    have e1 := VerifyNames.storeU8_ok w1
    have e2 := VerifyNames.storeU8_ok w2
    rw [UInt64.add_zero] at e1
    subst e1
    subst e2
    clear hl w1 w2
    rw [UInt64.add_zero, hexDigit_hi, hexDigit_lo] at h
    have hlt := dst.toNat_lt
    have hslt := src.toNat_lt
    have hd1 : (dst + 1).toNat = dst.toNat + 1 := by aw
    have hd2 : (dst + 2).toNat = (dst.toNat + 2) % 2 ^ 64 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    have hs1 : (src + 1).toNat = (src.toNat + 1) % 2 ^ 64 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    obtain ⟨i1, i2, i3, i4⟩ := ih (dst + 2) (src + 1) (n - 1) _ s' hn1 (by omega) h
    have n01 : dst ≠ dst + 1 := by
      intro he; have := congrArg UInt64.toNat he; omega
    refine ⟨i1, i2, ?_, ?_⟩
    · intro x hx
      rw [i3 x (by omega), mem_writeU8, mem_writeU8, ite_eq_right, ite_eq_right]
      · rintro rfl; omega
      · rintro rfl; omega
    · intro hs hdis
      have hsrc : ((s.writeU8 dst (hexChar ((s.readU8 src).toNat / 16))).writeU8 (dst + 1)
          (hexChar ((s.readU8 src).toNat % 16))).readBytes (src + 1) k = s.readBytes (src + 1) k := by
        refine readBytes_eq_of_mem_eq (by omega) fun x hx1 hx2 => ?_
        rw [mem_writeU8, mem_writeU8, ite_eq_right, ite_eq_right]
        · rintro rfl; omega
        · rintro rfl; omega
      have e22 : dst + 1 + 1 = dst + 2 := by rw [UInt64.add_assoc]; rfl
      have hk2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hk2]
      simp only [SvmState.readBytes, hex, e22]
      rw [i4 (by omega) (by omega), hsrc]
      simp only [SvmState.readU8]
      rw [i3 dst (by omega), i3 (dst + 1) (by omega)]
      simp only [mem_writeU8, n01, ite_true, ite_false]
      rfl

/-- **`writeHex`.** The `2 * n` bytes at `dst` are left holding `hex` of the `n` bytes at `src`, and
nothing else changes. Neither range wraps around `2^64`, and they do not overlap. -/
theorem writeHex_spec (dst src n : UInt64) (s s' : SvmState)
    (hd : dst.toNat + 2 * n.toNat ≤ 2 ^ 64) (hs : src.toNat + n.toNat ≤ 2 ^ 64)
    (hdis : src.toNat + n.toNat ≤ dst.toNat ∨ dst.toNat + 2 * n.toNat ≤ src.toNat)
    (h : writeHex dst src n s = .ok () s') :
    s'.readBytes dst (2 * n.toNat) = hex (s.readBytes src n.toNat) ∧
    (∀ x : UInt64, (x.toNat < dst.toNat ∨ dst.toNat + 2 * n.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp := by
  obtain ⟨h1, _, h3, h4⟩ := writeHex_gen n.toNat dst src n s s' rfl hd h
  exact ⟨h4 hs hdis, h3, h1⟩

/-- It always runs, so the above is never about nothing. -/
theorem writeHex_runs : ∀ (k : Nat) (dst src n : UInt64) (s : SvmState), n.toNat = k →
    ∃ s', writeHex dst src n s = .ok () s' := by
  intro k
  induction k with
  | zero =>
    intro dst src n s hk
    have hn : n = 0 := UInt64.toNat_inj.mp hk
    rw [writeHex]
    simp only [hn, ↓reduceDIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro dst src n s hk
    have hn : n ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hn1 : (n - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [writeHex]
    simp only [hn, ↓reduceDIte, Bind.bind, SolanaM.bind, loadU8, rawLoadU8, storeU8, rawStoreU8]
    exact ih _ _ _ _ hn1

/-! ## `isReceiptKey` -/

theorem writeBytes_sp (s : SvmState) (a : UInt64) (bs : List UInt8) :
    (s.writeBytes a bs).stackSp = s.stackSp ∧ (s.writeBytes a bs).cpiHandler = s.cpiHandler := by
  induction bs generalizing s a with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih => exact ih (s.writeU8 a b) (a + 1)

/-- The hash that succeeds writes the 32 bytes of the digest, and they are lean-svm's SHA-256 of the
slices it was given. -/
theorem sha256_ok {vals n res rc : UInt64} {s s' : SvmState} (h : sha256 vals n res s = .ok rc s')
    (hrc : rc = 0) (hres : res.toNat + 32 ≤ 2 ^ 64) :
    Touch s s' res.toNat (res.toNat + 32) ∧
    s'.readBytes res 32 = Sha256.hash (s.readSliceVec vals n.toNat) := by
  subst hrc
  have hlen := Sha256.hash_length (s.readSliceVec vals n.toNat)
  unfold sha256 sysSha256 at h
  split at h
  · injection h with h1 h2
    exact absurd h1 (by decide)
  · dsimp only at h
    cases h
    refine ⟨⟨(writeBytes_sp _ _ _).1, (writeBytes_sp _ _ _).2, fun x hx =>
      SvmState.writeBytes_mem_outside _ _ _ x (by rw [hlen]; exact hres) (by rw [hlen]; omega)⟩, ?_⟩
    have := SvmState.readBytes_writeBytes_same s res _ (by rw [hlen]; exact hres)
    rwa [hlen] at this

/-- The `k` bytes at `p` do not wrap around `2^64`, and are none of the 112 bytes of stack below the
stack pointer, which `isReceiptKey` takes. -/
def OffStack (s : SvmState) (p : Ptr) (k : Nat) : Prop :=
  p.toNat + k ≤ 2 ^ 64 ∧ (p.toNat + k ≤ s.stackSp.toNat - 112 ∨ s.stackSp.toNat ≤ p.toNat)

/-- From `s` to `s'` the 112 bytes of stack below the stack pointer were taken, and nothing but they
changed: not the rest of memory, and not the model of the other programs. -/
structure TookStack (s s' : SvmState) : Prop where
  sp : s'.stackSp.toNat + 112 = s.stackSp.toNat
  handler : s'.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 112 ∨ s.stackSp.toNat ≤ x.toNat) →
    s'.mem x = s.mem x

/-- Bytes off the stack are read the same after. -/
theorem TookStack.readBytes {s s' : SvmState} (T : TookStack s s') {p : Ptr} {k : Nat}
    (h : OffStack s p k) : s'.readBytes p k = s.readBytes p k :=
  readBytes_eq_of_mem_eq h.1 fun x h1 h2 => T.frame x (by have := h.2; omega)

/-- Everything `isReceiptKey` does: it takes 112 bytes of stack and changes nothing else; and if it
says yes, the address at `key` is the hash. -/
theorem isReceiptKey_run {key base drop owner : Ptr} {b : Bool} {s s' : SvmState}
    (h : isReceiptKey key base drop owner s = .ok b s') (hsp : 112 ≤ s.stackSp.toNat) :
    TookStack s s' ∧
    (OffStack s key 32 → OffStack s base 32 → OffStack s drop 16 → OffStack s owner 32 → b = true →
      s.readBytes key 32 =
        Sha256.hash (s.readBytes base 32 ++ hex (s.readBytes drop 16) ++ s.readBytes owner 32)) := by
  unfold isReceiptKey at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 112) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : buf.toNat + 112 ≤ 2 ^ 64 := by omega
  -- the seed
  obtain ⟨_, s2, hw, h⟩ := bind_ok h
  obtain ⟨g1, g2, g3, g4⟩ := writeHex_gen 16 buf drop 16 s1 s2 rfl (by omega) hw
  clear hw
  have W : Touch s1 s2 buf.toNat (buf.toNat + 32) := ⟨g1, g2, fun x hx => g3 x (by omega)⟩
  -- the three slices
  obtain ⟨_, t1, w0, h⟩ := bind_ok h
  obtain ⟨_, t2, w1, h⟩ := bind_ok h
  obtain ⟨_, t3, w2, h⟩ := bind_ok h
  obtain ⟨_, t4, w3, h⟩ := bind_ok h
  obtain ⟨_, t5, w4, h⟩ := bind_ok h
  obtain ⟨_, t6, w5, h⟩ := bind_ok h
  have T5 : Touch t5 t6 (buf.toNat + 104) (buf.toNat + 112) := storeU64_touch w5 (by aw) (by aw) hB
  have T4 : Touch t4 t6 (buf.toNat + 96) (buf.toNat + 112) :=
    (storeU64_touch w4 (by aw) (by aw) hB).trans (T5.mono (by omega) (by omega))
  have T3 : Touch t3 t6 (buf.toNat + 88) (buf.toNat + 112) :=
    (storeU64_touch w3 (by aw) (by aw) hB).trans (T4.mono (by omega) (by omega))
  have T2 : Touch t2 t6 (buf.toNat + 80) (buf.toNat + 112) :=
    (storeU64_touch w2 (by aw) (by aw) hB).trans (T3.mono (by omega) (by omega))
  have T1 : Touch t1 t6 (buf.toNat + 72) (buf.toNat + 112) :=
    (storeU64_touch w1 (by aw) (by aw) hB).trans (T2.mono (by omega) (by omega))
  have T0 : Touch s2 t6 (buf.toNat + 64) (buf.toNat + 112) :=
    (storeU64_touch w0 (by aw) (by aw) hB).trans (T1.mono (by omega) (by omega))
  have r0 : t6.readU64 (buf + 64 + 0) = base :=
    (T1.readU64 (a := buf + 64 + 0) (by aw) (by aw)).trans (storeU64_read w0 (by aw))
  have r1 : t6.readU64 (buf + 64 + 8) = 32 :=
    (T2.readU64 (a := buf + 64 + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  have r2 : t6.readU64 (buf + 64 + 16) = buf :=
    (T3.readU64 (a := buf + 64 + 16) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  have r3 : t6.readU64 (buf + 64 + 24) = 32 :=
    (T4.readU64 (a := buf + 64 + 24) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  have r4 : t6.readU64 (buf + 64 + 32) = owner :=
    (T5.readU64 (a := buf + 64 + 32) (by aw) (by aw)).trans (storeU64_read w4 (by aw))
  have r5 : t6.readU64 (buf + 64 + 40) = 32 := storeU64_read w5 (by aw)
  clear w0 w1 w2 w3 w4 w5 T1 T2 T3 T4 T5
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
  have R : Touch s1 s3 buf.toNat (buf.toNat + 112) :=
    ((W.mono (by omega) (by omega)).trans (T0.mono (by omega) (by omega))).trans
      (H.mono (by omega) (by omega))
  have TS : TookStack s s3 :=
    ⟨by rw [R.sp, hsp1]; exact hb, R.handler.trans hh1,
      fun x hx => (R.frame x (by omega)).trans (by rw [hmem1])⟩
  refine ⟨TS, fun hk hbase hdrop hown hyes => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk
  obtain ⟨hb1, hb2⟩ := hbase
  obtain ⟨hd1, hd2⟩ := hdrop
  obtain ⟨ho1, ho2⟩ := hown
  -- what was hashed
  have hseed : t6.readBytes buf 32 = hex (s.readBytes drop 16) := by
    have e : s1.readBytes drop 16 = s.readBytes drop 16 := readBytes_congr fun i _ => by rw [hmem1]
    rw [← e, ← g4 (by omega) (by omega)]
    exact readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => T0.frame x (by omega)
  have hpre : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 112 ≤ x.toNat) → t6.mem x = s.mem x :=
    fun x hx => (T0.frame x (by omega)).trans ((W.frame x (by omega)).trans (by rw [hmem1]))
  have hbaseb : t6.readBytes base 32 = s.readBytes base 32 :=
    readBytes_eq_of_mem_eq hb1 fun x h1 h2 => hpre x (by omega)
  have hownb : t6.readBytes owner 32 = s.readBytes owner 32 :=
    readBytes_eq_of_mem_eq ho1 fun x h1 h2 => hpre x (by omega)
  have a1 : buf + 64 + 16 + 8 = buf + 64 + 24 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have a2 : buf + 64 + 16 + 16 = buf + 64 + 32 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have a3 : buf + 64 + 32 + 8 = buf + 64 + 40 := by rw [UInt64.add_assoc (buf + 64)]; rfl
  have a0 : buf + 64 + 0 = buf + 64 := UInt64.add_zero _
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have hmsg : t6.readSliceVec (buf + 64) (3 : UInt64).toNat
      = s.readBytes base 32 ++ hex (s.readBytes drop 16) ++ s.readBytes owner 32 := by
    rw [a0] at r0
    show t6.readSliceVec (buf + 64) 3 = _
    simp only [SvmState.readSliceVec, a1, a2, a3, r0, r1, r2, r3, r4, r5, n32, hbaseb, hseed, hownb,
      List.append_nil, List.append_assoc]
  rw [hmsg] at hdigest
  rw [← hdigest, sameKey_bytes (hsame hyes)]
  exact (TS.readBytes ⟨hk1, hk2⟩).symm

/-- **`isReceiptKey` changes only its own stack**: the 112 bytes below the stack pointer, whatever it
is asked and whatever it answers. -/
theorem isReceiptKey_frame {key base drop owner : Ptr} {b : Bool} {s s' : SvmState}
    (h : isReceiptKey key base drop owner s = .ok b s') (hsp : 112 ≤ s.stackSp.toNat) :
    TookStack s s' :=
  (isReceiptKey_run h hsp).1

/-- **`isReceiptKey`.** If it says yes, the 32 bytes at `key` are the SHA-256 of the 32 bytes at
`base`, the first 16 bytes at `drop` in hexadecimal, and the 32 bytes at `owner`, one after the other:
the address Solana's System program derives from that base, that seed and that owner. Only the 112
bytes of stack it takes change, and the stack pointer goes down by 112.

The hypotheses: there are 112 bytes of stack to take, and the four regions do not wrap around `2^64`
and are outside those 112 bytes. -/
theorem isReceiptKey_ok {key base drop owner : Ptr} {b : Bool} {s s' : SvmState}
    (h : isReceiptKey key base drop owner s = .ok b s') (hsp : 112 ≤ s.stackSp.toNat)
    (hkey : OffStack s key 32) (hbase : OffStack s base 32) (hdrop : OffStack s drop 16)
    (howner : OffStack s owner 32) (hb : b = true) :
    s.readBytes key 32 =
      Sha256.hash (s.readBytes base 32 ++ hex (s.readBytes drop 16) ++ s.readBytes owner 32) ∧
    s'.stackSp.toNat + 112 = s.stackSp.toNat ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 112 ∨ s.stackSp.toNat ≤ x.toNat) →
      s'.mem x = s.mem x) := by
  obtain ⟨T, hhash⟩ := isReceiptKey_run h hsp
  exact ⟨hhash hkey hbase hdrop howner hb, T.sp, T.frame⟩

/-! ## A receipt, checked -/

/-- Everything a receipt was checked for: `receipt` is the receipt of `buyer` for `drop`, of the
program at `progId`, and it counts `count`. -/
structure ReceiptChecked (s : SvmState) (receipt buyer drop : AccountView) (progId : Ptr)
    (count : UInt64) : Prop where
  /-- the claim may write to it -/
  writable : Writable s receipt
  /-- it is this program's, so only this program can write its data -/
  owned : SameKey s (AccountView.ownerPtr receipt) progId
  /-- it is of a receipt's size, 8 bytes -/
  size : s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize
  /-- the count is what its data holds -/
  count : s.readU64 (AccountView.dataPtr receipt) = count
  /-- its address is the one derived from the buyer's, the drop's (the first 16 bytes of it, in
  hexadecimal, as the seed) and the program's: the SHA-256 of the three, one after the other -/
  address : s.readBytes (AccountView.keyPtr receipt) 32 =
    Sha256.hash (s.readBytes (AccountView.keyPtr buyer) 32 ++
      hex (s.readBytes (AccountView.keyPtr drop) 16) ++ s.readBytes progId 32)

/-- `receiptCount`, step by step: the checks that only read, the count, and the check of the address,
which said yes. -/
theorem receiptCount_run {receipt buyer drop : AccountView} {progId : Ptr} {count : UInt64}
    {s s' : SvmState} (h : receiptCount receipt buyer drop progId s = .ok count s') :
    Writable s receipt ∧ SameKey s (AccountView.ownerPtr receipt) progId ∧
    s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize ∧
    s.readU64 (AccountView.dataPtr receipt) = count ∧
    isReceiptKey (AccountView.keyPtr receipt) (AccountView.keyPtr buyer) (AccountView.keyPtr drop)
      progId s = .ok true s' := by
  unfold receiptCount at h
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
  obtain ⟨cnt, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨yes, s2, hkey, h⟩ := bind_ok h
  obtain ⟨_, s3, hreq, h⟩ := bind_ok h
  obtain ⟨hyes, rfl⟩ := require_ok' hreq
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  subst hyes
  rw [UInt64.add_zero]
  exact ⟨by simpa [Writable] using hw, hown ho, by simpa using hlen, rfl, hkey⟩

/-- **`receiptCount` changes only its own stack.** -/
theorem receiptCount_frame {receipt buyer drop : AccountView} {progId : Ptr} {count : UInt64}
    {s s' : SvmState} (h : receiptCount receipt buyer drop progId s = .ok count s')
    (hsp : 112 ≤ s.stackSp.toNat) : TookStack s s' :=
  isReceiptKey_frame (receiptCount_run h).2.2.2.2 hsp

/-- **`receiptCount`.** A receipt that passes is writable, this program's, 8 bytes, and at the
address derived from the buyer, the drop and the program; and the count returned is the one its data
holds. The addresses hashed and the one compared are off the 112 bytes of stack the check takes. -/
theorem receiptCount_ok {receipt buyer drop : AccountView} {progId : Ptr} {count : UInt64}
    {s s' : SvmState} (h : receiptCount receipt buyer drop progId s = .ok count s')
    (hsp : 112 ≤ s.stackSp.toNat)
    (hreceipt : OffStack s (AccountView.keyPtr receipt) 32)
    (hbuyer : OffStack s (AccountView.keyPtr buyer) 32)
    (hdrop : OffStack s (AccountView.keyPtr drop) 16)
    (hprog : OffStack s progId 32) :
    ReceiptChecked s receipt buyer drop progId count ∧ TookStack s s' := by
  obtain ⟨hw, ho, hl, hc, hk⟩ := receiptCount_run h
  obtain ⟨T, hhash⟩ := isReceiptKey_run hk hsp
  exact ⟨⟨hw, ho, hl, hc, hhash hreceipt hbuyer hdrop hprog rfl⟩, T⟩

/-! ## The rule -/

/-- `walletRule`, step by step. On a drop with no limit: eight accounts and one for each of its other
treasuries (`others`), and up to four more (a claim's new assets past its first), nothing to write,
nothing changed, and the treasuries' entries to follow Core's. On a drop with one: nine and one for
each of the others, and up to four more, the ninth a full entry that `receiptCount` passes, its count
below the limit, to be written to its data that count and one more, and the treasuries' entries to
follow the receipt's. -/
theorem walletRule_run {c : ClaimAccounts} {prev : AccountView} {n limit others : UInt64} {progId : Ptr}
    {r : Ptr × UInt64 × AccountView}
    {s s' : SvmState} (h : walletRule c prev n progId limit others s = .ok r s') :
    (limit = 0 ∧ (8 + others ≤ n ∧ n ≤ 8 + others + 4) ∧ r = (0, 0, prev) ∧ s' = s) ∨
    (∃ receipt count, limit ≠ 0 ∧ (9 + others ≤ n ∧ n ≤ 9 + others + 4) ∧ Follows s prev receipt ∧
      Full s receipt ∧ receiptCount receipt c.buyer c.drop progId s = .ok count s' ∧
      count.toNat < limit.toNat ∧ r = (AccountView.dataPtr receipt, count + 1, receipt) ∧
      (count + 1).toNat = count.toNat + 1) := by
  unfold walletRule at h
  by_cases hl : limit = 0
  · have hl' : (limit == 0) = true := by simpa using hl
    rw [ite_eq_left hl'] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hn, rfl⟩ := require_ok' h1
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    exact Or.inl ⟨hl, by simpa [maxPerClaim] using hn, rfl, rfl⟩
  · have hl' : ¬ (limit == 0) = true := by simpa using hl
    rw [ite_eq_right hl'] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hn, rfl⟩ := require_ok' h1
    obtain ⟨receipt, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hfol, hfull⟩ := nextDistinct_ok h1
    obtain ⟨count, s2, hrc, h⟩ := bind_ok h
    obtain ⟨newCount, s3, hstep, h⟩ := bind_ok h
    obtain ⟨-, hnew, hle, hst⟩ := receiptStep_ok _ _ _ _ _ hstep
    obtain rfl := hst.symm
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hlim := limit.toNat_lt
    have hadd : (count + 1).toNat = count.toNat + 1 := by
      rw [UInt64.toNat_add, h1nat]; exact Nat.mod_eq_of_lt (by omega)
    have hnc : newCount = count + 1 := UInt64.toNat_inj.mp (by rw [hnew, hadd])
    subst hnc
    exact Or.inr ⟨receipt, count, hl, by simpa [maxPerClaim] using hn, hfol, hfull, hrc, by omega, rfl,
      hadd⟩

/-- **`walletRule` changes only the stack**, and no more of it than the 112 bytes below the stack
pointer. -/
theorem walletRule_frame {c : ClaimAccounts} {prev : AccountView} {n limit others : UInt64} {progId : Ptr}
    {r : Ptr × UInt64 × AccountView}
    {s s' : SvmState} (h : walletRule c prev n progId limit others s = .ok r s')
    (hsp : 112 ≤ s.stackSp.toNat) :
    s'.cpiHandler = s.cpiHandler ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 112 ∧
    (∀ x : UInt64, (x.toNat < s.stackSp.toNat - 112 ∨ s.stackSp.toNat ≤ x.toNat) →
      s'.mem x = s.mem x) := by
  rcases walletRule_run h with ⟨_, _, _, rfl⟩ | ⟨receipt, count, _, _, _, _, hrc, _⟩
  · exact ⟨rfl, Nat.le_refl _, by omega, fun _ _ => rfl⟩
  · have T := receiptCount_frame hrc hsp
    have := T.sp
    exact ⟨T.handler, by omega, by omega, T.frame⟩

/-- What is assumed of the machine a claim runs on, for the check of a receipt's address: there are
112 bytes of stack to take, and the addresses that are hashed and compared (the buyer's, the drop's,
the program's, and that of whatever entry follows `prev` in the input (Core's, or on a drop of
pictures the Instructions sysvar's), which is the receipt when there is one) are `OffStack`. -/
structure ReceiptSetting (s : SvmState) (c : ClaimAccounts) (prev : AccountView) (progId : Ptr) :
    Prop where
  room : 112 ≤ s.stackSp.toNat
  buyer : OffStack s (AccountView.keyPtr c.buyer) 32
  drop : OffStack s (AccountView.keyPtr c.drop) 16
  program : OffStack s progId 32
  receipt : ∀ receipt, Follows s prev receipt → OffStack s (AccountView.keyPtr receipt) 32

/-- **The limit per wallet, as a claim applies it.** If `walletRule` passes, then either the drop has
no limit, the claim has its eight accounts and one for each of the drop's `others` treasuries, and up
to four more (the new assets of a claim of more than one NFT), there is nothing to write, nothing
changed, and the entry the other treasuries follow is Core's; or it has one, the claim has nine
accounts and one for each of the others, and up to four more, the ninth is a full entry of the input
following Metaplex Core's, it is the buyer's receipt for this drop (`ReceiptChecked`), the count in it
is below the limit, what the claim is told to write to its data is that count and one more, and the
entry the other treasuries follow is the receipt's. -/
theorem walletRule_ok {c : ClaimAccounts} {prev : AccountView} {n limit others : UInt64} {progId : Ptr}
    {r : Ptr × UInt64 × AccountView}
    {s s' : SvmState} (h : walletRule c prev n progId limit others s = .ok r s')
    (hs : ReceiptSetting s c prev progId) :
    (limit = 0 ∧ (8 + others ≤ n ∧ n ≤ 8 + others + 4) ∧ r = (0, 0, prev) ∧ s' = s) ∨
    (∃ receipt count, limit ≠ 0 ∧ (9 + others ≤ n ∧ n ≤ 9 + others + 4) ∧ Follows s prev receipt ∧
      Full s receipt ∧ ReceiptChecked s receipt c.buyer c.drop progId count ∧
      count.toNat < limit.toNat ∧ r = (AccountView.dataPtr receipt, count + 1, receipt) ∧
      (count + 1).toNat = count.toNat + 1 ∧ TookStack s s') := by
  rcases walletRule_run h with h0 | ⟨receipt, count, hl, hn, hfol, hfull, hrc, hlt, hr, hadd⟩
  · exact Or.inl h0
  · obtain ⟨hchecked, T⟩ :=
      receiptCount_ok hrc hs.room (hs.receipt receipt hfol) hs.buyer hs.drop hs.program
    exact Or.inr ⟨receipt, count, hl, hn, hfol, hfull, hchecked, hlt, hr, hadd, T⟩

end LeanDrop.VerifyReceipts
