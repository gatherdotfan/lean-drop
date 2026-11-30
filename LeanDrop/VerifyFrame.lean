import LeanDrop.VerifyWrites
import LeanDrop.VerifyNames

/-!
# The rest of the drop's account, verified

`LeanDrop.VerifyWrites` proves what a claim leaves in the drop account's `minted` and `collected`.
This file proves that a claim leaves the rest of the account's data as it was: the cap, the price,
the treasury, the collection, the two prefixes and their lengths, the bump.

`claim` itself writes to the drop's account only at those two counts. But between reading them and
writing them it calls two other programs (`payAndMint`): the System program, to pay the treasury, and
Metaplex Core, to create the NFT. In lean-svm's machine a call may change memory, within the bound the
runtime enforces (`cpiAddrWritable`): only bytes of the accounts the call was given, and of each only
its lamports, its owner, the length of its data, and its data with the 10240 bytes it may grow by.
The drop's account is given to neither call. The accounts of an instruction lie one after another in
its input, each with those 10240 spare bytes after its data, so the bound keeps a callee inside the
accounts it was given and out of the drop's.

* `coreCreateSigned_keeps`: the call to Metaplex Core changes no byte that is outside its own 576
  bytes of stack and clear of the six accounts it passes. Nothing is assumed of what Core does: the
  theorem is about every `cpiHandler`.
* `mint_keeps`, `payAndMint_free_keeps_drop`: so a free claim, which pays nothing and makes that one
  call, keeps all 272 bytes of the drop's data.
* `systemTransfer_run`: the payment changes only its own 200 bytes of stack and the lamports of the
  payer and the payee. This is about lean-svm's model of the System program (`SystemModelled`).
* `payAndMint_keeps_drop`: the two calls together keep all 272 bytes of the drop's data.
* `claim_keeps_the_rest`: a claim that goes through changes no byte of the drop's data outside
  `minted` and `collected`.

## What is assumed

`ClaimChecked`, which every claim that goes through has passed (`claimAccounts_ok`), and `Setting`:
no account's data is longer than Solana's 10 MiB; the input is below `2^48` and the stack below the
input, with 1072 bytes to take; and the drop's two prefixes are no longer than a drop opens with
(`createData` is given 224 bytes for the instruction's data, which those lengths fit).

`SystemModelled`, for a claim that pays: a call to the System program does what lean-svm's
`defaultCpiHandler` says. It is needed because the bound above lets a callee rewrite the length of
an account it was given, and the buyer is given to both calls: a System program that made the
buyer's data out to be huge would move the bound on what Core may write. lean-svm's transfer changes
two balances. Of Metaplex Core, and of any program but the System program, nothing is assumed.

## What these do not say

They are about lean-svm's model of the runtime's bound on a callee, not about the runtime. They say
nothing of what the calls do to the other seven accounts. And that the drop's prefixes are as short
as a drop opens with is assumed of the account here; `openDrop` writes them so and, by these
theorems, no claim changes them, but that chain is not put together as one theorem.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyFrame

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyWrites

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

/-! ## The structures a call is given -/

theorem writeMeta_touch {p A : UInt64} {w sg : UInt8} {s s' : SvmState} {u : Unit}
    (h : writeMeta p A w sg s = .ok u s') {n lo hi : Nat} (hp : p.toNat = n) (h1 : lo ≤ n)
    (h2 : n + 16 ≤ hi) (h3 : hi ≤ 2 ^ 64) : Touch s s' lo hi := by
  unfold writeMeta at h
  obtain ⟨_, s1, w1, h⟩ := bind_ok h
  obtain ⟨_, s2, w2, h⟩ := bind_ok h
  exact ((storeU64_touch w1 (by aw) (by aw) h3).trans (storeU8_touch w2 (by aw) (by aw))).trans
    (storeU8_touch h (by aw) (by aw))

/-- The `SolAccountInfo` at `q` (whose address is `n`) says of account `A` what the runtime's bound
on a callee's writes goes by: where its lamports, its data and its owner are, and that its data is
`L` bytes long. -/
structure InfoAt (t : SvmState) (q : UInt64) (n : Nat) (A L : UInt64) : Prop where
  pos : q.toNat = n
  lamports : t.readU64 (q + 8) = A + 72
  len : t.readU64 (q + 16) = L
  data : t.readU64 (q + 24) = A + 88
  owner : t.readU64 (q + 32) = A + 40

/-- It still does after writes elsewhere. -/
theorem InfoAt.push {t t' : SvmState} {q A L : UInt64} {n lo hi : Nat} (h : InfoAt t q n A L)
    (T : Touch t t' lo hi) (hn : n + 56 ≤ 2 ^ 64) (hd : hi ≤ n ∨ n + 56 ≤ lo) :
    InfoAt t' q n A L := by
  have hp := h.pos
  exact ⟨hp, (T.readU64 (a := q + 8) (by aw) (by aw)).trans h.lamports,
    (T.readU64 (a := q + 16) (by aw) (by aw)).trans h.len,
    (T.readU64 (a := q + 24) (by aw) (by aw)).trans h.data,
    (T.readU64 (a := q + 32) (by aw) (by aw)).trans h.owner⟩

/-- `writeAccountInfo` writes only the 56 bytes at `q`, and leaves there the account's addresses and
the length of its data as the account's entry has it. -/
theorem writeAccountInfo_run {q A : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeAccountInfo q A s = .ok u s') (hq : q.toNat = n) (hn : n + 56 ≤ 2 ^ 64) :
    Touch s s' n (n + 56) ∧ InfoAt s' q n A (s.readU64 (A + ABI.accDataLenOffset)) := by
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
  have T6 : Touch s6 s' (n + 40) (n + 56) :=
    (((storeU64_touch w6 (by aw) (by aw) hn).trans (storeU8_touch w7 (by aw) (by aw))).trans
      (storeU8_touch w8 (by aw) (by aw))).trans (storeU8_touch h (by aw) (by aw))
  have T5 : Touch s5 s' (n + 32) (n + 56) :=
    (storeU64_touch w5 (by aw) (by aw) hn).trans (T6.mono (by omega) (by omega))
  have T4 : Touch s4 s' (n + 24) (n + 56) :=
    (storeU64_touch w4 (by aw) (by aw) hn).trans (T5.mono (by omega) (by omega))
  have T3 : Touch s3 s' (n + 16) (n + 56) :=
    (storeU64_touch w3 (by aw) (by aw) hn).trans (T4.mono (by omega) (by omega))
  have T2 : Touch s2 s' (n + 8) (n + 56) :=
    (storeU64_touch w2 (by aw) (by aw) hn).trans (T3.mono (by omega) (by omega))
  have T1 : Touch s s' n (n + 56) :=
    (storeU64_touch w1 (by aw) (by aw) hn).trans (T2.mono (by omega) (by omega))
  refine ⟨T1, hq, ?_, ?_, ?_, ?_⟩
  · exact (T3.readU64 (a := q + 8) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  · exact (T4.readU64 (a := q + 16) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  · exact (T5.readU64 (a := q + 24) (by aw) (by aw)).trans (storeU64_read w4 (by aw))
  · exact (T6.readU64 (a := q + 32) (by aw) (by aw)).trans (storeU64_read w5 (by aw))

/-- `writeInstruction` writes only the 40 bytes at `p`, and leaves there the address of the program
called and of the instruction's data. -/
theorem writeInstruction_run {p k m nm dp dl : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeInstruction p k m nm dp dl s = .ok u s') (hp : p.toNat = n) (hn : n + 40 ≤ 2 ^ 64) :
    Touch s s' n (n + 40) ∧ s'.readU64 (p + 0) = k ∧ s'.readU64 (p + 24) = dp := by
  unfold writeInstruction at h
  obtain ⟨_, s1, w1, h⟩ := bind_ok h
  obtain ⟨_, s2, w2, h⟩ := bind_ok h
  obtain ⟨_, s3, w3, h⟩ := bind_ok h
  obtain ⟨_, s4, w4, h⟩ := bind_ok h
  have T5 : Touch s4 s' (n + 32) (n + 40) := storeU64_touch h (by aw) (by aw) hn
  have T2 : Touch s1 s' (n + 8) (n + 40) :=
    (((storeU64_touch w2 (by aw) (by aw) hn).trans (storeU64_touch w3 (by aw) (by aw) hn)).trans
      (storeU64_touch w4 (by aw) (by aw) hn)).trans (T5.mono (by omega) (by omega))
  refine ⟨(storeU64_touch w1 (by aw) (by aw) hn).trans (T2.mono (by omega) (by omega)), ?_, ?_⟩
  · exact (T2.readU64 (a := p + 0) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  · exact (T5.readU64 (a := p + 24) (by aw) (by aw)).trans (storeU64_read w4 (by aw))

/-! ## What a call may write -/

/-- `a - p < n` on 64-bit addresses, when `[p, p + n)` does not wrap: `a` is in that range. -/
theorem sub_lt_range {a p n : UInt64} (h : a - p < n) (hw : p.toNat + n.toNat ≤ 2 ^ 64) :
    p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n.toNat := by
  have h' := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub] at h'
  have := a.toNat_lt
  have := p.toNat_lt
  omega

/-- However long a callee says an account's data has become, the runtime lets it write at most
10240 bytes past the length the account had. -/
theorem maxLen_le (newLen L : UInt64) (hL : L.toNat + 10240 < 2 ^ 64) :
    (if newLen > L then (if newLen ≤ L + 10240 then newLen else L + 10240) else L).toNat
      ≤ L.toNat + 10240 := by
  have e : (L + 10240).toNat = L.toNat + 10240 := by aw
  split
  · split
    · next h => have := UInt64.le_iff_toNat_le.mp h; omega
    · omega
  · omega

/-- One `SolAccountInfo`, as the runtime decodes it. -/
def infoOf (mem : UInt64 → UInt8) (q : UInt64) : CpiAccountInfo :=
  { infoPtr     := q
    keyPtr      := memReadU64 mem q
    lamportsPtr := memReadU64 mem (q + 8)
    dataLen     := memReadU64 mem (q + 16)
    dataPtr     := memReadU64 mem (q + 24)
    ownerPtr    := memReadU64 mem (q + 32)
    isSigner    := mem (q + 48) != 0
    isWritable  := mem (q + 49) != 0 }

/-- The bytes a callee may write of an account it was given are within the account's own: its
lamports, owner, length and data, `[A + 40, A + 88 + len + 10240)`, and 8 bytes of the
`SolAccountInfo` itself. A byte in neither is not writable, whatever the account's flags and whatever
the callee proposes. -/
theorem cpiAccountWritable_false (pm : UInt64 → UInt8) (info : CpiAccountInfo) (A x : UInt64)
    (hl : info.lamportsPtr = A + 72) (hd : info.dataPtr = A + 88) (ho : info.ownerPtr = A + 40)
    (hi : info.infoPtr.toNat + 56 ≤ 2 ^ 64)
    (hix : x.toNat < info.infoPtr.toNat ∨ info.infoPtr.toNat + 56 ≤ x.toNat)
    (hA : A.toNat + 88 + info.dataLen.toNat + 10240 ≤ 2 ^ 64)
    (hx : x.toNat < A.toNat + 40 ∨ A.toNat + 88 + info.dataLen.toNat + 10240 ≤ x.toNat) :
    cpiAccountWritable pm info x = false := by
  have hm := maxLen_le (memReadU64 pm (info.infoPtr + 16)) info.dataLen (by omega)
  unfold cpiAccountWritable
  split
  · rfl
  · simp only [hl, hd, ho, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by revert hm; aw)
      revert this hm; aw

theorem cpiAddrWritable_cons (pm : UInt64 → UInt8) (info : CpiAccountInfo)
    (rest : List CpiAccountInfo) (x : UInt64) :
    cpiAddrWritable pm (info :: rest) x
      = (cpiAccountWritable pm info x || cpiAddrWritable pm rest x) := rfl

/-- A byte that none of six accounts makes writable is not writable. -/
theorem six_not_writable (pm mem : UInt64 → UInt8) (q x : UInt64)
    (h0 : cpiAccountWritable pm (infoOf mem q) x = false)
    (h1 : cpiAccountWritable pm (infoOf mem (q + 56)) x = false)
    (h2 : cpiAccountWritable pm (infoOf mem (q + 56 + 56)) x = false)
    (h3 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56)) x = false)
    (h4 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56 + 56)) x = false)
    (h5 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56 + 56 + 56)) x = false) :
    cpiAddrWritable pm (decodeCpiInfos mem q 6) x = false := by
  show cpiAddrWritable pm (infoOf mem q :: infoOf mem (q + 56) :: infoOf mem (q + 56 + 56) ::
    infoOf mem (q + 56 + 56 + 56) :: infoOf mem (q + 56 + 56 + 56 + 56) ::
    infoOf mem (q + 56 + 56 + 56 + 56 + 56) :: []) x = false
  simp only [cpiAddrWritable_cons, h0, h1, h2, h3, h4, h5, Bool.false_or]
  rfl

/-- What `InfoAt` says of an account is enough: a byte outside the `SolAccountInfo` and outside
`[A + 40, A + 88 + L + 10240)` is not writable through it. -/
theorem InfoAt.not_writable {t : SvmState} {q A L : UInt64} {n : Nat} (hI : InfoAt t q n A L)
    (pm : UInt64 → UInt8) (x : UInt64) (hn : n + 56 ≤ 2 ^ 64)
    (hqx : x.toNat < n ∨ n + 56 ≤ x.toNat)
    (hA : A.toNat + 88 + L.toNat + 10240 ≤ 2 ^ 64)
    (hx : x.toNat < A.toNat + 40 ∨ A.toNat + 88 + L.toNat + 10240 ≤ x.toNat) :
    cpiAccountWritable pm (infoOf t.mem q) x = false := by
  have hp := hI.pos
  have hlen : (infoOf t.mem q).dataLen = L := hI.len
  exact cpiAccountWritable_false pm (infoOf t.mem q) A x hI.lamports hI.data hI.owner
    (by show q.toNat + 56 ≤ 2 ^ 64; omega) (by show x.toNat < q.toNat ∨ q.toNat + 56 ≤ x.toNat; omega)
    (by rw [hlen]; exact hA) (by rw [hlen]; exact hx)

theorem readU64_of_mem_eq {s t : SvmState} (h : s.mem = t.mem) (a : UInt64) :
    s.readU64 a = t.readU64 a := by
  simp only [SvmState.readU64, SvmState.readU32, h]

/-! ## The call to Metaplex Core -/

/-- Byte `x` is none of those a callee given account `A` may write: `A`'s lamports, owner, the length
of its data and its data with the 10240 bytes it may grow by, which are `[A + 40, A + 88 + len +
10240)`, `len` being the length `A`'s entry gives. That range does not wrap around `2^64`, and the
length is not kept in the stack range `[lo, hi)`. -/
structure Clear (s : SvmState) (lo hi : Nat) (A x : UInt64) : Prop where
  nowrap : A.toNat + 88 + (s.readU64 (A + ABI.accDataLenOffset)).toNat + 10240 ≤ 2 ^ 64
  entry : hi ≤ A.toNat + 80 ∨ A.toNat + 88 ≤ lo
  out : x.toNat < A.toNat + 40 ∨
    A.toNat + 88 + (s.readU64 (A + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat

/-- The `SolAccountInfo` written in the buffer `[b, b + 576)` for an account clear of `x` does not
make `x` writable. -/
theorem info_clear {s s1 t t' : SvmState} {q A x : UInt64} {n b : Nat}
    (hI : InfoAt t' q n A (t.readU64 (A + ABI.accDataLenOffset)))
    (hmem : s1.mem = s.mem) (R : Touch s1 t b (b + 576))
    (hc : Clear s b (b + 576) A x) (hn : b ≤ n ∧ n + 56 ≤ b + 576 ∧ b + 576 ≤ 2 ^ 64)
    (hx : x.toNat < b ∨ b + 576 ≤ x.toNat) (pm : UInt64 → UInt8) :
    cpiAccountWritable pm (infoOf t'.mem q) x = false := by
  have hnw := hc.nowrap
  have hen := hc.entry
  have hout := hc.out
  have hlen : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    (R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _)
  rw [hlen] at hI
  exact hI.not_writable pm x (by omega) (by omega) hnw hout

/-- **The call to Metaplex Core changes no byte that is outside its own 576 bytes of stack and clear
of the six accounts it passes**, whatever Core does: this is for any model of the programs called.
The six accounts are the ones whose addresses are at `accs`. -/
theorem coreCreateSigned_keeps {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreCreateSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 576 ≤ s.stackSp.toNat) (x : UInt64)
    (hx : x.toNat < s.stackSp.toNat - 576 ∨ s.stackSp.toNat ≤ x.toNat)
    (hclear : ∀ k ∈ [0, 8, 16, 24, 32, 40],
      Clear s (s.stackSp.toNat - 576) s.stackSp.toNat (s.readU64 (accs + k)) x) :
    s'.mem x = s.mem x := by
  have c0 := hclear 0 (by simp)
  have c8 := hclear 8 (by simp)
  have c16 := hclear 16 (by simp)
  have c24 := hclear 24 (by simp)
  have c32 := hclear 32 (by simp)
  have c40 := hclear 40 (by simp)
  clear hclear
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
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, -, hmem, -⟩ := stackAlloc_ok (k := 576) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : s.stackSp.toNat - 576 = buf.toNat ∧ s.stackSp.toNat = buf.toNat + 576 ∧
      buf.toNat + 576 ≤ 2 ^ 64 := by omega
  obtain ⟨hB1, hB2, hB3⟩ := hB
  rw [hB1, hB2] at c0 c8 c16 c24 c32 c40 hx
  clear hB1 hB2 hb hlt hsp
  -- the eight account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  obtain ⟨_, t7, m7, h⟩ := bind_ok h
  obtain ⟨_, t8, m8, h⟩ := bind_ok h
  have M : Touch s1 t8 buf.toNat (buf.toNat + 576) :=
    (((((((writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) hB3).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m3 (n := buf.toNat + 72) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m5 (n := buf.toNat + 104) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m6 (n := buf.toNat + 120) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m7 (n := buf.toNat + 136) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m8 (n := buf.toNat + 152) (by aw) (by omega) (by omega) hB3)
  clear m1 m2 m3 m4 m5 m6 m7 m8
  -- the six account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_run i0 (n := buf.toNat + 168) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, I1⟩ := writeAccountInfo_run i1 (n := buf.toNat + 224) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, I2⟩ := writeAccountInfo_run i2 (n := buf.toNat + 280) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, I3⟩ := writeAccountInfo_run i3 (n := buf.toNat + 336) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, I4⟩ := writeAccountInfo_run i4 (n := buf.toNat + 392) (by aw) (by omega)
  obtain ⟨_, u6, i5, h⟩ := bind_ok h
  obtain ⟨X5, I5⟩ := writeAccountInfo_run i5 (n := buf.toNat + 448) (by aw) (by omega)
  clear i0 i1 i2 i3 i4 i5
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
  -- every byte outside the buffer is as it was, up to the call
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 576) := M.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 576) := R1.trans (X1.mono (by omega) (by omega))
  have R3 : Touch s1 u3 buf.toNat (buf.toNat + 576) := R2.trans (X2.mono (by omega) (by omega))
  have R4 : Touch s1 u4 buf.toNat (buf.toNat + 576) := R3.trans (X3.mono (by omega) (by omega))
  have R5 : Touch s1 u5 buf.toNat (buf.toNat + 576) := R4.trans (X4.mono (by omega) (by omega))
  have R6 : Touch s1 u6 buf.toNat (buf.toNat + 576) := R5.trans (X5.mono (by omega) (by omega))
  have R : Touch s1 v11 buf.toNat (buf.toNat + 576) :=
    (R6.trans (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  -- each info is still there at the call
  replace I0 := ((((((I0.push X1 (by omega) (by omega)).push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I1 := (((((I1.push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I2 := ((((I2.push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I3 := (((I3.push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I4 := ((I4.push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I5 := (I5.push XI (by omega) (by omega)).push XS (by omega) (by omega)
  clear X0 X1 X2 X3 X4 X5 XI XS
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h
  have hpre : v11.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  refine Eq.trans ?_ hpre
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hinv).2 x ?_
  have e2 : buf + 168 + 56 + 56 = buf + 168 + 112 := by rw [UInt64.add_assoc (buf + 168)]; rfl
  have e3 : buf + 168 + 56 + 56 + 56 = buf + 168 + 168 := by
    rw [e2, UInt64.add_assoc (buf + 168)]; rfl
  have e4 : buf + 168 + 56 + 56 + 56 + 56 = buf + 168 + 224 := by
    rw [e3, UInt64.add_assoc (buf + 168)]; rfl
  have e5 : buf + 168 + 56 + 56 + 56 + 56 + 56 = buf + 168 + 280 := by
    rw [e4, UInt64.add_assoc (buf + 168)]; rfl
  apply six_not_writable
  · exact info_clear I0 hmem M c8 (by omega) hx _
  · exact info_clear I1 hmem R1 c16 (by omega) hx _
  · rw [e2]; exact info_clear I2 hmem R2 c24 (by omega) hx _
  · rw [e3]; exact info_clear I3 hmem R3 c32 (by omega) hx _
  · rw [e4]; exact info_clear I4 hmem R4 c40 (by omega) hx _
  · rw [e5]; exact info_clear I5 hmem R5 c0 (by omega) hx _

/-! ## Minting: the instruction's data, the six accounts, the call -/

theorem Clear.of_len {t t' : SvmState} {lo hi lo' hi' : Nat} {A x : UInt64} (h : Clear t lo hi A x)
    (hlen : t'.readU64 (A + ABI.accDataLenOffset) = t.readU64 (A + ABI.accDataLenOffset))
    (he : hi' ≤ A.toNat + 80 ∨ A.toNat + 88 ≤ lo') : Clear t' lo' hi' A x :=
  ⟨by rw [hlen]; exact h.nowrap, he, by rw [hlen]; exact h.out⟩

/-- **Minting keeps every byte above the stack that is clear of the six accounts Core is given.**
This is `payAndMint` at a price of 0, which is all of it but the payment: the instruction's data
(`createData`), the six accounts, and the call to Metaplex Core, for any model of Core. The stack is
the 872 bytes below the stack pointer; the drop's data is above it and its two prefixes are no longer
than a drop opens with. -/
theorem mint_keeps {c : ClaimAccounts} {number : UInt64} {t s' : SvmState}
    (h : payAndMint c number 0 t = .ok () s')
    (hname : (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ≤ 32)
    (huri : (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128)
    (hsp : 872 ≤ t.stackSp.toNat)
    (hd : t.stackSp.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 272 ≤ 2 ^ 64)
    (x : UInt64) (hx : t.stackSp.toNat ≤ x.toNat)
    (hclear : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      Clear t 0 t.stackSp.toNat A x) :
    s'.mem x = t.mem x := by
  have k0 := hclear c.coreProg (by simp)
  have k1 := hclear c.asset (by simp)
  have k2 := hclear c.collection (by simp)
  have k3 := hclear c.auth (by simp)
  have k4 := hclear c.buyer (by simp)
  have k5 := hclear c.sysProg (by simp)
  clear hclear
  unfold payAndMint at h
  obtain ⟨bump, t0, h0, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := loadU8_ok h0
  clear h0
  have hlt := t.stackSp.toNat_lt
  have e24 : (24 : UInt64).toNat = 24 := rfl
  -- the 224 bytes of the instruction's data
  obtain ⟨data, t1, ha, h⟩ := bind_ok h
  obtain ⟨hdata, hsp1, hmem1, -⟩ := stackAlloc_ok (k := 224) ha (by decide) rfl (by omega)
  clear ha
  obtain ⟨dataLen, t2, hcd, h⟩ := bind_ok h
  obtain ⟨-, -, -, hsp2, hmem2⟩ := VerifyNames.createData_run data (AccountView.dataPtr c.drop)
    number dataLen t1 t2
    (by show (t1.mem _).toNat ≤ 32; rw [hmem1]; exact hname)
    (by show (t1.mem _).toNat ≤ 128; rw [hmem1]; exact huri)
    (by omega) hd.2 (by rw [hsp1]; omega) (by omega) (by rw [hsp1]; omega) (by rw [hsp1]; omega) hcd
  clear hcd
  rw [hsp1] at hsp2 hmem2
  have hsp2' : t2.stackSp.toNat + 24 = data.toNat := by
    rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e24]; omega)), e24]
    omega
  -- the six accounts
  obtain ⟨accs, t3, ha3, h⟩ := bind_ok h
  obtain ⟨haccs, hsp3, hmem3, -⟩ := stackAlloc_ok (k := 48) ha3 (by decide) rfl (by omega)
  clear ha3
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, u5, w4, h⟩ := bind_ok h
  obtain ⟨_, u6, w5, h⟩ := bind_ok h
  have hA : accs.toNat + 296 = t.stackSp.toNat := by omega
  have hA2 : accs.toNat + 48 ≤ 2 ^ 64 := by omega
  have T5 : Touch u5 u6 (accs.toNat + 40) (accs.toNat + 48) := storeU64_touch w5 (by aw) (by aw) hA2
  have T4 : Touch u4 u6 (accs.toNat + 32) (accs.toNat + 48) :=
    (storeU64_touch w4 (by aw) (by aw) hA2).trans (T5.mono (by omega) (by omega))
  have T3 : Touch u3 u6 (accs.toNat + 24) (accs.toNat + 48) :=
    (storeU64_touch w3 (by aw) (by aw) hA2).trans (T4.mono (by omega) (by omega))
  have T2 : Touch u2 u6 (accs.toNat + 16) (accs.toNat + 48) :=
    (storeU64_touch w2 (by aw) (by aw) hA2).trans (T3.mono (by omega) (by omega))
  have T1 : Touch u1 u6 (accs.toNat + 8) (accs.toNat + 48) :=
    (storeU64_touch w1 (by aw) (by aw) hA2).trans (T2.mono (by omega) (by omega))
  have T0 : Touch t3 u6 accs.toNat (accs.toNat + 48) :=
    (storeU64_touch w0 (by aw) (by aw) hA2).trans (T1.mono (by omega) (by omega))
  have r0 : u6.readU64 (accs + 0) = c.coreProg :=
    (T1.readU64 (a := accs + 0) (by aw) (by aw)).trans (storeU64_read w0 (by aw))
  have r1 : u6.readU64 (accs + 8) = c.asset :=
    (T2.readU64 (a := accs + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  have r2 : u6.readU64 (accs + 16) = c.collection :=
    (T3.readU64 (a := accs + 16) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  have r3 : u6.readU64 (accs + 24) = c.auth :=
    (T4.readU64 (a := accs + 24) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  have r4 : u6.readU64 (accs + 32) = c.buyer :=
    (T5.readU64 (a := accs + 32) (by aw) (by aw)).trans (storeU64_read w4 (by aw))
  have r5 : u6.readU64 (accs + 40) = c.sysProg := storeU64_read w5 (by aw)
  clear w0 w1 w2 w3 w4 w5 T1 T2 T3 T4 T5
  -- everything above the stack is as it was
  have hup : ∀ y : UInt64, t.stackSp.toNat ≤ y.toNat → u6.mem y = t.mem y := by
    intro y hy
    rw [T0.frame y (by omega), hmem3, hmem2 y (by omega) (by omega), hmem1]
  have hlen : ∀ A : UInt64, t.stackSp.toNat ≤ A.toNat + 80 → A.toNat + 88 ≤ 2 ^ 64 →
      u6.readU64 (A + ABI.accDataLenOffset) = t.readU64 (A + ABI.accDataLenOffset) := by
    intro A h1 h2
    exact readU64_congr (by aw) fun y hy1 _ => hup y (by revert hy1; aw)
  have hsp6 : u6.stackSp.toNat = accs.toNat := by rw [T0.sp, hsp3]
  -- the call
  refine (coreCreateSigned_keeps h (by rw [hsp6]; omega) x (by rw [hsp6]; omega) ?_).trans (hup x hx)
  intro k hk
  rw [hsp6]
  have key : ∀ A : UInt64, Clear t 0 t.stackSp.toNat A x →
      Clear u6 (accs.toNat - 576) accs.toNat A x := by
    intro A hA'
    have h1 := hA'.entry
    have h2 := hA'.nowrap
    exact hA'.of_len (hlen A (by omega) (by omega)) (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0]; exact key _ k0
  · rw [r1]; exact key _ k1
  · rw [r2]; exact key _ k2
  · rw [r3]; exact key _ k3
  · rw [r4]; exact key _ k4
  · rw [r5]; exact key _ k5

/-! ## Where the accounts are -/

/-- Rounding down to a multiple of 8, as the stride from one account's entry to the next does. -/
theorem and_mask (y : Nat) (hy : y < 2 ^ 64) : y &&& 18446744073709551608 = y / 8 * 8 := by
  have h1 : (y &&& 18446744073709551608) / 2 ^ 3 = y / 2 ^ 3 &&& 18446744073709551608 / 2 ^ 3 :=
    Nat.and_div_two_pow
  have h2 : (y &&& 18446744073709551608) % 2 ^ 3 = (y % 2 ^ 3) &&& (18446744073709551608 % 2 ^ 3) :=
    Nat.and_mod_two_pow
  have e1 : 18446744073709551608 / 2 ^ 3 = 2 ^ 61 - 1 := by decide
  have e2 : 18446744073709551608 % 2 ^ 3 = 0 := by decide
  rw [e1, Nat.and_two_pow_sub_one_eq_mod] at h1
  rw [e2, Nat.and_zero] at h2
  omega

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- The entry after a full one begins past all of it: its 88 bytes of header, its data, and the
10240 bytes the data may grow by. (And no more than 7 bytes of padding past the 8 that follow.) -/
theorem follows_bounds {s : SvmState} {A N : AccountView} (hf : Follows s A N) (hfull : Full s A)
    (hA : A.toNat + lenOf s A + 10343 < 2 ^ 64) :
    A.toNat + lenOf s A + 10336 ≤ N.toNat ∧ N.toNat ≤ A.toNat + lenOf s A + 10343 := by
  unfold Follows at hf
  have hfull' : s.mem A = ABI.nonDupMarker := hfull
  rw [AccountView.nextCursor_exact, ite_eq_left hfull'] at hf
  injection hf with hN _
  subst hN
  have hmask : (ABI.align8Mask).toNat = 18446744073709551608 := rfl
  have hadd : (s.readU64 (A + ABI.accDataLenOffset) + ABI.accStrideRoundAdd).toNat
      = lenOf s A + 10343 := by
    show (s.readU64 (A + ABI.accDataLenOffset) + 10343).toNat = _
    aw
  have hst : ((s.readU64 (A + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
      ABI.align8Mask).toNat = (lenOf s A + 10343) / 8 * 8 := by
    rw [UInt64.toNat_and, hmask, hadd, and_mask _ (by omega)]
  rw [UInt64.toNat_add, hst]
  omega

/-- What is assumed of the machine a claim runs on, beyond what the claim's checks establish. -/
structure Setting (s : SvmState) (c : ClaimAccounts) : Prop where
  /-- no account's data is longer than 10 MiB, which is Solana's limit (the drop's own is 272
  bytes, which a claim checks) -/
  sizes : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg],
    (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760
  /-- the instruction's input is low in the address space (Solana puts it at `0x400000000`) -/
  low : c.buyer.toNat ≤ 2 ^ 48
  /-- the stack is below the input (Solana puts it at `0x200000000`), with room for the 1072 bytes
  a claim takes of it: 200 for the payment, 224 and 24 for the instruction's data, 48 and 576 for
  the call to Metaplex Core -/
  room : 1072 ≤ s.stackSp.toNat
  stack : s.stackSp.toNat ≤ c.buyer.toNat
  /-- the drop's two prefixes are no longer than a drop opens with -/
  name : (s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ≤ 32
  uri : (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128

/-- The eight accounts of a claim one after another, each entry (its 88 bytes of header, its data
and the 10240 bytes the data may grow by) ending before the next begins, and none wrapping around
`2^64`. -/
structure Layout (s : SvmState) (c : ClaimAccounts) : Prop where
  drop : c.buyer.toNat + lenOf s c.buyer + 10336 ≤ c.drop.toNat
  auth : c.drop.toNat + 272 + 10336 ≤ c.auth.toNat
  treasury : c.auth.toNat + lenOf s c.auth + 10336 ≤ c.treasury.toNat
  collection : c.treasury.toNat + lenOf s c.treasury + 10336 ≤ c.collection.toNat
  asset : c.collection.toNat + lenOf s c.collection + 10336 ≤ c.asset.toNat
  sysProg : c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat
  coreProg : c.sysProg.toNat + lenOf s c.sysProg + 10336 ≤ c.coreProg.toNat
  top : c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ 2 ^ 64

/-- A claim's checks walk the eight accounts in order, so they are laid out so. -/
theorem layout {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    (hc : ClaimChecked s a0 progId c) (hs : Setting s c) : Layout s c := by
  have z1 := hs.sizes c.buyer (by simp)
  have z3 := hs.sizes c.auth (by simp)
  have z4 := hs.sizes c.treasury (by simp)
  have z5 := hs.sizes c.collection (by simp)
  have z6 := hs.sizes c.asset (by simp)
  have z7 := hs.sizes c.sysProg (by simp)
  have z8 := hs.sizes c.coreProg (by simp)
  have z2 : lenOf s c.drop = 272 := by rw [hc.open_drop.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds hc.drop.1 hc.buyer.2 (by omega)
  have b2 := follows_bounds hc.auth.1 hc.drop.2 (by omega)
  have b3 := follows_bounds hc.treasury.1 hc.auth.2 (by omega)
  have b4 := follows_bounds hc.collection.1 hc.treasury.2 (by omega)
  have b5 := follows_bounds hc.asset.1 hc.collection.2 (by omega)
  have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
  have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- So a byte of the drop's data is clear of each of the six accounts Core is given. -/
theorem Layout.clear {s : SvmState} {c : ClaimAccounts} (L : Layout s c) {sp : Nat}
    (hstack : sp ≤ c.buyer.toNat) {x : UInt64} (hx1 : c.drop.toNat + 88 ≤ x.toNat)
    (hx2 : x.toNat < c.drop.toNat + 360) :
    ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], Clear s 0 sp A x := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := L
  intro A hA
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩

theorem dataPtr_toNat {A : AccountView} (h : A.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr A).toNat = A.toNat + 88 := by
  show (A + 88).toNat = _
  aw

/-- **A free claim keeps the drop.** At a price of 0 a claim pays nothing and makes one call, to
Metaplex Core. Whatever Core does, every byte of the drop's data is after it as it was before. -/
theorem payAndMint_free_keeps_drop {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {number : UInt64} {s s' : SvmState} (h : payAndMint c number 0 s = .ok () s')
    (hc : ClaimChecked s a0 progId c) (hs : Setting s c) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 272 → s'.mem x = s.mem x := by
  intro x hx1 hx2
  have L := layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have h1 := hs.room
  have h2 := hs.stack
  have h3 := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  rw [hd] at hx1 hx2
  exact mint_keeps h hs.name hs.uri (by omega) (by omega) x (by omega)
    (L.clear h2 (by omega) (by omega))

/-! ## The payment -/

/-- The System program is modelled as lean-svm models it: a call to the program whose address is
all zeros does what `defaultCpiHandler` says. Nothing is assumed of any other program. -/
def SystemModelled (s : SvmState) : Prop :=
  ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation),
    memReadU64 mem inv.progKeyPtr = 0 → memReadU64 mem (inv.progKeyPtr + 8) = 0 →
    memReadU64 mem (inv.progKeyPtr + 16) = 0 → memReadU64 mem (inv.progKeyPtr + 24) = 0 →
    s.cpiHandler mem inv = defaultCpiHandler mem inv

/-- A machine can meet that whatever its other programs do: here they do `other`, anything at all.
(lean-svm's own `defaultCpiHandler` refuses every call to a program it does not know, Metaplex Core
among them, so on a machine with exactly that handler no claim would go through.) -/
theorem systemModelled_with (s : SvmState)
    (other : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) :
    SystemModelled { s with cpiHandler := fun mem inv =>
      if (memReadU64 mem inv.progKeyPtr = 0 ∧ memReadU64 mem (inv.progKeyPtr + 8) = 0 ∧
          memReadU64 mem (inv.progKeyPtr + 16) = 0 ∧ memReadU64 mem (inv.progKeyPtr + 24) = 0)
      then defaultCpiHandler mem inv else other mem inv } := by
  intro mem inv k0 k1 k2 k3
  simp only [k0, k1, k2, k3, and_self, ite_true]

theorem memWriteU64_frame (mem : UInt64 → UInt8) (p v a : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (ha : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) : memWriteU64 mem p v a = mem a := by
  have n0 : (a == p) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; omega
  have n1 : (a == p + 1) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n2 : (a == p + 2) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n3 : (a == p + 3) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n4 : (a == p + 4) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n5 : (a == p + 5) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n6 : (a == p + 6) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n7 : (a == p + 7) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  simp only [memWriteU64, memWriteU8, n0, n1, n2, n3, n4, n5, n6, n7, Bool.false_eq_true, ite_false]

/-- A call that succeeds leaves each byte either as it was or as the callee proposed. -/
theorem sysInvoke_zero {ix infos n sp sl : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ix infos n sp sl s = .ok 0 s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ a : UInt64, s'.mem a = s.mem a ∨
      s'.mem a = (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).2 a := by
  unfold sysInvokeSignedC at h
  split at h
  · injection h with h1 h2
    exact absurd h1 (by decide)
  · dsimp only at h
    split at h
    · next hne =>
      injection h with h1 h2
      rw [h1] at hne
      exact absurd hne (by decide)
    · cases h
      refine ⟨rfl, rfl, fun a => ?_⟩
      dsimp only
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- What lean-svm's System program does on a transfer (instruction 2): it fails, or it changes the
lamports of the first two accounts it was given and nothing else. -/
theorem defaultCpiHandler_transfer (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (k0 : memReadU64 mem inv.progKeyPtr = 0) (k1 : memReadU64 mem (inv.progKeyPtr + 8) = 0)
    (k2 : memReadU64 mem (inv.progKeyPtr + 16) = 0) (k3 : memReadU64 mem (inv.progKeyPtr + 24) = 0)
    (hop : memReadU32 mem inv.dataPtr = 2) (hinfos : inv.infos = src :: dst :: rest)
    (hs : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (a : UInt64) (ha1 : a.toNat < src.lamportsPtr.toNat ∨ src.lamportsPtr.toNat + 8 ≤ a.toNat)
    (ha2 : a.toNat < dst.lamportsPtr.toNat ∨ dst.lamportsPtr.toNat + 8 ≤ a.toNat) :
    (defaultCpiHandler mem inv).2 a = mem a := by
  have z : ((0 : UInt64) ||| 0 ||| 0 ||| 0 == 0) = true := by decide
  unfold defaultCpiHandler
  simp only [k0, k1, k2, k3, hop, hinfos, z, beq_self_eq_true, ite_true]
  repeat' split
  all_goals first
    | rfl
    | (show memWriteU64 _ _ _ a = mem a
       rw [memWriteU64_frame _ _ _ _ hd ha2, memWriteU64_frame _ _ _ _ hs ha1])

/-- **The payment changes two balances and its own stack.** With the System program as lean-svm
models it, a transfer that goes through leaves every byte as it was but the 200 bytes of stack it
takes and the lamports of the two accounts, payer and payee. -/
theorem systemTransfer_run {sysProg src dst lamports : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst lamports s = .ok () s')
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hsp : 200 ≤ s.stackSp.toNat)
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64)
    (hsrc : src.toNat + 80 ≤ 2 ^ 64) (hdst : dst.toNat + 80 ≤ 2 ^ 64) :
    s'.stackSp.toNat + 200 = s.stackSp.toNat ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 200 ∨ s.stackSp.toNat ≤ x.toNat) →
      (x.toNat < src.toNat + 72 ∨ src.toNat + 80 ≤ x.toNat) →
      (x.toNat < dst.toNat + 72 ∨ dst.toNat + 80 ≤ x.toNat) → s'.mem x = s.mem x := by
  obtain ⟨z0, z1, z2, z3⟩ : s.readU64 (sysProg + 8 + 0) = 0 ∧ s.readU64 (sysProg + 8 + 8) = 0 ∧
    s.readU64 (sysProg + 8 + 16) = 0 ∧ s.readU64 (sysProg + 8 + 24) = 0 := hsys
  unfold systemTransfer at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 200) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 200 ≤ 2 ^ 64 := by omega
  obtain ⟨_, t1, w1, h⟩ := bind_ok h
  obtain ⟨_, t2, w2, h⟩ := bind_ok h
  obtain ⟨_, t3, m1, h⟩ := bind_ok h
  obtain ⟨_, t4, m2, h⟩ := bind_ok h
  obtain ⟨_, t5, i0, h⟩ := bind_ok h
  obtain ⟨_, t6, i1, h⟩ := bind_ok h
  obtain ⟨_, t7, wi, h⟩ := bind_ok h
  obtain ⟨rc, t8, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  -- what each step writes
  have X1 : Touch s1 t1 (buf.toNat + 184) (buf.toNat + 188) :=
    storeU32_touch w1 (by aw) (by aw) (by omega)
  have X2 : Touch t1 t2 (buf.toNat + 188) (buf.toNat + 196) :=
    storeU64_touch w2 (by aw) (by aw) (by omega)
  have X3 : Touch t2 t4 (buf.toNat + 40) (buf.toNat + 72) :=
    (writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) (by omega)).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) (by omega))
  obtain ⟨X4, I0⟩ := writeAccountInfo_run i0 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨X5, I1⟩ := writeAccountInfo_run i1 (n := buf.toNat + 128) (by aw) (by omega)
  obtain ⟨X6, rk, rd⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
  clear m1 m2 i0 i1 wi
  -- what the call is given
  replace I0 := (I0.push X5 (by omega) (by omega)).push X6 (by omega) (by omega)
  replace I1 := I1.push X6 (by omega) (by omega)
  have hop : t7.readU32 (buf + 184 + 0) = 2 :=
    (X6.readU32 (by aw) (by aw)).trans <| (X5.readU32 (by aw) (by aw)).trans <|
      (X4.readU32 (by aw) (by aw)).trans <| (X3.readU32 (by aw) (by aw)).trans <|
      (X2.readU32 (by aw) (by aw)).trans (storeU32_read w1 (by aw))
  have R : Touch s1 t7 buf.toNat (buf.toNat + 200) :=
    (((((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))).trans (X4.mono (by omega) (by omega))).trans
      (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))
  clear X1 X2 X3 X4 X5 X6 w1 w2
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  have e184 : buf + 184 + 0 = buf + 184 := UInt64.add_zero _
  rw [e0] at rk
  rw [e184] at hop
  have hkw : ∀ j : UInt64, j.toNat ≤ 24 → s.readU64 (sysProg + 8 + j) = 0 →
      t7.readU64 (sysProg + 8 + j) = 0 := by
    intro j hj hz
    rw [R.readU64 (by aw) (by aw), readU64_of_mem_eq hmem, hz]
  obtain ⟨hsp8, -, hmem8⟩ := sysInvoke_zero hinv
  refine ⟨by rw [hsp8, R.sp, hsp1]; exact hb, fun x hx hx1 hx2 => ?_⟩
  have hpre : t7.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  rcases hmem8 x with hm | hm
  · exact hm.trans hpre
  · rw [hm, show t7.cpiHandler = s.cpiHandler from R.handler.trans hh1]
    have hpk : (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).progKeyPtr = sysProg + 8 := rk
    have hdp : (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).dataPtr = buf + 184 := rd
    have hl0 : (infoOf t7.mem (buf + 72)).lamportsPtr = src + 72 := I0.lamports
    have hl1 : (infoOf t7.mem (buf + 72 + 56)).lamportsPtr = dst + 72 := I1.lamports
    have k0 : memReadU64 t7.mem (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).progKeyPtr = 0 := by
      rw [hpk, ← UInt64.add_zero (sysProg + 8)]; exact hkw 0 (by decide) z0
    have k1 : memReadU64 t7.mem
        ((decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).progKeyPtr + 8) = 0 := by
      rw [hpk]; exact hkw 8 (by decide) z1
    have k2 : memReadU64 t7.mem
        ((decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).progKeyPtr + 16) = 0 := by
      rw [hpk]; exact hkw 16 (by decide) z2
    have k3 : memReadU64 t7.mem
        ((decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).progKeyPtr + 24) = 0 := by
      rw [hpk]; exact hkw 24 (by decide) z3
    rw [hmodel _ _ k0 k1 k2 k3]
    refine (defaultCpiHandler_transfer t7.mem _ (infoOf t7.mem (buf + 72))
      (infoOf t7.mem (buf + 72 + 56)) [] k0 k1 k2 k3 (by rw [hdp]; exact hop) rfl
      (by rw [hl0]; aw) (by rw [hl1]; aw) x (by rw [hl0]; revert hx1; aw)
      (by rw [hl1]; revert hx2; aw)).trans hpre

/-! ## A claim's two calls keep the drop -/

/-- **`payAndMint` keeps the drop.** The payment to the treasury and the call to Metaplex Core, with
the stack writes around them, leave all 272 bytes of the drop's data as they were: for any model of
Metaplex Core, and with the System program as lean-svm models it. -/
theorem payAndMint_keeps_drop {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {number price : UInt64} {s s' : SvmState} (h : payAndMint c number price s = .ok () s')
    (hc : ClaimChecked s a0 progId c) (hs : Setting s c) (hmodel : SystemModelled s) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 272 → s'.mem x = s.mem x := by
  by_cases hp : price = 0
  · subst hp
    exact payAndMint_free_keeps_drop h hc hs
  · intro x hx1 hx2
    have hne : (price != 0) = true := by simpa using hp
    unfold payAndMint at h
    rw [ite_eq_left hne] at h
    obtain ⟨_, s1, hpay, hmint⟩ := bind_ok h
    replace hmint : payAndMint c number 0 s1 = .ok () s' := hmint
    have L := layout hc hs
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := L
    have h1 := hs.room
    have h2 := hs.stack
    obtain ⟨hsp1, hfr⟩ := systemTransfer_run hpay hmodel hc.system (by omega) (by omega) (by omega)
      (by omega)
    have hd := dataPtr_toNat (A := c.drop) (by omega)
    rw [hd] at hx1 hx2
    -- the payment changed no account's length
    have hlen : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
        (A.toNat + 88 ≤ c.buyer.toNat + 72 ∨ c.buyer.toNat ≤ A.toNat) →
        (A.toNat + 88 ≤ c.treasury.toNat + 72 ∨ c.treasury.toNat ≤ A.toNat) →
        s1.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
      intro A g1 g2 g3 g4
      exact readU64_congr (by aw) fun y hy1 hy2 =>
        hfr y (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
    have hx' : s1.mem x = s.mem x := hfr x (by omega) (by omega) (by omega)
    refine (mint_keeps hmint ?name ?uri (by omega) (by omega) x (by omega) ?clear).trans hx'
    case name =>
      show (s1.mem (c.drop + 88 + 9)).toNat ≤ 32
      rw [hfr (c.drop + 88 + 9) (by aw) (by aw) (by aw)]
      exact hs.name
    case uri =>
      show (s1.mem (c.drop + 88 + 10)).toNat ≤ 128
      rw [hfr (c.drop + 88 + 10) (by aw) (by aw) (by aw)]
      exact hs.uri
    case clear =>
      intro A hA
      have hcl := Layout.clear ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ h2 (x := x) (by omega) (by omega) A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      refine hcl.of_len (hlen A ?_ ?_ ?_ ?_) (Or.inl ?_)
      all_goals rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **A claim changes nothing of the drop but its two counts.** A claim that goes through passed its
checks, and every byte of the drop's 272 bytes of data outside `minted` and `collected` (bytes 32 to
48) is after it as it was before: the cap, the price, the treasury, the collection, the two prefixes
and their lengths, the bump. This is for any model of Metaplex Core; of the System program it needs
lean-svm's model, or nothing at all when the drop is free. -/
theorem claim_keeps_the_rest (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 progId s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (Setting s c →
        (SystemModelled s ∨ s.readU64 (AccountView.dataPtr c.drop + offPrice) = 0) →
        ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr c.drop).toNat + 272 →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  unfold claim at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨price, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collected, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨⟨number, newCollected⟩, s1, h1, h⟩ := bind_ok h
  obtain rfl := claimStep_same h1
  simp only at h
  obtain ⟨_, s2, hpm, h⟩ := bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  refine ⟨c, hc, fun hs hm x hx1 hx2 hx3 => ?_⟩
  have hpay : s2.mem x = s.mem x := by
    rcases hm with hm | hm
    · exact payAndMint_keeps_drop hpm hc hs hm x hx1 hx2
    · rw [hm] at hpm
      exact payAndMint_free_keeps_drop hpm hc hs x hx1 hx2
  have L := layout hc hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have T3 : Touch s2 s3 ((AccountView.dataPtr c.drop).toNat + 32)
      ((AccountView.dataPtr c.drop).toNat + 40) :=
    storeU64_touch h3 (by show _ ≤ (AccountView.dataPtr c.drop + 32).toNat; aw)
      (by show (AccountView.dataPtr c.drop + 32).toNat + 8 ≤ _; aw) (by omega)
  have T4 : Touch s3 s' ((AccountView.dataPtr c.drop).toNat + 40)
      ((AccountView.dataPtr c.drop).toNat + 48) :=
    storeU64_touch h (by show _ ≤ (AccountView.dataPtr c.drop + 40).toNat; aw)
      (by show (AccountView.dataPtr c.drop + 40).toNat + 8 ≤ _; aw) (by omega)
  exact ((T4.frame x (by omega)).trans (T3.frame x (by omega))).trans hpay

/-- In particular the terms of the sale: a claim leaves the drop's cap and its price as they were. -/
theorem claim_keeps_cap_and_price (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 progId s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (Setting s c →
        (SystemModelled s ∨ s.readU64 (AccountView.dataPtr c.drop + offPrice) = 0) →
        s'.readU64 (AccountView.dataPtr c.drop + offCap)
          = s.readU64 (AccountView.dataPtr c.drop + offCap) ∧
        s'.readU64 (AccountView.dataPtr c.drop + offPrice)
          = s.readU64 (AccountView.dataPtr c.drop + offPrice)) := by
  obtain ⟨c, hc, hkeep⟩ := claim_keeps_the_rest a0 progId s s' h
  refine ⟨c, hc, fun hs hm => ?_⟩
  have L := layout hc hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  constructor
  · show s'.readU64 (AccountView.dataPtr c.drop + 16) = s.readU64 (AccountView.dataPtr c.drop + 16)
    exact readU64_congr (by aw) fun x h1 h2 =>
      hkeep hs hm x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)
  · show s'.readU64 (AccountView.dataPtr c.drop + 24) = s.readU64 (AccountView.dataPtr c.drop + 24)
    exact readU64_congr (by aw) fun x h1 h2 =>
      hkeep hs hm x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)

end LeanDrop.VerifyFrame
