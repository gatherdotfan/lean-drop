import LeanDrop.Program
import LeanDrop.Verify

/-!
# The name and URI a claim mints under, verified

A claim of NFT `number` asks Metaplex Core to create an asset named `prefix ++ number` whose URI is
`prefix ++ number ++ ".json"`, the number in decimal. `LeanDrop.Program` writes those bytes with
`writeDigits` and `createData`. These theorems are about those two functions themselves, as lean-svm
runs them over its machine state `SvmState`, byte by byte:

* `decimal` is the specification of a numeral. `decimal_injective`: two numbers never share one (so
  two NFTs of a drop never share a name or a URI). `decimal_length`, `decimal_digits`: a 64-bit
  number's numeral is 1 to 20 ASCII digits. `decimal_eq_toString`: it is what Lean prints.
* `writeDigits_spec`: `writeDigits buf 20 n 20` leaves `decimal n` at the end of the 20 bytes at `buf`
  and returns where it starts, changing nothing outside them.
* `createData_spec`: the bytes `createData` leaves at `data`, and the length it returns, are exactly
  `createV1 name uri` for that name and URI: Core's `CreateV1`. The drop's account data is unchanged.
  `createData_run` adds what else it leaves: the stack pointer, and every byte outside the output and
  the scratch buffer.
* `createData_ok`: it always runs, so the above is never about nothing.
* `Lengths`: what `createData` needs of the drop it reads: that the two lengths the drop records are
  no more than the 32 and 128 bytes a drop opens with. It is not assumed of a drop. An opening leaves
  it so (`LeanDrop.VerifyWrites.openDrop_lengths`), and a claim and a handing back keep it
  (`LeanDrop.VerifyFrame.claim_keeps_lengths`, `LeanDrop.VerifyHandBack.handBack_keeps_lengths`).

Addresses are 64-bit and wrap, so every theorem that reads or writes a range says the range does not
wrap around `2^64`, and those that copy say source and destination do not overlap.
-/

namespace LeanDrop.VerifyNames

open LeanSVM
open LeanDrop.Verify (bind_ok pure_ok)

/-! ## The specification -/

/-- The decimal numeral of `n`, as ASCII bytes, most significant digit first, no leading zeros. -/
def decimal (n : Nat) : List UInt8 :=
  if n < 10 then [(48 + n).toUInt8] else decimal (n / 10) ++ [(48 + n % 10).toUInt8]

/-- A 32-bit length, little-endian. -/
def le32 (n : Nat) : List UInt8 :=
  [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]

/-- Metaplex Core's CreateV1 instruction data: CreateV1 (0), kept in the account (0), the name and the
URI each as a 32-bit length and its bytes, and no plugins (0). -/
def createV1 (name uri : List UInt8) : List UInt8 :=
  [0, 0] ++ le32 name.length ++ name ++ le32 uri.length ++ uri ++ [0]

/-- ".json" -/
def dotJson : List UInt8 := [0x2e, 0x6a, 0x73, 0x6f, 0x6e]

/-! ## Decimal numerals -/

theorem decimal_lt {n : Nat} (h : n < 10) : decimal n = [(48 + n).toUInt8] := by
  rw [decimal, ite_eq_left h]

theorem decimal_ge {n : Nat} (h : ¬ n < 10) :
    decimal n = decimal (n / 10) ++ [(48 + n % 10).toUInt8] := by
  rw [decimal, ite_eq_right h]

theorem decimal_length_pos (n : Nat) : 1 ≤ (decimal n).length := by
  by_cases h : n < 10
  · rw [decimal_lt h]; simp
  · rw [decimal_ge h]; simp

theorem decimal_length_le (k n : Nat) (h : n < 10 ^ (k + 1)) : (decimal n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero => rw [decimal_lt (by omega)]; simp
  | succ k ih =>
    by_cases h10 : n < 10
    · rw [decimal_lt h10]; simp
    · rw [decimal_ge h10, List.length_append]
      have hp : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := by rw [Nat.pow_succ]
      have := ih (n / 10) (by omega)
      simp only [List.length_cons, List.length_nil]
      omega

/-- A 64-bit number's numeral has between 1 and 20 digits. -/
theorem decimal_length {n : Nat} (h : n < 2 ^ 64) :
    1 ≤ (decimal n).length ∧ (decimal n).length ≤ 20 :=
  ⟨decimal_length_pos n, decimal_length_le 19 n (Nat.lt_trans h (by decide))⟩

/-- Every byte of a numeral is an ASCII digit, `'0'` to `'9'`. -/
theorem decimal_digits (n : Nat) : ∀ b ∈ decimal n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro b hb
    by_cases h : n < 10
    · rw [decimal_lt h] at hb
      simp only [List.mem_singleton] at hb
      subst hb
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · rw [decimal_ge h, List.mem_append] at hb
      rcases hb with hb | hb
      · exact ih (n / 10) (by omega) b hb
      · simp only [List.mem_singleton] at hb
        subst hb
        simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
        omega

/-- The number a string of ASCII digits is the numeral of. -/
def value (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0

/-- Reading a numeral back gives the number. -/
theorem value_decimal (n : Nat) : value (decimal n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 10
    · rw [decimal_lt h]
      simp only [value, List.foldl_cons, List.foldl_nil, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · have := ih (n / 10) (by omega)
      rw [decimal_ge h]
      simp only [value, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.toUInt8_eq,
        UInt8.toNat_ofNat'] at this ⊢
      rw [this]
      omega

/-- Different numbers never get the same numeral. -/
theorem decimal_injective {m n : Nat} (h : decimal m = decimal n) : m = n := by
  rw [← value_decimal m, ← value_decimal n, h]

/-- A numeral is what Lean itself prints for the number. -/
theorem decimal_eq_toString (n : Nat) :
    (decimal n).map (fun b => Char.ofNat b.toNat) = (toString n).toList := by
  have hdig : ∀ m, m < 10 → Char.ofNat (48 + m) = m.digitChar := by decide
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases h : n < 10
    · rw [decimal_lt h, ite_eq_left h]
      simp only [List.map_cons, List.map_nil, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), hdig n h]
    · rw [decimal_ge h, ite_eq_right h, List.map_append, ih (n / 10) (by omega)]
      simp only [List.map_cons, List.map_nil, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega), hdig (n % 10) (by omega)]

example : decimal 0 = [0x30] := by simp [decimal]
example : decimal 1234 = [0x31, 0x32, 0x33, 0x34] := by simp [decimal]

/-! ## Bytes of memory -/

theorem toNat_add_ofNat (a : UInt64) (i : Nat) (h : a.toNat + i < 2 ^ 64) :
    (a + UInt64.ofNat i).toNat = a.toNat + i := by
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  omega

theorem toNat_add_of_lt (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem add_ofNat_succ (a : UInt64) (i : Nat) :
    a + UInt64.ofNat (i + 1) = a + 1 + UInt64.ofNat i := by
  rw [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm (UInt64.ofNat i)]; rfl

theorem add_ofNat_zero (a : UInt64) : a + UInt64.ofNat 0 = a := UInt64.add_zero a

theorem readBytes_length (s : SvmState) (a : UInt64) (n : Nat) : (s.readBytes a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp [SvmState.readBytes, ih]

/-- Reading depends only on the bytes read. -/
theorem readBytes_congr {s t : SvmState} {a b : UInt64} {n : Nat}
    (h : ∀ i, i < n → s.mem (a + UInt64.ofNat i) = t.mem (b + UInt64.ofNat i)) :
    s.readBytes a n = t.readBytes b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readBytes, SvmState.readU8]
    have h0 := h 0 (by omega)
    rw [add_ofNat_zero, add_ofNat_zero] at h0
    rw [h0, ih]
    intro i hi
    have := h (i + 1) (by omega)
    rwa [add_ofNat_succ, add_ofNat_succ] at this

theorem readBytes_append (s : SvmState) (a : UInt64) (m n : Nat) :
    s.readBytes a (m + n) = s.readBytes a m ++ s.readBytes (a + UInt64.ofNat m) n := by
  induction m generalizing a with
  | zero => rw [add_ofNat_zero, Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.add_right_comm]
    simp only [SvmState.readBytes, List.cons_append]
    rw [ih, add_ofNat_succ]

/-- Two states that agree on `[a, a + n)` read the same bytes there. -/
theorem readBytes_eq_of_mem_eq {s t : SvmState} {a : UInt64} {n : Nat} (hnw : a.toNat + n ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → s.mem x = t.mem x) :
    s.readBytes a n = t.readBytes a n :=
  readBytes_congr fun i hi =>
    h _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

theorem mem_writeU8 (s : SvmState) (a x : UInt64) (v : UInt8) :
    (s.writeU8 a v).mem x = if x = a then v else s.mem x := by
  simp [SvmState.writeU8]

/-- `s'` is `s` with the bytes `bs` written at `a`, and nothing else changed. -/
structure Wrote (s s' : SvmState) (a : UInt64) (bs : List UInt8) : Prop where
  sp : s'.stackSp = s.stackSp
  bytes : s'.readBytes a bs.length = bs
  frame : ∀ x : UInt64, (x.toNat < a.toNat ∨ a.toNat + bs.length ≤ x.toNat) → s'.mem x = s.mem x

theorem wrote_writeU8 (s : SvmState) (a : UInt64) (v : UInt8) : Wrote s (s.writeU8 a v) a [v] where
  sp := rfl
  bytes := by simp [SvmState.readBytes, SvmState.readU8, mem_writeU8]
  frame := by
    intro x hx
    rw [mem_writeU8, ite_eq_right]
    rintro rfl
    simp only [List.length_cons, List.length_nil] at hx
    omega

/-- The four bytes `writeU32` writes, in order. -/
def u32Bytes (v : UInt32) : List UInt8 :=
  [v.toUInt16.toUInt8, (v.toUInt16 >>> 8).toUInt8,
   (v >>> 16).toUInt16.toUInt8, ((v >>> 16).toUInt16 >>> 8).toUInt8]

theorem mem_writeU32 (s : SvmState) (a x : UInt64) (v : UInt32) :
    (s.writeU32 a v).mem x =
      if x = a + 2 + 1 then ((v >>> 16).toUInt16 >>> 8).toUInt8
      else if x = a + 2 then (v >>> 16).toUInt16.toUInt8
      else if x = a + 1 then (v.toUInt16 >>> 8).toUInt8
      else if x = a then v.toUInt16.toUInt8
      else s.mem x := by
  simp only [SvmState.writeU32, SvmState.writeU16, mem_writeU8]

theorem wrote_writeU32 (s : SvmState) (a : UInt64) (v : UInt32) (h : a.toNat + 4 ≤ 2 ^ 64) :
    Wrote s (s.writeU32 a v) a (u32Bytes v) where
  sp := rfl
  bytes := by
    have e2 : a + 1 + 1 = a + 2 := by rw [UInt64.add_assoc]; rfl
    have n1 : a ≠ a + 2 + 1 := by
      intro h; have h' := congrArg UInt64.toNat h
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at h'; omega
    have n2 : a ≠ a + 2 := by
      intro h; have h' := congrArg UInt64.toNat h
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at h'; omega
    have n3 : a ≠ a + 1 := by
      intro h; have h' := congrArg UInt64.toNat h
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at h'; omega
    have n4 : a + 1 ≠ a + 2 + 1 := by
      intro h; have h' := congrArg UInt64.toNat h
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at h'; omega
    have n5 : a + 1 ≠ a + 2 := by
      intro h; have h' := congrArg UInt64.toNat h
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at h'; omega
    have n6 : a + 2 ≠ a + 2 + 1 := by
      intro h; have h' := congrArg UInt64.toNat h
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at h'; omega
    simp only [u32Bytes, List.length_cons, List.length_nil, SvmState.readBytes, SvmState.readU8,
      mem_writeU32, e2, n1, n2, n3, n4, n5, n6, ite_true, ite_false]
  frame := by
    intro x hx
    simp only [u32Bytes, List.length_cons, List.length_nil] at hx
    rw [mem_writeU32, ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right] <;>
      (rintro rfl; (try simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at hx); omega)

/-- A 64-bit length, cut to 32 bits and written by `writeU32`, is that length little-endian. -/
theorem u32Bytes_toUInt32 (x : UInt64) : u32Bytes x.toUInt32 = le32 x.toNat := by
  simp [u32Bytes, le32, ← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow]
  omega

/-! ## `memcpy` -/

theorem memcpyLoop_spec (dst src len : UInt64)
    (hd : dst.toNat + len.toNat ≤ 2 ^ 64) (hs : src.toNat + len.toNat ≤ 2 ^ 64)
    (hdis : src.toNat + len.toNat ≤ dst.toNat ∨ dst.toNat + len.toNat ≤ src.toNat) :
    ∀ (i : Nat) (st : SvmState), i ≤ len.toNat →
      (sysMemcpy.loop dst src len i st).stackSp = st.stackSp ∧
      (∀ x : UInt64, (x.toNat < dst.toNat + (len.toNat - i) ∨ dst.toNat + len.toNat ≤ x.toNat) →
        (sysMemcpy.loop dst src len i st).mem x = st.mem x) ∧
      (∀ j, len.toNat - i ≤ j → j < len.toNat →
        (sysMemcpy.loop dst src len i st).mem (dst + UInt64.ofNat j) = st.mem (src + UInt64.ofNat j)) := by
  intro i
  induction i with
  | zero =>
    intro st _
    exact ⟨rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro st hi
    simp only [sysMemcpy.loop]
    obtain ⟨hsp, hout, hin⟩ := ih (st.writeU8 (dst + (len.toNat - (n + 1)).toUInt64)
      (st.readU8 (src + (len.toNat - (n + 1)).toUInt64))) (by omega)
    have hoff : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
      toNat_add_ofNat _ _ (by omega)
    refine ⟨hsp, ?_, ?_⟩
    · intro x hx
      rw [hout x (by omega), mem_writeU8, ite_eq_right]
      rintro rfl
      omega
    · intro j hj1 hj2
      by_cases hj : j = len.toNat - (n + 1)
      · subst hj
        rw [hout _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), mem_writeU8, ite_eq_left rfl]
        rfl
      · rw [hin j (by omega) hj2, mem_writeU8, ite_eq_right]
        intro heq
        have h' := congrArg UInt64.toNat heq
        rw [hoff, toNat_add_ofNat _ _ (by omega)] at h'
        omega

/-- `memcpy` between ranges that do not overlap: the destination gets the source's bytes, and nothing
else changes. -/
theorem memcpy_ok {dst src len : UInt64} {s s' : SvmState} {u : Unit}
    (h : memcpy dst src len s = .ok u s')
    (hd : dst.toNat + len.toNat ≤ 2 ^ 64) (hs : src.toNat + len.toNat ≤ 2 ^ 64)
    (hdis : src.toNat + len.toNat ≤ dst.toNat ∨ dst.toNat + len.toNat ≤ src.toNat) :
    Wrote s s' dst (s.readBytes src len.toNat) := by
  simp only [memcpy, sysMemcpy] at h
  cases h
  obtain ⟨hsp, hout, hin⟩ := memcpyLoop_spec dst src len hd hs hdis len.toNat s (Nat.le_refl _)
  refine ⟨hsp, ?_, ?_⟩
  · rw [readBytes_length]
    exact readBytes_congr fun i hi => hin i (by omega) hi
  · intro x hx
    rw [readBytes_length] at hx
    exact hout x (by omega)

/-! ## Small steps -/

theorem loadU8_ok {p off : UInt64} {v : UInt8} {s s' : SvmState} (h : loadU8 p off s = .ok v s') :
    v = s.readU8 (p + off) ∧ s = s' := by
  simp only [loadU8, rawLoadU8] at h
  cases h; exact ⟨rfl, rfl⟩

theorem storeU8_ok {p off : UInt64} {v : UInt8} {u : Unit} {s s' : SvmState}
    (h : storeU8 p off v s = .ok u s') : s' = s.writeU8 (p + off) v := by
  simp only [storeU8, rawStoreU8] at h
  cases h; rfl

theorem storeU32_ok {p off : UInt64} {v : UInt32} {u : Unit} {s s' : SvmState}
    (h : storeU32 p off v s = .ok u s') : s' = s.writeU32 (p + off) v := by
  simp only [storeU32, rawStoreU32] at h
  cases h; rfl

theorem stackAlloc24_ok {p : UInt64} {s s' : SvmState} (h : stackAlloc 24 s = .ok p s') :
    p = s.stackSp - 24 ∧ s'.mem = s.mem ∧ s'.stackSp = s.stackSp - 24 := by
  simp only [stackAlloc, rawStackAlloc] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

/-! ## `writeDigits` -/

/-- The byte `writeDigits` stores for the last digit of `n`. -/
theorem digit_eq (n : UInt64) : (n % 10).toUInt8 + 48 = (48 + n.toNat % 10).toUInt8 := by
  simp [← UInt8.toNat_inj]
  omega

/-- `writeDigits` from any position with enough room before it and enough fuel: the digits of `n`
end just before `buf + pos`, and nothing outside them changes. -/
theorem writeDigits_gen (buf : UInt64) (hbuf : buf.toNat + 20 ≤ 2 ^ 64) :
    ∀ (k : Nat) (pos n fuel : UInt64) (s s' : SvmState) (first : UInt64),
      fuel.toNat = k → (decimal n.toNat).length ≤ fuel.toNat →
      (decimal n.toNat).length ≤ pos.toNat → pos.toNat ≤ 20 →
      writeDigits buf pos n fuel s = .ok first s' →
      first.toNat + (decimal n.toNat).length = pos.toNat ∧
      s'.readBytes (buf + first) (decimal n.toNat).length = decimal n.toNat ∧
      (∀ x : UInt64, (x.toNat < buf.toNat + first.toNat ∨ buf.toNat + pos.toNat ≤ x.toNat) →
        s'.mem x = s.mem x) ∧
      s'.stackSp = s.stackSp := by
  intro k
  induction k with
  | zero =>
    intro pos n fuel s s' first hk hfuel _ _ _
    have := decimal_length_pos n.toNat
    omega
  | succ k ih =>
    intro pos n fuel s s' first hk hfuel hpos hpos20 h
    have hf : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have h10nat : (10 : UInt64).toNat = 10 := rfl
    have hlen := decimal_length_pos n.toNat
    rw [writeDigits] at h
    simp only [hf, ↓reduceDIte] at h
    obtain ⟨u, s1, h1, h2⟩ := bind_ok h
    have hs1 := storeU8_ok h1
    subst hs1
    have hp : (pos - 1).toNat = pos.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
    have hbp : (buf + (pos - 1)).toNat = buf.toNat + (pos.toNat - 1) := by
      rw [toNat_add_of_lt _ _ (by omega), hp]
    have hrest : (n / 10).toNat = n.toNat / 10 := by rw [UInt64.toNat_div, h10nat]
    by_cases hr : (n / 10 == 0) = true
    · simp only [hr, ite_true] at h2
      obtain ⟨rfl, rfl⟩ := pure_ok h2
      have hn : n.toNat < 10 := by
        have h0 : (n / 10).toNat = 0 := by rw [beq_iff_eq.mp hr]; rfl
        omega
      rw [decimal_lt hn]
      simp only [List.length_cons, List.length_nil]
      refine ⟨by omega, ?_, ?_, rfl⟩
      · simp only [SvmState.readBytes, SvmState.readU8, mem_writeU8, ite_true]
        rw [digit_eq, Nat.mod_eq_of_lt hn]
      · intro x hx
        rw [mem_writeU8, ite_eq_right]
        rintro rfl
        omega
    · simp only [hr] at h2
      have hn : ¬ n.toNat < 10 := by
        intro hlt
        apply hr
        rw [beq_iff_eq]
        exact UInt64.toNat_inj.mp (by rw [hrest]; show n.toNat / 10 = 0; omega)
      have hdec := decimal_ge hn
      have hfuel1 : (fuel - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
        omega
      rw [hdec, List.length_append] at hfuel hpos
      simp only [List.length_cons, List.length_nil] at hfuel hpos
      obtain ⟨e1, e2, e3, e4⟩ := ih (pos - 1) (n / 10) (fuel - 1) _ s' first hfuel1
        (by rw [hrest, hfuel1]; omega) (by rw [hrest, hp]; omega) (by omega) h2
      rw [hrest] at e1 e2
      rw [hdec, List.length_append]
      simp only [List.length_cons, List.length_nil]
      refine ⟨by omega, ?_, ?_, e4⟩
      · have hlast : buf + first + UInt64.ofNat (decimal (n.toNat / 10)).length = buf + (pos - 1) :=
          UInt64.toNat_inj.mp (by
            rw [toNat_add_ofNat _ _ (by rw [toNat_add_of_lt _ _ (by omega)]; omega),
              toNat_add_of_lt _ _ (by omega), hbp]
            omega)
        rw [readBytes_append, e2, hlast]
        simp only [SvmState.readBytes, SvmState.readU8]
        rw [e3 _ (Or.inr (by omega)), mem_writeU8, ite_eq_left rfl, digit_eq]
      · intro x hx
        rw [e3 x (by omega), mem_writeU8, ite_eq_right]
        rintro rfl
        omega

/-- **`writeDigits`, as the program calls it.** The numeral of `n` is written so that it ends at the
end of the 20-byte buffer `buf`; `first` is where it starts. Nothing outside the buffer changes. -/
theorem writeDigits_spec (buf n first : UInt64) (s s' : SvmState)
    (hbuf : buf.toNat + 20 ≤ 2 ^ 64)
    (h : writeDigits buf 20 n 20 s = .ok first s') :
    first.toNat + (decimal n.toNat).length = 20 ∧
    s'.readBytes (buf + first) (decimal n.toNat).length = decimal n.toNat ∧
    (∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 20 ≤ x.toNat) → s'.mem x = s.mem x) ∧
    s'.stackSp = s.stackSp := by
  have h20 : (20 : UInt64).toNat = 20 := rfl
  have hlen := (decimal_length n.toNat_lt).2
  obtain ⟨e1, e2, e3, e4⟩ := writeDigits_gen buf hbuf 20 20 n 20 s s' first h20
    (by rw [h20]; exact hlen) (by rw [h20]; exact hlen) (by rw [h20]; omega) h
  rw [h20] at e1 e3
  exact ⟨e1, e2, fun x hx => e3 x (by omega), e4⟩

/-! ## `createData` -/

theorem storeU8_wrote {p off : UInt64} {v : UInt8} {u : Unit} {s s' : SvmState}
    (h : storeU8 p off v s = .ok u s') : Wrote s s' (p + off) [v] := by
  rw [storeU8_ok h]; exact wrote_writeU8 _ _ _

theorem storeU32_wrote {p off : UInt64} {v : UInt32} {u : Unit} {s s' : SvmState}
    (h : storeU32 p off v s = .ok u s') (hnw : (p + off).toNat + 4 ≤ 2 ^ 64) :
    Wrote s s' (p + off) (u32Bytes v) := by
  rw [storeU32_ok h]; exact wrote_writeU32 _ _ _ hnw

/-- `s` is `s0` with `bs` written at `a`, anything else that changed being inside `[a, a + room)`. -/
structure Built (s0 s : SvmState) (a : UInt64) (room : Nat) (bs : List UInt8) : Prop where
  sp : s.stackSp = s0.stackSp
  bytes : s.readBytes a bs.length = bs
  frame : ∀ x : UInt64, (x.toNat < a.toNat ∨ a.toNat + room ≤ x.toNat) → s.mem x = s0.mem x

theorem Built.start (s : SvmState) (a : UInt64) (room : Nat) : Built s s a room [] :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- Writing `Q` right after what is built so far. -/
theorem Built.extend {s0 s s' : SvmState} {a b : UInt64} {room : Nat} {P Q : List UInt8}
    (hB : Built s0 s a room P) (hW : Wrote s s' b Q)
    (hb : b.toNat = a.toNat + P.length) (hfit : P.length + Q.length ≤ room) :
    Built s0 s' a room (P ++ Q) where
  sp := hW.sp.trans hB.sp
  bytes := by
    have hlt := b.toNat_lt
    have hbo : a + UInt64.ofNat P.length = b :=
      UInt64.toNat_inj.mp (by rw [toNat_add_ofNat _ _ (by omega), hb])
    rw [List.length_append, readBytes_append, hbo, hW.bytes]
    congr 1
    exact (readBytes_eq_of_mem_eq (by omega) fun x _ h2 => hW.frame x (Or.inl (by omega))).trans
      hB.bytes
  frame := fun x hx => (hW.frame x (by omega)).trans (hB.frame x hx)

/-- A fact kept out of `omega`'s sight until it is asked for: `omega` reads every hypothesis, and gets
slow when there are many. -/
def Hide (p : Prop) : Prop := p

theorem Hide.out {p : Prop} (h : Hide p) : p := h

/-- `omega`, with the hidden facts named. -/
local syntax "ow" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| ow) => `(tactic| omega)
  | `(tactic| ow $h $hs*) => `(tactic| (have := Hide.out $h; ow $hs*))

/-- Address arithmetic: sums that do not wrap, read as natural numbers. -/
local syntax "aw" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| aw) =>
    `(tactic| (show _ = _; simp only [UInt64.toNat_add, UInt64.toNat_ofNat, offName, offUri]; omega))
  | `(tactic| aw $h $hs*) => `(tactic| (have := Hide.out $h; aw $hs*))

/-- Lengths of the lists built here. -/
local syntax "lw" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| lw) =>
    `(tactic| ((try simp only [List.length_append, List.length_cons, List.length_nil, le32,
        readBytes_length]); omega))
  | `(tactic| lw $h $hs*) => `(tactic| (have := Hide.out $h; lw $hs*))

theorem u32Bytes_jso : u32Bytes 0x6f736a2e = [0x2e, 0x6a, 0x73, 0x6f] := by decide

/-- What `createData` writes, piece by piece, is `createV1`. -/
theorem createV1_eq (nb ub dg : List UInt8) :
    [] ++ [(0 : UInt8)] ++ [0] ++ le32 (nb.length + dg.length) ++ nb ++ dg
        ++ le32 (ub.length + dg.length + 5) ++ ub ++ dg ++ [0x2e, 0x6a, 0x73, 0x6f] ++ [0x6e] ++ [0]
      = createV1 (nb ++ dg) (ub ++ dg ++ dotJson) := by
  simp [createV1, dotJson, Nat.add_assoc]

theorem createV1_length (nb ub dg : List UInt8) :
    (createV1 (nb ++ dg) (ub ++ dg ++ dotJson)).length
      = 6 + (nb.length + dg.length) + 4 + (ub.length + dg.length + 5) + 1 := by
  simp [createV1, dotJson, le32]
  omega

/-- **The lengths a drop records are lengths a drop opens with.** `d` is where a drop's data is. The
byte at `offNameLen` says how many of the 32 bytes at `offName` are the name prefix, and the byte at
`offUriLen` how many of the 128 at `offUri` are the URI prefix: this says the first is no more than 32
and the second no more than 128. `createData` copies the two prefixes by these lengths into 224 bytes,
which is what those bounds fit.

This is an invariant of a drop, not an assumption about one. It is so after the opening
(`LeanDrop.VerifyWrites.openDrop_lengths`: `openChecks` refuses longer prefixes, and `openDrop` records
the lengths it checked). And each of the two instructions that take an open drop leaves it so, if it
was so before: a claim (`LeanDrop.VerifyFrame.claim_keeps_lengths`) and a handing back
(`LeanDrop.VerifyHandBack.handBack_keeps_lengths`). The program has no other instruction, and an
opening refuses a drop that is already open (`LeanDrop.VerifyChecks.OpenChecked.fresh`).

Those three theorems are about instructions that go through: `openDrop`, `claim` or `handBack` ending
in `.ok`. They say nothing of one that fails, and need not: Solana discards everything a failed
instruction wrote, so the account is then as it was. That is the runtime's, and is not proven here.
And each is about the drop the instruction is given as its drop. What an instruction on one drop
could do to another drop's account, were it handed that account in some other place, they do not say:
on Solana only the program that owns an account can change its data, which lean-svm's bound on what a
called program may write does not model. -/
structure Lengths (s : SvmState) (d : UInt64) : Prop where
  /-- the name prefix is no longer than the 32 bytes a drop has for it -/
  name : (s.readU8 (d + offNameLen)).toNat ≤ 32
  /-- the URI prefix is no longer than the 128 bytes a drop has for it -/
  uri : (s.readU8 (d + offUriLen)).toNat ≤ 128

/-- It is about two bytes, so it is still so in any state where those two are as they were. -/
theorem Lengths.of_frame {s t : SvmState} {d : UInt64} (h : Lengths s d)
    (hn : t.mem (d + offNameLen) = s.mem (d + offNameLen))
    (hu : t.mem (d + offUriLen) = s.mem (d + offUriLen)) : Lengths t d :=
  ⟨by show (t.mem _).toNat ≤ 32; rw [hn]; exact h.name,
   by show (t.mem _).toNat ≤ 128; rw [hu]; exact h.uri⟩

/-- Everything `createData` does. -/
theorem createData_run (data d number len : UInt64) (s s' : SvmState)
    (hl : Lengths s d)
    (hdata : data.toNat + 224 ≤ 2 ^ 64)
    (hd : d.toNat + 352 ≤ 2 ^ 64)
    (hsp : 24 ≤ s.stackSp.toNat)
    (hdd : data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat)
    (hsd : s.stackSp.toNat ≤ data.toNat ∨ data.toNat + 224 ≤ s.stackSp.toNat - 24)
    (hsdr : s.stackSp.toNat ≤ d.toNat ∨ d.toNat + 352 ≤ s.stackSp.toNat - 24)
    (h : createData data d number s = .ok len s') :
    s'.readBytes data len.toNat =
      createV1
        (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat ++ decimal number.toNat)
        (s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal number.toNat ++ dotJson) ∧
    len.toNat =
      (createV1
        (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat ++ decimal number.toNat)
        (s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal number.toNat ++ dotJson)).length ∧
    len.toNat ≤ 216 ∧
    s'.stackSp = s.stackSp - 24 ∧
    (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) →
      (x.toNat < s.stackSp.toNat - 24 ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  obtain ⟨hname, huri⟩ := hl
  unfold createData at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  clear h1 h
  obtain ⟨_, _, h1, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  clear h1 k1
  generalize hNdef : (s.readU8 (d + offNameLen)).toUInt64 = nameLen at k2
  generalize hUdef : (s.readU8 (d + offUriLen)).toUInt64 = uriLen at k2
  have hN : nameLen.toNat = (s.readU8 (d + offNameLen)).toNat := by
    rw [← hNdef]; exact UInt8.toNat_toUInt64 _
  have hU : uriLen.toNat = (s.readU8 (d + offUriLen)).toNat := by
    rw [← hUdef]; exact UInt8.toNat_toUInt64 _
  rw [← hN] at hname ⊢
  rw [← hU] at huri ⊢
  clear hN hU hNdef hUdef
  -- the scratch buffer and the digits
  obtain ⟨scratch, s1, h1, k3⟩ := bind_ok k2
  clear k2
  obtain ⟨hscdef, hm1, hsp1⟩ := stackAlloc24_ok h1
  clear h1
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h20 : (20 : UInt64).toNat = 20 := rfl
  have hsc : scratch.toNat + 24 = s.stackSp.toNat := by
    rw [hscdef, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h24]; exact hsp)), h24]
    omega
  have hsplt := s.stackSp.toNat_lt
  replace hsd : Hide (scratch.toNat + 24 ≤ data.toNat ∨ data.toNat + 224 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hsdr : Hide (scratch.toNat + 24 ≤ d.toNat ∨ d.toNat + 352 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hdd : Hide (data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat) := hdd
  have hscb : Hide (scratch.toNat + 24 = s.stackSp.toNat ∧ s.stackSp.toNat < 2 ^ 64) := ⟨hsc, hsplt⟩
  clear hscdef hsp hsc hsplt
  obtain ⟨first, s2, hwd, k4⟩ := bind_ok k3
  clear k3
  obtain ⟨e1, e2, e3, e4⟩ := writeDigits_spec _ _ _ _ _ (by ow hscb) hwd
  clear hwd
  generalize hnumdef : scratch + first = num at k4 e2
  generalize hdigdef : 20 - first = digits at k4
  have hK := decimal_length number.toNat_lt
  have hdig : digits.toNat = (decimal number.toNat).length := by
    rw [← hdigdef, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h20]; omega)), h20]
    omega
  have hnum : Hide (num.toNat + (decimal number.toNat).length = scratch.toNat + 20) := by
    show _ = _
    rw [← hnumdef, toNat_add_of_lt _ _ (by ow hscb)]
    omega
  clear hnumdef hdigdef e1 h20 h24
  -- the steps
  obtain ⟨_, s3, h3, k5⟩ := bind_ok k4
  obtain ⟨_, s4, h4, k6⟩ := bind_ok k5
  clear k4 k5
  generalize hntdef : nameLen + digits = nameTotal at k6
  obtain ⟨_, s5, h5, k7⟩ := bind_ok k6
  obtain ⟨_, s6, h6, k8⟩ := bind_ok k7
  obtain ⟨_, s7, h7, k9⟩ := bind_ok k8
  clear k6 k7 k8
  generalize hudef : data + 6 + nameTotal = u at k9
  generalize hutdef : uriLen + digits + 5 = uriTotal at k9
  obtain ⟨_, s8, h8, k10⟩ := bind_ok k9
  obtain ⟨_, s9, h9, k11⟩ := bind_ok k10
  obtain ⟨_, s10, h10, k12⟩ := bind_ok k11
  clear k9 k10 k11
  generalize hedef : u + 4 + uriLen + digits = e at k12
  obtain ⟨_, s11, h11, k13⟩ := bind_ok k12
  obtain ⟨_, s12, h12, k14⟩ := bind_ok k13
  obtain ⟨_, s13, h13, k15⟩ := bind_ok k14
  obtain ⟨hlen, rfl⟩ := pure_ok k15
  clear k12 k13 k14 k15
  -- where everything is
  have hon : Hide ((d + offName).toNat = d.toNat + 112) := by aw
  have hou : Hide ((d + offUri).toNat = d.toNat + 144) := by aw
  have hnt : Hide (nameTotal.toNat = nameLen.toNat + (decimal number.toNat).length) := by
    rw [← hntdef]; aw
  have hu : Hide (u.toNat = data.toNat + 6 + nameLen.toNat + (decimal number.toNat).length) := by
    rw [← hudef]; aw hnt
  have hut : Hide (uriTotal.toNat = uriLen.toNat + (decimal number.toNat).length + 5) := by
    rw [← hutdef]; aw
  have he : Hide (e.toNat = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal number.toNat).length) := by
    rw [← hedef]; aw hu
  have a0 : Hide ((data + 0).toNat = data.toNat) := by aw
  have a1 : Hide ((data + 1).toNat = data.toNat + 1) := by aw
  have a2 : Hide ((data + 2).toNat = data.toNat + 2) := by aw
  have a6 : Hide ((data + 6).toNat = data.toNat + 6) := by aw
  have a6n : Hide ((data + 6 + nameLen).toNat = data.toNat + 6 + nameLen.toNat) := by aw
  have u0 : Hide ((u + 0).toNat = data.toNat + 6 + nameLen.toNat + (decimal number.toNat).length) := by
    aw hu
  have u4 : Hide ((u + 4).toNat
      = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length) := by
    aw hu
  have u4u : Hide ((u + 4 + uriLen).toNat
      = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length + uriLen.toNat) := by
    aw hu
  have e0 : Hide ((e + 0).toNat = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal number.toNat).length) := by
    aw he
  have e4' : Hide ((e + 4).toNat = data.toNat + 14 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal number.toNat).length) := by
    aw he
  have e5 : Hide ((e + 5).toNat = data.toNat + 15 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal number.toNat).length) := by
    aw he
  have hlenN : len.toNat = 6 + (nameLen.toNat + (decimal number.toNat).length) + 4
      + (uriLen.toNat + (decimal number.toNat).length + 5) + 1 := by
    rw [← hlen]; aw hnt hut
  clear hntdef hudef hutdef hedef hlen
  -- what is read along the way is what was there at the start
  have hdrop : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 352 → t.mem x = s.mem x := by
    intro t ht x hx1 hx2
    rw [ht x (by ow hdd), e3 x (by ow hsdr), hm1]
  have hdigs : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      t.readBytes num digits.toNat = decimal number.toNat := by
    intro t ht
    rw [hdig]
    refine Eq.trans ?_ e2
    exact readBytes_eq_of_mem_eq (by ow hnum hscb) fun x _ _ => ht x (by ow hnum hsd)
  have hnameb : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      t.readBytes (d + offName) nameLen.toNat = s.readBytes (d + offName) nameLen.toNat :=
    fun t ht => readBytes_eq_of_mem_eq (by ow hon) fun x _ _ => hdrop t ht x (by ow hon) (by ow hon)
  have hurib : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      t.readBytes (d + offUri) uriLen.toNat = s.readBytes (d + offUri) uriLen.toNat :=
    fun t ht => readBytes_eq_of_mem_eq (by ow hou) fun x _ _ => hdrop t ht x (by ow hou) (by ow hou)
  -- the bytes, in the order they are written
  have B2 := Built.start s2 data 224
  have B3 := B2.extend (storeU8_wrote h3) (by lw a0) (by lw)
  have B4 := B3.extend (storeU8_wrote h4) (by lw a1) (by lw)
  have W5 := storeU32_wrote h5 (by ow a2)
  rw [u32Bytes_toUInt32, hnt.out] at W5
  have B5 := B4.extend W5 (by lw a2) (by lw)
  have W6 := memcpy_ok h6 (by ow a6) (by ow hon) (by ow a6 hon hdd)
  rw [hnameb s5 B5.frame] at W6
  have B6 := B5.extend W6 (by lw a6) (by lw)
  have W7 := memcpy_ok h7 (by ow a6n) (by ow hnum hscb) (by ow a6n hnum hsd)
  rw [hdigs s6 B6.frame] at W7
  have B7 := B6.extend W7 (by lw a6n) (by lw)
  have W8 := storeU32_wrote h8 (by ow u0)
  rw [u32Bytes_toUInt32, hut.out] at W8
  have B8 := B7.extend W8 (by lw u0) (by lw)
  have W9 := memcpy_ok h9 (by ow u4) (by ow hou) (by ow u4 hou hdd)
  rw [hurib s8 B8.frame] at W9
  have B9 := B8.extend W9 (by lw u4) (by lw)
  have W10 := memcpy_ok h10 (by ow u4u) (by ow hnum hscb) (by ow u4u hnum hsd)
  rw [hdigs s9 B9.frame] at W10
  have B10 := B9.extend W10 (by lw u4u) (by lw)
  have W11 := storeU32_wrote h11 (by ow e0)
  rw [u32Bytes_jso] at W11
  have B11 := B10.extend W11 (by lw e0) (by lw)
  have B12 := B11.extend (storeU8_wrote h12) (by lw e4') (by lw)
  have B13 := B12.extend (storeU8_wrote h13) (by lw e5) (by lw)
  have key := createV1_eq (s.readBytes (d + offName) nameLen.toNat)
    (s.readBytes (d + offUri) uriLen.toNat) (decimal number.toNat)
  rw [readBytes_length, readBytes_length] at key
  rw [key] at B13
  have hcl : len.toNat = (createV1
      (s.readBytes (d + offName) nameLen.toNat ++ decimal number.toNat)
      (s.readBytes (d + offUri) uriLen.toNat ++ decimal number.toNat ++ dotJson)).length := by
    rw [createV1_length, readBytes_length, readBytes_length, hlenN]
  refine ⟨?_, hcl, by omega, ?_, ?_⟩
  · rw [hcl]; exact B13.bytes
  · rw [B13.sp, e4, hsp1]
  · intro x hx1 hx2
    rw [B13.frame x hx1, e3 x (by ow hscb), hm1]

/-- "pack.json": the end of a pack's URI. -/
def packJson : List UInt8 := [0x70, 0x61, 0x63, 0x6b, 0x2e, 0x6a, 0x73, 0x6f, 0x6e]

/-- The eight bytes `writeU64` writes, in order (as `LeanDrop.VerifyCollection.u64Bytes`). -/
def u64Le (v : UInt64) : List UInt8 := u32Bytes v.toUInt32 ++ u32Bytes (v >>> 32).toUInt32

theorem wrote_writeU64' (s : SvmState) (a v : UInt64) (h : a.toNat + 8 ≤ 2 ^ 64) :
    Wrote s (s.writeU64 a v) a (u64Le v) := by
  have e4 : (a + 4).toNat = a.toNat + 4 := toNat_add_ofNat a 4 (by omega)
  have W1 := wrote_writeU32 s a v.toUInt32 (by omega)
  have W2 := wrote_writeU32 (s.writeU32 a v.toUInt32) (a + 4) (v >>> 32).toUInt32 (by rw [e4]; omega)
  have B := ((Built.start s a 8).extend W1 (by simp) (by simp [u32Bytes])).extend W2
    (by simp only [List.nil_append, u32Bytes, List.length_cons, List.length_nil]; rw [e4])
    (by simp [u32Bytes])
  rw [List.nil_append] at B
  exact ⟨B.sp, B.bytes, fun x hx => B.frame x (by
    simp only [u64Le, u32Bytes, List.length_append, List.length_cons, List.length_nil] at hx ⊢
    omega)⟩

theorem u64Le_packJso : u64Le packJso = [0x70, 0x61, 0x63, 0x6b, 0x2e, 0x6a, 0x73, 0x6f] := by decide

/-- What `packData` writes, piece by piece, is `createV1`. -/
theorem packV1_eq (nb ub dg : List UInt8) :
    [] ++ [(0 : UInt8)] ++ [0] ++ le32 (nb.length + dg.length) ++ nb ++ dg
        ++ le32 (ub.length + 9) ++ ub ++ [0x70, 0x61, 0x63, 0x6b, 0x2e, 0x6a, 0x73, 0x6f] ++ [0x6e] ++ [0]
      = createV1 (nb ++ dg) (ub ++ packJson) := by
  simp [createV1, packJson, Nat.add_assoc]

theorem packV1_length (nb ub dg : List UInt8) :
    (createV1 (nb ++ dg) (ub ++ packJson)).length
      = 6 + (nb.length + dg.length) + 4 + (ub.length + 9) + 1 := by
  simp [createV1, packJson, le32]
  omega

set_option maxHeartbeats 4000000 in
/-- **`packData`, the data of a pack.** As `createData_run`: the `len ≤ 200` bytes written at `data` are
Core's `CreateV1` for the name `prefix ++ number` and the URI `prefix ++ "pack.json"`; it takes 24 bytes
of stack and writes nothing else but the 224 bytes at `data`. -/
theorem packData_run (data d number len : UInt64) (s s' : SvmState)
    (hl : Lengths s d)
    (hdata : data.toNat + 224 ≤ 2 ^ 64)
    (hd : d.toNat + 352 ≤ 2 ^ 64)
    (hsp : 24 ≤ s.stackSp.toNat)
    (hdd : data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat)
    (hsd : s.stackSp.toNat ≤ data.toNat ∨ data.toNat + 224 ≤ s.stackSp.toNat - 24)
    (hsdr : s.stackSp.toNat ≤ d.toNat ∨ d.toNat + 352 ≤ s.stackSp.toNat - 24)
    (h : packData data d number s = .ok len s') :
    s'.readBytes data len.toNat =
      createV1
        (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat ++ decimal number.toNat)
        (s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ packJson) ∧
    len.toNat ≤ 200 ∧
    s'.stackSp = s.stackSp - 24 ∧
    (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) →
      (x.toNat < s.stackSp.toNat - 24 ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  obtain ⟨hname, huri⟩ := hl
  unfold packData at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  clear h1 h
  obtain ⟨_, _, h1, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  clear h1 k1
  generalize hNdef : (s.readU8 (d + offNameLen)).toUInt64 = nameLen at k2
  generalize hUdef : (s.readU8 (d + offUriLen)).toUInt64 = uriLen at k2
  have hN : nameLen.toNat = (s.readU8 (d + offNameLen)).toNat := by
    rw [← hNdef]; exact UInt8.toNat_toUInt64 _
  have hU : uriLen.toNat = (s.readU8 (d + offUriLen)).toNat := by
    rw [← hUdef]; exact UInt8.toNat_toUInt64 _
  rw [← hN] at hname ⊢
  rw [← hU] at huri ⊢
  clear hN hU hNdef hUdef
  obtain ⟨scratch, s1, h1, k3⟩ := bind_ok k2
  clear k2
  obtain ⟨hscdef, hm1, hsp1⟩ := stackAlloc24_ok h1
  clear h1
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h20 : (20 : UInt64).toNat = 20 := rfl
  have hsc : scratch.toNat + 24 = s.stackSp.toNat := by
    rw [hscdef, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h24]; exact hsp)), h24]
    omega
  have hsplt := s.stackSp.toNat_lt
  replace hsd : Hide (scratch.toNat + 24 ≤ data.toNat ∨ data.toNat + 224 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hsdr : Hide (scratch.toNat + 24 ≤ d.toNat ∨ d.toNat + 352 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hdd : Hide (data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat) := hdd
  have hscb : Hide (scratch.toNat + 24 = s.stackSp.toNat ∧ s.stackSp.toNat < 2 ^ 64) := ⟨hsc, hsplt⟩
  clear hscdef hsp hsc hsplt
  obtain ⟨first, s2, hwd, k4⟩ := bind_ok k3
  clear k3
  obtain ⟨e1, e2, e3, e4⟩ := writeDigits_spec _ _ _ _ _ (by ow hscb) hwd
  clear hwd
  generalize hnumdef : scratch + first = num at k4 e2
  generalize hdigdef : 20 - first = digits at k4
  have hK := decimal_length number.toNat_lt
  have hdig : digits.toNat = (decimal number.toNat).length := by
    rw [← hdigdef, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h20]; omega)), h20]
    omega
  have hnum : Hide (num.toNat + (decimal number.toNat).length = scratch.toNat + 20) := by
    show _ = _
    rw [← hnumdef, toNat_add_of_lt _ _ (by ow hscb)]
    omega
  clear hnumdef hdigdef e1 h20 h24
  obtain ⟨_, s3, h3, k5⟩ := bind_ok k4
  obtain ⟨_, s4, h4, k6⟩ := bind_ok k5
  clear k4 k5
  generalize hntdef : nameLen + digits = nameTotal at k6
  obtain ⟨_, s5, h5, k7⟩ := bind_ok k6
  obtain ⟨_, s6, h6, k8⟩ := bind_ok k7
  obtain ⟨_, s7, h7, k9⟩ := bind_ok k8
  clear k6 k7 k8
  generalize hudef : data + 6 + nameTotal = u at k9
  generalize hutdef : uriLen + 9 = uriTotal at k9
  obtain ⟨_, s8, h8, k10⟩ := bind_ok k9
  obtain ⟨_, s9, h9, k11⟩ := bind_ok k10
  clear k9 k10
  generalize hedef : u + 4 + uriLen = e at k11
  obtain ⟨_, s10, h10, k12⟩ := bind_ok k11
  obtain ⟨_, s11, h11, k13⟩ := bind_ok k12
  obtain ⟨_, s12, h12, k14⟩ := bind_ok k13
  obtain ⟨hlen, rfl⟩ := pure_ok k14
  clear k11 k12 k13 k14
  have hon : Hide ((d + offName).toNat = d.toNat + 112) := by aw
  have hou : Hide ((d + offUri).toNat = d.toNat + 144) := by aw
  have hnt : Hide (nameTotal.toNat = nameLen.toNat + (decimal number.toNat).length) := by
    rw [← hntdef]; aw
  have hu : Hide (u.toNat = data.toNat + 6 + nameLen.toNat + (decimal number.toNat).length) := by
    rw [← hudef]; aw hnt
  have hut : Hide (uriTotal.toNat = uriLen.toNat + 9) := by
    rw [← hutdef]; aw
  have he : Hide (e.toNat = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat) := by
    rw [← hedef]; aw hu
  have a0 : Hide ((data + 0).toNat = data.toNat) := by aw
  have a1 : Hide ((data + 1).toNat = data.toNat + 1) := by aw
  have a2 : Hide ((data + 2).toNat = data.toNat + 2) := by aw
  have a6 : Hide ((data + 6).toNat = data.toNat + 6) := by aw
  have a6n : Hide ((data + 6 + nameLen).toNat = data.toNat + 6 + nameLen.toNat) := by aw
  have u0 : Hide ((u + 0).toNat = data.toNat + 6 + nameLen.toNat + (decimal number.toNat).length) := by
    aw hu
  have u4 : Hide ((u + 4).toNat
      = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length) := by
    aw hu
  have e0 : Hide ((e + 0).toNat = data.toNat + 10 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat) := by
    aw he
  have e8' : Hide ((e + 8).toNat = data.toNat + 18 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat) := by
    aw he
  have e9 : Hide ((e + 9).toNat = data.toNat + 19 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat) := by
    aw he
  have hlenN : len.toNat = 6 + (nameLen.toNat + (decimal number.toNat).length) + 4
      + (uriLen.toNat + 9) + 1 := by
    rw [← hlen]; aw hnt hut
  clear hntdef hudef hutdef hedef hlen
  have hdrop : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 352 → t.mem x = s.mem x := by
    intro t ht x hx1 hx2
    rw [ht x (by ow hdd), e3 x (by ow hsdr), hm1]
  have hdigs : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      t.readBytes num digits.toNat = decimal number.toNat := by
    intro t ht
    rw [hdig]
    refine Eq.trans ?_ e2
    exact readBytes_eq_of_mem_eq (by ow hnum hscb) fun x _ _ => ht x (by ow hnum hsd)
  have hnameb : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      t.readBytes (d + offName) nameLen.toNat = s.readBytes (d + offName) nameLen.toNat :=
    fun t ht => readBytes_eq_of_mem_eq (by ow hon) fun x _ _ => hdrop t ht x (by ow hon) (by ow hon)
  have hurib : ∀ t : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → t.mem x = s2.mem x) →
      t.readBytes (d + offUri) uriLen.toNat = s.readBytes (d + offUri) uriLen.toNat :=
    fun t ht => readBytes_eq_of_mem_eq (by ow hou) fun x _ _ => hdrop t ht x (by ow hou) (by ow hou)
  have B2 := Built.start s2 data 224
  have B3 := B2.extend (storeU8_wrote h3) (by lw a0) (by lw)
  have B4 := B3.extend (storeU8_wrote h4) (by lw a1) (by lw)
  have W5 := storeU32_wrote h5 (by ow a2)
  rw [u32Bytes_toUInt32, hnt.out] at W5
  have B5 := B4.extend W5 (by lw a2) (by lw)
  have W6 := memcpy_ok h6 (by ow a6) (by ow hon) (by ow a6 hon hdd)
  rw [hnameb s5 B5.frame] at W6
  have B6 := B5.extend W6 (by lw a6) (by lw)
  have W7 := memcpy_ok h7 (by ow a6n) (by ow hnum hscb) (by ow a6n hnum hsd)
  rw [hdigs s6 B6.frame] at W7
  have B7 := B6.extend W7 (by lw a6n) (by lw)
  have W8 := storeU32_wrote h8 (by ow u0)
  rw [u32Bytes_toUInt32, hut.out] at W8
  have B8 := B7.extend W8 (by lw u0) (by lw)
  have W9 := memcpy_ok h9 (by ow u4) (by ow hou) (by ow u4 hou hdd)
  rw [hurib s8 B8.frame] at W9
  have B9 := B8.extend W9 (by lw u4) (by lw)
  have W10 : Wrote s9 s10 (e + 0) (u64Le packJso) := by
    simp only [storeU64, rawStoreU64] at h10
    cases h10
    exact wrote_writeU64' _ _ _ (by ow e0)
  rw [u64Le_packJso] at W10
  have B10 := B9.extend W10 (by lw e0) (by lw)
  have B11 := B10.extend (storeU8_wrote h11) (by lw e8') (by lw)
  have B12 := B11.extend (storeU8_wrote h12) (by lw e9) (by lw)
  have key := packV1_eq (s.readBytes (d + offName) nameLen.toNat)
    (s.readBytes (d + offUri) uriLen.toNat) (decimal number.toNat)
  rw [readBytes_length, readBytes_length] at key
  rw [key] at B12
  have hcl : len.toNat = (createV1
      (s.readBytes (d + offName) nameLen.toNat ++ decimal number.toNat)
      (s.readBytes (d + offUri) uriLen.toNat ++ packJson)).length := by
    rw [packV1_length, readBytes_length, readBytes_length, hlenN]
  refine ⟨?_, by omega, ?_, ?_⟩
  · rw [hcl]; exact B12.bytes
  · rw [B12.sp, e4, hsp1]
  · intro x hx1 hx2
    rw [B12.frame x hx1, e3 x (by ow hscb), hm1]

/-- **`createData`.** For the drop whose account data is at `d`, with a name prefix of `nameLen ≤ 32`
bytes and a URI prefix of `uriLen ≤ 128` bytes (`Lengths`: what `open` checks before it records them,
and what the drop's account says from then on), the `len ≤ 216` bytes written at `data` are exactly
Metaplex Core's `CreateV1` for the name `prefix ++ number` and the URI `prefix ++ number ++ ".json"`,
the number in decimal; and the drop's account data is untouched.

The hypotheses: no address wraps around `2^64`, and the three regions do not overlap: the 224 bytes at
`data`, the first 352 bytes of the drop's data at `d` (all of it that is read), and the 24 bytes of scratch that `stackAlloc 24` takes just below
`s.stackSp`. In the program `data` is what `stackAlloc 224` has just returned, so `s.stackSp = data`
and the scratch is the 24 bytes just below `data`, which `hsd` allows. -/
theorem createData_spec (data d number len : UInt64) (s s' : SvmState)
    (hl : Lengths s d)
    (hdata : data.toNat + 224 ≤ 2 ^ 64)
    (hd : d.toNat + 352 ≤ 2 ^ 64)
    (hsp : 24 ≤ s.stackSp.toNat)
    (hdd : data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat)
    (hsd : s.stackSp.toNat ≤ data.toNat ∨ data.toNat + 224 ≤ s.stackSp.toNat - 24)
    (hsdr : s.stackSp.toNat ≤ d.toNat ∨ d.toNat + 352 ≤ s.stackSp.toNat - 24)
    (h : createData data d number s = .ok len s') :
    let name := s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat ++ decimal number.toNat
    let uri := s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal number.toNat
      ++ dotJson
    s'.readBytes data len.toNat = createV1 name uri ∧
    len.toNat = (createV1 name uri).length ∧
    len.toNat ≤ 216 ∧
    (∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 352 → s'.mem x = s.mem x) := by
  obtain ⟨r1, r2, r3, _, r5⟩ := createData_run data d number len s s' hl hdata hd hsp hdd hsd hsdr h
  exact ⟨r1, r2, r3, fun x h1 h2 => r5 x (by omega) (by omega)⟩

/-! ## They always run

Neither function has a failing path, so the theorems above are never about nothing. -/

theorem writeDigits_ok (buf : UInt64) :
    ∀ (k : Nat) (pos n fuel : UInt64) (s : SvmState), fuel.toNat = k →
      ∃ first s', writeDigits buf pos n fuel s = .ok first s' := by
  intro k
  induction k with
  | zero =>
    intro pos n fuel s hk
    have hf : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [writeDigits]
    simp only [hf, ↓reduceDIte]
    exact ⟨_, _, rfl⟩
  | succ k ih =>
    intro pos n fuel s hk
    have hf : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hfuel1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [writeDigits]
    simp only [hf, ↓reduceDIte, Bind.bind, SolanaM.bind, storeU8, rawStoreU8]
    by_cases hr : (n / 10 == 0) = true
    · simp only [hr, ite_true]
      exact ⟨_, _, rfl⟩
    · simp only [hr]
      exact ih _ _ _ _ hfuel1

theorem ok_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 : SvmState} {a : α}
    {r : SvmStep β} (h : m s = .ok a s1) (hk : f a s1 = r) : (m >>= f) s = r := by
  simp only [Bind.bind, SolanaM.bind, h, hk]

theorem createData_ok (data d number : UInt64) (s : SvmState) :
    ∃ len s', createData data d number s = .ok len s' := by
  obtain ⟨scratch, s1, ha⟩ : ∃ p s1, stackAlloc 24 s = .ok p s1 := ⟨_, _, rfl⟩
  obtain ⟨first, s2, hw⟩ := writeDigits_ok scratch 20 20 number 20 s1 rfl
  apply Exists.intro
  apply Exists.intro
  unfold createData
  apply ok_bind; exact rfl
  apply ok_bind; exact rfl
  apply ok_bind ha
  apply ok_bind hw
  iterate 11 (apply ok_bind; exact rfl)
  rfl

theorem packData_ok (data d number : UInt64) (s : SvmState) :
    ∃ len s', packData data d number s = .ok len s' := by
  obtain ⟨scratch, s1, ha⟩ : ∃ p s1, stackAlloc 24 s = .ok p s1 := ⟨_, _, rfl⟩
  obtain ⟨first, s2, hw⟩ := writeDigits_ok scratch 20 20 number 20 s1 rfl
  apply Exists.intro
  apply Exists.intro
  unfold packData
  apply ok_bind; exact rfl
  apply ok_bind; exact rfl
  apply ok_bind ha
  apply ok_bind hw
  iterate 10 (apply ok_bind; exact rfl)
  rfl

end LeanDrop.VerifyNames
