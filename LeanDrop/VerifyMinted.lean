import LeanDrop.Bytes
import LeanDrop.VerifyWrites

/-!
# A claim's check of the NFT, verified

A claim asks Metaplex Core to make the NFT and then reads the account back: `LeanDrop.checkMinted`,
which `payAndMint` runs straight after its call to Core. This file is about that function alone, as
lean-svm runs it, with nothing assumed of Core or of any other program: it makes no call.

* `checkMinted_run`: everything a `checkMinted` that goes through says of the state it ran in, and
  the state it left, with no side condition at all.
* `checkMinted_ok`: the same in the lengths a reader wants (`dataLen + 64` bytes of the account against
  `dataLen - 2` of the instruction's data), with the two conditions that form needs.
* `checkMinted_frame`: what it writes, alone: 4 of the 8 bytes of stack it takes.

What it finds, of the state `t` it runs in: the asset's account is owned by Core's address; its data
is `dataLen + 64` bytes long; and those bytes are `1` (an asset), the buyer's address, `2` (its update
authority is a collection), the collection's address, and then the very bytes that were sent to Core
after the first two: the name and the URI, each a 32-bit length and its bytes, and the `0` that ends
them. What it leaves: the state it ran in, but for the 8 bytes of stack it takes, in the first four of
which is the answer of the comparison, 0.

What these lengths and bytes come to at a claim (an asset owned by the claim's buyer, in the drop's
collection, with the name and the URI of the drop's next NFT) is `LeanDrop.VerifyNft`.

## What is assumed, and what is not

Nothing, for `checkMinted_run`. In particular:

* not that the ranges compared do not wrap around `2^64`. `SvmState.readBytes` steps from an address
  to the next as lean-svm's comparison does (`LeanDrop.Bytes.memcmpLoop_zero`), so a range that wraps
  is compared, and read here, as the same bytes;
* not that the word the answer is written to is off the ranges compared. lean-svm's `sysMemcmp`
  compares first, in the memory as it is, and writes after: what was compared is the state `t`, and
  that is the state these are about;
* not that there is stack to take. With less than 8 bytes below the stack pointer the address of the
  answer wraps around to the top of memory, and the answer is still read back as written
  (`LeanDrop.Bytes.readU32_writeU32_same`).

`checkMinted_ok` takes two things, each for one of its conclusions as worded:

* `2 ≤ dataLen`, for the data to be `dataLen + 64` bytes against `dataLen - 2`. The program compares
  `dataLen - 2` bytes as a 64-bit number; with `dataLen` 0 or 1 that is `2^64 - 2` or `2^64 - 1`
  bytes and not none, and 66 bytes and none are not `dataLen + 64` bytes. A claim's `dataLen` is at
  least 11.
* 8 bytes of stack, for "every byte outside the 4 at the new stack pointer is as it was" to speak of
  4 bytes of the stack and not of 4 that wrapped around.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyMinted

open LeanSVM LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
open LeanDrop.VerifyNames (readBytes_append readBytes_congr)
open LeanDrop.Bytes (memcmpLoop_zero readU32_writeU32_same)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- Taking 8 bytes of stack: the stack pointer goes down by 8, and that is all. -/
theorem stackAlloc8_ok {p : UInt64} {s s' : SvmState} (h : stackAlloc 8 s = .ok p s') :
    p = s.stackSp - 8 ∧ s' = { s with stackSp := s.stackSp - 8 } := by
  simp only [stackAlloc, rawStackAlloc] at h
  cases h; exact ⟨rfl, rfl⟩

/-- **Everything `checkMinted` finds, and all it does.** If `checkMinted asset buyer collection data
dataLen` goes through from `t` to `t'`, then in `t`:

* the address at the asset's owner is Metaplex Core's;
* the length of the asset's data, as its entry has it, is `dataLen + 64`;
* the first 66 bytes of that data and as many after them as were compared are `1`, the 32 bytes of the
  buyer's address, `2`, the 32 bytes of the collection's address, and the bytes at `data + 2`: as many
  of those as the program compared, which is `dataLen - 2` as a 64-bit number;

and `t'` is `t` with the stack pointer 8 lower and a 32-bit 0 written there: the answer of the
comparison, which the program reads back. Nothing else differs, and nothing is assumed. -/
theorem checkMinted_run {asset buyer collection : AccountView} {data dataLen : UInt64}
    {t t' : SvmState} (h : checkMinted asset buyer collection data dataLen t = .ok () t') :
    IsCore t (AccountView.ownerPtr asset) ∧
    t.readU64 (asset + ABI.accDataLenOffset) = dataLen + 64 ∧
    t.readBytes (AccountView.dataPtr asset) (66 + (dataLen - 2).toNat)
      = [1] ++ t.readBytes (AccountView.keyPtr buyer) 32 ++ [2]
        ++ t.readBytes (AccountView.keyPtr collection) 32
        ++ t.readBytes (data + 2) (dataLen - 2).toNat ∧
    t' = ({ t with stackSp := t.stackSp - 8 } : SvmState).writeU32 (t.stackSp - 8) 0 := by
  unfold checkMinted at h
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcore⟩ := isCoreKey_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb, rfl⟩ := require_ok' h1
  obtain ⟨len, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlen, rfl⟩ := require_ok' h1
  obtain ⟨k1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hk1, rfl⟩ := require_ok' h1
  obtain ⟨b1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb1, rfl⟩ := require_ok' h1
  obtain ⟨k2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hk2, rfl⟩ := require_ok' h1
  obtain ⟨b2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcoll⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb2, rfl⟩ := require_ok' h1
  clear h1
  -- the 8 bytes of stack, and the comparison written to them
  obtain ⟨out, s1, ha, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := stackAlloc8_ok ha
  clear ha
  obtain ⟨_, s2, hm, h⟩ := bind_ok h
  have e2 : s2 = ({ t with stackSp := t.stackSp - 8 } : SvmState).writeU32 (t.stackSp - 8)
      (({ t with stackSp := t.stackSp - 8 } : SvmState).memcmpLoop (AccountView.dataPtr asset + 66)
        (data + 2) (dataLen - 2).toNat 0) := by
    unfold sysMemcmp at hm; cases hm; rfl
  subst e2
  clear hm
  obtain ⟨w, s3, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h1
  obtain ⟨hz, rfl⟩ := require_ok' h
  -- the answer read back is the answer written, and it is 0
  rw [UInt64.add_zero, readU32_writeU32_same] at hz
  replace hz : ({ t with stackSp := t.stackSp - 8 } : SvmState).memcmpLoop
      (AccountView.dataPtr asset + 66) (data + 2) (dataLen - 2).toNat 0 = 0 := by simpa using hz
  refine ⟨hcore hb, by simpa using hlen, ?_, by rw [hz]⟩
  -- so the bytes compared are the same: in `t`, whose memory the comparison read
  have hcmp := memcmpLoop_zero _ _ _ _ _ hz
  rw [UInt64.add_zero, UInt64.add_zero] at hcmp
  have hrb : ∀ (a : UInt64) (n : Nat),
      ({ t with stackSp := t.stackSp - 8 } : SvmState).readBytes a n = t.readBytes a n :=
    fun a n => readBytes_congr fun _ _ => rfl
  rw [hrb, hrb] at hcmp
  have e0 : AccountView.dataPtr asset + 0 = AccountView.dataPtr asset := UInt64.add_zero _
  rw [e0] at hk1
  replace hk1 : t.readU8 (AccountView.dataPtr asset) = 1 := by simpa using hk1
  replace hk2 : t.readU8 (AccountView.dataPtr asset + 33) = 2 := by simpa using hk2
  have e33 : AccountView.dataPtr asset + UInt64.ofNat 1 + UInt64.ofNat 32
      = AccountView.dataPtr asset + 33 := by rw [UInt64.add_assoc]; rfl
  have e34 : AccountView.dataPtr asset + 33 + UInt64.ofNat 1 = AccountView.dataPtr asset + 34 := by
    rw [UInt64.add_assoc]; rfl
  have e66 : AccountView.dataPtr asset + 34 + UInt64.ofNat 32 = AccountView.dataPtr asset + 66 := by
    rw [UInt64.add_assoc]; rfl
  have e : 66 + (dataLen - 2).toNat = 1 + (32 + (1 + (32 + (dataLen - 2).toNat))) := by omega
  rw [e]
  rw [readBytes_append, readBytes_append, e33, readBytes_append, e34, readBytes_append, e66, hcmp]
  have o1 : t.readBytes (AccountView.dataPtr asset) 1 = [1] := by
    show [t.readU8 (AccountView.dataPtr asset)] = [1]
    rw [hk1]
  have o2 : t.readBytes (AccountView.dataPtr asset + 33) 1 = [2] := by
    show [t.readU8 (AccountView.dataPtr asset + 33)] = [2]
    rw [hk2]
  have ob : t.readBytes (AccountView.dataPtr asset + UInt64.ofNat 1) 32
      = t.readBytes (AccountView.keyPtr buyer) 32 := sameKey_bytes (hown hb1)
  have oc : t.readBytes (AccountView.dataPtr asset + 34) 32
      = t.readBytes (AccountView.keyPtr collection) 32 := sameKey_bytes (hcoll hb2)
  rw [o1, o2, ob, oc]
  simp only [List.append_assoc]

/-- **`checkMinted` writes only to the 8 bytes of stack it takes.** With 8 bytes of stack to take, a
`checkMinted` that goes through leaves the stack pointer 8 lower, the model of the other programs as
it was, and every byte as it was but the 4 at the new stack pointer, where the answer of the
comparison is. (`checkMinted_run` says what `t'` is exactly, with nothing assumed; the 8 bytes are for
those 4 to be the stack's and not 4 at the top of memory.) -/
theorem checkMinted_frame {asset buyer collection : AccountView} {data dataLen : UInt64}
    {t t' : SvmState} (h : checkMinted asset buyer collection data dataLen t = .ok () t')
    (hsp : 8 ≤ t.stackSp.toNat) :
    t'.stackSp.toNat + 8 = t.stackSp.toNat ∧ t'.cpiHandler = t.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < t'.stackSp.toNat ∨ t'.stackSp.toNat + 4 ≤ x.toNat) →
      t'.mem x = t.mem x := by
  obtain ⟨-, -, -, rfl⟩ := checkMinted_run h
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have esp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e8]; exact hsp)), e8]
  have hlt := t.stackSp.toNat_lt
  refine ⟨?_, rfl, fun x hx => ?_⟩
  · show (t.stackSp - 8).toNat + 8 = t.stackSp.toNat
    omega
  · replace hx : x.toNat < (t.stackSp - 8).toNat ∨ (t.stackSp - 8).toNat + 4 ≤ x.toNat := hx
    exact writeU32_frame _ _ x _ (by omega) hx

/-- **What `checkMinted` gives.** If `checkMinted asset buyer collection data dataLen` goes through
from `t` to `t'`, with `dataLen` at least 2 and 8 bytes of stack to take, then in `t`, the state it
ran in:

* the asset's account is owned by Metaplex Core's address;
* its data is `dataLen + 64` bytes long, as its entry has it;
* and those bytes are `1`, the buyer's address, `2`, the collection's address, and the `dataLen - 2`
  bytes at `data + 2`: all of the instruction's data that was sent to Core but its first two bytes;

and `t'` is `t` but for the stack pointer, which is 8 lower, and the 4 bytes there, where the answer
of the comparison is: every other byte is as it was, and so is the model of the other programs.

Nothing is assumed of where the asset, the two addresses or the data are, nor that they do not wrap
around `2^64`, nor that the answer is written off them: `checkMinted_run`, which this is, takes
nothing. The two conditions are for the wording: with `dataLen` below 2 the program compares
`dataLen - 2` bytes as a 64-bit number, which is not none; and with less than 8 bytes below the stack
pointer the answer is written at the top of memory. -/
theorem checkMinted_ok {asset buyer collection : AccountView} {data dataLen : UInt64}
    {t t' : SvmState} (h : checkMinted asset buyer collection data dataLen t = .ok () t')
    (hlen : 2 ≤ dataLen.toNat) (hsp : 8 ≤ t.stackSp.toNat) :
    IsCore t (AccountView.ownerPtr asset) ∧
    t.readU64 (asset + ABI.accDataLenOffset) = dataLen + 64 ∧
    t.readBytes (AccountView.dataPtr asset) (dataLen.toNat + 64)
      = [1] ++ t.readBytes (AccountView.keyPtr buyer) 32 ++ [2]
        ++ t.readBytes (AccountView.keyPtr collection) 32
        ++ t.readBytes (data + 2) (dataLen.toNat - 2) ∧
    t'.stackSp.toNat + 8 = t.stackSp.toNat ∧ t'.cpiHandler = t.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < t'.stackSp.toNat ∨ t'.stackSp.toNat + 4 ≤ x.toNat) →
      t'.mem x = t.mem x := by
  obtain ⟨hcore, hl, hbytes, -⟩ := checkMinted_run h
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have en : (dataLen - 2).toNat = dataLen.toNat - 2 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e2]; exact hlen)), e2]
  rw [en] at hbytes
  refine ⟨hcore, hl, ?_, checkMinted_frame h hsp⟩
  have e : dataLen.toNat + 64 = 66 + (dataLen.toNat - 2) := by omega
  rw [e]
  exact hbytes

end LeanDrop.VerifyMinted
