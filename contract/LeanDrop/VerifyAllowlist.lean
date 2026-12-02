import LeanDrop.VerifyWindow

/-!
# The allowlist, verified

A drop can be opened with the root of a Merkle tree of the wallets that may claim from it.
`LeanDrop.Program` applies that to a claim with `allowRule`, which reads the root from the drop's
account and, if it is not zeros, hashes the buyer's address into a leaf and works its way up from it
with `merkleUp`, by the proof the claim carries in its data, and refuses unless it arrives at the
root. These theorems are about those functions themselves, as lean-svm runs them over its machine
state `SvmState`. The SHA-256 is lean-svm's `LeanSVM.Sha256.hash`, which its `sol_sha256` is defined
by.

* `leaf`, `node` and `climb` are the specification of the tree, over lists of bytes: a leaf is the
  SHA-256 of a zero byte and a wallet's address; what is above two hashes is the SHA-256 of a one byte
  and the two of them; and `climb h path proof` goes up from the hash `h` by the hashes in `proof`,
  lowest first, bit `i` of `path` saying on which side the `i`th of them goes.
* `pubkeyCopy_run`: copying an address writes only the 32 bytes it is copied to, and leaves there the
  32 bytes that were at the source.
* `merkleUp_ok`: if `merkleUp buf sib path fuel` succeeds from a state where the buffer is laid out as
  it expects (`ProofBuf`), the 32 bytes at `buf + 8` are left holding `climb` of the 32 bytes that were
  there, `path`, and the `fuel` hashes of 32 bytes at `sib` (`chunks`), as they were when it began. And
  it wrote only within the 120 bytes of `buf`.
* `allowRule_ok`: if `allowRule d buyerKey ixPtr ixLen` passes at a state `s`, then either the drop's
  root is zeros and nothing at all changed; or the instruction's data is 5 bytes and `k` hashes of 32,
  `k` at most 32, and `climb` from the `leaf` of the buyer's address, by the 32-bit number at
  `ixPtr + 1` and those `k` hashes, is the drop's root. Either way nothing changed but the 120 bytes
  of stack below the stack pointer (`Took s s' 120`). `allowRule_frame` is that last part alone, which
  assumes nothing of where things are.
* `allowRule_passes_or_not_allowed`, `allowRule_not_allowed`: run forward, on a drop with a root and
  given data of the right shape, the rule either passes or refuses with `errNotAllowed`; so a proof
  that does not climb to the root is refused with that error. `merkleUp_runs`: `merkleUp` always
  runs.
* `root`, `proofFor` and `climb_proofFor`: in the specification, for a tree over `2^n` hashes, going
  up from the `i`th of them by the proof made for it gives the root. So a wallet on the list can
  always be given a proof (`listed_wallet_has_proof`).
* `climb_to_root`, `allowed_wallet_is_listed`: and a proof of `n` hashes that climbs to that root
  either starts from the hash the tree has at that place, or there are two different strings of bytes
  with the same SHA-256 (`Collision`).

The hashing is done in a buffer on the stack. So the theorems about what was hashed assume that the
drop's root, the buyer's address and the instruction's data are not in the 120 bytes of stack the rule
takes, and do not wrap around `2^64` (`LeanDrop.VerifyWindow.OffStackOf`). Solana puts the stack at
`0x200000000` and everything an instruction is given at `0x400000000`.

A claim checks its allowlist after the time and before the buyer's receipt. The last part of this file
is for carrying what is read after it back to the state the claim began in: `Took`, which is what
`TookClock` and `TookStack` say with the number of bytes left open.

## What these do not say

That only the wallets on the list can claim. A wallet that is not on the list passes if it is given a
proof that climbs to the root all the same, and that there is none is not a property of this program:
it is that no one can find two inputs SHA-256 hashes alike, which is believed and not proven.
`climb_to_root` says what such a proof would come with, and no more than that: its `Collision` is a
statement that is true of SHA-256, by counting, so the theorem does not rule such a proof out.

Nor that the root a drop holds is the root of any list: an opening records the 32 bytes it is given
(`LeanDrop.VerifyWrites.openDrop_records_root`). And `allowRule` does not say the clock is as it was;
it does not ask the time, and nothing after it in a claim reads the clock.

`rawLoadU64_ok`, `rawStoreU64_ok`, `words_bytes` and `pubkeyCopy_run` were in `LeanDrop.VerifyWrites`;
they are here so that both files can use them. No proof here uses `bv_decide`, nor any lemma of
lean-svm's that does.
-/

namespace LeanDrop.VerifyAllowlist

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow
open LeanDrop.VerifyNames (readBytes_length readBytes_congr readBytes_append readBytes_eq_of_mem_eq
  ok_bind)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## The tree -/

/-- The leaf of a wallet: the SHA-256 of a zero byte and the wallet's address. -/
def leaf (key : List UInt8) : List UInt8 := Sha256.hash ([0] ++ key)

/-- What is above two hashes: the SHA-256 of a one byte, the left one and the right one. The two bytes
keep a leaf from being taken for what is above two others. -/
def node (l r : List UInt8) : List UInt8 := Sha256.hash ([1] ++ l ++ r)

/-- Up the tree from the hash `h`, by the hashes in the proof, lowest first. At each level the lowest
bit of `path` says on which side the proof's hash goes (0: `h` is the left one and the proof's the
right; 1: the other way round), and `path` moves on by a bit. So bit `i` of `path` is the side at
level `i`. -/
def climb : List UInt8 → Nat → List (List UInt8) → List UInt8
  | h, _, [] => h
  | h, path, sib :: proof => climb (if path % 2 = 0 then node h sib else node sib h) (path / 2) proof

example (h : List UInt8) (path : Nat) : climb h path [] = h := rfl

example (h a b : List UInt8) : climb h 0b10 [a, b] = node b (node h a) := rfl

/-! ## Copying an address -/

theorem rawLoadU64_ok {p v : UInt64} {s s' : SvmState} (h : rawLoadU64 p s = .ok v s') :
    v = s.readU64 p ∧ s = s' := by
  unfold rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

theorem rawStoreU64_ok {p v : UInt64} {s s' : SvmState} {u : Unit}
    (h : rawStoreU64 p v s = .ok u s') : s' = s.writeU64 p v := by
  unfold rawStoreU64 at h; cases h; rfl

/-- Four words that are the same are the same 32 bytes, in two states and at two places. -/
theorem words_bytes {s t : SvmState} {p q : Ptr} (h0 : s.readU64 p = t.readU64 q)
    (h1 : s.readU64 (p + 8) = t.readU64 (q + 8)) (h2 : s.readU64 (p + 16) = t.readU64 (q + 16))
    (h3 : s.readU64 (p + 24) = t.readU64 (q + 24)) : s.readBytes p 32 = t.readBytes q 32 := by
  have e16 : ∀ x : UInt64, x + UInt64.ofNat 8 + UInt64.ofNat 8 = x + 16 := fun x => by
    rw [UInt64.add_assoc]; rfl
  have e24 : ∀ x : UInt64, x + 16 + UInt64.ofNat 8 = x + 24 := fun x => by
    rw [UInt64.add_assoc]; rfl
  show s.readBytes p (8 + (8 + (8 + 8))) = t.readBytes q (8 + (8 + (8 + 8)))
  rw [VerifyNames.readBytes_append, VerifyNames.readBytes_append, VerifyNames.readBytes_append,
    VerifyNames.readBytes_append, VerifyNames.readBytes_append, VerifyNames.readBytes_append,
    e16, e16, e24, e24]
  rw [readU64_bytes h0, readU64_bytes (a := p + UInt64.ofNat 8) (b := q + UInt64.ofNat 8) h1,
    readU64_bytes h2, readU64_bytes h3]

/-- `pubkeyCopy` writes only the 32 bytes at `dst`; and when the 32 bytes at `src` do not wrap around
`2^64` and are none of those, it leaves at `dst` the 32 bytes that were at `src`. -/
theorem pubkeyCopy_run {dst src : Ptr} {s s' : SvmState} {u : Unit}
    (h : pubkeyCopy dst src s = .ok u s') (hd : dst.toNat + 32 ≤ 2 ^ 64) :
    Touch s s' dst.toNat (dst.toNat + 32) ∧
    (src.toNat + 32 ≤ 2 ^ 64 → (src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) →
      s'.readBytes dst 32 = s.readBytes src 32) := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s0, l0, h⟩ := bind_ok h
  obtain ⟨hw0, rfl⟩ := rawLoadU64_ok l0
  obtain ⟨_, s1, k0, h⟩ := bind_ok h
  obtain ⟨w1, s1', l1, h⟩ := bind_ok h
  obtain ⟨hw1, rfl⟩ := rawLoadU64_ok l1
  obtain ⟨_, s2, k1, h⟩ := bind_ok h
  obtain ⟨w2, s2', l2, h⟩ := bind_ok h
  obtain ⟨hw2, rfl⟩ := rawLoadU64_ok l2
  obtain ⟨_, s3, k2, h⟩ := bind_ok h
  obtain ⟨w3, s3', l3, h⟩ := bind_ok h
  obtain ⟨hw3, rfl⟩ := rawLoadU64_ok l3
  have e0 := rawStoreU64_ok k0
  have e1 := rawStoreU64_ok k1
  have e2 := rawStoreU64_ok k2
  have e3 := rawStoreU64_ok h
  clear l0 l1 l2 l3 k0 k1 k2 h
  have T0 : Touch s s1 dst.toNat (dst.toNat + 8) := by
    rw [e0]; exact (writeU64_touch _ _ _ (Nat.le_refl _) (Nat.le_refl _) (by omega)).1
  have T1 : Touch s1 s2 (dst.toNat + 8) (dst.toNat + 16) := by
    rw [e1]; exact (writeU64_touch _ _ _ (by aw) (by aw) (by omega)).1
  have T2 : Touch s2 s3 (dst.toNat + 16) (dst.toNat + 24) := by
    rw [e2]; exact (writeU64_touch _ _ _ (by aw) (by aw) (by omega)).1
  have T3 : Touch s3 s' (dst.toNat + 24) (dst.toNat + 32) := by
    rw [e3]; exact (writeU64_touch _ _ _ (by aw) (by aw) (by omega)).1
  have r0 : s1.readU64 dst = w0 := by rw [e0]; exact readU64_writeU64 _ _ _ (by omega)
  have r1 : s2.readU64 (dst + 8) = w1 := by rw [e1]; exact readU64_writeU64 _ _ _ (by aw)
  have r2 : s3.readU64 (dst + 16) = w2 := by rw [e2]; exact readU64_writeU64 _ _ _ (by aw)
  have r3 : s'.readU64 (dst + 24) = w3 := by rw [e3]; exact readU64_writeU64 _ _ _ (by aw)
  clear e0 e1 e2 e3
  refine ⟨(((T0.mono (Nat.le_refl _) (by omega)).trans (T1.mono (by omega) (by omega))).trans
    (T2.mono (by omega) (by omega))).trans (T3.mono (by omega) (Nat.le_refl _)), fun hs hdis => ?_⟩
  apply words_bytes
  · rw [T3.readU64 (by omega) (by omega), T2.readU64 (by omega) (by omega),
      T1.readU64 (by omega) (by omega), r0, hw0]
  · rw [T3.readU64 (by aw) (by aw), T2.readU64 (by aw) (by aw), r1, hw1]
    exact T0.readU64 (by aw) (by aw)
  · rw [T3.readU64 (by aw) (by aw), r2, hw2]
    exact (T1.readU64 (by aw) (by aw)).trans (T0.readU64 (by aw) (by aw))
  · rw [r3, hw3]
    exact (T2.readU64 (by aw) (by aw)).trans <| (T1.readU64 (by aw) (by aw)).trans
      (T0.readU64 (by aw) (by aw))

/-! ## The proof a claim carries -/

/-- The `k` hashes of 32 bytes at `p`, one after the other, as they are in `s`. -/
def chunks (s : SvmState) : Ptr → Nat → List (List UInt8)
  | _, 0 => []
  | p, k + 1 => s.readBytes p 32 :: chunks s (p + 32) k

theorem chunks_length (s : SvmState) : ∀ (k : Nat) (p : Ptr), (chunks s p k).length = k
  | 0, _ => rfl
  | k + 1, p => by simp only [chunks, List.length_cons, chunks_length s k]

/-- Two states that agree on the `32 * k` bytes at `p` have the same hashes there. -/
theorem chunks_congr {s t : SvmState} : ∀ (k : Nat) (p : Ptr), p.toNat + 32 * k ≤ 2 ^ 64 →
    (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 * k → s.mem x = t.mem x) →
    chunks s p k = chunks t p k
  | 0, _, _, _ => rfl
  | k + 1, p, hp, h => by
    have e : (p + 32).toNat = (p.toNat + 32) % 2 ^ 64 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    have hlt := p.toNat_lt
    show s.readBytes p 32 :: chunks s (p + 32) k = t.readBytes p 32 :: chunks t (p + 32) k
    rw [readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => h x h1 (by omega),
      chunks_congr k (p + 32) (by omega) fun x h1 h2 => h x (by omega) (by omega)]

/-! ## `merkleUp` -/

/-- The buffer `merkleUp` is given, 120 bytes at `buf`, as it expects to find it: the byte 1 at
`buf`; and of the three slices at `buf + 72` (an address and a length each) the first is that one
byte, and the other two are 32 bytes long. Where those two are is `merkleUp`'s to write, as are the
hash at `buf + 8` and the 32 bytes at `buf + 40` where the next one is made. -/
structure ProofBuf (s : SvmState) (buf : Ptr) : Prop where
  one : s.readU8 buf = 1
  first : s.readU64 (buf + 72) = buf
  firstLen : s.readU64 (buf + 80) = 1
  secondLen : s.readU64 (buf + 96) = 32
  thirdLen : s.readU64 (buf + 112) = 32

/-- It is still so after writes to the parts of the buffer that are `merkleUp`'s to write, or outside
the buffer. -/
theorem ProofBuf.push {s s' : SvmState} {buf : Ptr} {lo hi : Nat} (h : ProofBuf s buf)
    (T : Touch s s' lo hi) (hB : buf.toNat + 120 ≤ 2 ^ 64)
    (hd : hi ≤ buf.toNat ∨ (buf.toNat + 8 ≤ lo ∧ hi ≤ buf.toNat + 72) ∨
      (buf.toNat + 88 ≤ lo ∧ hi ≤ buf.toNat + 96) ∨ (buf.toNat + 104 ≤ lo ∧ hi ≤ buf.toNat + 112) ∨
      buf.toNat + 120 ≤ lo) : ProofBuf s' buf :=
  ⟨(T.frame buf (by omega)).trans h.one,
    (T.readU64 (a := buf + 72) (by aw) (by aw)).trans h.first,
    (T.readU64 (a := buf + 80) (by aw) (by aw)).trans h.firstLen,
    (T.readU64 (a := buf + 96) (by aw) (by aw)).trans h.secondLen,
    (T.readU64 (a := buf + 112) (by aw) (by aw)).trans h.thirdLen⟩

/-- The lowest bit of `path`, as `merkleUp` tests it. -/
theorem low_bit (path : UInt64) : (path &&& 1 == 0) = true ↔ path.toNat % 2 = 0 := by
  have e1 : UInt64.toNat 1 = 2 ^ 1 - 1 := rfl
  have e : (path &&& 1).toNat = path.toNat % 2 := by
    rw [UInt64.toNat_and, e1, Nat.and_two_pow_sub_one_eq_mod]
  rw [beq_iff_eq, ← UInt64.toNat_inj, e]
  rfl

/-- And `path` moved on by a bit. -/
theorem shift_bit (path : UInt64) : (path >>> 1).toNat = path.toNat / 2 := by
  have e1 : UInt64.toNat 1 % 64 = 1 := rfl
  rw [UInt64.toNat_shiftRight, e1, Nat.shiftRight_eq_div_pow]

/-- The hash `merkleUp` takes at each level: of the byte at `buf`, which is 1, and the two slices of
32 bytes, at `l` and at `r`. It is written to the 32 bytes at `buf + 40`, and is `node` of the two. -/
theorem hash_node {buf l r rc : UInt64} {s s' : SvmState}
    (h : sha256 (buf + 72) 3 (buf + 40) s = .ok rc s') (hrc : rc = 0)
    (hB : buf.toNat + 120 ≤ 2 ^ 64) (hP : ProofBuf s buf)
    (hl : s.readU64 (buf + 88) = l) (hr : s.readU64 (buf + 104) = r) :
    Touch s s' (buf.toNat + 40) (buf.toNat + 72) ∧
    s'.readBytes (buf + 40) 32 = node (s.readBytes l 32) (s.readBytes r 32) := by
  obtain ⟨H, hdigest⟩ := sha256_ok h hrc (by aw)
  have e40 : (buf + 40).toNat = buf.toNat + 40 := by aw
  rw [e40] at H
  refine ⟨H, ?_⟩
  have c1 : buf + 72 + 8 = buf + 80 := by rw [UInt64.add_assoc]; rfl
  have c2 : buf + 72 + 16 = buf + 88 := by rw [UInt64.add_assoc]; rfl
  have c3 : buf + 88 + 8 = buf + 96 := by rw [UInt64.add_assoc]; rfl
  have c4 : buf + 88 + 16 = buf + 104 := by rw [UInt64.add_assoc]; rfl
  have c5 : buf + 104 + 8 = buf + 112 := by rw [UInt64.add_assoc]; rfl
  have n1 : (1 : UInt64).toNat = 1 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have b1 : s.readBytes buf 1 = [1] := by
    show [s.readU8 buf] = [1]
    rw [hP.one]
  have hmsg : s.readSliceVec (buf + 72) (3 : UInt64).toNat
      = [1] ++ s.readBytes l 32 ++ s.readBytes r 32 := by
    show s.readSliceVec (buf + 72) 3 = _
    simp only [SvmState.readSliceVec, c1, c2, c3, c4, c5, hP.first, hP.firstLen, hP.secondLen,
      hP.thirdLen, hl, hr, n1, n32, b1, List.append_nil, List.append_assoc]
  rw [hdigest, hmsg]
  rfl

/-- One level of `merkleUp`: the two slices are pointed at `l` and at `r`, the three slices are hashed
into `buf + 40`, and the hash is copied to `buf + 8`. Only the parts of the buffer that are
`merkleUp`'s to write change, so the buffer is still as `merkleUp` expects it; and the 32 bytes at
`buf + 8` are left holding `node` of the 32 bytes that were at `l` and at `r`, when neither is where
the two addresses are written. -/
theorem level_run {buf l r rc : UInt64} {s a1 a2 a3 a4 : SvmState}
    (w1 : storeU64 (buf + 72) 16 l s = .ok () a1) (w2 : storeU64 (buf + 72) 32 r a1 = .ok () a2)
    (hsha : sha256 (buf + 72) 3 (buf + 40) a2 = .ok rc a3) (hrc : rc = 0)
    (hcp : pubkeyCopy (buf + 8) (buf + 40) a3 = .ok () a4) (hB : buf.toNat + 120 ≤ 2 ^ 64) :
    Touch s a4 buf.toNat (buf.toNat + 120) ∧
    (ProofBuf s buf → ProofBuf a4 buf ∧
      (l.toNat + 32 ≤ 2 ^ 64 → (l.toNat + 32 ≤ buf.toNat + 88 ∨ buf.toNat + 112 ≤ l.toNat) →
        r.toNat + 32 ≤ 2 ^ 64 → (r.toNat + 32 ≤ buf.toNat + 88 ∨ buf.toNat + 112 ≤ r.toNat) →
        a4.readBytes (buf + 8) 32 = node (s.readBytes l 32) (s.readBytes r 32))) := by
  have c2 : buf + 72 + 16 = buf + 88 := by rw [UInt64.add_assoc]; rfl
  have c4 : buf + 72 + 32 = buf + 104 := by rw [UInt64.add_assoc]; rfl
  have W1 : Touch s a1 (buf.toNat + 88) (buf.toNat + 96) := storeU64_touch w1 (by aw) (by aw) (by omega)
  have W2 : Touch a1 a2 (buf.toNat + 104) (buf.toNat + 112) :=
    storeU64_touch w2 (by aw) (by aw) (by omega)
  have rl : a2.readU64 (buf + 88) = l := by
    rw [← c2]
    exact (W2.readU64 (a := buf + 72 + 16) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  have rr : a2.readU64 (buf + 104) = r := by
    rw [← c4]
    exact storeU64_read w2 (by aw)
  obtain ⟨C, hcopy⟩ := pubkeyCopy_run hcp (by aw)
  have e8 : (buf + 8).toNat = buf.toNat + 8 := by aw
  have e40 : (buf + 40).toNat = buf.toNat + 40 := by aw
  rw [e8] at C hcopy
  rw [e40] at hcopy
  replace hcopy := hcopy (by omega) (by omega)
  -- the hash is taken once the buffer is known to be as it should
  have key : ProofBuf s buf → ProofBuf a2 buf ∧ Touch a2 a3 (buf.toNat + 40) (buf.toNat + 72) ∧
      a3.readBytes (buf + 40) 32 = node (a2.readBytes l 32) (a2.readBytes r 32) := by
    intro hP
    have P2 : ProofBuf a2 buf := (hP.push W1 hB (by omega)).push W2 hB (by omega)
    exact ⟨P2, hash_node hsha hrc hB P2 rl rr⟩
  -- whatever it hashed, it wrote the 32 bytes at `buf + 40`
  have H : Touch a2 a3 (buf.toNat + 40) (buf.toNat + 72) := by
    have := (sha256_ok hsha hrc (by aw)).1
    rwa [e40] at this
  refine ⟨(((W1.mono (by omega) (by omega)).trans (W2.mono (by omega) (by omega))).trans
    (H.mono (by omega) (by omega))).trans (C.mono (by omega) (by omega)), fun hP => ?_⟩
  obtain ⟨P2, -, hnode⟩ := key hP
  refine ⟨(P2.push H hB (by omega)).push C hB (by omega), fun hl1 hl2 hr1 hr2 => ?_⟩
  rw [hcopy, hnode,
    readBytes_eq_of_mem_eq hl1 fun x h1 h2 => (W2.frame x (by omega)).trans (W1.frame x (by omega)),
    readBytes_eq_of_mem_eq hr1 fun x h1 h2 => (W2.frame x (by omega)).trans (W1.frame x (by omega))]

/-- When there is a hash left in the proof, `merkleUp` is one level and then itself on the rest. -/
theorem merkleUp_step {buf sib path fuel : UInt64} (hn : fuel ≠ 0) :
    merkleUp buf sib path fuel = (do
      storeU64 (buf + 72) 16 (if path &&& 1 == 0 then buf + 8 else sib)
      storeU64 (buf + 72) 32 (if path &&& 1 == 0 then sib else buf + 8)
      let rc ← sha256 (buf + 72) 3 (buf + 40)
      SolanaM.require (rc == 0) rc
      pubkeyCopy (buf + 8) (buf + 40)
      merkleUp buf (sib + 32) (path >>> 1) (fuel - 1)) := by
  conv => lhs; rw [merkleUp]
  simp only [hn, ↓reduceDIte]
  by_cases hc : (path &&& 1 == 0) = true
  · simp only [hc, ite_true]
  · simp only [hc, ite_false, Bool.false_eq_true]

/-- `merkleUp` for any number of hashes: it writes only within the 120 bytes of its buffer, and, when
the buffer is as it expects and the proof's hashes are none of them in it, leaves at `buf + 8` what
`climb` gives from the hash that was there. -/
theorem merkleUp_run : ∀ (k : Nat) (buf sib path fuel : UInt64) (s s' : SvmState), fuel.toNat = k →
    buf.toNat + 120 ≤ 2 ^ 64 → merkleUp buf sib path fuel s = .ok () s' →
    Touch s s' buf.toNat (buf.toNat + 120) ∧
    (ProofBuf s buf → sib.toNat + 32 * k ≤ 2 ^ 64 →
      (sib.toNat + 32 * k ≤ buf.toNat ∨ buf.toNat + 120 ≤ sib.toNat) →
      ProofBuf s' buf ∧
      s'.readBytes (buf + 8) 32 = climb (s.readBytes (buf + 8) 32) path.toNat (chunks s sib k)) := by
  intro k
  induction k with
  | zero =>
    intro buf sib path fuel s s' hk _ h
    have hn : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [merkleUp] at h
    simp only [hn, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := pure_ok' h
    exact ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun hP _ _ => ⟨hP, rfl⟩⟩
  | succ k ih =>
    intro buf sib path fuel s s' hk hB h
    have hn : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hn1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [merkleUp_step hn] at h
    obtain ⟨_, a1, w1, h⟩ := bind_ok h
    obtain ⟨_, a2, w2, h⟩ := bind_ok h
    obtain ⟨rc, a3, hsha, h⟩ := bind_ok h
    obtain ⟨_, a3', hreq, h⟩ := bind_ok h
    obtain ⟨hrc, rfl⟩ := require_ok' hreq
    obtain ⟨_, a4, hcp, h⟩ := bind_ok h
    obtain ⟨L, hlevel⟩ := level_run w1 w2 hsha (by simpa using hrc) hcp hB
    obtain ⟨R, hrest⟩ := ih buf (sib + 32) (path >>> 1) (fuel - 1) a4 s' hn1 hB h
    clear w1 w2 hsha hreq hcp h
    refine ⟨L.trans R, fun hP hs hdis => ?_⟩
    obtain ⟨P4, hnode⟩ := hlevel hP
    have e32 : (sib + 32).toNat = (sib.toNat + 32) % 2 ^ 64 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    have e8 : (buf + 8).toNat = buf.toNat + 8 := by aw
    have hlt := sib.toNat_lt
    obtain ⟨P', hclimb⟩ := hrest P4 (by omega) (by omega)
    refine ⟨P', ?_⟩
    rw [hclimb, shift_bit,
      chunks_congr (s := a4) (t := s) k (sib + 32) (by omega) fun x h1 h2 => L.frame x (by omega)]
    show _ = climb (if path.toNat % 2 = 0 then node (s.readBytes (buf + 8) 32) (s.readBytes sib 32)
      else node (s.readBytes sib 32) (s.readBytes (buf + 8) 32)) (path.toNat / 2)
      (chunks s (sib + 32) k)
    by_cases hc : (path &&& 1 == 0) = true
    · rw [ite_eq_left hc, ite_eq_left hc] at hnode
      rw [ite_eq_left ((low_bit path).mp hc),
        hnode (by omega) (by omega) (by omega) (by omega)]
    · rw [ite_eq_right hc, ite_eq_right hc] at hnode
      rw [ite_eq_right (fun h0 => hc ((low_bit path).mpr h0)),
        hnode (by omega) (by omega) (by omega) (by omega)]

/-- **`merkleUp`.** If it succeeds from a state `s` where the buffer is as it expects (`ProofBuf`: the
byte 1 at `buf`, and the three slices at `buf + 72` set but for where the second and the third are),
then the 32 bytes at `buf + 8` are left holding `climb` of the 32 bytes that were there, `path`, and
the `fuel` hashes of 32 bytes at `sib` as they were in `s`. And only the 120 bytes of the buffer
changed.

The hypotheses: the buffer does not wrap around `2^64`, nor do the proof's hashes, and none of them is
in the buffer. -/
theorem merkleUp_ok {buf sib path fuel : UInt64} {s s' : SvmState}
    (h : merkleUp buf sib path fuel s = .ok () s') (hbuf : buf.toNat + 120 ≤ 2 ^ 64)
    (hP : ProofBuf s buf) (hsib : sib.toNat + 32 * fuel.toNat ≤ 2 ^ 64)
    (hdis : sib.toNat + 32 * fuel.toNat ≤ buf.toNat ∨ buf.toNat + 120 ≤ sib.toNat) :
    s'.readBytes (buf + 8) 32
      = climb (s.readBytes (buf + 8) 32) path.toNat (chunks s sib fuel.toNat) ∧
    Touch s s' buf.toNat (buf.toNat + 120) := by
  obtain ⟨T, hc⟩ := merkleUp_run fuel.toNat buf sib path fuel s s' rfl hbuf h
  exact ⟨(hc hP hsib hdis).2, T⟩

/-! ## Stack taken, and nothing else changed -/

/-- From `s` to `s'` no more than the `n` bytes of stack below the stack pointer were taken, and
nothing but they changed: not the rest of memory, and not the model of the other programs. (What
`TookClock` says of memory with 40 for `n`, and `TookStack` with 112.) -/
structure Took (s s' : SvmState) (n : Nat) : Prop where
  /-- the stack pointer went down, by `n` at most -/
  sp_le : s'.stackSp.toNat ≤ s.stackSp.toNat
  sp_ge : s.stackSp.toNat ≤ s'.stackSp.toNat + n
  handler : s'.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < s.stackSp.toNat - n ∨ s.stackSp.toNat ≤ x.toNat) →
    s'.mem x = s.mem x

theorem Took.refl (s : SvmState) (n : Nat) : Took s s n :=
  ⟨Nat.le_refl _, by omega, rfl, fun _ _ => rfl⟩

/-- One after the other, they take what the two take between them. -/
theorem Took.trans {s t u : SvmState} {n m : Nat} (h1 : Took s t n) (h2 : Took t u m) :
    Took s u (n + m) := by
  have a1 := h1.sp_le
  have a2 := h1.sp_ge
  have b1 := h2.sp_le
  have b2 := h2.sp_ge
  exact ⟨by omega, by omega, h2.handler.trans h1.handler,
    fun x hx => (h2.frame x (by omega)).trans (h1.frame x (by omega))⟩

/-- The check of the time took 40 at most. -/
theorem took_of_clock {s t : SvmState} (T : TookClock s t) : Took s t 40 :=
  ⟨T.sp_le, T.sp_ge, T.handler, T.frame⟩

/-! ## `allowRule` -/

/-- Four words that are 0 are 32 bytes of zeros. -/
theorem zero_words_bytes {s : SvmState} {p : Ptr} (h0 : s.readU64 p = 0)
    (h1 : s.readU64 (p + 8) = 0) (h2 : s.readU64 (p + 16) = 0) (h3 : s.readU64 (p + 24) = 0) :
    s.readBytes p 32 = List.replicate 32 0 := by
  have z : ∀ a : UInt64, ({ s with mem := fun _ => 0 } : SvmState).readU64 a = 0 := fun _ => by
    simp only [SvmState.readU64, SvmState.readU32]
    decide
  exact words_bytes (t := { s with mem := fun _ => 0 }) (q := 0) (h0.trans (z _).symm)
    (h1.trans (z _).symm) (h2.trans (z _).symm) (h3.trans (z _).symm)

/-- The hash `allowRule` takes first: of the byte at `buf`, which is 0, and the 32 bytes at `key`. It
is written to the 32 bytes at `buf + 8`, and is `leaf` of those 32. -/
theorem hash_leaf {buf key rc : UInt64} {s s' : SvmState}
    (h : sha256 (buf + 72) 2 (buf + 8) s = .ok rc s') (hrc : rc = 0)
    (hB : buf.toNat + 120 ≤ 2 ^ 64) (h0 : s.readU8 buf = 0)
    (p0 : s.readU64 (buf + 72) = buf) (n0 : s.readU64 (buf + 80) = 1)
    (p1 : s.readU64 (buf + 88) = key) (n1 : s.readU64 (buf + 96) = 32) :
    Touch s s' (buf.toNat + 8) (buf.toNat + 40) ∧
    s'.readBytes (buf + 8) 32 = leaf (s.readBytes key 32) := by
  obtain ⟨H, hdigest⟩ := sha256_ok h hrc (by aw)
  have e8 : (buf + 8).toNat = buf.toNat + 8 := by aw
  rw [e8] at H
  refine ⟨H, ?_⟩
  have c1 : buf + 72 + 8 = buf + 80 := by rw [UInt64.add_assoc]; rfl
  have c2 : buf + 72 + 16 = buf + 88 := by rw [UInt64.add_assoc]; rfl
  have c3 : buf + 88 + 8 = buf + 96 := by rw [UInt64.add_assoc]; rfl
  have m1 : (1 : UInt64).toNat = 1 := rfl
  have m32 : (32 : UInt64).toNat = 32 := rfl
  have b1 : s.readBytes buf 1 = [0] := by
    show [s.readU8 buf] = [0]
    rw [h0]
  have hmsg : s.readSliceVec (buf + 72) (2 : UInt64).toNat = [0] ++ s.readBytes key 32 := by
    show s.readSliceVec (buf + 72) 2 = _
    simp only [SvmState.readSliceVec, c1, c2, c3, p0, n0, p1, n1, m1, m32, b1, List.append_nil]
  rw [hdigest, hmsg]
  rfl

/-- `allowRule`, step by step. Either the drop's root is zeros, and nothing changed; or the data is 5
bytes and `k` hashes of 32, `k` at most 32, the 120 bytes of stack below the stack pointer were taken
and nothing else changed, and, when what is hashed and compared is not in those 120 bytes, going up
from the buyer's leaf by the proof gave the drop's root. -/
theorem allowRule_run {d buyerKey ixPtr : Ptr} {ixLen rootOff : UInt64} {u : Unit} {s s' : SvmState}
    (h : allowRule d buyerKey ixPtr ixLen rootOff s = .ok u s') (hsp : 120 ≤ s.stackSp.toNat) :
    (s.readBytes (d + rootOff) 32 = List.replicate 32 0 ∧ s' = s) ∨
    (∃ k : Nat, k ≤ 32 ∧ ixLen.toNat = 5 + 32 * k ∧ s'.stackSp.toNat + 120 = s.stackSp.toNat ∧
      Took s s' 120 ∧
      (OffStackOf s 120 (d + rootOff) 32 → OffStackOf s 120 buyerKey 32 →
        OffStackOf s 120 ixPtr ixLen.toNat →
        climb (leaf (s.readBytes buyerKey 32)) (s.readU32 (ixPtr + 1)).toNat
          (chunks s (ixPtr + 5) k) = s.readBytes (d + rootOff) 32)) := by
  unfold allowRule at h
  obtain ⟨r0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨r1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨r2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨r3, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  have a8 : d + (rootOff + 8) = d + rootOff + 8 := (UInt64.add_assoc _ _ _).symm
  have a16 : d + (rootOff + 16) = d + rootOff + 16 := (UInt64.add_assoc _ _ _).symm
  have a24 : d + (rootOff + 24) = d + rootOff + 24 := (UInt64.add_assoc _ _ _).symm
  rw [a8, a16, a24] at h
  by_cases hc : (s.readU64 (d + rootOff) != 0 || s.readU64 (d + rootOff + 8) != 0 ||
      s.readU64 (d + rootOff + 16) != 0 || s.readU64 (d + rootOff + 24) != 0) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨h5, rfl⟩ := require_ok' h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hk, rfl⟩ := require_ok' h1
    obtain ⟨p, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU32_ok h1
    clear h1
    -- the shape of the data: 5 bytes and `k` hashes
    generalize (ixLen - 5) / 32 = K at h hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ge_iff_le] at h5 hk
    have h5N : 5 ≤ ixLen.toNat := UInt64.le_iff_toNat_le.mp h5
    have hKN : K.toNat ≤ 32 := UInt64.le_iff_toNat_le.mp hk.1
    have hlenN : ixLen.toNat = 5 + 32 * K.toNat := by
      have e := congrArg UInt64.toNat hk.2
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] at e
      omega
    -- the 120 bytes
    obtain ⟨buf, s1, ha, h⟩ := bind_ok h
    obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 120) ha (by decide) rfl hsp
    clear ha
    have hlt := s.stackSp.toNat_lt
    have hB : buf.toNat + 120 ≤ 2 ^ 64 := by omega
    -- the leaf: a zero byte and the buyer's address
    obtain ⟨_, b1, w0, h⟩ := bind_ok h
    obtain ⟨_, b2, v0, h⟩ := bind_ok h
    obtain ⟨_, b3, v1, h⟩ := bind_ok h
    obtain ⟨_, b4, v2, h⟩ := bind_ok h
    obtain ⟨_, b5, v3, h⟩ := bind_ok h
    obtain ⟨rc, b6, hsha, h⟩ := bind_ok h
    obtain ⟨_, b6', hreq, h⟩ := bind_ok h
    obtain ⟨hrc, rfl⟩ := require_ok' hreq
    -- and up from it
    obtain ⟨_, b7, w1, h⟩ := bind_ok h
    obtain ⟨_, b8, v4, h⟩ := bind_ok h
    obtain ⟨_, b9, hup, h⟩ := bind_ok h
    obtain ⟨yes, b9', heq, h⟩ := bind_ok h
    obtain ⟨rfl, hsame⟩ := pubkeyEq_ok heq
    obtain ⟨hyes, rfl⟩ := require_ok' h
    clear hreq heq h
    have c0 : buf + 72 + 0 = buf + 72 := UInt64.add_zero _
    have c1 : buf + 72 + 8 = buf + 80 := by rw [UInt64.add_assoc]; rfl
    have c2 : buf + 72 + 16 = buf + 88 := by rw [UInt64.add_assoc]; rfl
    have c3 : buf + 72 + 24 = buf + 96 := by rw [UInt64.add_assoc]; rfl
    have c5 : buf + 72 + 40 = buf + 112 := by rw [UInt64.add_assoc]; rfl
    have cb : buf + 0 = buf := UInt64.add_zero _
    -- what each step writes
    have X0 : Touch s1 b1 buf.toNat (buf.toNat + 1) := storeU8_touch w0 (by aw) (by aw)
    have X1 : Touch b1 b2 (buf.toNat + 72) (buf.toNat + 80) :=
      storeU64_touch v0 (by aw) (by aw) (by omega)
    have X2 : Touch b2 b3 (buf.toNat + 80) (buf.toNat + 88) :=
      storeU64_touch v1 (by aw) (by aw) (by omega)
    have X3 : Touch b3 b4 (buf.toNat + 88) (buf.toNat + 96) :=
      storeU64_touch v2 (by aw) (by aw) (by omega)
    have X4 : Touch b4 b5 (buf.toNat + 96) (buf.toNat + 104) :=
      storeU64_touch v3 (by aw) (by aw) (by omega)
    have X7 : Touch b6 b7 buf.toNat (buf.toNat + 1) := storeU8_touch w1 (by aw) (by aw)
    have X8 : Touch b7 b8 (buf.toNat + 112) (buf.toNat + 120) :=
      storeU64_touch v4 (by aw) (by aw) (by omega)
    -- what the first hash is given
    have z0 : b5.readU8 buf = 0 := by
      have e : b1.mem buf = 0 := by
        rw [VerifyNames.storeU8_ok w0, cb, VerifyNames.mem_writeU8, ite_eq_left rfl]
      exact (X4.frame buf (by omega)).trans <| (X3.frame buf (by omega)).trans <|
        (X2.frame buf (by omega)).trans <| (X1.frame buf (by omega)).trans e
    have p0 : b5.readU64 (buf + 72) = buf := by
      have e := storeU64_read v0 (by aw)
      rw [c0] at e
      exact (X4.readU64 (by aw) (by aw)).trans <| (X3.readU64 (by aw) (by aw)).trans <|
        (X2.readU64 (by aw) (by aw)).trans e
    have n0 : b5.readU64 (buf + 80) = 1 := by
      have e := storeU64_read v1 (by aw)
      rw [c1] at e
      exact (X4.readU64 (by aw) (by aw)).trans <| (X3.readU64 (by aw) (by aw)).trans e
    have p1 : b5.readU64 (buf + 88) = buyerKey := by
      have e := storeU64_read v2 (by aw)
      rw [c2] at e
      exact (X4.readU64 (by aw) (by aw)).trans e
    have n1 : b5.readU64 (buf + 96) = 32 := by
      have e := storeU64_read v3 (by aw)
      rwa [c3] at e
    obtain ⟨H, hleaf⟩ := hash_leaf hsha (by simpa using hrc) hB z0 p0 n0 p1 n1
    -- the buffer, as `merkleUp` expects it
    have P : ProofBuf b8 buf := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have e : b7.mem buf = 1 := by
          rw [VerifyNames.storeU8_ok w1, cb, VerifyNames.mem_writeU8, ite_eq_left rfl]
        exact (X8.frame buf (by omega)).trans e
      · exact (X8.readU64 (by aw) (by aw)).trans <| (X7.readU64 (by aw) (by aw)).trans <|
          (H.readU64 (by aw) (by aw)).trans p0
      · exact (X8.readU64 (by aw) (by aw)).trans <| (X7.readU64 (by aw) (by aw)).trans <|
          (H.readU64 (by aw) (by aw)).trans n0
      · exact (X8.readU64 (by aw) (by aw)).trans <| (X7.readU64 (by aw) (by aw)).trans <|
          (H.readU64 (by aw) (by aw)).trans n1
      · have e := storeU64_read v4 (by aw)
        rwa [c5] at e
    obtain ⟨M, hclimb⟩ := merkleUp_run K.toNat buf (ixPtr + 5) _ K b8 b9 rfl hB hup
    clear w0 v0 v1 v2 v3 hsha w1 v4 hup z0 p0 n0 p1 n1
    -- nothing but the 120 bytes changed
    have R5 : Touch s1 b5 buf.toNat (buf.toNat + 120) :=
      ((((X0.mono (by omega) (by omega)).trans (X1.mono (by omega) (by omega))).trans
        (X2.mono (by omega) (by omega))).trans (X3.mono (by omega) (by omega))).trans
        (X4.mono (by omega) (by omega))
    have R8 : Touch s1 b8 buf.toNat (buf.toNat + 120) :=
      ((R5.trans (H.mono (by omega) (by omega))).trans (X7.mono (by omega) (by omega))).trans
        (X8.mono (by omega) (by omega))
    have R : Touch s1 b9 buf.toNat (buf.toNat + 120) := R8.trans M
    have F : ∀ (t : SvmState), Touch s1 t buf.toNat (buf.toNat + 120) → ∀ x : UInt64,
        (x.toNat < s.stackSp.toNat - 120 ∨ s.stackSp.toNat ≤ x.toNat) → t.mem x = s.mem x :=
      fun t T x hx => (T.frame x (by omega)).trans (by rw [hmem1])
    refine Or.inr ⟨K.toNat, hKN, hlenN, by rw [R.sp, hsp1]; exact hb,
      ⟨by rw [R.sp, hsp1]; omega, by rw [R.sp, hsp1]; omega, R.handler.trans hh1, F b9 R⟩,
      fun hroot hkey hix => ?_⟩
    obtain ⟨hr1, hr2⟩ := hroot
    obtain ⟨hk1, hk2⟩ := hkey
    obtain ⟨hi1, hi2⟩ := hix
    have e5 : (ixPtr + 5).toNat = (ixPtr.toNat + 5) % 2 ^ 64 := by
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    have hilt := ixPtr.toNat_lt
    -- what was hashed first, and what was climbed from
    have hkeyb : b5.readBytes buyerKey 32 = s.readBytes buyerKey 32 :=
      readBytes_eq_of_mem_eq hk1 fun x h1 h2 => F b5 R5 x (by omega)
    have hstart : b8.readBytes (buf + 8) 32 = leaf (s.readBytes buyerKey 32) := by
      rw [← hkeyb, ← hleaf]
      exact readBytes_eq_of_mem_eq (by aw) fun x h1 h2 =>
        (X8.frame x (by revert h2; aw)).trans (X7.frame x (by revert h1; aw))
    have hproof : chunks b8 (ixPtr + 5) K.toNat = chunks s (ixPtr + 5) K.toNat :=
      chunks_congr K.toNat (ixPtr + 5) (by omega) fun x h1 h2 => F b8 R8 x (by omega)
    obtain ⟨-, hup⟩ := hclimb P (by omega) (by omega)
    rw [hstart, hproof, UInt32.toNat_toUInt64] at hup
    -- and where it arrived is the drop's root
    rw [← hup, sameKey_bytes (hsame hyes)]
    exact readBytes_eq_of_mem_eq hr1 fun x h1 h2 => F b9 R x (by omega)
  · rw [ite_eq_right hc] at h
    obtain ⟨-, rfl⟩ := pure_ok' h
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
    exact Or.inl ⟨zero_words_bytes hc.1.1.1 hc.1.1.2 hc.1.2 hc.2, rfl⟩

/-- **`allowRule` changes only its own stack**: no more than the 120 bytes below the stack pointer,
whatever the drop's root, whatever the claim was given, and wherever those are. -/
theorem allowRule_frame {d buyerKey ixPtr : Ptr} {ixLen rootOff : UInt64} {u : Unit} {s s' : SvmState}
    (h : allowRule d buyerKey ixPtr ixLen rootOff s = .ok u s') (hsp : 120 ≤ s.stackSp.toNat) :
    Took s s' 120 := by
  rcases allowRule_run h hsp with ⟨-, rfl⟩ | ⟨k, -, -, -, T, -⟩
  · exact Took.refl _ _
  · exact T

/-- **The allowlist, as a claim checks it.** If `allowRule d buyerKey ixPtr ixLen rootOff` passes at a state
`s`, one of two things happened, `root` being the 32 bytes at `rootOff` of the drop's data in `s`.
The root is zeros, which is a drop with no allowlist, and nothing changed. Or the instruction's data
is 5 bytes and `k` hashes of 32 bytes, `k` at most 32; 120 bytes of stack were taken; and `climb`
from the `leaf` of the 32 bytes at `buyerKey`, by the 32-bit number at `ixPtr + 1` and the `k` hashes
at `ixPtr + 5`, all as they are in `s`, is the root: the proof the claim carried leads from the
buyer's leaf to the drop's root. Either way nothing changed but the 120 bytes of stack below the
stack pointer (`Took`): the stack pointer went down by 120 at most, and the rest of memory and the
model of the other programs are as they were.

The hypotheses: there are 120 bytes of stack to take, and the drop's root, the buyer's address and
the instruction's data do not wrap around `2^64` and are outside those 120 bytes
(`OffStackOf s 120`). -/
theorem allowRule_ok {d buyerKey ixPtr : Ptr} {ixLen rootOff : UInt64} {s s' : SvmState}
    (h : allowRule d buyerKey ixPtr ixLen rootOff s = .ok () s') (hsp : 120 ≤ s.stackSp.toNat)
    (hroot : OffStackOf s 120 (d + rootOff) 32) (hkey : OffStackOf s 120 buyerKey 32)
    (hdata : OffStackOf s 120 ixPtr ixLen.toNat) :
    let root := s.readBytes (d + rootOff) 32
    ((root = List.replicate 32 0 ∧ s' = s) ∨
      (∃ k : Nat, k ≤ 32 ∧ ixLen.toNat = 5 + 32 * k ∧ s'.stackSp.toNat + 120 = s.stackSp.toNat ∧
        climb (leaf (s.readBytes buyerKey 32)) (s.readU32 (ixPtr + 1)).toNat
          (chunks s (ixPtr + 5) k) = root)) ∧
    Took s s' 120 := by
  intro root
  refine ⟨?_, allowRule_frame h hsp⟩
  rcases allowRule_run h hsp with h0 | ⟨k, hk, hlen, hsp', -, hclimb⟩
  · exact Or.inl h0
  · exact Or.inr ⟨k, hk, hlen, hsp', hclimb hroot hkey hdata⟩

/-! ## The rule, run forward

The theorems above are about a rule that passed. These say what the rule does on a drop with an
allowlist, when the claim's data has the shape of a proof: it gets as far as its last check, the
comparison with the drop's root, and so either passes or refuses with `errNotAllowed`. They assume
the 120 bytes of stack and nothing else. (lean-svm's SHA-256 refuses to write its hash at address 0,
or to read its slices from there; the rule's hashes are written 8 and 40 bytes into its buffer and its
slices are 72 bytes into it, so neither is ever there.) -/

theorem require_true {c : Bool} (e : UInt64) (s : SvmState) (h : c = true) :
    SolanaM.require c e s = .ok () s := by
  subst h; rfl

/-- The hash goes through when it is given somewhere to write and no more than 20000 slices to read,
which is lean-svm's bound and Solana's. -/
theorem sha256_runs {vals n res : UInt64} (s : SvmState) (hres : res ≠ 0) (hvals : vals ≠ 0)
    (hn : n.toNat ≤ 20000) :
    sha256 vals n res s = .ok 0 (s.writeBytes res (Sha256.hash (s.readSliceVec vals n.toNat))) := by
  have h1 : (res == 0) = false := by simpa using hres
  have h2 : (vals == 0) = false := by simpa using hvals
  have h3 : decide (n > 20000) = false :=
    decide_eq_false fun h => by
      have := UInt64.lt_iff_toNat_lt.mp h
      have e : (20000 : UInt64).toNat = 20000 := rfl
      omega
  unfold sha256 sysSha256
  simp only [h1, h2, h3, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false]

/-- Comparing two addresses always gives an answer, and changes nothing. -/
theorem pubkeyEq_runs (p q : Ptr) (s : SvmState) : ∃ b, pubkeyEq p q s = .ok b s := by
  unfold pubkeyEq rawLoadU64
  by_cases h0 : s.readU64 p = s.readU64 q
  · by_cases h1 : s.readU64 (p + 8) = s.readU64 (q + 8)
    · by_cases h2 : s.readU64 (p + 16) = s.readU64 (q + 16)
      · exact ⟨s.readU64 (p + 24) == s.readU64 (q + 24), by
          simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2]⟩
      · exact ⟨false, by simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2]⟩
    · exact ⟨false, by simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1]⟩
  · exact ⟨false, by simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0]⟩

/-- A step that goes through, and then steps that go through. -/
theorem runs_bind {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s s1 : SvmState} {a : α}
    (h : m s = .ok a s1) (hk : ∃ s', f a s1 = .ok () s') : ∃ s', (m >>= f) s = .ok () s' := by
  obtain ⟨s', hk⟩ := hk
  exact ⟨s', ok_bind h hk⟩

/-- `merkleUp` always runs, whatever it is given to hash, so `merkleUp_ok` is never about nothing. -/
theorem merkleUp_runs : ∀ (k : Nat) (buf sib path fuel : UInt64) (s : SvmState), fuel.toNat = k →
    buf.toNat + 120 ≤ 2 ^ 64 → ∃ s', merkleUp buf sib path fuel s = .ok () s' := by
  intro k
  induction k with
  | zero =>
    intro buf sib path fuel s hk _
    have hn : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [merkleUp]
    simp only [hn, ↓reduceDIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro buf sib path fuel s hk hB
    have hn : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hn1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    have z0 : (0 : UInt64).toNat = 0 := rfl
    have hres : buf + 40 ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h; revert this; aw
    have hvals : buf + 72 ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h; revert this; aw
    rw [merkleUp_step hn]
    apply runs_bind; exact rfl
    apply runs_bind; exact rfl
    apply runs_bind (sha256_runs _ hres hvals (by decide))
    apply runs_bind (require_true _ _ rfl)
    apply runs_bind; exact rfl
    exact ih _ _ _ _ _ hn1 hB

/-- A step that goes through, and then steps that come down to one last check. -/
theorem ends_bind {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s s1 : SvmState} {a : α}
    {e : UInt64} (h : m s = .ok a s1)
    (hk : ∃ (yes : Bool) (t : SvmState), f a s1 = SolanaM.require yes e t) :
    ∃ (yes : Bool) (t : SvmState), (m >>= f) s = SolanaM.require yes e t := by
  obtain ⟨yes, t, hk⟩ := hk
  exact ⟨yes, t, ok_bind h hk⟩

/-- On a drop with a root that is not zeros, given data that is 5 bytes and `k` hashes of 32, `k` at
most 32, `allowRule` comes down to its last check: whether where the climb arrived is the root, which
it refuses with `errNotAllowed` when it is not. -/
theorem allowRule_eq {d buyerKey ixPtr : Ptr} {ixLen rootOff : UInt64} {s : SvmState}
    (hsp : 120 ≤ s.stackSp.toNat) (hroot : s.readBytes (d + rootOff) 32 ≠ List.replicate 32 0)
    {k : Nat} (hk : k ≤ 32) (hlen : ixLen.toNat = 5 + 32 * k) :
    ∃ (yes : Bool) (t : SvmState),
      allowRule d buyerKey ixPtr ixLen rootOff s = SolanaM.require yes errNotAllowed t := by
  have a8 : d + (rootOff + 8) = d + rootOff + 8 := (UInt64.add_assoc _ _ _).symm
  have a16 : d + (rootOff + 16) = d + rootOff + 16 := (UInt64.add_assoc _ _ _).symm
  have a24 : d + (rootOff + 24) = d + rootOff + 24 := (UInt64.add_assoc _ _ _).symm
  have hc : (s.readU64 (d + rootOff) != 0 || s.readU64 (d + (rootOff + 8)) != 0 ||
      s.readU64 (d + (rootOff + 16)) != 0 || s.readU64 (d + (rootOff + 24)) != 0) = true := by
    rw [a8, a16, a24]
    apply Decidable.byContradiction
    intro hz
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hz
    exact hroot (zero_words_bytes hz.1.1.1 hz.1.1.2 hz.1.2 hz.2)
  -- the shape of the data
  have n5 : (5 : UInt64).toNat = 5 := rfl
  have n32 : (32 : UInt64).toNat = 32 := rfl
  have h5 : decide (ixLen ≥ 5) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))
  have hK : ((ixLen - 5) / 32).toNat = k := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), n5, n32]
    omega
  have hshape :
      (decide ((ixLen - 5) / 32 ≤ maxProof) && ixLen == 5 + 32 * ((ixLen - 5) / 32)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨UInt64.le_iff_toNat_le.mpr (by rw [hK]; exact hk), UInt64.toNat_inj.mp ?_⟩
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat, hK]
    omega
  -- the 120 bytes: no part of them is at address 0
  obtain ⟨buf, s1, ha⟩ : ∃ p s1, stackAlloc 120 s = .ok p s1 := ⟨_, _, rfl⟩
  obtain ⟨hb, -, -, -⟩ := stackAlloc_ok (k := 120) ha (by decide) rfl hsp
  have hlt := s.stackSp.toNat_lt
  have hB : buf.toNat + 120 ≤ 2 ^ 64 := by omega
  have hres : buf + 8 ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h; revert this; aw
  have hvals : buf + 72 ≠ 0 := fun h => by
    have := congrArg UInt64.toNat h; revert this; aw
  unfold allowRule
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  rw [ite_eq_left hc]
  apply ends_bind (require_true _ _ h5)
  apply ends_bind (require_true _ _ hshape)
  apply ends_bind; exact rfl
  apply ends_bind ha
  -- the leaf
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  apply ends_bind (sha256_runs _ hres hvals (by decide))
  apply ends_bind (require_true _ _ rfl)
  -- and up from it
  apply ends_bind; exact rfl
  apply ends_bind; exact rfl
  obtain ⟨b9, hup⟩ := merkleUp_runs _ buf (ixPtr + 5) (s.readU32 (ixPtr + 1)).toUInt64
    ((ixLen - 5) / 32) _ rfl hB
  apply ends_bind hup
  obtain ⟨yes, heq⟩ := pubkeyEq_runs (buf + 8) (d + rootOff) b9
  exact ⟨yes, b9, ok_bind heq rfl⟩

/-- **On a drop with an allowlist, a claim with a proof passes the rule or is refused with
`errNotAllowed`**: nothing else stops it there. The drop's root is not zeros, the data is 5 bytes and
`k` hashes of 32, `k` at most 32, and there are 120 bytes of stack. -/
theorem allowRule_passes_or_not_allowed {d buyerKey ixPtr : Ptr} {ixLen rootOff : UInt64} {s : SvmState}
    (hsp : 120 ≤ s.stackSp.toNat) (hroot : s.readBytes (d + rootOff) 32 ≠ List.replicate 32 0)
    {k : Nat} (hk : k ≤ 32) (hlen : ixLen.toNat = 5 + 32 * k) :
    ∃ t, allowRule d buyerKey ixPtr ixLen rootOff s = .ok () t ∨
      allowRule d buyerKey ixPtr ixLen rootOff s = .err errNotAllowed t := by
  obtain ⟨yes, t, h⟩ := allowRule_eq (buyerKey := buyerKey) (ixPtr := ixPtr) hsp hroot hk hlen
  refine ⟨t, ?_⟩
  cases yes
  · exact Or.inr h
  · exact Or.inl h

/-- **A proof that does not lead to the drop's root is refused**, with `errNotAllowed`: on a drop
whose root is not zeros, a claim whose data is 5 bytes and `k` hashes of 32, `k` at most 32, by which
`climb` from the leaf of the buyer's address gives anything but that root. The root, the buyer's
address and the data are not in the 120 bytes of stack the rule takes. -/
theorem allowRule_not_allowed {d buyerKey ixPtr : Ptr} {ixLen rootOff : UInt64} {s : SvmState}
    (hsp : 120 ≤ s.stackSp.toNat)
    (hroot : OffStackOf s 120 (d + rootOff) 32) (hkey : OffStackOf s 120 buyerKey 32)
    (hdata : OffStackOf s 120 ixPtr ixLen.toNat)
    (hlisted : s.readBytes (d + rootOff) 32 ≠ List.replicate 32 0)
    {k : Nat} (hk : k ≤ 32) (hlen : ixLen.toNat = 5 + 32 * k)
    (hwrong : climb (leaf (s.readBytes buyerKey 32)) (s.readU32 (ixPtr + 1)).toNat
      (chunks s (ixPtr + 5) k) ≠ s.readBytes (d + rootOff) 32) :
    ∃ t, allowRule d buyerKey ixPtr ixLen rootOff s = .err errNotAllowed t := by
  obtain ⟨t, h | h⟩ := allowRule_passes_or_not_allowed (buyerKey := buyerKey) (ixPtr := ixPtr) hsp
    hlisted hk hlen
  · obtain ⟨hpass, -⟩ := allowRule_ok h hsp hroot hkey hdata
    rcases hpass with ⟨h0, -⟩ | ⟨k', -, hlen', -, hclimb⟩
    · exact absurd h0 hlisted
    · have : k' = k := by omega
      subst this
      exact absurd hclimb hwrong
  · exact ⟨t, h⟩

/-! ## What is read after stack is taken

A claim checks its allowlist after the time and before the limit per wallet, so the limit and the
buyer's receipt are read from a state in which the clock's 40 bytes of stack and the allowlist's 120
may have changed. What follows carries what is read then back to the state the claim began in, given
that it is not in the stack. It is what `LeanDrop.VerifyWindow` has for the clock alone, for any
number of bytes. -/

/-- What is off the `n + m` bytes of stack below the stack pointer is off the `m` below it once `n`
at most have been taken. -/
theorem OffStackOf.after {s t : SvmState} {n m : Nat} {p : Ptr} {k : Nat}
    (h : OffStackOf s (n + m) p k) (T : Took s t n) : OffStackOf t m p k := by
  obtain ⟨h1, h2⟩ := h
  have := T.sp_le
  have := T.sp_ge
  exact ⟨h1, by omega⟩

/-- Bytes off the stack that was taken are the same after. -/
theorem Took.mem {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {p : Ptr} {k : Nat}
    (h : OffStackOf s n p k) (hn : m ≤ n) (x : UInt64) (h1 : p.toNat ≤ x.toNat)
    (h2 : x.toNat < p.toNat + k) : t.mem x = s.mem x :=
  T.frame x (by have := h.2; omega)

theorem Took.readU8 {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {p : Ptr}
    (h : OffStackOf s n p 1) (hn : m ≤ n) : t.readU8 p = s.readU8 p :=
  T.mem h hn p (Nat.le_refl _) (by omega)

theorem Took.readU32 {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {p : Ptr}
    (h : OffStackOf s n p 4) (hn : m ≤ n) : t.readU32 p = s.readU32 p :=
  readU32_congr h.1 fun x h1 h2 => T.mem h hn x h1 h2

theorem Took.readU64 {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {p : Ptr}
    (h : OffStackOf s n p 8) (hn : m ≤ n) : t.readU64 p = s.readU64 p :=
  readU64_congr h.1 fun x h1 h2 => T.mem h hn x h1 h2

theorem Took.readBytes {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {p : Ptr} {k : Nat}
    (h : OffStackOf s n p k) (hn : m ≤ n) : t.readBytes p k = s.readBytes p k :=
  readBytes_eq_of_mem_eq h.1 fun x h1 h2 => T.mem h hn x h1 h2

/-- Two addresses that are the same after were the same before. -/
theorem Took.sameKey {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {p q : Ptr}
    (hp : OffStackOf s n p 32) (hq : OffStackOf s n q 32) (hn : m ≤ n) (h : SameKey t p q) :
    SameKey s p q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have p0 := T.readU64 (hp.mono (Nat.le_refl _) (by omega : 8 ≤ 32)) hn
  have q0 := T.readU64 (hq.mono (Nat.le_refl _) (by omega : 8 ≤ 32)) hn
  have p1 := T.readU64 (hp.part 8 8 (by decide)) hn
  have q1 := T.readU64 (hq.part 8 8 (by decide)) hn
  have p2 := T.readU64 (hp.part 16 8 (by decide)) hn
  have q2 := T.readU64 (hq.part 16 8 (by decide)) hn
  have p3 := T.readU64 (hp.part 24 8 (by decide)) hn
  have q3 := T.readU64 (hq.part 24 8 (by decide)) hn
  exact ⟨by rw [← p0, ← q0]; exact h0, by rw [← p1, ← q1]; exact h1, by rw [← p2, ← q2]; exact h2,
    by rw [← p3, ← q3]; exact h3⟩

/-- The entry that follows `A` is found from `A`'s own 88 bytes, so it is the same one after. -/
theorem Took.follows {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat} {A N : AccountView}
    (hA : OffStackOf s n A 88) (hn : m ≤ n) : Follows t A N ↔ Follows s A N := by
  have e0 : t.mem A = s.mem A := T.mem hA hn A (Nat.le_refl _) (by omega)
  have e1 : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    T.readU64 (hA.part 80 8 (by decide)) hn
  unfold Follows
  rw [AccountView.nextCursor_exact, AccountView.nextCursor_exact, e0, e1]
  constructor
  · intro h
    injection h with h1 _
    rw [h1]
  · intro h
    injection h with h1 _
    rw [h1]

/-- A receipt that passes its checks after stack was taken is one that would have passed them before:
its entry (88 bytes and the 8 of its data), the buyer's address, the drop's and the program's are none
of them in that stack. -/
theorem ReceiptChecked.before {s t : SvmState} {m : Nat} (T : Took s t m) {n : Nat}
    {receipt buyer drop : AccountView} {progId : Ptr} {count : UInt64}
    (hr : OffStackOf s n receipt 96) (hb : OffStackOf s n (AccountView.keyPtr buyer) 32)
    (hd : OffStackOf s n (AccountView.keyPtr drop) 16) (hp : OffStackOf s n progId 32)
    (hn : m ≤ n) (h : ReceiptChecked t receipt buyer drop progId count) :
    ReceiptChecked s receipt buyer drop progId count := by
  obtain ⟨hw, ho, hsz, hc, ha⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := T.readU8 (hr.part ABI.accIsWritableOffset 1 (by decide)) hn
    unfold Writable at hw ⊢
    rwa [e] at hw
  · exact T.sameKey (hr.part ABI.accOwnerOffset 32 (by decide)) hp hn ho
  · rw [← T.readU64 (hr.part ABI.accDataLenOffset 8 (by decide)) hn]; exact hsz
  · have e : t.readU64 (AccountView.dataPtr receipt) = s.readU64 (AccountView.dataPtr receipt) :=
      T.readU64 (hr.part ABI.accDataOffset 8 (by decide)) hn
    rw [← e]; exact hc
  · have e : t.readBytes (AccountView.keyPtr receipt) 32 = s.readBytes (AccountView.keyPtr receipt) 32 :=
      T.readBytes (hr.part ABI.accKeyOffset 32 (by decide)) hn
    rw [← e, ← T.readBytes hb hn, ← T.readBytes hd hn, ← T.readBytes hp hn]
    exact ha

/-! ## A wallet on the list has a proof

The rest is about the specification alone: lists of bytes and lean-svm's SHA-256, no machine. The tree
here is the one whoever keeps the list would build: over `2^n` hashes, each level the `node`s of the
one below, two by two. -/

/-- The level above: the `node` of each two neighbours. -/
def above : List (List UInt8) → List (List UInt8)
  | l :: r :: rest => node l r :: above rest
  | _ => []

/-- The root of the tree of depth `n` over the `2^n` hashes `hs`. -/
def root : Nat → List (List UInt8) → List UInt8
  | 0, hs => hs.getD 0 []
  | n + 1, hs => root n (above hs)

/-- The proof for the `i`th of the `2^n` hashes `hs`: at each level, the neighbour of where the path
from it is, which is the one after at an even place and the one before at an odd one. -/
def proofFor : Nat → List (List UInt8) → Nat → List (List UInt8)
  | 0, _, _ => []
  | n + 1, hs, i => hs.getD (if i % 2 = 0 then i + 1 else i - 1) [] :: proofFor n (above hs) (i / 2)

theorem above_length : ∀ hs : List (List UInt8), (above hs).length = hs.length / 2
  | [] => rfl
  | [_] => by simp [above]
  | _ :: _ :: rest => by
    simp only [above, List.length_cons, above_length rest]
    omega

theorem above_getD : ∀ (hs : List (List UInt8)) (j : Nat), 2 * j + 1 < hs.length →
    (above hs).getD j [] = node (hs.getD (2 * j) []) (hs.getD (2 * j + 1) [])
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | _ :: _ :: _, 0, _ => rfl
  | l :: r :: rest, j + 1, h => by
    have ih := above_getD rest j (by simp only [List.length_cons] at h; omega)
    have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    rw [e1]
    simp only [above, List.getD_cons_succ]
    exact ih

/-- A proof for a tree of depth `n` is `n` hashes. -/
theorem proofFor_length : ∀ (n : Nat) (hs : List (List UInt8)) (i : Nat),
    (proofFor n hs i).length = n
  | 0, _, _ => rfl
  | n + 1, hs, i => by simp only [proofFor, List.length_cons, proofFor_length n]

/-- **Going up from a hash of the tree by its proof gives the root.** For the tree over `2^n` hashes,
and the `i`th of them: `climb` from it, with `i` itself for the path and `proofFor n hs i` for the
proof, is `root n hs`. -/
theorem climb_proofFor : ∀ (n : Nat) (hs : List (List UInt8)) (i : Nat), hs.length = 2 ^ n →
    i < 2 ^ n → climb (hs.getD i []) i (proofFor n hs i) = root n hs
  | 0, hs, i, _, hi => by
    have h0 : i = 0 := by simpa using hi
    subst h0
    rfl
  | n + 1, hs, i, hl, hi => by
    rw [Nat.pow_succ] at hl hi
    have ih := climb_proofFor n (above hs) (i / 2) (by rw [above_length, hl]; omega) (by omega)
    have hab := above_getD hs (i / 2) (by omega)
    show climb (if i % 2 = 0
        then node (hs.getD i []) (hs.getD (if i % 2 = 0 then i + 1 else i - 1) [])
        else node (hs.getD (if i % 2 = 0 then i + 1 else i - 1) []) (hs.getD i [])) (i / 2)
      (proofFor n (above hs) (i / 2)) = root n (above hs)
    rw [← ih, hab]
    by_cases h : i % 2 = 0
    · have e1 : 2 * (i / 2) = i := by omega
      rw [ite_eq_left h, ite_eq_left h, e1]
    · have e1 : 2 * (i / 2) = i - 1 := by omega
      have e2 : i - 1 + 1 = i := by omega
      rw [ite_eq_right h, ite_eq_right h, e1, e2]

theorem getD_map_leaf (keys : List (List UInt8)) (i : Nat) (hi : i < keys.length) :
    (keys.map leaf).getD i [] = leaf (keys.getD i []) := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- **A wallet on the list can always be given a proof.** For a list of `2^n` addresses, the tree over
their leaves, and the `i`th address: going up from its leaf, with `i` for the path and the proof made
for that place, gives the tree's root. With `n` at most 32, which is as long a proof as a claim may
carry, that is a proof `allowRule` passes on a drop opened with that root. -/
theorem listed_wallet_has_proof (n : Nat) (keys : List (List UInt8)) (i : Nat)
    (hl : keys.length = 2 ^ n) (hi : i < 2 ^ n) :
    climb (leaf (keys.getD i [])) i (proofFor n (keys.map leaf) i) = root n (keys.map leaf) := by
  rw [← getD_map_leaf keys i (by omega)]
  exact climb_proofFor n _ i (by rw [List.length_map, hl]) hi

/-! ## A proof that leads to the root

The other way round is not a theorem: that only the hashes of the tree climb to its root is the
collision resistance of SHA-256. What can be proven is what a proof for anything else would be. -/

/-- Two different strings of bytes with the same SHA-256. There are such strings, by counting, SHA-256
taking strings of any length to 32 bytes; what is believed of it is that no one can find two. -/
def Collision : Prop := ∃ x y : List UInt8, x ≠ y ∧ Sha256.hash x = Sha256.hash y

/-- Two pairs of hashes with the same `node` are the same pair, or a collision. -/
theorem node_eq {a b a' b' : List UInt8} (ha : a.length = 32) (ha' : a'.length = 32)
    (h : node a b = node a' b') : (a = a' ∧ b = b') ∨ Collision := by
  by_cases he : [1] ++ a ++ b = [1] ++ a' ++ b'
  · left
    have he' : a ++ b = a' ++ b' := by simpa using he
    exact List.append_inj he' (by rw [ha, ha'])
  · exact Or.inr ⟨_, _, he, h⟩

/-- Two addresses with the same `leaf` are the same address, or a collision. -/
theorem leaf_eq {k k' : List UInt8} (h : leaf k = leaf k') : k = k' ∨ Collision := by
  by_cases he : [0] ++ k = [0] ++ k'
  · left
    simpa using he
  · exact Or.inr ⟨_, _, he, h⟩

theorem above_hashes : ∀ (hs : List (List UInt8)), ∀ x ∈ above hs, x.length = 32
  | [], x, hx => by simp [above] at hx
  | [_], x, hx => by simp [above] at hx
  | l :: r :: rest, x, hx => by
    simp only [above, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Sha256.hash_length _
    · exact above_hashes rest x hx

theorem getD_mem {hs : List (List UInt8)} {i : Nat} (hi : i < hs.length) : hs.getD i [] ∈ hs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- The hashes of a proof read from memory are 32 bytes each. -/
theorem chunks_hashes (s : SvmState) : ∀ (k : Nat) (p : Ptr), ∀ x ∈ chunks s p k, x.length = 32
  | 0, _, x, hx => by simp [chunks] at hx
  | k + 1, p, x, hx => by
    simp only [chunks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact readBytes_length _ _ _
    · exact chunks_hashes s k _ x hx

/-- **A proof that climbs to the root starts from the tree's own hash at that place, or shows a
collision.** For the tree over `2^n` hashes of 32 bytes, a hash `h` of 32 bytes and a proof of `n`
hashes of 32 bytes: if `climb h path proof` is the root, then `h` is the hash the tree has at place
`path` (its lowest `n` bits), or there are two different strings with the same SHA-256.

This is not the statement that there is no proof for a hash outside the tree. `Collision` is not
false; it is what no one is believed able to produce, and the proof here produces one from any proof
that climbs to the root from somewhere else. -/
theorem climb_to_root : ∀ (n : Nat) (hs : List (List UInt8)) (h : List UInt8) (path : Nat)
    (proof : List (List UInt8)), hs.length = 2 ^ n → (∀ x ∈ hs, x.length = 32) → h.length = 32 →
    proof.length = n → (∀ x ∈ proof, x.length = 32) → climb h path proof = root n hs →
    h = hs.getD (path % 2 ^ n) [] ∨ Collision
  | 0, hs, h, path, proof, _, _, _, hp, _, hc => by
    have : proof = [] := List.eq_nil_of_length_eq_zero hp
    subst this
    left
    rw [Nat.pow_zero, Nat.mod_one]
    exact hc
  | n + 1, hs, h, path, sib :: proof, hl, hs32, hh, hp, hp32, hc => by
    rw [Nat.pow_succ] at hl
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hj : path / 2 % 2 ^ n < 2 ^ n := Nat.mod_lt _ hpos
    have hmod : path % (2 ^ n * 2) = 2 * (path / 2 % 2 ^ n) + path % 2 := by
      rw [Nat.mul_comm, Nat.mod_mul]; omega
    rw [Nat.pow_succ, hmod]
    have hab := above_getD hs (path / 2 % 2 ^ n) (by omega)
    have hl0 := hs32 _ (getD_mem (hs := hs) (i := 2 * (path / 2 % 2 ^ n)) (by omega))
    have hsib : sib.length = 32 := hp32 sib (by simp)
    have hup : (if path % 2 = 0 then node h sib else node sib h).length = 32 := by
      split <;> exact Sha256.hash_length _
    rcases climb_to_root n (above hs) _ (path / 2) proof (by rw [above_length, hl]; omega)
      (above_hashes hs) hup (by simpa using hp) (fun x hx => hp32 x (by simp [hx])) hc with
      hstep | hcol
    · rw [hab] at hstep
      by_cases hb : path % 2 = 0
      · rw [ite_eq_left hb] at hstep
        rcases node_eq hh hl0 hstep with ⟨e, -⟩ | hcol
        · left
          rw [hb, Nat.add_zero]
          exact e
        · exact Or.inr hcol
      · rw [ite_eq_right hb] at hstep
        rcases node_eq hsib hl0 hstep with ⟨-, e⟩ | hcol
        · left
          have : path % 2 = 1 := by omega
          rw [this]
          exact e
        · exact Or.inr hcol
    · exact Or.inr hcol

/-- So for a list of `2^n` addresses and the tree over their leaves: an address whose leaf climbs to
the root, by a path and a proof of `n` hashes of 32 bytes, is the address the list has at that place,
or there are two different strings with the same SHA-256. (The hashes of a proof `allowRule` reads are
32 bytes each: `chunks_hashes`.) -/
theorem allowed_wallet_is_listed (n : Nat) (keys : List (List UInt8)) (key : List UInt8) (path : Nat)
    (proof : List (List UInt8)) (hl : keys.length = 2 ^ n) (hp : proof.length = n)
    (hp32 : ∀ x ∈ proof, x.length = 32) (hc : climb (leaf key) path proof = root n (keys.map leaf)) :
    key = keys.getD (path % 2 ^ n) [] ∨ Collision := by
  have hlt : path % 2 ^ n < keys.length := by rw [hl]; exact Nat.mod_lt _ (Nat.two_pow_pos n)
  rcases climb_to_root n (keys.map leaf) (leaf key) path proof (by rw [List.length_map, hl])
    (fun x hx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      exact Sha256.hash_length _)
    (Sha256.hash_length _) hp hp32 hc with h | h
  · rw [getD_map_leaf keys _ hlt] at h
    exact leaf_eq h
  · exact Or.inr h

end LeanDrop.VerifyAllowlist
