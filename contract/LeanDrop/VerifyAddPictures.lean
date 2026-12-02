import LeanDrop.VerifyDraw

/-!
# Adding a drop's pictures, verified

A drop of pictures is opened with its count of pictures and none of them; then the wallet the opening
recorded adds them, in batches, in order (`LeanDrop.addPictures`). These theorems are about that, as
lean-svm runs it:

* `addLoop_ok`: the loop over a batch writes each picture at its place, one after another from the
  one it begins at: a supply that is not 0, none minted, a name of 1 to 32 bytes that is text; and it
  adds their supplies to the sum. It writes nothing else: no other picture's entry, and nothing but the
  sum of the header.
* `addPictures_ok`: a batch that goes through was signed by the wallet the pictures account records,
  on an open drop of this program's with pictures, its pictures account the one at the drop's derived
  address, the drop's and of the size for its count; the batch begins at the first picture not yet
  added and goes no further than the last; the supplies add up to no more than the cap, and once every
  picture is in, to the cap; and what is recorded as added is the batch's end. It writes only the
  pictures account's data, the sum, the count added and the batch's entries, and 88 bytes of stack:
  never the drop's account.
* `addPictures_after_all`: once every picture is in, no batch goes through: nothing about the
  pictures can change but by a claim.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyAddPictures

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyPictures LeanDrop.VerifyDraw
open LeanDrop.VerifyNames (readBytes_eq_of_mem_eq readBytes_length)
open LeanDrop.VerifyUtf8 (Text)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## A picture added -/

/-- **What an added picture's entry holds**, at `e`: a supply that is not 0, none of it minted, and a
name of 1 to 32 bytes that is text. -/
structure Added (s : SvmState) (e : Ptr) : Prop where
  supply : s.readU32 (e + entSupply) ≠ 0
  minted : s.readU32 (e + entMinted) = 0
  len : 1 ≤ (s.readU8 (e + entNameLen)).toNat ∧ (s.readU8 (e + entNameLen)).toNat ≤ 32
  text : Text (s.readBytes (e + entName) (s.readU8 (e + entNameLen)).toNat)

/-- The supplies of `k` pictures whose entries are one after another from `e`, added up. -/
def supplySum (s : SvmState) (e : Ptr) : Nat → Nat
  | 0 => 0
  | k + 1 => (s.readU32 (e + entSupply)).toNat + supplySum s (e + picEntry) k

/-- An entry's 48 bytes depend only on those bytes. -/
theorem added_congr {s t : SvmState} {e : Ptr} (he : e.toNat + 48 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, e.toNat ≤ x.toNat → x.toNat < e.toNat + 48 → t.mem x = s.mem x)
    (ha : Added s e) : Added t e := by
  have e0 : (e + entSupply).toNat = e.toNat := by show (e + 0).toNat = _; rw [UInt64.add_zero]
  have e4 : (e + entMinted).toNat = e.toNat + 4 := by show (e + 4).toNat = _; aw
  have e8 : (e + entNameLen).toNat = e.toNat + 8 := by show (e + 8).toNat = _; aw
  have e16 : (e + entName).toNat = e.toNat + 16 := by show (e + 16).toNat = _; aw
  have hl : t.readU8 (e + entNameLen) = s.readU8 (e + entNameLen) := h _ (by omega) (by omega)
  have hlen := ha.len
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readU32_congr (s := t) (t := s) (a := e + entSupply) (by omega)
      fun x h1 h2 => h x (by omega) (by omega)]; exact ha.supply
  · rw [readU32_congr (s := t) (t := s) (a := e + entMinted) (by omega)
      fun x h1 h2 => h x (by omega) (by omega)]; exact ha.minted
  · rw [hl]; exact ha.len
  · rw [hl, readBytes_eq_of_mem_eq (s := t) (t := s) (a := e + entName) (by omega)
      fun x h1 h2 => h x (by omega) (by omega)]; exact ha.text

theorem supplySum_congr {s t : SvmState} : ∀ (k : Nat) (e : Ptr),
    (∀ j, j < k → t.readU32 (e + picEntry * UInt64.ofNat j + entSupply)
      = s.readU32 (e + picEntry * UInt64.ofNat j + entSupply)) →
    supplySum t e k = supplySum s e k := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro e h
    show (t.readU32 (e + entSupply)).toNat + supplySum t (e + picEntry) k
      = (s.readU32 (e + entSupply)).toNat + supplySum s (e + picEntry) k
    have h0 := h 0 (by omega)
    rw [entry_zero] at h0
    have h1 := ih (e + picEntry) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [← entry_succ] at this
    rw [h0, h1]

theorem memcpyLoop_handler' (dst src len : UInt64) :
    ∀ (i : Nat) (st : SvmState), (sysMemcpy.loop dst src len i st).cpiHandler = st.cpiHandler := by
  intro i
  induction i with
  | zero => intro st; rfl
  | succ n ih => intro st; simp only [sysMemcpy.loop]; rw [ih]; rfl

theorem memcpy_handler' {dst src len : UInt64} {s s' : SvmState} {u : Unit}
    (h : memcpy dst src len s = .ok u s') : s'.cpiHandler = s.cpiHandler := by
  simp only [memcpy, sysMemcpy] at h
  cases h
  exact memcpyLoop_handler' ..

theorem addLoop_zero {p ixPtr : Ptr} {pos ixLen i : UInt64} :
    addLoop p ixPtr pos ixLen i 0 = pure pos := by
  rw [addLoop]; rfl

theorem addLoop_step {p ixPtr : Ptr} {pos ixLen i fuel : UInt64} (hn : fuel ≠ 0) :
    addLoop p ixPtr pos ixLen i fuel = (do
      SolanaM.require (pos + 1 <= ixLen) Err.invalidInstructionData
      let len := (← loadU8 ixPtr pos).toUInt64
      SolanaM.require (len >= 1 && len <= maxPicName) Err.invalidArgument
      SolanaM.require (pos + 1 + len + 4 <= ixLen) Err.invalidInstructionData
      utf8Loop (ixPtr + pos + 1) len len
      let supply := (← loadU32 ixPtr (pos + 1 + len)).toUInt64
      SolanaM.require (supply != 0) Err.invalidArgument
      let e := p + picHeader + picEntry * i
      storeU32 e entSupply supply.toUInt32
      storeU32 e entMinted 0
      storeU8 e entNameLen len.toUInt8
      memcpy (e + entName) (ixPtr + pos + 1) len
      let sum ← loadU64 p picSum
      storeU64 p picSum (sum + supply)
      addLoop p ixPtr (pos + 1 + len + 4) ixLen (i + 1) (fuel - 1)) := by
  rw [addLoop]; simp only [hn, ↓reduceDIte]

/-- **The loop over a batch of pictures.** A run of `addLoop` that goes through, with `fuel` pictures
from picture `i` on, from `pos` in the instruction's data, which is not in the pictures account's
data: each of those pictures' entries holds an added picture (`Added`); the sum in the header is
what it was and their supplies; and nothing else changed but the sum and those entries, not the stack
pointer nor the model of the other programs. (The loop reads the instruction's data from `pos` on,
within its `ixLen` bytes.) -/
theorem addLoop_ok {p ixPtr : Ptr} {ixLen : UInt64}
    (hp' : p.toNat + 64 + 48 * 256 < 2 ^ 64) (hixl : ixLen.toNat < 2 ^ 62)
    (hix : ixPtr.toNat + ixLen.toNat ≤ 2 ^ 64)
    (hdisj : ixPtr.toNat + ixLen.toNat ≤ p.toNat ∨ p.toNat + 64 + 48 * 256 ≤ ixPtr.toNat) :
    ∀ (k : Nat) (pos i fuel after : UInt64) (s s' : SvmState), fuel.toNat = k →
      i.toNat + k ≤ 256 → pos.toNat ≤ ixLen.toNat →
      (s.readU64 (p + picSum)).toNat + 4294967296 * k < 2 ^ 64 →
      addLoop p ixPtr pos ixLen i fuel s = .ok after s' →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, (x.toNat < p.toNat + 40 ∨ p.toNat + 48 ≤ x.toNat) →
        (x.toNat < (p + picHeader + picEntry * i).toNat ∨
          (p + picHeader + picEntry * i).toNat + 48 * k ≤ x.toNat) → s'.mem x = s.mem x) ∧
      (∀ j, j < k → Added s' (p + picHeader + picEntry * i + picEntry * UInt64.ofNat j)) ∧
      (s'.readU64 (p + picSum)).toNat
        = (s.readU64 (p + picSum)).toNat + supplySum s' (p + picHeader + picEntry * i) k ∧
      after.toNat ≤ ixLen.toNat := by
  have hp : p.toNat + 64 + 48 * 256 ≤ 2 ^ 64 := Nat.le_of_lt hp'
  have e40 : (p + picSum).toNat = p.toNat + 40 := by show (p + 40).toNat = _; aw
  intro k
  induction k with
  | zero =>
    intro pos i fuel after s s' hk _ hpos _ h
    have hn : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [hn, addLoop_zero] at h
    obtain ⟨rfl, hs⟩ := pure_ok' h
    subst s'
    exact ⟨rfl, rfl, fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), by
      show _ = _ + 0; rfl, hpos⟩
  | succ k ih =>
    intro pos i fuel after s s' hk hik hpos hsum h
    have hn : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hfuel : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [addLoop_step hn] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hp1, hs⟩ := require_ok' h1
    subst s1
    obtain ⟨lb, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hs⟩ := loadU8_ok h1
    subst s1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hl1, hs⟩ := require_ok' h1
    subst s1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hl2, hs⟩ := require_ok' h1
    subst s1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hs1, htext⟩ := VerifyUtf8.utf8Loop_sound h1
    subst s1
    obtain ⟨sup, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hs⟩ := loadU32_ok h1
    subst s1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hsup, hs⟩ := require_ok' h1
    subst s1
    obtain ⟨_, u1, w1, h⟩ := bind_ok h
    obtain ⟨_, u2, w2, h⟩ := bind_ok h
    obtain ⟨_, u3, w3, h⟩ := bind_ok h
    obtain ⟨_, u4, w4, h⟩ := bind_ok h
    obtain ⟨sum, u5, w5, h⟩ := bind_ok h
    obtain ⟨rfl, hs⟩ := loadU64_ok w5
    subst u5
    obtain ⟨_, u6, w6, hrest⟩ := bind_ok h
    -- the numbers
    generalize hL : (s.readU8 (ixPtr + pos)).toUInt64 = len at *
    have hlen : 1 ≤ len.toNat ∧ len.toNat ≤ 32 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl1
      exact ⟨UInt64.le_iff_toNat_le.mp hl1.1, UInt64.le_iff_toNat_le.mp hl1.2⟩
    have hLn : (s.readU8 (ixPtr + pos)).toNat = len.toNat := by rw [← hL, UInt8.toNat_toUInt64]
    have hp1' : pos.toNat + 1 ≤ ixLen.toNat := by
      have := UInt64.le_iff_toNat_le.mp (by simpa using hp1)
      rw [UInt64.toNat_add] at this; rw [h1nat] at this; omega
    have hq : (pos + 1 + len).toNat = pos.toNat + 1 + len.toNat := by aw
    have hq4 : (pos + 1 + len + 4).toNat = pos.toNat + 1 + len.toNat + 4 := by aw
    have hl2' : pos.toNat + 1 + len.toNat + 4 ≤ ixLen.toNat := by
      have := UInt64.le_iff_toNat_le.mp (by simpa using hl2)
      rw [hq4] at this; exact this
    -- the entry
    have hi : i.toNat < 256 := by omega
    have ee := entry_toNat p i.toNat hi hp
    rw [UInt64.ofNat_toNat] at ee
    generalize he : p + picHeader + picEntry * i = e at *
    have eS : (e + entSupply).toNat = e.toNat := by show (e + 0).toNat = _; rw [UInt64.add_zero]
    have eM : (e + entMinted).toNat = e.toNat + 4 := by show (e + 4).toNat = _; aw
    have eN : (e + entNameLen).toNat = e.toNat + 8 := by show (e + 8).toNat = _; aw
    have eD : (e + entName).toNat = e.toNat + 16 := by show (e + 16).toNat = _; aw
    have esrc : (ixPtr + pos + 1).toNat = ixPtr.toNat + pos.toNat + 1 := by aw
    have T1 := storeU32_touch w1 (lo := e.toNat) (hi := e.toNat + 4) (by omega) (by omega) (by omega)
    have T2 := storeU32_touch w2 (lo := e.toNat + 4) (hi := e.toNat + 8) (by omega) (by omega) (by omega)
    have T3 := storeU8_touch w3 (lo := e.toNat + 8) (hi := e.toNat + 9) (by omega) (by omega)
    have W4 := VerifyNames.memcpy_ok w4 (by omega) (by omega) (by omega)
    have W4b : u4.readBytes (e + entName) len.toNat = u3.readBytes (ixPtr + pos + 1) len.toNat := by
      have := W4.bytes; rwa [readBytes_length] at this
    have W4f : ∀ x : UInt64, (x.toNat < (e + entName).toNat ∨ (e + entName).toNat + len.toNat ≤ x.toNat) →
        u4.mem x = u3.mem x := fun x hx => W4.frame x (by rw [readBytes_length]; exact hx)
    have T5 := storeU64_touch w6 (lo := p.toNat + 40) (hi := p.toNat + 48) (by omega) (by omega)
      (by omega)
    -- the state before the rest of the batch, `u6`
    have F6 : ∀ x : UInt64, (x.toNat < p.toNat + 40 ∨ p.toNat + 48 ≤ x.toNat) →
        (x.toNat < e.toNat ∨ e.toNat + 48 ≤ x.toNat) → u6.mem x = s.mem x := by
      intro x hx1 hx2
      rw [T5.frame x hx1, W4f x (by omega), T3.frame x (by omega), T2.frame x (by omega),
        T1.frame x (by omega)]
    have A6 : Added u6 e := by
      have r4 : u4.readU32 (e + entSupply) = (s.readU32 (ixPtr + (pos + 1 + len))).toUInt64.toUInt32 := by
        rw [readU32_congr (s := u4) (t := u1) (a := e + entSupply) (by omega) fun x h1 h2 => by
          rw [W4f x (by omega), T3.frame x (by omega), T2.frame x (by omega)]]
        exact storeU32_read w1 (by omega)
      have r4m : u4.readU32 (e + entMinted) = 0 := by
        rw [readU32_congr (s := u4) (t := u2) (a := e + entMinted) (by omega) fun x h1 h2 => by
          rw [W4f x (by omega), T3.frame x (by omega)]]
        exact storeU32_read w2 (by omega)
      have r4l : u4.readU8 (e + entNameLen) = len.toUInt8 := by
        show u4.mem _ = _
        rw [W4f _ (by omega), VerifyNames.storeU8_ok w3, VerifyNames.mem_writeU8, if_pos rfl]
      have hl8 : (len.toUInt8).toNat = len.toNat := by
        rw [UInt64.toNat_toUInt8]; omega
      have r4n : u4.readBytes (e + entName) len.toNat = s.readBytes (ixPtr + pos + 1) len.toNat := by
        rw [W4b]
        exact readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => by
          rw [T3.frame x (by omega), T2.frame x (by omega), T1.frame x (by omega)]
      have A4 : Added u4 e := by
        refine ⟨?_, r4m, ?_, ?_⟩
        · rw [r4]
          intro h0
          apply (by simpa using hsup : (s.readU32 (ixPtr + (pos + 1 + len))).toUInt64 ≠ 0)
          rw [← UInt32.toNat_inj] at h0
          apply UInt64.toNat_inj.mp
          rw [UInt32.toNat_toUInt64]
          simpa [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64] using h0
        · rw [r4l, hl8]; exact hlen
        · rw [r4l, hl8, r4n]; exact htext
      exact added_congr (by omega) (fun x h1 h2 => by rw [T5.frame x (by omega)]) A4
    have hsup6 : (u6.readU32 (e + entSupply)).toNat = (s.readU32 (ixPtr + (pos + 1 + len))).toNat := by
      have r : u6.readU32 (e + entSupply) = (s.readU32 (ixPtr + (pos + 1 + len))).toUInt64.toUInt32 := by
        rw [readU32_congr (s := u6) (t := u1) (a := e + entSupply) (by omega) fun x h1 h2 => by
          rw [T5.frame x (by omega), W4f x (by omega), T3.frame x (by omega),
            T2.frame x (by omega)]]
        exact storeU32_read w1 (by omega)
      rw [r, UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)
    have hsum6 : (u6.readU64 (p + picSum)).toNat
        = (s.readU64 (p + picSum)).toNat + (u6.readU32 (e + entSupply)).toNat := by
      have h4s : u4.readU64 (p + picSum) = s.readU64 (p + picSum) :=
        readU64_congr (by omega) fun x h1 h2 => by
          rw [W4f x (by omega), T3.frame x (by omega), T2.frame x (by omega), T1.frame x (by omega)]
      rw [storeU64_read w6 (by omega), UInt64.toNat_add, UInt32.toNat_toUInt64, hsup6, h4s]
      have := (s.readU32 (ixPtr + (pos + 1 + len))).toNat_lt
      exact Nat.mod_eq_of_lt (by omega)
    -- the rest of the batch
    have hi1 : (i + 1).toNat = i.toNat + 1 := by aw
    have enext : p + picHeader + picEntry * (i + 1) = e + picEntry := by
      rw [← he, UInt64.mul_add, UInt64.mul_one]
      exact (UInt64.add_assoc _ _ _).symm
    have hsum' : (u6.readU64 (p + picSum)).toNat + 4294967296 * k < 2 ^ 64 := by
      rw [hsum6]
      have := (u6.readU32 (e + entSupply)).toNat_lt
      omega
    obtain ⟨sp', hh', fr', ad', sm', aft'⟩ := ih (pos + 1 + len + 4) (i + 1) (fuel - 1) after u6 s'
      hfuel (by rw [hi1]; omega) (by rw [hq4]; omega) hsum' hrest
    rw [enext] at fr' ad' sm'
    have ee2 : e.toNat = p.toNat + 64 + 48 * i.toNat := by
      rw [← he]; have := entry_toNat p i.toNat hi hp; rwa [UInt64.ofNat_toNat] at this
    have ee1 : (e + picEntry).toNat = e.toNat + 48 := by
      rw [UInt64.toNat_add]
      show (e.toNat + 48) % 2 ^ 64 = _
      have := ee2
      have := hi
      omega
    rw [ee1] at fr'
    have A' : Added s' e := added_congr (by omega)
      (fun x h1 h2 => fr' x (by omega) (Or.inl (by omega))) A6
    refine ⟨sp'.trans (T5.sp.trans (W4.sp.trans (T3.sp.trans (T2.sp.trans T1.sp)))),
      hh'.trans (T5.handler.trans ?_), fun x hx1 hx2 => ?_, fun j hj => ?_, ?_, aft'⟩
    · rw [memcpy_handler' w4, T3.handler, T2.handler, T1.handler]
    · rcases hx2 with hx2 | hx2
      · exact (fr' x hx1 (Or.inl (by omega))).trans (F6 x hx1 (Or.inl hx2))
      · exact (fr' x hx1 (Or.inr (by omega))).trans (F6 x hx1 (Or.inr (by omega)))
    · cases j with
      | zero => rw [entry_zero]; exact A'
      | succ j =>
        have := ad' j (by omega)
        rwa [entry_succ] at this
    · have hs' : s'.readU32 (e + entSupply) = u6.readU32 (e + entSupply) :=
        readU32_congr (by omega) fun x h1 h2 => fr' x (by omega) (Or.inl (by omega))
      rw [sm', hsum6]
      show _ = _ + ((s'.readU32 (e + entSupply)).toNat + supplySum s' (e + picEntry) k)
      rw [hs']
      omega

/-! ## A batch -/

/-- Two addresses that read the same in two states. -/
theorem sameKey_congr' {s t : SvmState} {p q : UInt64} (hp : p.toNat + 32 ≤ 2 ^ 64)
    (hq : q.toNat + 32 ≤ 2 ^ 64)
    (hfp : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x)
    (hfq : ∀ x : UInt64, q.toNat ≤ x.toNat → x.toNat < q.toNat + 32 → t.mem x = s.mem x) :
    SameKey t p q ↔ SameKey s p q := by
  have w : ∀ (a : UInt64) (o : Nat), o + 8 ≤ 32 → a.toNat + 32 ≤ 2 ^ 64 →
      (∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 32 → t.mem x = s.mem x) →
      t.readU64 (a + UInt64.ofNat o) = s.readU64 (a + UInt64.ofNat o) := by
    intro a o ho ha hf
    have e : (a + UInt64.ofNat o).toNat = a.toNat + o := VerifyNames.toNat_add_ofNat _ _ (by omega)
    exact readU64_congr (by omega) fun x h1 h2 => hf x (by omega) (by omega)
  have p0 : t.readU64 p = s.readU64 p := by
    have := w p 0 (by omega) hp hfp
    rwa [show p + UInt64.ofNat 0 = p from UInt64.add_zero p] at this
  have p8 : t.readU64 (p + 8) = s.readU64 (p + 8) := w p 8 (by omega) hp hfp
  have p16 : t.readU64 (p + 16) = s.readU64 (p + 16) := w p 16 (by omega) hp hfp
  have p24 : t.readU64 (p + 24) = s.readU64 (p + 24) := w p 24 (by omega) hp hfp
  have q0 : t.readU64 q = s.readU64 q := by
    have := w q 0 (by omega) hq hfq
    rwa [show q + UInt64.ofNat 0 = q from UInt64.add_zero q] at this
  have q8 : t.readU64 (q + 8) = s.readU64 (q + 8) := w q 8 (by omega) hq hfq
  have q16 : t.readU64 (q + 16) = s.readU64 (q + 16) := w q 16 (by omega) hq hfq
  have q24 : t.readU64 (q + 24) = s.readU64 (q + 24) := w q 24 (by omega) hq hfq
  unfold SameKey
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨by rw [← p0, ← q0]; exact a, by rw [← p8, ← q8]; exact b,
      by rw [← p16, ← q16]; exact c, by rw [← p24, ← q24]; exact d⟩,
    fun ⟨a, b, c, d⟩ => ⟨by rw [p0, q0]; exact a, by rw [p8, q8]; exact b,
      by rw [p16, q16]; exact c, by rw [p24, q24]; exact d⟩⟩

/-- Where things are, for a batch of pictures: the stack, with the 88 bytes the check of the
pictures account's address takes, is below the input; the drop's data, the pictures account's and
the instruction's data are apart; and the sum of the supplies so far fits in 32 bits, as every
pictures account's does (each batch's sum is no more than the cap, which fits in 32 bits). -/
structure AddSetting (s : SvmState) (a0 drop pics : AccountView) (ixPtr : Ptr) (ixLen : UInt64) :
    Prop where
  room : 88 ≤ s.stackSp.toNat
  loader_above : s.stackSp.toNat ≤ a0.toNat
  loader_fits : a0.toNat + 40 ≤ 2 ^ 64
  drop_above : s.stackSp.toNat ≤ (AccountView.dataPtr drop).toNat
  drop_apart : (AccountView.dataPtr drop).toNat + 560 ≤ (AccountView.dataPtr pics).toNat
  pics_fits : (AccountView.dataPtr pics).toNat + 64 + 48 * 256 < 2 ^ 64
  ix_above : s.stackSp.toNat ≤ ixPtr.toNat
  ix_fits : ixPtr.toNat + ixLen.toNat ≤ 2 ^ 64
  ix_len : ixLen.toNat < 2 ^ 62
  ix_apart : ixPtr.toNat + ixLen.toNat ≤ (AccountView.dataPtr pics).toNat ∨
    (AccountView.dataPtr pics).toNat + 64 + 48 * 256 ≤ ixPtr.toNat
  sum_small : (s.readU64 (AccountView.dataPtr pics + picSum)).toNat ≤ 4294967295

set_option maxHeartbeats 4000000 in
/-- **A batch of pictures.** An AddPictures instruction that goes through, given `a0` first, was
signed by `a0`; its second account is a drop of this program's, open, of pictures; its third is that
drop's pictures account: writable, this program's, of the size for the drop's count of pictures, at
the address derived from the drop's (`isPicturesKey`), opened, and recording `a0`'s address as the
wallet that may add pictures. And, on the machine it runs on (`AddSetting`), the batch, of `k`
pictures from `first`, both in the instruction's data:

* is at least one picture, begins at the first not yet added and goes no further than the last;
* leaves each of its pictures' entries holding an added picture (`Added`);
* leaves the sum of the supplies what it was and theirs, no more than the drop's cap, and, if the
  batch was the last, the cap;
* leaves the count of pictures added the batch's end;
* and writes nothing else but 88 bytes of stack: not the drop's account, nor any picture's entry
  outside the batch, nor any other byte of the pictures account but the sum and the count added. -/
theorem addPictures_ok (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : addPictures a0 progId ixPtr ixLen s = .ok () s') :
    ∃ drop pics : AccountView,
      Full s a0 ∧ Follows s a0 drop ∧ Full s drop ∧ Follows s drop pics ∧ Full s pics ∧
      s.readU8 (a0 + ABI.accIsSignerOffset) ≠ 0 ∧
      SameKey s (AccountView.ownerPtr drop) progId ∧
      s.readU64 (drop + ABI.accDataLenOffset) = dropSize ∧
      s.readU64 (AccountView.dataPtr drop + offMagic) = magic ∧
      (s.readU8 (AccountView.dataPtr drop + offPictures)).toUInt64 ≠ 0 ∧
      Writable s pics ∧ SameKey s (AccountView.ownerPtr pics) progId ∧
      s.readU64 (pics + ABI.accDataLenOffset)
        = picHeader + picEntry * (s.readU8 (AccountView.dataPtr drop + offPictures)).toUInt64 ∧
      (∃ t, isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr drop) progId s = .ok true t) ∧
      (AddSetting s a0 drop pics ixPtr ixLen →
        let p := AccountView.dataPtr pics
        let first := (s.readU8 (ixPtr + 1)).toNat
        let k := (s.readU8 (ixPtr + 2)).toNat
        let count := (s.readU8 (AccountView.dataPtr drop + offPictures)).toNat
        let cap := (if (s.readU8 (AccountView.dataPtr drop + offCards)).toUInt64 == 0 then s.readU64 (AccountView.dataPtr drop + offCap)
          else s.readU64 (AccountView.dataPtr drop + offCap) * (s.readU8 (AccountView.dataPtr drop + offCards)).toUInt64).toNat
        s.readU64 (p + 0) = picsMagic ∧
        SameKey s (p + picLoader) (AccountView.keyPtr a0) ∧
        1 ≤ k ∧ first = (s.readU8 (p + picLoaded)).toNat ∧ first + k ≤ count ∧
        (∀ j, j < k → Added s' (p + picHeader + picEntry * UInt64.ofNat first + picEntry * UInt64.ofNat j)) ∧
        (s'.readU64 (p + picSum)).toNat
          = (s.readU64 (p + picSum)).toNat + supplySum s' (p + picHeader + picEntry * UInt64.ofNat first) k ∧
        (s'.readU64 (p + picSum)).toNat ≤ cap ∧ (first + k = count → (s'.readU64 (p + picSum)).toNat = cap) ∧
        (s'.readU8 (p + picLoaded)).toNat = first + k ∧
        s'.cpiHandler = s.cpiHandler ∧
        ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 88 ∨ s.stackSp.toNat ≤ x.toNat) →
          (x.toNat < p.toNat + 40 ∨ p.toNat + 48 ≤ x.toNat) → x.toNat ≠ p.toNat + 49 →
          (x.toNat < p.toNat + 64 + 48 * first ∨ p.toNat + 64 + 48 * (first + k) ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  unfold addPictures at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hf0, hs⟩ := requireNonDup_ok h1
  subst s1
  obtain ⟨drop, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs, hfd, hfulld⟩ := nextDistinct_ok h1
  subst s1
  obtain ⟨pics, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs, hfp, hfullp⟩ := nextDistinct_ok h1
  subst s1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := isSigner_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hsig, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs, hown⟩ := pubkeyEq_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb, hs⟩ := require_ok' h1
  subst s1
  replace hown := hown hb
  obtain ⟨v, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := dataLen_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hsize, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨v, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU64_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hmag, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨cb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU8_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcnt, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := isWritable_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hwr, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs, hown2⟩ := pubkeyEq_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb2, hs⟩ := require_ok' h1
  subst s1
  replace hown2 := hown2 hb2
  obtain ⟨v, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := dataLen_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hpsize, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨bk, t, hkey, h⟩ := bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hbk, hs⟩ := require_ok' h1
  subst s1
  rw [hbk] at hkey
  have hW := h
  refine ⟨drop, pics, hf0, hfd, hfulld, hfp, hfullp, by simpa using hsig, hown,
    by simpa using hsize, by simpa using hmag, by simpa using hcnt, by simpa [Writable] using hwr,
    hown2, by simpa using hpsize, ⟨t, hkey⟩, fun S => ?_⟩
  -- the check of the address took 88 bytes of stack and changed nothing else
  have hroom := S.room
  obtain ⟨TC, tsp⟩ := isPicturesKey_frame hkey hroom
  have T := TC.took
  have hp := S.pics_fits
  have hpa := S.drop_apart
  have hdA := S.drop_above
  have hiA := S.ix_above
  have hix := S.ix_fits
  have hixl := S.ix_len
  have hapart := S.ix_apart
  have hsmall := S.sum_small
  have hlA := S.loader_above
  have hlF := S.loader_fits
  have hlt := s.stackSp.toNat_lt
  generalize hP : AccountView.dataPtr pics = p at *
  generalize hD : AccountView.dataPtr drop = d at *
  have FT : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x :=
    fun x hx => T.frame x (Or.inr hx)
  obtain ⟨v, s1, h1, h⟩ := bind_ok hW
  obtain ⟨rfl, hs⟩ := loadU64_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hpm, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨hs, hldr⟩ := pubkeyEq_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb3, hs⟩ := require_ok' h1
  subst s1
  replace hldr := hldr hb3
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hix3, hs⟩ := require_ok' h1
  subst s1
  have hix3' : 3 ≤ ixLen.toNat :=
    UInt64.le_iff_toNat_le.mp (show (3 : UInt64) ≤ ixLen by simpa using hix3)
  obtain ⟨fb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU8_ok h1
  subst s1
  obtain ⟨kb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU8_ok h1
  subst s1
  obtain ⟨lb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU8_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hbatch, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨after, u, hloop, h⟩ := bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨haft, hs⟩ := require_ok' h1
  subst s1
  obtain ⟨sum, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU64_ok h1
  subst s1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU64_ok h1
  subst s1
  obtain ⟨kc, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hs⟩ := loadU8_ok h1
  subst s1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcap, hs⟩ := require_ok' h1
  subst s1
  -- the reads in `t` are of `s`
  have e1 : (ixPtr + 1).toNat = ixPtr.toNat + 1 := by
    rw [UInt64.toNat_add]; show (ixPtr.toNat + 1) % 2 ^ 64 = _
    have := hix3'
    omega
  have e2 : (ixPtr + 2).toNat = ixPtr.toNat + 2 := by
    rw [UInt64.toNat_add]; show (ixPtr.toNat + 2) % 2 ^ 64 = _
    have := hix3'
    omega
  have e49 : (p + picLoaded).toNat = p.toNat + 49 := by show (p + 49).toNat = _; aw
  have e40 : (p + picSum).toNat = p.toNat + 40 := by show (p + 40).toNat = _; aw
  have e8 : (p + picLoader).toNat = p.toNat + 8 := by show (p + 8).toNat = _; aw
  have e0 : (p + 0).toNat = p.toNat := by rw [UInt64.add_zero]
  have r1 : t.readU8 (ixPtr + 1) = s.readU8 (ixPtr + 1) := FT _ (by omega)
  have r2 : t.readU8 (ixPtr + 2) = s.readU8 (ixPtr + 2) := FT _ (by omega)
  have r49 : t.readU8 (p + picLoaded) = s.readU8 (p + picLoaded) := FT _ (by omega)
  have r0 : t.readU64 (p + 0) = s.readU64 (p + 0) :=
    readU64_congr (by omega) fun x h1 h2 => FT x (by omega)
  have rsum : t.readU64 (p + picSum) = s.readU64 (p + picSum) :=
    readU64_congr (by omega) fun x h1 h2 => FT x (by omega)
  have ek : (AccountView.keyPtr a0).toNat = a0.toNat + 8 := by show (a0 + 8).toNat = _; aw
  have hldr' : SameKey s (p + picLoader) (AccountView.keyPtr a0) :=
    (sameKey_congr' (by omega) (by omega) (fun x h1 h2 => FT x (by omega))
      (fun x h1 h2 => FT x (by omega))).mp hldr
  rw [r1, r2, r49] at hbatch
  rw [r1, r2] at hloop
  -- the batch
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbatch
  obtain ⟨⟨hk1, hfirst⟩, hend⟩ := hbatch
  have hcount8 := (s.readU8 (d + offPictures)).toNat_lt
  have hf8 := (s.readU8 (ixPtr + 1)).toNat_lt
  have hk8 := (s.readU8 (ixPtr + 2)).toNat_lt
  have hk1' : 1 ≤ (s.readU8 (ixPtr + 2)).toNat := by
    have := UInt64.le_iff_toNat_le.mp hk1; rwa [UInt8.toNat_toUInt64] at this
  have hend' : (s.readU8 (ixPtr + 1)).toNat + (s.readU8 (ixPtr + 2)).toNat
      ≤ (s.readU8 (d + offPictures)).toNat := by
    have := UInt64.le_iff_toNat_le.mp hend
    rw [UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at this
    omega
  have hfirst' : (s.readU8 (ixPtr + 1)).toNat = (s.readU8 (p + picLoaded)).toNat := by
    have := congrArg UInt64.toNat hfirst
    rwa [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at this
  obtain ⟨usp, uh, ufr, uad, usum, uaft⟩ := addLoop_ok hp hixl hix hapart
    (s.readU8 (ixPtr + 2)).toNat 3 (s.readU8 (ixPtr + 1)).toUInt64 (s.readU8 (ixPtr + 2)).toUInt64
    after t u (UInt8.toNat_toUInt64 _) (by rw [UInt8.toNat_toUInt64]; omega)
    (by show 3 ≤ ixLen.toNat; exact hix3')
    (by rw [rsum]; omega) hloop
  have hfo : UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat = (s.readU8 (ixPtr + 1)).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hf8 (by decide))]
  have eE := entry_toNat p (s.readU8 (ixPtr + 1)).toNat (by omega) (Nat.le_of_lt hp)
  rw [hfo] at eE
  rw [eE] at ufr
  -- the sum and the cap, read after the batch
  have hcapu : u.readU64 (d + offCap) = s.readU64 (d + offCap) := by
    have e16 : (d + offCap).toNat = d.toNat + 16 := by show (d + 16).toNat = _; aw
    exact readU64_congr (by omega) fun x h1 h2 =>
      (ufr x (Or.inl (by omega)) (Or.inl (by omega))).trans (FT x (by omega))
  have hcardsu : u.readU8 (d + offCards) = s.readU8 (d + offCards) := by
    have e554 : (d + offCards).toNat = d.toNat + 554 := by show (d + 554).toNat = _; aw
    exact (ufr _ (Or.inl (by omega)) (Or.inl (by omega))).trans (FT _ (by omega))
  rw [hcapu, hcardsu] at hcap
  generalize (if (s.readU8 (d + offCards)).toUInt64 == 0 then s.readU64 (d + offCap)
    else s.readU64 (d + offCap) * (s.readU8 (d + offCards)).toUInt64) = total at hcap ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcap
  obtain ⟨hle, hlast⟩ := hcap
  have hs' := VerifyNames.storeU8_ok h
  rw [r1, r2] at hs'
  -- the store of the count added writes byte 49 only
  have hsumS : s'.readU64 (p + picSum) = u.readU64 (p + picSum) := by
    rw [hs']
    exact readU64_congr (by omega) fun x h1 h2 => by
      rw [VerifyNames.mem_writeU8, if_neg]; intro hx; rw [hx] at h1 h2; omega
  have hlo : (s'.readU8 (p + picLoaded)).toNat
      = (s.readU8 (ixPtr + 1)).toNat + (s.readU8 (ixPtr + 2)).toNat := by
    show (s'.mem (p + picLoaded)).toNat = _
    rw [hs', VerifyNames.mem_writeU8, if_pos rfl, UInt64.toNat_toUInt8, UInt64.toNat_add,
      UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]
    omega
  have hAdd : ∀ j, j < (s.readU8 (ixPtr + 2)).toNat →
      Added s' (p + picHeader + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat
        + picEntry * UInt64.ofNat j) := by
    intro j hj
    have hA := uad j hj
    rw [← hfo] at hA
    have hjE := entry_toNat p ((s.readU8 (ixPtr + 1)).toNat + j) (by omega) (Nat.le_of_lt hp)
    have ea : p + picHeader + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat
        + picEntry * UInt64.ofNat j
        = p + picHeader + picEntry * UInt64.ofNat ((s.readU8 (ixPtr + 1)).toNat + j) := by
      rw [UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc]
    rw [ea] at hA ⊢
    refine added_congr (by omega) (fun x h1 h2 => ?_) hA
    rw [hs', VerifyNames.mem_writeU8, if_neg]
    intro hx; rw [hx] at h1 h2; omega
  have hsu := usum
  rw [rsum, ← hfo] at hsu
  have hss : supplySum s' (p + picHeader + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat)
      (s.readU8 (ixPtr + 2)).toNat
      = supplySum u (p + picHeader + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat)
      (s.readU8 (ixPtr + 2)).toNat := by
    refine supplySum_congr _ _ fun j hj => ?_
    have ea : p + picHeader + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat
        + picEntry * UInt64.ofNat j
        = p + picHeader + picEntry * UInt64.ofNat ((s.readU8 (ixPtr + 1)).toNat + j) := by
      rw [UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc]
    have hjE := entry_toNat p ((s.readU8 (ixPtr + 1)).toNat + j) (by omega) (Nat.le_of_lt hp)
    rw [ea]
    have eS : (p + picHeader + picEntry * UInt64.ofNat ((s.readU8 (ixPtr + 1)).toNat + j)
        + entSupply).toNat = p.toNat + 64 + 48 * ((s.readU8 (ixPtr + 1)).toNat + j) := by
      rw [show (entSupply : UInt64) = 0 from rfl, UInt64.add_zero, hjE]
    exact readU32_congr (by omega) fun x h1 h2 => by
      rw [hs', VerifyNames.mem_writeU8, if_neg]
      intro hx; rw [hx] at h1 h2; omega
  have hsumN : (s'.readU64 (p + picSum)).toNat = (s.readU64 (p + picSum)).toNat
      + supplySum s' (p + picHeader + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat)
        (s.readU8 (ixPtr + 2)).toNat := by
    rw [hsumS, hsu, hss]
  refine ⟨by rw [← r0]; simpa using hpm, hldr', hk1', hfirst', hend', hAdd, hsumN, ?_, ?_, hlo, ?_, ?_⟩
  · rw [hsumS]; exact UInt64.le_iff_toNat_le.mp hle
  · intro hk
    rw [r1, r2] at hlast
    rcases hlast with hlt' | heq
    · exfalso
      have := UInt64.lt_iff_toNat_lt.mp hlt'
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64] at this
      omega
    · rw [hsumS, heq]
  · rw [hs']; exact uh.trans T.handler
  · intro x hx1 hx2 hx3 hx4
    rw [hs', VerifyNames.mem_writeU8, if_neg (fun hx => by rw [hx] at hx3; exact hx3 e49)]
    exact (ufr x hx2 (by omega)).trans (T.frame x hx1)

/-- The supplies of `a + b` pictures are those of the first `a` and of the `b` after them. -/
theorem supplySum_append (s : SvmState) : ∀ (a b : Nat) (e : Ptr),
    supplySum s e (a + b) = supplySum s e a + supplySum s (e + picEntry * UInt64.ofNat a) b := by
  intro a
  induction a with
  | zero => intro b e; rw [entry_zero]; simp [supplySum]
  | succ a ih =>
    intro b e
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (s.readU32 (e + entSupply)).toNat + supplySum s (e + picEntry) (a + b)
      = ((s.readU32 (e + entSupply)).toNat + supplySum s (e + picEntry) a) + _
    rw [ih b (e + picEntry), entry_succ]
    omega

/-- **Once every picture is in, no batch goes through.** A batch that goes through, on the machine it
runs on, began with fewer pictures added than the drop has: so after the last batch, which leaves
every picture added, no other can, and the pictures' names and supplies can change no more. -/
theorem addPictures_after_all (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : addPictures a0 progId ixPtr ixLen s = .ok () s') :
    ∃ drop pics : AccountView, Follows s a0 drop ∧ Follows s drop pics ∧
      (AddSetting s a0 drop pics ixPtr ixLen →
        (s.readU8 (AccountView.dataPtr pics + picLoaded)).toNat
          < (s.readU8 (AccountView.dataPtr drop + offPictures)).toNat) := by
  obtain ⟨drop, pics, -, hfd, -, hfp, -, -, -, -, -, -, -, -, -, -, k⟩ :=
    addPictures_ok a0 progId ixPtr ixLen s s' h
  refine ⟨drop, pics, hfd, hfp, fun S => ?_⟩
  obtain ⟨-, -, hk, hf, he, -⟩ := k S
  omega

/-- **A batch never writes the drop's account**: on the machine it runs on, the 560 bytes of the
drop's data are as they were. So a batch is no step of the drop's history
(`LeanDrop.VerifyHistory.History`): every theorem about a history holds of one with batches of
pictures among its steps, as it stands. -/
theorem addPictures_keeps_the_drop (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : addPictures a0 progId ixPtr ixLen s = .ok () s') :
    ∃ drop pics : AccountView, Follows s a0 drop ∧ Follows s drop pics ∧
      (AddSetting s a0 drop pics ixPtr ixLen →
        s'.readBytes (AccountView.dataPtr drop) 560 = s.readBytes (AccountView.dataPtr drop) 560) := by
  obtain ⟨drop, pics, -, hfd, -, hfp, -, -, -, -, -, -, -, -, -, -, k⟩ :=
    addPictures_ok a0 progId ixPtr ixLen s s' h
  refine ⟨drop, pics, hfd, hfp, fun S => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfr⟩ := k S
  have h1 := S.drop_above
  have h2 := S.drop_apart
  have h3 := S.pics_fits
  exact readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
    hfr x (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (Or.inl (by omega))

/-- **A batch keeps the sum the sum of the supplies added.** On the machine it runs on, if the sum
in the pictures account's header was what the pictures added so far have between them, it is after
the batch too, of the pictures added then; and if the batch was the last, that is the drop's cap.
The opening leaves the sum 0 and none added (`LeanDrop.VerifyWrites.openDrop_records_pictures`), so
along any sequence of batches the sum is the supplies of the pictures added, and once all are in,
their supplies add up to the cap. -/
theorem addPictures_keeps_the_sum (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : addPictures a0 progId ixPtr ixLen s = .ok () s') :
    ∃ drop pics : AccountView, Follows s a0 drop ∧ Follows s drop pics ∧
      (AddSetting s a0 drop pics ixPtr ixLen →
        (s.readU64 (AccountView.dataPtr pics + picSum)).toNat
          = supplySum s (AccountView.dataPtr pics + picHeader)
              (s.readU8 (AccountView.dataPtr pics + picLoaded)).toNat →
        (s'.readU64 (AccountView.dataPtr pics + picSum)).toNat
          = supplySum s' (AccountView.dataPtr pics + picHeader)
              (s'.readU8 (AccountView.dataPtr pics + picLoaded)).toNat ∧
        ((s'.readU8 (AccountView.dataPtr pics + picLoaded)).toNat
            = (s.readU8 (AccountView.dataPtr drop + offPictures)).toNat →
          supplySum s' (AccountView.dataPtr pics + picHeader)
              (s'.readU8 (AccountView.dataPtr pics + picLoaded)).toNat
            = (if (s.readU8 (AccountView.dataPtr drop + offCards)).toUInt64 == 0 then s.readU64 (AccountView.dataPtr drop + offCap)
              else s.readU64 (AccountView.dataPtr drop + offCap) * (s.readU8 (AccountView.dataPtr drop + offCards)).toUInt64).toNat)) := by
  obtain ⟨drop, pics, -, hfd, -, hfp, -, -, -, -, -, -, -, -, -, -, k⟩ :=
    addPictures_ok a0 progId ixPtr ixLen s s' h
  refine ⟨drop, pics, hfd, hfp, fun S hsum => ?_⟩
  obtain ⟨-, -, hk, hf, he, -, hsum', -, hcap, hlo, -, hfr⟩ := k S
  have h1 := S.drop_above
  have h2 := S.drop_apart
  have h3 := S.pics_fits
  have hc8 := (s.readU8 (AccountView.dataPtr drop + offPictures)).toNat_lt
  generalize AccountView.dataPtr pics = p at *
  generalize hF : (s.readU8 (ixPtr + 1)).toNat = first at *
  generalize hK : (s.readU8 (ixPtr + 2)).toNat = kk at *
  -- the pictures before the batch are as they were
  have hpre : supplySum s' (p + picHeader) first = supplySum s (p + picHeader) first := by
    refine supplySum_congr _ _ fun j hj => ?_
    have ej := entry_toNat p j (by omega) (Nat.le_of_lt h3)
    have eS : (p + picHeader + picEntry * UInt64.ofNat j + entSupply).toNat
        = p.toNat + 64 + 48 * j := by
      rw [show (entSupply : UInt64) = 0 from rfl, UInt64.add_zero, ej]
    exact readU32_congr (by omega) fun x x1 x2 =>
      hfr x (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (Or.inl (by omega))
  have hsplit := supplySum_append s' first kk (p + picHeader)
  have hall : (s'.readU64 (p + picSum)).toNat = supplySum s' (p + picHeader) (first + kk) := by
    rw [hsplit, hsum', hpre, hsum, ← hf]
  refine ⟨by rw [hlo]; exact hall, fun hl => ?_⟩
  rw [hlo] at hl ⊢
  rw [← hall]
  exact hcap hl

/-- Of pictures none of which has been minted, what they have left between them is their supplies. -/
theorem leftSum_of_added {s : SvmState} : ∀ (N : Nat) (e : Ptr),
    (∀ j, j < N → Added s (e + picEntry * UInt64.ofNat j)) → leftSum s e N = supplySum s e N := by
  intro N
  induction N with
  | zero => intro _ _; rfl
  | succ N ih =>
    intro e h
    show leftOf s e + leftSum s (e + picEntry) N
      = (s.readU32 (e + entSupply)).toNat + supplySum s (e + picEntry) N
    have h0 := h 0 (by omega)
    rw [entry_zero] at h0
    have h1 := ih (e + picEntry) fun j hj => by
      have := h (j + 1) (by omega)
      rwa [← entry_succ] at this
    unfold leftOf
    rw [h0.minted, h1]
    show (s.readU32 (e + entSupply)).toNat - 0 + _ = _
    omega

/-- **The last batch sets what the pictures have left to the cap.** On the machine a batch runs on, of
a pictures account whose sum is the supplies of the pictures added so far and each of whose added
pictures is an added picture (`Added`: none minted, as the opening and every batch leave them): after
the batch the same holds of the pictures added then; and if the batch was the last, what the drop's
pictures have left between them (`LeanDrop.VerifyDraw.leftSum`) is its cap. Before the last batch no
claim goes through (`LeanDrop.VerifyRandom.claim_waits_for_every_picture`), so the drop has minted
none, and what its pictures have left is what it has left: the cap less what it has minted. Each NFT
after that is one draw, which leaves the pictures one fewer between them
(`LeanDrop.VerifyDraw.drawPicture_one_fewer`). -/
theorem addPictures_sets_what_is_left (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : addPictures a0 progId ixPtr ixLen s = .ok () s') :
    ∃ drop pics : AccountView, Follows s a0 drop ∧ Follows s drop pics ∧
      (AddSetting s a0 drop pics ixPtr ixLen →
        (s.readU64 (AccountView.dataPtr pics + picSum)).toNat
          = supplySum s (AccountView.dataPtr pics + picHeader)
              (s.readU8 (AccountView.dataPtr pics + picLoaded)).toNat →
        (∀ j, j < (s.readU8 (AccountView.dataPtr pics + picLoaded)).toNat →
          Added s (AccountView.dataPtr pics + picHeader + picEntry * UInt64.ofNat j)) →
        (∀ j, j < (s'.readU8 (AccountView.dataPtr pics + picLoaded)).toNat →
          Added s' (AccountView.dataPtr pics + picHeader + picEntry * UInt64.ofNat j)) ∧
        ((s'.readU8 (AccountView.dataPtr pics + picLoaded)).toNat
            = (s.readU8 (AccountView.dataPtr drop + offPictures)).toNat →
          leftSum s' (AccountView.dataPtr pics + picHeader)
              (s.readU8 (AccountView.dataPtr drop + offPictures)).toNat
            = (if (s.readU8 (AccountView.dataPtr drop + offCards)).toUInt64 == 0 then s.readU64 (AccountView.dataPtr drop + offCap)
              else s.readU64 (AccountView.dataPtr drop + offCap) * (s.readU8 (AccountView.dataPtr drop + offCards)).toUInt64).toNat)) := by
  obtain ⟨drop, pics, -, hfd, -, hfp, -, -, -, -, -, -, -, -, -, -, k⟩ :=
    addPictures_ok a0 progId ixPtr ixLen s s' h
  obtain ⟨drop', pics', hfd', hfp', ksum⟩ := addPictures_keeps_the_sum a0 progId ixPtr ixLen s s' h
  obtain rfl : drop' = drop := hfd'.unique hfd
  obtain rfl : pics' = pics := hfp'.unique hfp
  refine ⟨drop', pics', hfd', hfp', fun S hsum hadd => ?_⟩
  obtain ⟨-, -, hk, hf, he, hnew, -, -, -, hlo, -, hfr⟩ := k S
  obtain ⟨-, hlast⟩ := ksum S hsum
  have h1 := S.drop_above
  have h2 := S.drop_apart
  have h3 := S.pics_fits
  have hc8 := (s.readU8 (AccountView.dataPtr drop' + offPictures)).toNat_lt
  have hall : ∀ j, j < (s'.readU8 (AccountView.dataPtr pics' + picLoaded)).toNat →
      Added s' (AccountView.dataPtr pics' + picHeader + picEntry * UInt64.ofNat j) := by
    intro j hj
    rw [hlo] at hj
    by_cases hb : j < (s.readU8 (ixPtr + 1)).toNat
    · have ej := entry_toNat (AccountView.dataPtr pics') j (by omega) (Nat.le_of_lt h3)
      refine added_congr (by omega) (fun x x1 x2 => ?_) (hadd j (by omega))
      exact hfr x (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (Or.inl (by omega))
    · have := hnew (j - (s.readU8 (ixPtr + 1)).toNat) (by omega)
      have ea : AccountView.dataPtr pics' + picHeader
          + picEntry * UInt64.ofNat (s.readU8 (ixPtr + 1)).toNat
          + picEntry * UInt64.ofNat (j - (s.readU8 (ixPtr + 1)).toNat)
          = AccountView.dataPtr pics' + picHeader + picEntry * UInt64.ofNat j := by
        rw [UInt64.add_assoc, ← UInt64.mul_add, ← UInt64.ofNat_add,
          show (s.readU8 (ixPtr + 1)).toNat + (j - (s.readU8 (ixPtr + 1)).toNat) = j by omega]
      rwa [ea] at this
  refine ⟨hall, fun hl => ?_⟩
  rw [← hlast hl, ← hl]
  exact leftSum_of_added _ _ hall

end LeanDrop.VerifyAddPictures
