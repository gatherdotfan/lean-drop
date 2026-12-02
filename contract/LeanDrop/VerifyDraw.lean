import LeanDrop.VerifyPictures

/-!
# A drop of pictures: the draw, verified

What a claim on a drop of pictures does to pick the picture of each NFT (`LeanDrop.Program`):

* `pickLoop_ok`: the walk over the pictures, from the one at `e`, finds the picture `m` places on
  such that what the pictures before it have left between them is at most `r`, and with that one's
  left, more than `r`. So the picture found is among the `fuel` walked, and has some left. It reads
  only.
* `drawPicture_ok`: the draw of the next NFT's picture, on a drop that has minted `minted`: it goes
  through only with `minted` below the cap; the picture it returns is one of the drop's, and had some
  left; and the only bytes it writes, beside 88 bytes of stack, are the 4 of that picture's minted
  count, which goes up by one.

What is not proven is anything about the randomness of the draw.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyDraw

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyPictures

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## How many a picture has left -/

/-- How many the picture whose entry is at `e` has left: its supply less how many of it were minted
(none, if as many or more were). -/
def leftOf (s : SvmState) (e : Ptr) : Nat :=
  (s.readU32 (e + entSupply)).toNat - (s.readU32 (e + entMinted)).toNat

/-- How many the `m` pictures whose entries are one after another from `e` have left between them. -/
def leftSum (s : SvmState) (e : Ptr) : Nat → Nat
  | 0 => 0
  | m + 1 => leftOf s e + leftSum s (e + picEntry) m

theorem pickLoop_zero {e : Ptr} {r i : UInt64} :
    pickLoop e r i 0 = SolanaM.fail Err.invalidAccountData := by
  rw [pickLoop]; rfl

theorem pickLoop_step {e : Ptr} {r i fuel : UInt64} (hn : fuel ≠ 0) :
    pickLoop e r i fuel = (do
      let supply := (← loadU32 e entSupply).toUInt64
      let made := (← loadU32 e entMinted).toUInt64
      let left := if made < supply then supply - made else 0
      if r < left then
        return i
      else
        pickLoop (e + picEntry) (r - left) (i + 1) (fuel - 1)) := by
  rw [pickLoop]; simp only [hn, ↓reduceDIte]

/-- The count a picture has left, as the walk computes it, is `leftOf`. -/
theorem left_toNat (s : SvmState) (e : Ptr) :
    (if (s.readU32 (e + entMinted)).toUInt64 < (s.readU32 (e + entSupply)).toUInt64 then
        (s.readU32 (e + entSupply)).toUInt64 - (s.readU32 (e + entMinted)).toUInt64 else 0).toNat
      = leftOf s e := by
  unfold leftOf
  split
  · rename_i h
    have h' := UInt64.lt_iff_toNat_lt.mp h
    simp only [UInt32.toNat_toUInt64] at h'
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt32.toNat_toUInt64]; omega))]
    simp only [UInt32.toNat_toUInt64]
  · rename_i h
    have h' : ¬ (s.readU32 (e + entMinted)).toNat < (s.readU32 (e + entSupply)).toNat := by
      intro hc; apply h; exact UInt64.lt_iff_toNat_lt.mpr (by simpa only [UInt32.toNat_toUInt64] using hc)
    show 0 = _
    omega

/-- **The walk over the pictures.** A run of `pickLoop` from the entry at `e`, with `fuel` pictures
to walk and `r` to place, that goes through changed nothing, and returned `i + m` for some `m` below
`fuel`, the picture at `e + 48 m` having some left, and `r` at least what the `m` before it have left
between them and less than that and its own left. -/
theorem pickLoop_ok : ∀ (k : Nat) (e : Ptr) (r i fuel j : UInt64) (s s' : SvmState),
    fuel.toNat = k → pickLoop e r i fuel s = .ok j s' →
    s' = s ∧ ∃ m : Nat, m < k ∧ j = i + UInt64.ofNat m ∧
      0 < leftOf s (e + picEntry * UInt64.ofNat m) ∧
      leftSum s e m ≤ r.toNat ∧ r.toNat < leftSum s e m + leftOf s (e + picEntry * UInt64.ofNat m) := by
  intro k
  induction k with
  | zero =>
    intro e r i fuel j s s' hk h
    have hn : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [hn, pickLoop_zero] at h
    cases h
  | succ k ih =>
    intro e r i fuel j s s' hk h
    have hn : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hn1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [pickLoop_step hn] at h
    obtain ⟨sup, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU32_ok h1
    obtain ⟨made, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU32_ok h1
    dsimp only at h
    generalize hL : (if (s.readU32 (e + entMinted)).toUInt64 < (s.readU32 (e + entSupply)).toUInt64
      then (s.readU32 (e + entSupply)).toUInt64 - (s.readU32 (e + entMinted)).toUInt64
      else 0) = left at h
    have hl : left.toNat = leftOf s e := by rw [← hL]; exact left_toNat s e
    have e0 : e + picEntry * UInt64.ofNat 0 = e := by
      show e + 48 * 0 = e; rw [UInt64.mul_zero, UInt64.add_zero]
    by_cases hr : r < left
    · rw [if_pos hr] at h
      obtain ⟨rfl, rfl⟩ := pure_ok' h
      have hr' := UInt64.lt_iff_toNat_lt.mp hr
      rw [hl] at hr'
      refine ⟨rfl, 0, by omega, (UInt64.add_zero i).symm, ?_, ?_, ?_⟩
      · rw [e0]; omega
      · show 0 ≤ _; omega
      · rw [e0]; show r.toNat < 0 + _; omega
    · rw [if_neg hr] at h
      have hr' : ¬ r.toNat < leftOf s e := by
        rw [← hl]; intro hc; exact hr (UInt64.lt_iff_toNat_lt.mpr hc)
      obtain ⟨hs, m, hm, hj, hpos, hlo, hhi⟩ := ih _ _ _ _ _ _ _ hn1 h
      have hsub : (r - left).toNat = r.toNat - leftOf s e := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hl]; omega)), hl]
      rw [hsub] at hlo hhi
      have ee : e + picEntry + picEntry * UInt64.ofNat m = e + picEntry * UInt64.ofNat (m + 1) := by
        rw [UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm picEntry]; rfl
      rw [ee] at hpos hhi
      refine ⟨hs, m + 1, by omega, ?_, hpos, ?_, ?_⟩
      · rw [hj, UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl
      · show leftOf s e + leftSum s (e + picEntry) m ≤ _; omega
      · show r.toNat < leftOf s e + leftSum s (e + picEntry) m + _; omega

/-! ## The draw -/

/-- Where picture `m` of a pictures account whose data is at `p` is: 64 bytes of header, then 48 a
picture. -/
theorem entry_toNat (p : Ptr) (m : Nat) (hm : m < 256) (hp : p.toNat + 64 + 48 * 256 ≤ 2 ^ 64) :
    (p + picHeader + picEntry * UInt64.ofNat m).toNat = p.toNat + 64 + 48 * m := by
  have h1 : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hm (by decide))
  have h2 : (picEntry * UInt64.ofNat m).toNat = 48 * m := by
    rw [UInt64.toNat_mul, h1]; show 48 * m % 2 ^ 64 = _; omega
  have h3 : (p + picHeader).toNat = p.toNat + 64 := by
    rw [UInt64.toNat_add]; show (p.toNat + 64) % 2 ^ 64 = _; omega
  rw [UInt64.toNat_add, h3, h2]; omega

/-- **The draw of an NFT's picture.** A run of `drawPicture` that goes through, for a drop whose data
is at `d` that has minted `minted`, on a pictures account whose data is at `p`, both above the stack
pointer, with the 88 bytes of stack it takes there: `minted` is below the drop's cap; it returned a
picture `i` of the drop's, below its count of pictures; that picture had some left; and it counted
it: its minted count went up by one. Beside those 4 bytes it wrote only the 88 bytes of stack it took.
-/
theorem drawPicture_ok {p d dropKey hash : Ptr} {minted i : UInt64} {s s' : SvmState}
    (h : drawPicture p d dropKey hash minted s = .ok i s')
    (hsp : 88 ≤ s.stackSp.toNat) (hp : s.stackSp.toNat ≤ p.toNat)
    (hpe : p.toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ d.toNat) (hde : d.toNat + 560 ≤ 2 ^ 64) :
    minted < s.readU64 (d + offCap) ∧
    i.toNat < (s.readU8 (d + offPictures)).toNat ∧
    0 < leftOf s (p + picHeader + picEntry * i) ∧
    s'.readU32 (p + picHeader + picEntry * i + entMinted)
      = s.readU32 (p + picHeader + picEntry * i + entMinted) + 1 ∧
    s'.stackSp.toNat + 88 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 88 ∨ s.stackSp.toNat ≤ x.toNat) →
      (x.toNat < (p + picHeader + picEntry * i).toNat + 4 ∨
        (p + picHeader + picEntry * i).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x := by
  unfold drawPicture at h
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlt, rfl⟩ := require_ok' h1
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 88) ha (by decide) rfl hsp
  have hB : buf.toNat + 88 ≤ 2 ^ 64 := by have := s.stackSp.toNat_lt; omega
  obtain ⟨_, u0, w0, h⟩ := bind_ok h
  obtain ⟨_, u1, w1, h⟩ := bind_ok h
  obtain ⟨_, u2, w2, h⟩ := bind_ok h
  obtain ⟨_, u3, w3, h⟩ := bind_ok h
  obtain ⟨_, u4, w4, h⟩ := bind_ok h
  obtain ⟨_, u5, w5, h⟩ := bind_ok h
  obtain ⟨_, u6, w6, h⟩ := bind_ok h
  obtain ⟨rc, u7, hsh, h⟩ := bind_ok h
  obtain ⟨_, u8, h8, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h8
  have hrc0 : rc = 0 := by simpa using hrc
  have T0 : Touch s1 u0 buf.toNat (buf.toNat + 88) := storeU64_touch w0 (by aw) (by aw) hB
  have T1 : Touch u0 u1 buf.toNat (buf.toNat + 88) := storeU64_touch w1 (by aw) (by aw) hB
  have T2 : Touch u1 u2 buf.toNat (buf.toNat + 88) := storeU64_touch w2 (by aw) (by aw) hB
  have T3 : Touch u2 u3 buf.toNat (buf.toNat + 88) := storeU64_touch w3 (by aw) (by aw) hB
  have T4 : Touch u3 u4 buf.toNat (buf.toNat + 88) := storeU64_touch w4 (by aw) (by aw) hB
  have T5 : Touch u4 u5 buf.toNat (buf.toNat + 88) := storeU64_touch w5 (by aw) (by aw) hB
  have T6 : Touch u5 u6 buf.toNat (buf.toNat + 88) := storeU64_touch w6 (by aw) (by aw) hB
  have T7 : Touch u6 u7 buf.toNat (buf.toNat + 88) :=
    ((sha256_ok hsh hrc0 (by aw)).1).mono (by aw) (by aw)
  have T : Touch s1 u7 buf.toNat (buf.toNat + 88) :=
    T0.trans (T1.trans (T2.trans (T3.trans (T4.trans (T5.trans (T6.trans T7))))))
  -- from `s` to `u7`, only the 88 bytes of stack changed
  have F : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 88 ≤ x.toNat) → u7.mem x = s.mem x :=
    fun x hx => by rw [T.frame x hx, hmem1]
  obtain ⟨w, u9, hw, h⟩ := bind_ok h
  obtain ⟨rfl, hu⟩ := loadU64_ok hw
  subst u9
  obtain ⟨cnt, u9, hc, h⟩ := bind_ok h
  obtain ⟨rfl, hu⟩ := loadU8_ok hc
  subst u9
  obtain ⟨j, u9, hpick, h⟩ := bind_ok h
  have e553 : (d + offPictures).toNat = d.toNat + 553 := by show (d + 553).toNat = _; aw
  have ecnt : u7.readU8 (d + offPictures) = s.readU8 (d + offPictures) :=
    F _ (Or.inr (by rw [e553]; omega))
  rw [ecnt] at hpick
  obtain ⟨hu, m, hm, hj, hpos, -, -⟩ := pickLoop_ok _ _ _ _ _ _ _ _ rfl hpick
  subst u9
  have hm' : m < 256 := by
    have := (s.readU8 (d + offPictures)).toNat_lt
    rw [UInt8.toNat_toUInt64] at hm; omega
  rw [UInt64.zero_add] at hj
  subst hj
  have ee := entry_toNat p m hm' hpe
  generalize he : p + picHeader + picEntry * UInt64.ofNat m = e at *
  have ee' : p + picHeader + picEntry * UInt64.ofNat m = e := he
  have e4 : (e + entMinted).toNat = e.toNat + 4 := by
    show (e + 4).toNat = _; rw [UInt64.toNat_add]; show (e.toNat + 4) % 2 ^ 64 = _; omega
  have e0 : (e + entSupply).toNat = e.toNat := by
    show (e + 0).toNat = _; rw [UInt64.add_zero]
  -- what the walk saw of the picture is what `s` holds
  have hleft : leftOf u7 e = leftOf s e := by
    unfold leftOf
    rw [readU32_congr (s := u7) (t := s) (a := e + entSupply) (by rw [e0]; omega)
        fun x h1 h2 => F x (Or.inr (by rw [e0] at h1; omega)),
      readU32_congr (s := u7) (t := s) (a := e + entMinted) (by rw [e4]; omega)
        fun x h1 h2 => F x (Or.inr (by rw [e4] at h1; omega))]
  rw [hleft] at hpos
  obtain ⟨made, u10, hmade, h⟩ := bind_ok h
  obtain ⟨rfl, hu⟩ := loadU32_ok hmade
  subst u10
  obtain ⟨_, u11, hst, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  rw [ee']
  have em : u7.readU32 (e + entMinted) = s.readU32 (e + entMinted) :=
    readU32_congr (by rw [e4]; omega) fun x h1 h2 => F x (Or.inr (by rw [e4] at h1; omega))
  have hmi : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hm' (by decide))
  refine ⟨by simpa using hlt, by rw [hmi]; rw [UInt8.toNat_toUInt64] at hm; omega,
    hpos, ?_, ?_, ?_, ?_⟩
  · rw [storeU32_read hst (by rw [e4]; omega), em]
  · rw [(storeU32_touch hst (lo := e.toNat + 4) (hi := e.toNat + 8) (by omega) (by omega)
      (by omega)).sp, T.sp, hsp1]; omega
  · rw [(storeU32_touch hst (lo := e.toNat + 4) (hi := e.toNat + 8) (by omega) (by omega)
      (by omega)).handler, T.handler, hh1]
  · intro x hx1 hx2
    rw [(storeU32_touch hst (lo := e.toNat + 4) (hi := e.toNat + 8) (by omega) (by omega)
      (by omega)).frame x hx2]
    exact F x (by omega)

/-! ## What the pictures have left, after a draw -/

theorem entry_succ (e : Ptr) (j : Nat) :
    e + picEntry + picEntry * UInt64.ofNat j = e + picEntry * UInt64.ofNat (j + 1) := by
  rw [UInt64.ofNat_add, UInt64.mul_add, UInt64.add_assoc, UInt64.add_comm picEntry]; rfl

theorem entry_zero (e : Ptr) : e + picEntry * UInt64.ofNat 0 = e := by
  show e + 48 * 0 = e; rw [UInt64.mul_zero, UInt64.add_zero]

/-- What `N` pictures have left between them is the same in two states where each has as many left. -/
theorem leftSum_congr {s s' : SvmState} : ∀ (N : Nat) (e : Ptr),
    (∀ j, j < N → leftOf s' (e + picEntry * UInt64.ofNat j) = leftOf s (e + picEntry * UInt64.ofNat j)) →
    leftSum s' e N = leftSum s e N := by
  intro N
  induction N with
  | zero => intro _ _; rfl
  | succ N ih =>
    intro e h
    show leftOf s' e + leftSum s' (e + picEntry) N = leftOf s e + leftSum s (e + picEntry) N
    have h0 := h 0 (by omega)
    rw [entry_zero] at h0
    rw [h0, ih (e + picEntry) fun j hj => by rw [entry_succ]; exact h (j + 1) (by omega)]

/-- And when one of them, the `m`th, has one fewer left, and every other as many, they have one fewer
left between them. -/
theorem leftSum_one_fewer {s s' : SvmState} : ∀ (N : Nat) (e : Ptr) (m : Nat), m < N →
    (∀ j, j < N → j ≠ m →
      leftOf s' (e + picEntry * UInt64.ofNat j) = leftOf s (e + picEntry * UInt64.ofNat j)) →
    leftOf s' (e + picEntry * UInt64.ofNat m) + 1 = leftOf s (e + picEntry * UInt64.ofNat m) →
    leftSum s' e N + 1 = leftSum s e N := by
  intro N
  induction N with
  | zero => intro _ _ hm; omega
  | succ N ih =>
    intro e m hm hj hmm
    show leftOf s' e + leftSum s' (e + picEntry) N + 1 = leftOf s e + leftSum s (e + picEntry) N
    cases m with
    | zero =>
      rw [entry_zero] at hmm
      have hc : leftSum s' (e + picEntry) N = leftSum s (e + picEntry) N :=
        leftSum_congr N (e + picEntry) fun j hj' => by
          have := hj (j + 1) (by omega) (by omega)
          rwa [← entry_succ] at this
      omega
    | succ m =>
      have h0 := hj 0 (by omega) (by omega)
      rw [entry_zero] at h0
      have := ih (e + picEntry) m (by omega)
        (fun j hj' hne => by
          have := hj (j + 1) (by omega) (by omega)
          rwa [← entry_succ] at this)
        (by rw [entry_succ]; exact hmm)
      omega

/-- **A draw leaves the pictures with one fewer left between them**, and the picture drawn with no
more minted than its supply. On a drop of `N` pictures (`N` its count), as `drawPicture_ok` assumes:
what its pictures have left between them after the draw is one less than before; the picture drawn
has minted no more than its supply; and every other picture has as many left as before. -/
theorem drawPicture_one_fewer {p d dropKey hash : Ptr} {minted i : UInt64} {s s' : SvmState}
    (h : drawPicture p d dropKey hash minted s = .ok i s')
    (hsp : 88 ≤ s.stackSp.toNat) (hp : s.stackSp.toNat ≤ p.toNat)
    (hpe : p.toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ d.toNat) (hde : d.toNat + 560 ≤ 2 ^ 64) :
    i.toNat < (s.readU8 (d + offPictures)).toNat ∧
    leftSum s' (p + picHeader) (s.readU8 (d + offPictures)).toNat + 1
      = leftSum s (p + picHeader) (s.readU8 (d + offPictures)).toNat ∧
    (s'.readU32 (p + picHeader + picEntry * i + entMinted)).toNat
      ≤ (s'.readU32 (p + picHeader + picEntry * i + entSupply)).toNat ∧
    (∀ j : Nat, j < (s.readU8 (d + offPictures)).toNat → j ≠ i.toNat →
      s'.readU32 (p + picHeader + picEntry * UInt64.ofNat j + entMinted)
        = s.readU32 (p + picHeader + picEntry * UInt64.ofNat j + entMinted) ∧
      s'.readU32 (p + picHeader + picEntry * UInt64.ofNat j + entSupply)
        = s.readU32 (p + picHeader + picEntry * UInt64.ofNat j + entSupply)) := by
  obtain ⟨-, hi, hpos, hup, hsp', -, hfr⟩ := drawPicture_ok h hsp hp hpe hd hde
  have hN := (s.readU8 (d + offPictures)).toNat_lt
  have hi256 : i.toNat < 256 := by omega
  have hiof : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have ei := entry_toNat p i.toNat hi256 hpe
  rw [hiof] at ei
  -- every byte of a picture's entry but the drawn one's minted count is as it was
  have keep : ∀ (j : Nat), j < 256 → ∀ (o : UInt64), o.toNat + 4 ≤ 48 →
      (j ≠ i.toNat ∨ (j = i.toNat ∧ o.toNat + 4 ≤ 4)) →
      s'.readU32 (p + picHeader + picEntry * UInt64.ofNat j + o)
        = s.readU32 (p + picHeader + picEntry * UInt64.ofNat j + o) := by
    intro j hj o ho hne
    have ej := entry_toNat p j hj hpe
    have ea : (p + picHeader + picEntry * UInt64.ofNat j + o).toNat
        = p.toNat + 64 + 48 * j + o.toNat := by
      rw [UInt64.toNat_add, ej]; omega
    refine readU32_congr (by omega) fun x h1 h2 => hfr x (Or.inr (by omega)) ?_
    rw [ea] at h1 h2
    rcases hne with hne | hne
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left; omega
      · right; omega
    · obtain ⟨rfl, hne⟩ := hne
      left; omega
  have e0 : (entSupply : UInt64).toNat = 0 := rfl
  have e4 : (entMinted : UInt64).toNat = 4 := rfl
  have hleft : ∀ j, j < (s.readU8 (d + offPictures)).toNat → j ≠ i.toNat →
      leftOf s' (p + picHeader + picEntry * UInt64.ofNat j)
        = leftOf s (p + picHeader + picEntry * UInt64.ofNat j) := by
    intro j hj hne
    unfold leftOf
    rw [keep j (by omega) entSupply (by rw [e0]; omega) (Or.inl hne),
      keep j (by omega) entMinted (by rw [e4]; omega) (Or.inl hne)]
  have hsup : s'.readU32 (p + picHeader + picEntry * i + entSupply)
      = s.readU32 (p + picHeader + picEntry * i + entSupply) := by
    have := keep i.toNat hi256 entSupply (by rw [e0]; omega) (Or.inr ⟨rfl, by rw [e0]; omega⟩)
    rwa [hiof] at this
  -- the drawn one's count: one more, and no wrap, as it had some left
  have hmade : (s'.readU32 (p + picHeader + picEntry * i + entMinted)).toNat
      = (s.readU32 (p + picHeader + picEntry * i + entMinted)).toNat + 1 := by
    rw [hup]
    unfold leftOf at hpos
    have hs32 := (s.readU32 (p + picHeader + picEntry * i + entSupply)).toNat_lt
    rw [UInt32.toNat_add]
    show (_ + 1) % 2 ^ 32 = _
    omega
  have hdrawn : leftOf s' (p + picHeader + picEntry * i) + 1
      = leftOf s (p + picHeader + picEntry * i) := by
    unfold leftOf at hpos ⊢
    rw [hsup, hmade]
    omega
  refine ⟨hi, leftSum_one_fewer _ _ i.toNat hi hleft (by rw [hiof]; exact hdrawn), ?_,
    fun j hj hne => ⟨keep j (by omega) entMinted (by rw [e4]; omega) (Or.inl hne),
      keep j (by omega) entSupply (by rw [e0]; omega) (Or.inl hne)⟩⟩
  rw [hsup, hmade]
  unfold leftOf at hpos
  omega

end LeanDrop.VerifyDraw
