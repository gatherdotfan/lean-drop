import LeanDrop.VerifyDraw
import LeanDrop.VerifyText

/-!
# A drop of packs, verified

A drop of packs sells packs, each of which its holder opens (`LeanDrop.openPack`, instruction 4) for
`k` cards, `k` the drop's cards per pack (byte 554 of its data), each card drawn from the drop's
designs as a claim on a drop of pictures draws its picture.

* `drawCard_ok`: the draw of a card's design, on a drop that has minted `count` cards of `total`: it
  goes through only with `count` below `total`; the design it returns is one of the drop's, and had
  some left; and the only bytes it writes, beside 88 bytes of stack, are the 4 of that design's minted
  count, which goes up by one (`LeanDrop.VerifyDraw.drawPicture_ok` for a picture).
* `drawCard_one_fewer`: so the designs have one fewer left between them, the one drawn no more minted
  than its supply, and every other as many left as before.
* `packAccounts_ok`, `findCards_ok`, `checkPack_ok`, `openPack_run`: an opening of a pack step by
  step: its accounts (`PackFound`), its cards, the pack (`HoldsPack`), the count of packs opened, the
  burn, the cards, and the count written back.
* `openPack_was_given`: so what an opening that goes through was given: the holder, who signed; a drop
  of packs of this program's; every design added and the opening alone in its transaction; one new
  card that signed for each card of a pack; and a pack that is a Core asset of the drop's collection,
  with the drop's pack URI, owned by the holder.
* `openPack_checks_keep`, `openPack_counts_one_more`: up to Core's burn an opening writes only its
  stack; and it counts one more pack opened, from fewer than were minted, so never more.
* `openCard_draws`, `cardLoop_cards`, `drawCard_lt`: each card is drawn, on the count of cards before
  it, which is below the designs' supplies added up: a card is only ever drawn while there are cards
  left.
* `openDrop_records_a_pack`: an opening records the cards per pack it is given, at most 5, and on a
  drop of packs designs and no creator; `handBack_needs_the_creator`: so a handing back of a drop of
  packs would need the signature of the System program's address.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyPacks

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyPictures LeanDrop.VerifyDraw
  LeanDrop.VerifyWrites
open LeanDrop.VerifyFrame (follows_of_frame dataPtr_toNat follows_bounds)
open LeanDrop.VerifyPayment (OpenSetting)
open LeanDrop.VerifyCore (OpenCallSetting)
open LeanDrop.VerifyText (openDrop_keeps_its_data openDrop_records_treasuries openEnd openEnd_facts
  openEnd_apart openEnd_apart_ix)
open LeanDrop.VerifyMinted (stackAlloc8_ok)
open LeanDrop.Bytes (memcmpLoop_zero readU32_writeU32_same)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## The draw of a card -/

/-- **The draw of a card.** A run of `drawCard` that goes through, on a drop whose account data is at
`d` that has minted `count` of its `total` cards, on a pictures account whose data is at `p`, both
above the stack pointer, with the 88 bytes of stack it takes there: `count` is below `total`; it
returned a design `i` of the drop's, below its count of designs; that design had some left; and it
counted it: its minted count went up by one. Beside those 4 bytes it wrote only the 88 bytes of stack
it took. -/
theorem drawCard_ok {p d dropKey hash : Ptr} {count total i : UInt64} {s s' : SvmState}
    (h : drawCard p d dropKey hash count total s = .ok i s')
    (hsp : 88 ≤ s.stackSp.toNat) (hp : s.stackSp.toNat ≤ p.toNat)
    (hpe : p.toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ d.toNat) (hde : d.toNat + 560 ≤ 2 ^ 64) :
    count < total ∧
    i.toNat < (s.readU8 (d + offPictures)).toNat ∧
    0 < leftOf s (p + picHeader + picEntry * i) ∧
    s'.readU32 (p + picHeader + picEntry * i + entMinted)
      = s.readU32 (p + picHeader + picEntry * i + entMinted) + 1 ∧
    s'.stackSp.toNat + 88 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 88 ∨ s.stackSp.toNat ≤ x.toNat) →
      (x.toNat < (p + picHeader + picEntry * i).toNat + 4 ∨
        (p + picHeader + picEntry * i).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x := by
  unfold drawCard at h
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

/-- **A card's draw leaves the designs with one fewer left between them**, and the design drawn with
no more minted than its supply. On a drop of `N` designs, as `drawCard_ok` assumes: what its designs
have left between them after the draw is one less than before; the design drawn has minted no more
than its supply; and every other design has as many left as before. -/
theorem drawCard_one_fewer {p d dropKey hash : Ptr} {count total i : UInt64} {s s' : SvmState}
    (h : drawCard p d dropKey hash count total s = .ok i s')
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
  obtain ⟨-, hi, hpos, hup, hsp', -, hfr⟩ := drawCard_ok h hsp hp hpe hd hde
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


/-! ## The accounts of an opening of a pack -/

/-- The new assets `xs`, in order, are listed at `out`, 8 bytes each. -/
def ListedAt (s : SvmState) : Ptr → List AccountView → Prop
  | _, [] => True
  | out, a :: rest => s.readU64 out = a ∧ ListedAt s (out + 8) rest

/-- New assets found in one state are found in another that has the same bytes from `lo` on, when
each of them, and the entry they follow, begins at `lo` or after. -/
theorem AssetsFrom.of_frame {s t : SvmState} {lo : Nat}
    (hfr : ∀ y : UInt64, lo ≤ y.toNat → t.mem y = s.mem y) :
    ∀ (xs : List AccountView) (prev : AccountView),
      (∀ A ∈ prev :: xs, lo ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64) →
      AssetsFrom t prev xs → AssetsFrom s prev xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _; trivial
  | cons a rest ih =>
    intro prev hb h
    obtain ⟨hf, hfull, hsg, hrest⟩ := h
    have hp := hb prev (by simp)
    have ha := hb a (by simp)
    refine ⟨(follows_of_frame hfr hp.1 hp.2).mp hf, ?_, ?_, ih a (fun A hA => hb A
      (List.mem_cons_of_mem _ hA)) hrest⟩
    · show s.mem a = _
      rw [← hfr a ha.1]; exact hfull
    · unfold Signed at hsg ⊢
      have e : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := by
        show (a + 1).toNat = _; aw
      show s.mem _ ≠ 0
      rw [← hfr _ (by omega)]; exact hsg

theorem findCards_zero {out : Ptr} {prev : AccountView} : findCards out prev 0 = pure () := by
  rw [findCards]; rfl

theorem findCards_step {out : Ptr} {prev : AccountView} {fuel : UInt64} (hn : fuel ≠ 0) :
    findCards out prev fuel = (do
      let card ← nextAsset prev
      storeU64 out 0 card
      findCards (out + 8) card (fuel - 1)) := by
  rw [findCards]; simp only [hn, ↓reduceDIte]

/-- **A pack's new cards.** A run of `findCards` for `k` cards after the entry `prev`, listing them at
`out`, that goes through found `k` accounts and listed them there, in order; it wrote nothing but
those `8 k` bytes; and, when the accounts and `prev` begin past them, the `k` are the `k` entries that
follow `prev`, each a full entry that signed (`AssetsFrom`). -/
theorem findCards_ok : ∀ (k : Nat) (out : Ptr) (prev : AccountView) (fuel : UInt64) (s s' : SvmState),
    fuel.toNat = k → findCards out prev fuel s = .ok () s' → out.toNat + 8 * k < 2 ^ 64 →
    ∃ cs : List AccountView, cs.length = k ∧ Touch s s' out.toNat (out.toNat + 8 * k) ∧
      ListedAt s' out cs ∧
      ((∀ A ∈ prev :: cs, out.toNat + 8 * k ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64) →
        AssetsFrom s prev cs) := by
  intro k
  induction k with
  | zero =>
    intro out prev fuel s s' hk h _
    have hn : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [hn, findCards_zero] at h
    obtain ⟨-, rfl⟩ := pure_ok' h
    exact ⟨[], rfl, ⟨rfl, rfl, fun _ _ => rfl⟩, trivial, fun _ => trivial⟩
  | succ m ih =>
    intro out prev fuel s s' hk h hnw
    have hn : fuel ≠ 0 := fun h0 => by rw [h0] at hk; cases hk
    rw [findCards_step hn] at h
    obtain ⟨card, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hf, hfull, hsg⟩ := nextAsset_ok h1
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    have hm : (fuel - 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
    have e8 : (out + 8).toNat = out.toNat + 8 := by aw
    obtain ⟨cs, hlen, T, L, hA⟩ := ih (out + 8) card (fuel - 1) s2 s' hm h (by rw [e8]; omega)
    rw [e8] at T hA
    have T0 : Touch s s2 out.toNat (out.toNat + 8 * (m + 1)) :=
      storeU64_touch h2 (by show _ ≤ (out + 0).toNat; aw) (by show (out + 0).toNat + 8 ≤ _; aw)
        (by omega)
    have r0 : s2.readU64 (out + 0) = card := storeU64_read h2 (by aw)
    rw [UInt64.add_zero] at r0
    refine ⟨card :: cs, by simp [hlen], T0.trans (T.mono (by omega) (by omega)), ⟨?_, L⟩, ?_⟩
    · rw [← r0]
      exact readU64_congr (by omega) fun y h1 h2 => T.frame y (Or.inl (by omega))
    · intro hb
      refine ⟨hf, hfull, hsg, ?_⟩
      refine AssetsFrom.of_frame (lo := out.toNat + 8 * (m + 1)) (fun y hy => T0.frame y
        (Or.inr hy)) cs card (fun A hA => hb A (List.mem_cons_of_mem _ hA)) ?_
      exact hA fun A hA' => by
        have := hb A (List.mem_cons_of_mem _ hA')
        exact ⟨by omega, this.2⟩

/-- What the accounts of an opening of a pack were, as `packAccounts` finds them, `t` the state its
rule on pictures left. -/
structure PackFound (s t : SvmState) (a0 : AccountView) (n : UInt64) (progId : Ptr) (o : PackAccounts) :
    Prop where
  /-- the holder is the instruction's first account, a full entry, and is named as the claim's buyer
  and treasury -/
  holder : o.c.buyer = a0 ∧ Full s o.c.buyer ∧ o.c.treasury = o.c.buyer
  /-- the next six are the entries after it, in order, each a full entry -/
  drop : Follows s o.c.buyer o.c.drop ∧ Full s o.c.drop
  auth : Follows s o.c.drop o.c.auth ∧ Full s o.c.auth
  collection : Follows s o.c.auth o.c.collection ∧ Full s o.c.collection
  pack : Follows s o.c.collection o.c.asset ∧ Full s o.c.asset
  sysProg : Follows s o.c.asset o.c.sysProg ∧ Full s o.c.sysProg
  coreProg : Follows s o.c.sysProg o.c.coreProg ∧ Full s o.c.coreProg
  /-- the holder signed -/
  signed : Signed s o.c.buyer
  /-- the drop is an open drop of this program's -/
  owned : SameKey s (AccountView.ownerPtr o.c.drop) progId
  size : s.readU64 (o.c.drop + ABI.accDataLenOffset) = dropSize
  opened : s.readU64 (AccountView.dataPtr o.c.drop + offMagic) = magic
  /-- the two programs are the System program and Metaplex Core -/
  system : IsSystem s (AccountView.keyPtr o.c.sysProg)
  core : IsCore s (AccountView.keyPtr o.c.coreProg)
  /-- the collection is the drop's -/
  collection_recorded :
    SameKey s (AccountView.dataPtr o.c.drop + offCollection) (AccountView.keyPtr o.c.collection)
  /-- the drop is of packs, and there are ten accounts and one for each card of a pack -/
  cards : (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64 ≠ 0
  accounts : n = 10 + (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64
  /-- the rule on pictures, on the drop's count of designs, went through -/
  pictures : pictureRule o.c n (s.readU8 (AccountView.dataPtr o.c.drop + offPictures)).toUInt64
    progId s = .ok o.pp t

/-- **The accounts of an opening of a pack, step by step.** A run of `packAccounts` that goes through
found what `PackFound` says, and then found the pack's cards (`findCards`), one for each card of a
pack, after the entry the rule on pictures ended at. -/
theorem packAccounts_ok {a0 : AccountView} {n : UInt64} {progId cards : Ptr} {o : PackAccounts}
    {s s' : SvmState} (h : packAccounts a0 n progId cards s = .ok o s') :
    ∃ t : SvmState, PackFound s t a0 n progId o ∧
      findCards cards o.pp.ixs (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64 t
        = .ok () s' := by
  unfold packAccounts at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hholder, rfl⟩ := requireNonDup_ok h1
  obtain ⟨drop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hdrop⟩ := nextDistinct_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hauth⟩ := nextDistinct_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcoll⟩ := nextDistinct_ok h1
  obtain ⟨pack, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hpack⟩ := nextDistinct_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsys⟩ := nextDistinct_ok h1
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcore⟩ := nextDistinct_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := isSigner_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hsig, rfl⟩ := require_ok' h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hob, rfl⟩ := require_ok' h1
  obtain ⟨len, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlen, rfl⟩ := require_ok' h1
  obtain ⟨mg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hmg, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsysk⟩ := checkSystemProg_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcr⟩ := requireRecorded_ok h1
  obtain ⟨kb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hk, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hn, rfl⟩ := require_ok' h1
  obtain ⟨pb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨pp, t, hpr, h⟩ := bind_ok h
  obtain ⟨_, t', hfc, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨t, ⟨⟨rfl, hholder, rfl⟩, hdrop, hauth, hcoll, hpack, hsys, hcore, by simpa [Signed] using hsig,
    hown hob, by simpa using hlen, by simpa using hmg, hsysk, hck hcb, hcr, by simpa using hk,
    by simpa using hn, hpr⟩, hfc⟩

/-! ## The pack -/

/-- Where the URI of the Core asset whose account is `pack` begins, in `s`: after its first 66 bytes,
the 4 of its name's length and the name. -/
def uriAt (s : SvmState) (pack : AccountView) : Ptr :=
  AccountView.dataPtr pack + 70 + (s.readU32 (AccountView.dataPtr pack + 66)).toUInt64

/-- **What `checkPack` checks of a pack**, in `s`, of the drop whose account data is at `d`: the account
`pack` is Metaplex Core's; its data is an asset (`1`) of a collection (`2`) whose address is
`collection`'s; after its name (`uriAt`) is a URI as long as the drop's URI prefix and nine bytes
more, which is the drop's URI prefix and then "pack.json" (the word `packJso`, "pack.jso", and "n");
all of it within the account's data; and its owner is `holder`. -/
structure HoldsPack (s : SvmState) (pack holder collection : AccountView) (d : Ptr) : Prop where
  core : IsCore s (AccountView.ownerPtr pack)
  asset : s.readU8 (AccountView.dataPtr pack) = coreKeyAsset
  in_collection : s.readU8 (AccountView.dataPtr pack + 33) = coreAuthorityCollection
  collection : SameKey s (AccountView.dataPtr pack + 34) (AccountView.keyPtr collection)
  fits : (s.readU32 (AccountView.dataPtr pack + 66)).toNat + (s.readU8 (d + offUriLen)).toNat + 83
    ≤ (s.readU64 (pack + ABI.accDataLenOffset)).toNat
  uri_len : (s.readU32 (uriAt s pack)).toUInt64 = (s.readU8 (d + offUriLen)).toUInt64 + 9
  uri_prefix : s.readBytes (uriAt s pack + 4) (s.readU8 (d + offUriLen)).toNat
    = s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat
  uri_pack : s.readU64 (uriAt s pack + 4 + (s.readU8 (d + offUriLen)).toUInt64) = packJso ∧
    s.readU8 (uriAt s pack + 4 + (s.readU8 (d + offUriLen)).toUInt64 + 8) = 0x6e
  owner : SameKey s (AccountView.dataPtr pack + 1) (AccountView.keyPtr holder)

/-- Keys above `lo` in two states that agree from `lo` on are the same in both. -/
theorem sameKey_of_above {s t : SvmState} {lo : Nat} {p q : UInt64}
    (hfr : ∀ x : UInt64, lo ≤ x.toNat → t.mem x = s.mem x)
    (hp : lo ≤ p.toNat) (hp' : p.toNat + 32 ≤ 2 ^ 64) (hq : lo ≤ q.toNat) (hq' : q.toNat + 32 ≤ 2 ^ 64)
    (h : SameKey t p q) : SameKey s p q := by
  have r : ∀ (a : UInt64) (j : UInt64), lo ≤ a.toNat → a.toNat + 32 ≤ 2 ^ 64 → j.toNat ≤ 24 →
      t.readU64 (a + j) = s.readU64 (a + j) := fun a j h1 h2 hj =>
    readU64_congr (by aw) fun x x1 _ => hfr x (by revert x1; aw)
  obtain ⟨e0, e1, e2, e3⟩ := h
  have r0 := r p 0 hp hp' (by decide)
  have r0' := r q 0 hq hq' (by decide)
  rw [UInt64.add_zero] at r0 r0'
  exact ⟨by rw [← r0, ← r0']; exact e0,
    by rw [← r p 8 hp hp' (by decide), ← r q 8 hq hq' (by decide)]; exact e1,
    by rw [← r p 16 hp hp' (by decide), ← r q 16 hq hq' (by decide)]; exact e2,
    by rw [← r p 24 hp hp' (by decide), ← r q 24 hq hq' (by decide)]; exact e3⟩

/-- **What an opening of a pack checks of the pack**, step by step: a run of `checkPack` that goes
through, on an asset whose data, and a holder whose address, are above the stack pointer, with 8 bytes
of stack below it for the comparison of the URI, found what `HoldsPack` says, in the state it began
in. -/
theorem checkPack_ok {pack holder collection : AccountView} {d : Ptr} {s s' : SvmState}
    (h : checkPack pack holder collection d s = .ok () s')
    (hsp : 8 ≤ s.stackSp.toNat)
    (ha : s.stackSp.toNat ≤ (AccountView.dataPtr pack).toNat)
    (hfit : (AccountView.dataPtr pack).toNat + (s.readU64 (pack + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64)
    (hh : s.stackSp.toNat ≤ (AccountView.keyPtr holder).toNat)
    (hhf : (AccountView.keyPtr holder).toNat + 32 ≤ 2 ^ 64) :
    HoldsPack s pack holder collection d ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold checkPack at h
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
  obtain ⟨k2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hk2, rfl⟩ := require_ok' h1
  obtain ⟨b2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hcoll⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb2, rfl⟩ := require_ok' h1
  obtain ⟨nl, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hnl, rfl⟩ := require_ok' h1
  obtain ⟨pl, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨ul, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h1
  obtain ⟨_, s1, h1, hR⟩ := bind_ok h
  obtain ⟨hul, rfl⟩ := require_ok' h1
  dsimp only at hR
  clear h
  -- the arithmetic of the lengths
  generalize hA : AccountView.dataPtr pack = A at *
  generalize hL : s.readU64 (pack + ABI.accDataLenOffset) = L at *
  generalize hN : s.readU32 (A + 66) = N at *
  generalize hP : s.readU8 (d + offUriLen) = P at *
  have hN32 := N.toNat_lt
  have hP8 := P.toNat_lt
  have eN : N.toUInt64.toNat = N.toNat := UInt32.toNat_toUInt64 N
  have eP : P.toUInt64.toNat = P.toNat := UInt8.toNat_toUInt64 P
  have h74 : 74 ≤ L.toNat := by
    have : (74 : UInt64) ≤ L := by simpa using hlen
    exact UInt64.le_iff_toNat_le.mp this
  have hnl' : N.toNat + 74 ≤ L.toNat := by
    have : N.toUInt64 ≤ L - 74 := by simpa using hnl
    have := UInt64.le_iff_toNat_le.mp this
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 74 ≤ L.toNat; omega)), eN] at this
    have e74 : (74 : UInt64).toNat = 74 := rfl
    omega
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hul
  obtain ⟨hul1, hul2⟩ := hul
  have hfits : N.toNat + P.toNat + 83 ≤ L.toNat := by
    have := UInt64.le_iff_toNat_le.mp hul2
    have e9 : (P.toUInt64 + 9).toNat = P.toNat + 9 := by rw [UInt64.toNat_add, eP]; show (_ + 9) % _ = _; omega
    have e74 : (L - 74).toNat = L.toNat - 74 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 74 ≤ L.toNat; omega))
    have eL : (L - 74 - N.toUInt64).toNat = L.toNat - 74 - N.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e74, eN]; omega)), e74, eN]
    rw [e9, eL] at this
    omega
  have eu : (A + 70 + N.toUInt64).toNat = A.toNat + 70 + N.toNat := by rw [UInt64.toNat_add, eN]; aw
  have eX : (A + 70 + N.toUInt64 + 4 + P.toUInt64).toNat = A.toNat + 74 + N.toNat + P.toNat := by
    rw [UInt64.toNat_add, eP, UInt64.toNat_add, eu]; aw
  have eX8 : (A + 70 + N.toUInt64 + 4 + P.toUInt64 + 8).toNat = A.toNat + 82 + N.toNat + P.toNat := by
    rw [UInt64.toNat_add, eX]; aw
  have eA1 : (A + 1).toNat = A.toNat + 1 := by aw
  rw [UInt64.add_zero] at hul1
  -- what the end of the check reads, in a state that has from the stack pointer up what `s` has
  have tail : ∀ t : SvmState, (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) →
      (do
        let w ← loadU64 (A + 70 + N.toUInt64 + 4 + P.toUInt64)
        let w1 ← loadU8 (A + 70 + N.toUInt64 + 4 + P.toUInt64) 8
        SolanaM.require (w == packJso && w1 == 110) errNotAPack
        let b ← pubkeyEq (A + 1) holder.keyPtr
        SolanaM.require b Err.illegalOwner) t = .ok () s' →
      (s.readU64 (A + 70 + N.toUInt64 + 4 + P.toUInt64) = packJso ∧
        s.readU8 (A + 70 + N.toUInt64 + 4 + P.toUInt64 + 8) = 0x6e) ∧
      SameKey s (A + 1) (AccountView.keyPtr holder) ∧ s' = t := by
    intro t hfr ht
    obtain ⟨w, t1, h1, ht⟩ := bind_ok ht
    obtain ⟨rfl, rfl⟩ := loadU64_ok h1
    obtain ⟨w1, t1, h1, ht⟩ := bind_ok ht
    obtain ⟨rfl, rfl⟩ := loadU8_ok h1
    obtain ⟨_, t1, h1, ht⟩ := bind_ok ht
    obtain ⟨hw, rfl⟩ := require_ok' h1
    obtain ⟨b, t1, h1, ht⟩ := bind_ok ht
    obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
    obtain ⟨hb, rfl⟩ := require_ok' ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    rw [UInt64.add_zero] at hw
    refine ⟨⟨?_, ?_⟩, sameKey_of_above hfr (by omega) (by omega) hh hhf (hown hb), rfl⟩
    · rw [← hw.1]
      exact (readU64_congr (by rw [eX]; omega) fun x x1 _ => hfr x (by rw [eX] at x1; omega)).symm
    · rw [← hw.2]
      exact (hfr _ (by rw [eX8]; omega)).symm
  have base : IsCore s pack.ownerPtr ∧ s.readU8 A = coreKeyAsset ∧ s.readU8 (A + 33) = coreAuthorityCollection ∧
      SameKey s (A + 34) collection.keyPtr := by
    refine ⟨hcore hb, ?_, ?_, hcoll hb2⟩
    · rw [UInt64.add_zero] at hk1; simpa using hk1
    · simpa using hk2
  split at hR
  · next hp =>
    obtain ⟨out, s1, ha8, h⟩ := bind_ok hR
    obtain ⟨rfl, rfl⟩ := stackAlloc8_ok ha8
    obtain ⟨_, s2, hm, h⟩ := bind_ok h
    have e2 : s2 = ({ s with stackSp := s.stackSp - 8 } : SvmState).writeU32 (s.stackSp - 8)
        (({ s with stackSp := s.stackSp - 8 } : SvmState).memcmpLoop (A + 70 + N.toUInt64 + 4)
          (d + offUri) P.toUInt64.toNat 0) := by
      unfold sysMemcmp at hm; cases hm; rfl
    subst e2
    obtain ⟨w, s3, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU32_ok h1
    obtain ⟨_, s3, h1, h⟩ := bind_ok h
    obtain ⟨hz, rfl⟩ := require_ok' h1
    rw [UInt64.add_zero, readU32_writeU32_same] at hz
    replace hz : ({ s with stackSp := s.stackSp - 8 } : SvmState).memcmpLoop (A + 70 + N.toUInt64 + 4)
        (d + offUri) P.toUInt64.toNat 0 = 0 := by simpa using hz
    have hcmp := memcmpLoop_zero _ _ _ _ _ hz
    rw [UInt64.add_zero, UInt64.add_zero, eP] at hcmp
    have hrb : ∀ (a : UInt64) (n : Nat),
        ({ s with stackSp := s.stackSp - 8 } : SvmState).readBytes a n = s.readBytes a n :=
      fun a n => VerifyNames.readBytes_congr fun _ _ => rfl
    rw [hrb, hrb] at hcmp
    have esp : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 8 ≤ s.stackSp.toNat; omega))
    have F : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (({ s with stackSp := s.stackSp - 8 } : SvmState).writeU32 (s.stackSp - 8)
          (({ s with stackSp := s.stackSp - 8 } : SvmState).memcmpLoop (A + 70 + N.toUInt64 + 4)
            (d + offUri) P.toUInt64.toNat 0)).mem x = s.mem x := fun x hx => by
      rw [writeU32_frame _ _ x _ (by rw [esp]; omega) (Or.inr (by rw [esp]; omega))]
    obtain ⟨T1, T2, T3⟩ := tail _ F h
    have hfit' := hfits
    subst hP hN hL hA T3
    exact ⟨⟨base.1, base.2.1, base.2.2.1, base.2.2.2, hfit', hul1, hcmp, T1, T2⟩, F⟩
  · next hp =>
    have hP0 : P.toNat = 0 := by
      have : P.toUInt64 = 0 := by simpa using hp
      rw [← eP, this]; rfl
    obtain ⟨T1, T2, T3⟩ := tail s (fun _ _ => rfl) hR
    have hfit' := hfits
    subst hP hN hL hA T3
    exact ⟨⟨base.1, base.2.1, base.2.2.1, base.2.2.2, hfit', hul1, by rw [hP0]; rfl, T1, T2⟩,
      fun _ _ => rfl⟩

/-- **An opening of a pack, step by step.** A run of `openPack` that goes through took 40 bytes of
stack for its cards' addresses; found its accounts (`PackFound`, in the state with those 40 bytes
taken, `t` the state its rule on pictures left) and then its cards, one for each card of a pack,
listed in those 40 bytes (`findCards`); checked the pack (`checkPack`); found, in the state `t2` that
check left, fewer packs opened than minted, the count opened being in the pictures account; had
Metaplex Core burn the pack (`coreBurn`), from `t2`; made the cards (`cardLoop`), from the count
`opened × k` of the sum of the designs' supplies, `k` the cards per pack; and, last, wrote the count
of packs opened one more than it read. -/
theorem openPack_run {a0 : AccountView} {n : UInt64} {progId : Ptr} {s s' : SvmState}
    (h : openPack a0 n progId s = .ok () s') :
    ∃ (o : PackAccounts) (t t1 t2 t3 t4 : SvmState),
      PackFound ({ s with stackSp := s.stackSp - 40 }) t a0 n progId o ∧
      findCards (s.stackSp - 40) o.pp.ixs
        (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64 t = .ok () t1 ∧
      checkPack o.c.asset o.c.buyer o.c.collection (AccountView.dataPtr o.c.drop) t1 = .ok () t2 ∧
      t2.readU64 (AccountView.dataPtr o.pp.pics + picOpened)
        < t2.readU64 (AccountView.dataPtr o.c.drop + offMinted) ∧
      coreBurn o.c.coreProg o.c.asset o.c.collection o.c.buyer o.c.sysProg t2 = .ok () t3 ∧
      (∃ (ctx : Ptr) (t3' : SvmState), cardLoop ctx (s.stackSp - 40)
        (t2.readU64 (AccountView.dataPtr o.pp.pics + picOpened)
          * (t2.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64)
        (t2.readU64 (AccountView.dataPtr o.pp.pics + picSum))
        (t2.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64 t3' = .ok () t4) ∧
      s' = t4.writeU64 (AccountView.dataPtr o.pp.pics + picOpened)
        (t2.readU64 (AccountView.dataPtr o.pp.pics + picOpened) + 1) := by
  unfold openPack at h
  obtain ⟨cards, s1, ha, h⟩ := bind_ok h
  have e1 : cards = s.stackSp - 40 ∧ s1 = { s with stackSp := s.stackSp - 40 } := by
    simp only [stackAlloc, rawStackAlloc] at ha; cases ha; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e1
  obtain ⟨o, t1, hpa, h⟩ := bind_ok h
  obtain ⟨t, hF, hfc⟩ := packAccounts_ok hpa
  dsimp only at h
  obtain ⟨_, t2, hcp, h⟩ := bind_ok h
  obtain ⟨opened, t2', h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨mn, t2', h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, t2', h1, h⟩ := bind_ok h
  obtain ⟨hlt, rfl⟩ := require_ok' h1
  obtain ⟨kb, t2', h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨total, t2', h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, t3, hburn, h⟩ := bind_ok h
  obtain ⟨ctx, t3a, hctx, h⟩ := bind_ok h
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, u5, w4, h⟩ := bind_ok h
  obtain ⟨_, u6, w5, h⟩ := bind_ok h
  obtain ⟨_, u7, w6, h⟩ := bind_ok h
  obtain ⟨_, u8, w7, h⟩ := bind_ok h
  obtain ⟨_, t4, hloop, h⟩ := bind_ok h
  exact ⟨o, t, t1, t2, t3, t4, hF, hfc, hcp, by simpa using hlt, hburn, ⟨ctx, u8, hloop⟩,
    storeU64_ok h⟩

/-- **Up to Metaplex Core's burn, an opening of a pack writes nothing above the stack.** It checked the
pack in the state `t1` its accounts' checks left (`HoldsPack`); and from the state `s` it begins in to
`t1`, and to the state `t2` its checks of the pack leave, on a stack with the room they take (136
bytes) and an opening of no more than five cards (no more than 15 accounts, as the entry point lets
through), with the pack's account and the holder's above the stack and within the address space,
every byte from the stack pointer up is as it was. -/
theorem openPack_checks_keep {a0 : AccountView} {n : UInt64} {progId : Ptr} {s : SvmState}
    {o : PackAccounts} {t t1 t2 : SvmState}
    (hF : PackFound ({ s with stackSp := s.stackSp - 40 }) t a0 n progId o)
    (hfc : findCards (s.stackSp - 40) o.pp.ixs
        (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64 t = .ok () t1)
    (hcp : checkPack o.c.asset o.c.buyer o.c.collection (AccountView.dataPtr o.c.drop) t1 = .ok () t2)
    (hn : n ≤ 15) (hsp : 136 ≤ s.stackSp.toNat)
    (ha : s.stackSp.toNat ≤ o.c.asset.toNat)
    (hfit : (AccountView.dataPtr o.c.asset).toNat
      + (s.readU64 (o.c.asset + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64)
    (hah : o.c.asset.toNat + 88 < 2 ^ 64)
    (hh : s.stackSp.toNat ≤ o.c.buyer.toNat) (hhf : o.c.buyer.toNat + 40 ≤ 2 ^ 64) :
    HoldsPack t1 o.c.asset o.c.buyer o.c.collection (AccountView.dataPtr o.c.drop) ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x) ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t2.mem x = s.mem x := by
  have hlt := s.stackSp.toNat_lt
  have e40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by show 40 ≤ s.stackSp.toNat; omega))
  -- the rule on pictures took 88 bytes of stack, below the 40 of the cards
  have T := (pictureRule_frame hF.pictures (by show 88 ≤ (s.stackSp - 40).toNat; omega)).1.took
  have F1 : ∀ x : UInt64, s.stackSp.toNat - 40 ≤ x.toNat → t.mem x = s.mem x := fun x hx =>
    T.frame x (Or.inr (by show (s.stackSp - 40).toNat ≤ _; omega))
  -- the cards: at most five, listed in those 40 bytes
  have hk : (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64.toNat ≤ 5 := by
    have e : n = 10 + (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64 := hF.accounts
    have h1 := UInt64.le_iff_toNat_le.mp hn
    have h15 : (15 : UInt64).toNat = 15 := rfl
    have h10 : (10 : UInt64).toNat = 10 := rfl
    have hb := (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toNat_lt
    rw [e, UInt64.toNat_add, UInt8.toNat_toUInt64, h15, h10] at h1
    rw [UInt8.toNat_toUInt64]
    omega
  obtain ⟨cs, -, Tc, -, -⟩ := findCards_ok _ _ _ _ t t1 rfl hfc (by rw [e40]; omega)
  rw [e40] at Tc
  have F2 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x := fun x hx =>
    (Tc.frame x (Or.inr (by omega))).trans (F1 x (by omega))
  have es1 : ({ s with stackSp := s.stackSp - 40 } : SvmState).stackSp.toNat
      = s.stackSp.toNat - 40 := e40
  have hT1 := T.sp_le
  have hT2 := T.sp_ge
  rw [es1] at hT1 hT2
  have hsp1 : t1.stackSp.toNat ≤ s.stackSp.toNat := by rw [Tc.sp]; omega
  have hsp1' : s.stackSp.toNat ≤ t1.stackSp.toNat + 128 := by rw [Tc.sp]; omega
  have hlen : t1.readU64 (o.c.asset + ABI.accDataLenOffset)
      = s.readU64 (o.c.asset + ABI.accDataLenOffset) :=
    readU64_congr (by show (o.c.asset + 80).toNat + 8 ≤ _; aw) fun x h1 _ =>
      F2 x (by revert h1; show (o.c.asset + 80).toNat ≤ _ → _; aw)
  have hda : (AccountView.dataPtr o.c.asset).toNat = o.c.asset.toNat + 88 := by
    show (o.c.asset + 88).toNat = _; aw
  have hkh : (AccountView.keyPtr o.c.buyer).toNat = o.c.buyer.toNat + 8 := by
    show (o.c.buyer + 8).toNat = _; aw
  obtain ⟨HP, F3⟩ := checkPack_ok hcp (by omega) (by omega) (by rw [hlen]; exact hfit) (by omega)
    (by omega)
  exact ⟨HP, F2, fun x hx => (F3 x (by omega)).trans (F2 x hx)⟩


/-- **An opening of a pack counts one more pack opened, and never more than were minted.** On a stack
with the room an opening's checks take, an opening of no more than five cards, and the pack's account,
the holder's, the pictures account's first 64 bytes and the drop's data above the stack and within
the address space: an opening that goes through found fewer packs opened than minted, in the state it
began in, and left the count opened one more, so no more than the drop had minted. -/
theorem openPack_counts_one_more {a0 : AccountView} {n : UInt64} {progId : Ptr} {s s' : SvmState}
    (h : openPack a0 n progId s = .ok () s') :
    ∃ (o : PackAccounts) (t : SvmState), PackFound ({ s with stackSp := s.stackSp - 40 }) t a0 n progId o ∧
      (n ≤ 15 → 136 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ o.c.asset.toNat →
        (AccountView.dataPtr o.c.asset).toNat
          + (s.readU64 (o.c.asset + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64 →
        o.c.asset.toNat + 88 < 2 ^ 64 →
        s.stackSp.toNat ≤ o.c.buyer.toNat → o.c.buyer.toNat + 40 ≤ 2 ^ 64 →
        s.stackSp.toNat ≤ (AccountView.dataPtr o.pp.pics).toNat →
        (AccountView.dataPtr o.pp.pics).toNat + 64 ≤ 2 ^ 64 →
        s.stackSp.toNat ≤ (AccountView.dataPtr o.c.drop).toNat →
        (AccountView.dataPtr o.c.drop).toNat + 560 ≤ 2 ^ 64 →
        s.readU64 (AccountView.dataPtr o.pp.pics + picOpened)
            < s.readU64 (AccountView.dataPtr o.c.drop + offMinted) ∧
          s'.readU64 (AccountView.dataPtr o.pp.pics + picOpened)
            = s.readU64 (AccountView.dataPtr o.pp.pics + picOpened) + 1 ∧
          (s'.readU64 (AccountView.dataPtr o.pp.pics + picOpened)).toNat
            ≤ (s.readU64 (AccountView.dataPtr o.c.drop + offMinted)).toNat) := by
  obtain ⟨o, t, t1, t2, t3, t4, hF, hfc, hcp, hlt, -, -, hs'⟩ := openPack_run h
  refine ⟨o, t, hF, fun hn hsp ha hfit hah hh hhf hp hpf hd hdf => ?_⟩
  obtain ⟨-, -, F⟩ := openPack_checks_keep hF hfc hcp hn hsp ha hfit hah hh hhf
  have ep : (AccountView.dataPtr o.pp.pics + picOpened).toNat
      = (AccountView.dataPtr o.pp.pics).toNat + 56 := by
    show (AccountView.dataPtr o.pp.pics + 56).toNat = _; aw
  have em : (AccountView.dataPtr o.c.drop + offMinted).toNat
      = (AccountView.dataPtr o.c.drop).toNat + 32 := by
    show (AccountView.dataPtr o.c.drop + 32).toNat = _; aw
  have r1 : t2.readU64 (AccountView.dataPtr o.pp.pics + picOpened)
      = s.readU64 (AccountView.dataPtr o.pp.pics + picOpened) :=
    readU64_congr (by omega) fun x h1 _ => F x (by omega)
  have r2 : t2.readU64 (AccountView.dataPtr o.c.drop + offMinted)
      = s.readU64 (AccountView.dataPtr o.c.drop + offMinted) :=
    readU64_congr (by omega) fun x h1 _ => F x (by omega)
  rw [r1, r2] at hlt
  have hw : s'.readU64 (AccountView.dataPtr o.pp.pics + picOpened)
      = s.readU64 (AccountView.dataPtr o.pp.pics + picOpened) + 1 := by
    rw [hs', readU64_writeU64 _ _ _ (by omega), r1]
  refine ⟨hlt, hw, ?_⟩
  rw [hw]
  have hl := UInt64.lt_iff_toNat_lt.mp hlt
  have hm := (s.readU64 (AccountView.dataPtr o.c.drop + offMinted)).toNat_lt
  rw [UInt64.toNat_add]
  show (_ + 1) % 2 ^ 64 ≤ _
  omega

/-- **What an opening of a pack that goes through was given.** Its accounts (`PackFound`): the holder
first, who signed, an open drop of this program's of packs whose collection it is, the System program
and Metaplex Core; on a drop with designs, its pictures account after Core's, with every design added,
and the opening alone in its transaction (`PicturesChecked`: its `loaded` and `alone`); and exactly one
new card for each card of a pack, listed in the 40 bytes of stack it took, which are the entries that
follow, each a full entry that signed (when they and the entry they follow begin past those 40
bytes). And, on a stack with the room its checks take, an opening of no more than five cards, and the
pack's account and the holder's above the stack and within the address space: the pack is a Core
asset of the drop's collection, with the URI every pack of the drop has, owned by the holder
(`HoldsPack`), in a state that has from the stack pointer up what the opening began with. -/
theorem openPack_was_given {a0 : AccountView} {n : UInt64} {progId : Ptr} {s s' : SvmState}
    (h : openPack a0 n progId s = .ok () s') :
    ∃ (o : PackAccounts) (t t1 : SvmState),
      PackFound ({ s with stackSp := s.stackSp - 40 }) t a0 n progId o ∧
      (((s.readU8 (AccountView.dataPtr o.c.drop + offPictures)).toUInt64 = 0 ∧
          o.pp = ⟨o.c.coreProg, o.c.coreProg, o.c.coreProg, 0⟩) ∨
        PicturesChecked ({ s with stackSp := s.stackSp - 40 }) t o.c n
          (s.readU8 (AccountView.dataPtr o.c.drop + offPictures)).toUInt64 progId o.pp) ∧
      ((s.stackSp - 40).toNat + 8 * (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toNat
          < 2 ^ 64 →
        ∃ cs : List AccountView,
          cs.length = (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toNat ∧
          ListedAt t1 (s.stackSp - 40) cs ∧
          ((∀ A ∈ o.pp.ixs :: cs, (s.stackSp - 40).toNat + 8 * cs.length ≤ A.toNat ∧
              A.toNat + 88 ≤ 2 ^ 64) → AssetsFrom t o.pp.ixs cs)) ∧
      (n ≤ 15 → 136 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ o.c.asset.toNat →
        (AccountView.dataPtr o.c.asset).toNat
          + (s.readU64 (o.c.asset + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64 →
        o.c.asset.toNat + 88 < 2 ^ 64 →
        s.stackSp.toNat ≤ o.c.buyer.toNat → o.c.buyer.toNat + 40 ≤ 2 ^ 64 →
        HoldsPack t1 o.c.asset o.c.buyer o.c.collection (AccountView.dataPtr o.c.drop) ∧
          ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t1.mem x = s.mem x) := by
  obtain ⟨o, t, t1, t2, t3, t4, hF, hfc, hcp, -, -, -, -⟩ := openPack_run h
  have hpr : ((s.readU8 (AccountView.dataPtr o.c.drop + offPictures)).toUInt64 = 0 ∧
        o.pp = ⟨o.c.coreProg, o.c.coreProg, o.c.coreProg, 0⟩) ∨
      PicturesChecked ({ s with stackSp := s.stackSp - 40 }) t o.c n
        (s.readU8 (AccountView.dataPtr o.c.drop + offPictures)).toUInt64 progId o.pp := by
    rcases pictureRule_run hF.pictures with ⟨h0, hp, -⟩ | P
    · exact Or.inl ⟨h0, hp⟩
    · exact Or.inr P
  have hk : (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toUInt64.toNat
      = (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toNat := UInt8.toNat_toUInt64 _
  refine ⟨o, t, t1, hF, hpr, fun hroom => ?_,
    fun hn hsp ha hfit hah hh hhf =>
      (openPack_checks_keep hF hfc hcp hn hsp ha hfit hah hh hhf).imp_right And.left⟩
  obtain ⟨cs, hlen, -, hL, hA⟩ := findCards_ok _ _ _ _ t t1 rfl hfc (by rw [hk]; exact hroom)
  rw [hk] at hlen hA
  exact ⟨cs, hlen, hL, fun hb => hA (by rw [← hlen]; exact hb)⟩

/-! ## The cards of an opened pack -/

/-- A card's draw goes through only with cards left: fewer minted than the designs' supplies add up
to. -/
theorem drawCard_lt {p d dropKey hash : Ptr} {count total i : UInt64} {s s' : SvmState}
    (h : drawCard p d dropKey hash count total s = .ok i s') : count < total := by
  unfold drawCard at h
  obtain ⟨_, s1, h1, -⟩ := bind_ok h
  obtain ⟨hlt, -⟩ := require_ok' h1
  simpa using hlt

/-- **Each card of an opened pack is drawn.** A run of `openCard` that goes through, for the card
numbered `count + 1` of `total`, drew its design (`drawCard`) on the drop, the pictures account and
the SlotHashes sysvar whose entries are listed at `ctx`, in some state `u`: from it, what
`drawCard_ok` says follows, and in particular `count` was below `total`. -/
theorem openCard_draws {ctx : Ptr} {count total : UInt64} {s s' : SvmState}
    (h : openCard ctx count total s = .ok () s') :
    count < total ∧ ∃ (u u' : SvmState) (i : UInt64),
      drawCard (AccountView.dataPtr (s.readU64 (ctx + 56))) (AccountView.dataPtr (s.readU64 (ctx + 48)))
        (AccountView.keyPtr (s.readU64 (ctx + 48))) (AccountView.dataPtr (s.readU64 (ctx + 64)) + 16)
        count total u = .ok i u' := by
  unfold openCard at h
  obtain ⟨card, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨coll, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨holder, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨drop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨pics, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sh, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨stray, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyFrame.lamports_ok h1
  obtain ⟨u, -, h⟩ := when_ok h
  obtain ⟨i, u', hd, -⟩ := bind_ok h
  exact ⟨drawCard_lt hd, u, u', i, hd⟩

theorem cardLoop_zero {ctx cards : Ptr} {count total : UInt64} :
    cardLoop ctx cards count total 0 = pure () := by
  rw [cardLoop]; rfl

theorem cardLoop_step {ctx cards : Ptr} {count total fuel : UInt64} (hn : fuel ≠ 0) :
    cardLoop ctx cards count total fuel = (do
      storeU64 ctx 8 (← loadU64 cards 0)
      openCard ctx count total
      cardLoop ctx (cards + 8) (count + 1) total (fuel - 1)) := by
  rw [cardLoop]; simp only [hn, ↓reduceDIte]

/-- **The cards of an opened pack, one after another.** A run of `cardLoop` for `k` cards that goes
through, the first of them numbered `count + 1`, ran `openCard` for each, the `j`th on the count
`count + j`. -/
theorem cardLoop_cards : ∀ (k : Nat) (ctx cards : Ptr) (count total fuel : UInt64) (s s' : SvmState),
    fuel.toNat = k → cardLoop ctx cards count total fuel s = .ok () s' →
    ∀ j : Nat, j < k → ∃ u u' : SvmState,
      openCard ctx (count + UInt64.ofNat j) total u = .ok () u' := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro ctx cards count total fuel s s' hk h j hj
    have hn : fuel ≠ 0 := fun h0 => by rw [h0] at hk; cases hk
    rw [cardLoop_step hn] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨_, s2, h2, h⟩ := bind_ok h
    obtain ⟨_, s3, h3, h⟩ := bind_ok h
    have hm : (fuel - 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
    rcases j with _ | j
    · exact ⟨s2, s3, by rw [show count + UInt64.ofNat 0 = count from UInt64.add_zero _]; exact h3⟩
    · obtain ⟨u, u', hu⟩ := ih ctx (cards + 8) (count + 1) total (fuel - 1) s3 s' hm h j (by omega)
      refine ⟨u, u', ?_⟩
      have e : count + 1 + UInt64.ofNat j = count + UInt64.ofNat (j + 1) := by
        rw [UInt64.add_assoc, UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat j)]; rfl
      rw [← e]; exact hu


/-! ## A drop of packs names no creator -/

/-- Eight of thirty-two bytes that are the same are the same. -/
theorem bytes8_of_bytes32 {s t : SvmState} {a b : UInt64} (h : s.readBytes a 32 = t.readBytes b 32)
    (k : Nat) (hk : k ≤ 24) :
    s.readBytes (a + UInt64.ofNat k) 8 = t.readBytes (b + UInt64.ofNat k) 8 := by
  have e : (32 : Nat) = k + (8 + (24 - k)) := by omega
  rw [e, VerifyNames.readBytes_append s a k, VerifyNames.readBytes_append t b k,
    VerifyNames.readBytes_append s _ 8, VerifyNames.readBytes_append t _ 8] at h
  have h1 := List.append_inj h (by rw [VerifyNames.readBytes_length, VerifyNames.readBytes_length])
  exact (List.append_inj h1.2 (by rw [VerifyNames.readBytes_length, VerifyNames.readBytes_length])).1

/-- **An opening of a drop of packs records its cards per pack, at most 5, and no creator.** An
opening that goes through checked the cards per pack it was given (`ixCards` of its data) to be at
most `maxCards`, 5; and on the machine an opening runs on (what
`LeanDrop.VerifyText.openDrop_keeps_its_data` assumes), it leaves the drop recording that number at
`offCards`; and if it is not 0, the drop has pictures and its recorded creator (the 32 bytes at
`offCreator`) is all zeros: the System program's address, which no wallet signs for. -/
theorem openDrop_records_a_pack (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (s.readU8 (ixPtr + ixCards)).toUInt64 ≤ maxCards ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → VerifyFrame.SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        s'.readU8 (AccountView.dataPtr o.drop + offCards) = s.readU8 (ixPtr + ixCards) ∧
        ((s'.readU8 (AccountView.dataPtr o.drop + offCards)).toUInt64 ≠ 0 →
          o.count ≠ 0 ∧ IsSystem s' (AccountView.dataPtr o.drop + offCreator))) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_its_data a0 n progId ixPtr ixLen s s' h
  obtain ⟨o1, ho1, hrec⟩ := openDrop_records_treasuries a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho1
  refine ⟨o, ho, ho.cards.1, fun hs hcs hsys hend => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have hkeep := hkeep hs hcs hsys hend
  have z1 := hs.sizes o.collection (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hdl := hs.data_low
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  obtain ⟨-, -, -, rc, rk⟩ := hrec (by omega) (by omega) (Or.inr (by omega)) (openEnd_apart hs hcs ho hend)
    (openEnd_apart_ix hs hcs ho hend 345)
  have i346 : (ixPtr + ixCards).toNat = ixPtr.toNat + 346 := by show (ixPtr + 346).toNat = _; aw
  have hk : s'.readU8 (AccountView.dataPtr o.drop + offCards) = s.readU8 (ixPtr + ixCards) :=
    (rk (by omega) (Or.inr (by omega))).trans (hkeep _ (by omega))
  refine ⟨hk, fun h0 => ?_⟩
  rw [hk] at h0
  rcases ho.cards.2 with hz | ⟨hcount, -, w0, w1, w2, w3⟩
  · exact absurd hz h0
  refine ⟨hcount, ?_⟩
  have i80 : (ixPtr + ixCreator).toNat = ixPtr.toNat + 80 := by show (ixPtr + 80).toNat = _; aw
  have hb : s'.readBytes (AccountView.dataPtr o.drop + offCreator) 32
      = s.readBytes (ixPtr + ixCreator) 32 :=
    rc.trans (VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x x1 _ => hkeep x (by omega))
  have r0 : s'.readU64 (AccountView.dataPtr o.drop + offCreator + 0)
      = s.readU64 (ixPtr + ixCreator + 0) := readU64_of_bytes (bytes8_of_bytes32 hb 0 (by omega))
  have r8 : s'.readU64 (AccountView.dataPtr o.drop + offCreator + 8)
      = s.readU64 (ixPtr + ixCreator + 8) := readU64_of_bytes (bytes8_of_bytes32 hb 8 (by omega))
  have r16 : s'.readU64 (AccountView.dataPtr o.drop + offCreator + 16)
      = s.readU64 (ixPtr + ixCreator + 16) := readU64_of_bytes (bytes8_of_bytes32 hb 16 (by omega))
  have r24 : s'.readU64 (AccountView.dataPtr o.drop + offCreator + 24)
      = s.readU64 (ixPtr + ixCreator + 24) := readU64_of_bytes (bytes8_of_bytes32 hb 24 (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r0, UInt64.add_zero]; exact w0
  · rw [r8, UInt64.add_assoc]; exact w1
  · rw [r16, UInt64.add_assoc]; exact w2
  · rw [r24, UInt64.add_assoc]; exact w3

/-- **A drop that records no creator is never handed back by a wallet.** A handing back that goes
through was signed by its first account, whose address is the creator the drop records
(`HandBackChecked`); on a drop whose recorded creator is all zeros, as every drop of packs's is
(`openDrop_records_a_pack`), that is the System program's address, for which no wallet holds a key. -/
theorem handBack_needs_the_creator (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (IsSystem s (AccountView.dataPtr b.drop + offCreator) →
        Signed s b.creator ∧ IsSystem s (AccountView.keyPtr b.creator)) := by
  obtain ⟨b, hb, -⟩ := VerifyHandBack.handBack_ok a0 progId s s' h
  refine ⟨b, hb, fun hz => ⟨hb.signed, ?_⟩⟩
  obtain ⟨e0, e1, e2, e3⟩ := hb.creator_recorded
  obtain ⟨z0, z1, z2, z3⟩ := hz
  rw [UInt64.add_zero] at z0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [UInt64.add_zero, ← e0]; exact z0
  · rw [← e1]; exact z1
  · rw [← e2]; exact z2
  · rw [← e3]; exact z3

end LeanDrop.VerifyPacks
