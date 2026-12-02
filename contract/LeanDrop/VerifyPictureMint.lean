import LeanDrop.VerifyFrame
import LeanDrop.VerifyCollection
import LeanDrop.VerifyDraw

/-!
# The NFT of a drop of pictures

What a claim on a drop of pictures asks Metaplex Core to make, as lean-svm runs it:

* `pictureData_run`: the data written for NFT `number` of picture `index` is Core's `CreateV1` of the
  name `<the picture's name> #<number>` and the URI `<the drop's URI prefix><index>.json`.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyPictureMint

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson Hide Built Wrote readBytes_length
  readBytes_eq_of_mem_eq memcpy_ok storeU8_wrote storeU32_wrote writeDigits_spec decimal_length
  u32Bytes_toUInt32 u32Bytes_jso toNat_add_of_lt le32)

/-- `omega`, with the hidden facts named. -/
local syntax "ow" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| ow) => `(tactic| omega)
  | `(tactic| ow $h $hs*) => `(tactic| (have := Hide.out $h; ow $hs*))

/-- Address arithmetic: sums that do not wrap, read as natural numbers. -/
local syntax "aw" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| aw) =>
    `(tactic| (show _ = _; simp only [UInt64.toNat_add, UInt64.toNat_ofNat, offUri, entName]; omega))
  | `(tactic| aw $h $hs*) => `(tactic| (have := Hide.out $h; aw $hs*))

/-- Lengths of the lists built here. -/
local syntax "lw" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| lw) =>
    `(tactic| ((try simp only [List.length_append, List.length_cons, List.length_nil, le32,
        readBytes_length]); omega))
  | `(tactic| lw $h $hs*) => `(tactic| (have := Hide.out $h; lw $hs*))

/-- " #", between a picture's name and the NFT's number. -/
def hashSep : List UInt8 := [0x20, 0x23]

/-- The name of NFT `number` of the picture whose entry is at `e`: the picture's name, " #" and the
number in decimal. -/
def pictureName (s : SvmState) (e : Ptr) (number : Nat) : List UInt8 :=
  s.readBytes (e + entName) (s.readU8 (e + entNameLen)).toNat ++ hashSep ++ decimal number

/-- The URI of an NFT of picture `index` of the drop whose data is at `d`: the drop's URI prefix, the
picture's number in decimal, and ".json". -/
def pictureUri (s : SvmState) (d : Ptr) (index : Nat) : List UInt8 :=
  s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal index ++ dotJson

theorem pictureV1_eq (nb ub dn di : List UInt8) :
    [] ++ [(0 : UInt8)] ++ [0] ++ le32 (nb.length + 2 + dn.length) ++ nb ++ hashSep ++ dn
        ++ le32 (ub.length + di.length + 5) ++ ub ++ di ++ [0x2e, 0x6a, 0x73, 0x6f] ++ [0x6e] ++ [0]
      = createV1 (nb ++ hashSep ++ dn) (ub ++ di ++ dotJson) := by
  simp [createV1, dotJson, hashSep, Nat.add_assoc]
  rw [Nat.add_comm 2 dn.length]

theorem pictureV1_length (nb ub dn di : List UInt8) :
    (createV1 (nb ++ hashSep ++ dn) (ub ++ di ++ dotJson)).length
      = 6 + (nb.length + 2 + dn.length) + 4 + (ub.length + di.length + 5) + 1 := by
  simp [createV1, dotJson, le32, hashSep]
  omega

theorem le16_hash : VerifyCollection.le16 (0x2320 : UInt16).toNat = hashSep := by decide

/-- `pictureData` leaves the model of the other programs as it was. -/
theorem pictureData_handler {data d e index number len : UInt64} {s s' : SvmState}
    (h : pictureData data d e index number s = .ok len s') : s'.cpiHandler = s.cpiHandler := by
  unfold pictureData at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  obtain ⟨scratch, s1, h1, h⟩ := bind_ok h
  have e1 : s1.cpiHandler = s.cpiHandler := by
    simp only [stackAlloc, rawStackAlloc] at h1
    cases h1
    rfl
  obtain ⟨first, s2, hwd, h⟩ := bind_ok h
  have e2 := VerifyFrame.writeDigits_handler _ _ _ _ _ _ _ _ rfl hwd
  obtain ⟨fi, s2b, hwi, h⟩ := bind_ok h
  have e2b := VerifyFrame.writeDigits_handler _ _ _ _ _ _ _ _ rfl hwi
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  obtain ⟨_, s8, h8, h⟩ := bind_ok h
  obtain ⟨_, s9, h9, h⟩ := bind_ok h
  obtain ⟨_, s10, h10, h⟩ := bind_ok h
  obtain ⟨_, s11, h11, h⟩ := bind_ok h
  obtain ⟨_, s12, h12, h⟩ := bind_ok h
  obtain ⟨_, s13, h13, h⟩ := bind_ok h
  obtain ⟨_, s14, h14, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := pure_ok h
  have e7 : s7.cpiHandler = s6.cpiHandler := by
    simp only [storeU16, rawStoreU16] at h7; cases h7; rfl
  rw [VerifyFrame.storeU8_handler h14, VerifyFrame.storeU8_handler h13,
    VerifyFrame.storeU32_handler h12, VerifyFrame.memcpy_handler h11, VerifyFrame.memcpy_handler h10,
    VerifyFrame.storeU32_handler h9, VerifyFrame.memcpy_handler h8, e7, VerifyFrame.memcpy_handler h6,
    VerifyFrame.storeU32_handler h5, VerifyFrame.storeU8_handler h4, VerifyFrame.storeU8_handler h3,
    e2b, e2, e1]

set_option maxHeartbeats 4000000 in
/-- **The data of an NFT of a picture.** For the drop whose data is at `d` and the picture whose entry
is at `e`, with a name of no more than 32 bytes and a URI prefix of no more than 128, the `len ≤ 218`
bytes `pictureData` writes at `data` are exactly Core's `CreateV1` for the name `pictureName` and the
URI `pictureUri`; it takes 48 bytes of stack for the two numbers, and writes nothing but those and the
224 bytes at `data`. The regions read (the drop's first 352 bytes, the picture's 48) are apart from
the 224 written and the 48 of scratch. -/
theorem pictureData_run (data d e index number len : UInt64) (s s' : SvmState)
    (hname : (s.readU8 (e + entNameLen)).toNat ≤ 32)
    (huri : (s.readU8 (d + offUriLen)).toNat ≤ 128)
    (hdata : data.toNat + 224 ≤ 2 ^ 64)
    (hd : d.toNat + 352 ≤ 2 ^ 64) (he : e.toNat + 48 ≤ 2 ^ 64)
    (hsp : 48 ≤ s.stackSp.toNat)
    (hdd : data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat)
    (hde : data.toNat + 224 ≤ e.toNat ∨ e.toNat + 48 ≤ data.toNat)
    (hsd : s.stackSp.toNat ≤ data.toNat ∨ data.toNat + 224 ≤ s.stackSp.toNat - 48)
    (hsdr : s.stackSp.toNat ≤ d.toNat ∨ d.toNat + 352 ≤ s.stackSp.toNat - 48)
    (hser : s.stackSp.toNat ≤ e.toNat ∨ e.toNat + 48 ≤ s.stackSp.toNat - 48)
    (h : pictureData data d e index number s = .ok len s') :
    s'.readBytes data len.toNat =
      createV1 (pictureName s e number.toNat) (pictureUri s d index.toNat) ∧
    len.toNat = (createV1 (pictureName s e number.toNat) (pictureUri s d index.toNat)).length ∧
    len.toNat ≤ 218 ∧
    s'.stackSp = s.stackSp - 48 ∧
    (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) →
      (x.toNat < s.stackSp.toNat - 48 ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  unfold pictureData at h
  obtain ⟨_, _, h1, k1⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  clear h1 h
  obtain ⟨_, _, h1, k2⟩ := bind_ok k1
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  clear h1 k1
  unfold pictureName pictureUri
  generalize hNdef : (s.readU8 (e + entNameLen)).toUInt64 = nameLen at k2
  generalize hUdef : (s.readU8 (d + offUriLen)).toUInt64 = uriLen at k2
  have hN : nameLen.toNat = (s.readU8 (e + entNameLen)).toNat := by
    rw [← hNdef]; exact UInt8.toNat_toUInt64 _
  have hU : uriLen.toNat = (s.readU8 (d + offUriLen)).toNat := by
    rw [← hUdef]; exact UInt8.toNat_toUInt64 _
  rw [← hN] at hname ⊢
  rw [← hU] at huri ⊢
  clear hN hU hNdef hUdef
  -- the scratch buffer and the two numbers
  obtain ⟨scratch, s1, h1, k3⟩ := bind_ok k2
  clear k2
  obtain ⟨hsc, hsp1, hm1, hh1⟩ := stackAlloc_ok (k := 48) h1 (by decide) rfl hsp
  clear h1
  have h20 : (20 : UInt64).toNat = 20 := rfl
  have hsplt := s.stackSp.toNat_lt
  replace hsd : Hide (scratch.toNat + 48 ≤ data.toNat ∨ data.toNat + 224 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hsdr : Hide (scratch.toNat + 48 ≤ d.toNat ∨ d.toNat + 352 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hser : Hide (scratch.toNat + 48 ≤ e.toNat ∨ e.toNat + 48 ≤ scratch.toNat) := by
    show _ ∨ _
    omega
  replace hdd : Hide (data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat) := hdd
  replace hde : Hide (data.toNat + 224 ≤ e.toNat ∨ e.toNat + 48 ≤ data.toNat) := hde
  have hscb : Hide (scratch.toNat + 48 = s.stackSp.toNat ∧ s.stackSp.toNat < 2 ^ 64) := ⟨hsc, hsplt⟩
  clear hsp hsc hsplt
  obtain ⟨first, s2, hwd, k4⟩ := bind_ok k3
  clear k3
  obtain ⟨e1, e2, e3, e4⟩ := writeDigits_spec _ _ _ _ _ (by ow hscb) hwd
  clear hwd
  generalize hnumdef : scratch + first = num at k4 e2
  have hK := decimal_length number.toNat_lt
  have hnum : Hide (num.toNat + (decimal number.toNat).length = scratch.toNat + 20) := by
    show _ = _
    rw [← hnumdef, toNat_add_of_lt _ _ (by ow hscb)]
    omega
  obtain ⟨fi, s2b, hwi, k5⟩ := bind_ok k4
  clear k4
  have hs24 : (scratch + 24).toNat = scratch.toNat + 24 := by aw hscb
  obtain ⟨f1, f2, f3, f4⟩ := writeDigits_spec _ _ _ _ _ (by rw [hs24]; ow hscb) hwi
  clear hwi
  rw [hs24] at f3
  generalize hidxdef : scratch + 24 + fi = idx at k5 f2
  have hKi := decimal_length index.toNat_lt
  have hidx : Hide (idx.toNat + (decimal index.toNat).length = scratch.toNat + 44) := by
    show _ = _
    rw [← hidxdef, toNat_add_of_lt _ _ (by rw [hs24]; ow hscb), hs24]
    omega
  dsimp only at k5
  generalize hdigdef : 20 - first = digits at k5
  generalize hidigdef : 20 - fi = idigits at k5
  have hdig : digits.toNat = (decimal number.toNat).length := by
    rw [← hdigdef, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h20]; omega)), h20]
    omega
  have hidig : idigits.toNat = (decimal index.toNat).length := by
    rw [← hidigdef, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h20]; omega)), h20]
    omega
  clear hnumdef hdigdef hidxdef hidigdef e1 f1 h20
  -- the steps
  obtain ⟨_, s3, h3, k6⟩ := bind_ok k5
  obtain ⟨_, s4, h4, k7⟩ := bind_ok k6
  clear k5 k6
  generalize hntdef : nameLen + 2 + digits = nameTotal at k7
  obtain ⟨_, s5, h5, k8⟩ := bind_ok k7
  obtain ⟨_, s6, h6, k9⟩ := bind_ok k8
  obtain ⟨_, s7, h7, k10⟩ := bind_ok k9
  obtain ⟨_, s8, h8, k11⟩ := bind_ok k10
  clear k7 k8 k9 k10
  generalize hudef : data + 6 + nameTotal = u at k11
  generalize hutdef : uriLen + idigits + 5 = uriTotal at k11
  obtain ⟨_, s9, h9, k12⟩ := bind_ok k11
  obtain ⟨_, s10, h10, k13⟩ := bind_ok k12
  obtain ⟨_, s11, h11, k14⟩ := bind_ok k13
  clear k11 k12 k13
  generalize htdef : u + 4 + uriLen + idigits = t at k14
  obtain ⟨_, s12, h12, k15⟩ := bind_ok k14
  obtain ⟨_, s13, h13, k16⟩ := bind_ok k15
  obtain ⟨_, s14, h14, k17⟩ := bind_ok k16
  obtain ⟨hlen, rfl⟩ := pure_ok k17
  clear k14 k15 k16 k17
  -- where everything is
  have hou : Hide ((d + offUri).toNat = d.toNat + 144) := by aw
  have hen : Hide ((e + entName).toNat = e.toNat + 16) := by aw
  have hnt : Hide (nameTotal.toNat = nameLen.toNat + 2 + (decimal number.toNat).length) := by
    rw [← hntdef]; aw
  have hu : Hide (u.toNat = data.toNat + 8 + nameLen.toNat + (decimal number.toNat).length) := by
    rw [← hudef]; aw hnt
  have hut : Hide (uriTotal.toNat = uriLen.toNat + (decimal index.toNat).length + 5) := by
    rw [← hutdef]; aw
  have ht : Hide (t.toNat = data.toNat + 12 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal index.toNat).length) := by
    rw [← htdef]; aw hu
  have a0 : Hide ((data + 0).toNat = data.toNat) := by aw
  have a1 : Hide ((data + 1).toNat = data.toNat + 1) := by aw
  have a2 : Hide ((data + 2).toNat = data.toNat + 2) := by aw
  have a6 : Hide ((data + 6).toNat = data.toNat + 6) := by aw
  have a6n : Hide ((data + (6 + nameLen)).toNat = data.toNat + 6 + nameLen.toNat) := by aw
  have a8n : Hide ((data + 8 + nameLen).toNat = data.toNat + 8 + nameLen.toNat) := by aw
  have u0 : Hide ((u + 0).toNat = data.toNat + 8 + nameLen.toNat + (decimal number.toNat).length) := by
    aw hu
  have u4 : Hide ((u + 4).toNat
      = data.toNat + 12 + nameLen.toNat + (decimal number.toNat).length) := by
    aw hu
  have u4u : Hide ((u + 4 + uriLen).toNat
      = data.toNat + 12 + nameLen.toNat + (decimal number.toNat).length + uriLen.toNat) := by
    aw hu
  have t0 : Hide ((t + 0).toNat = data.toNat + 12 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal index.toNat).length) := by
    aw ht
  have t4 : Hide ((t + 4).toNat = data.toNat + 16 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal index.toNat).length) := by
    aw ht
  have t5 : Hide ((t + 5).toNat = data.toNat + 17 + nameLen.toNat + (decimal number.toNat).length
      + uriLen.toNat + (decimal index.toNat).length) := by
    aw ht
  have hlenN : len.toNat = 6 + (nameLen.toNat + 2 + (decimal number.toNat).length) + 4
      + (uriLen.toNat + (decimal index.toNat).length + 5) + 1 := by
    rw [← hlen]; aw hnt hut
  clear hntdef hudef hutdef htdef hlen
  -- what is read along the way is what was there at the start
  have hst : ∀ x : UInt64, (x.toNat < scratch.toNat ∨ scratch.toNat + 48 ≤ x.toNat) →
      s2b.mem x = s.mem x := by
    intro x hx
    rw [f3 x (by omega), e3 x (by omega), hm1]
  have hdrop : ∀ w : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → w.mem x = s2b.mem x) →
      ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 352 → w.mem x = s.mem x := by
    intro w hw x hx1 hx2
    rw [hw x (by ow hdd), hst x (by ow hsdr)]
  have hpic : ∀ w : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → w.mem x = s2b.mem x) →
      ∀ x : UInt64, e.toNat ≤ x.toNat → x.toNat < e.toNat + 48 → w.mem x = s.mem x := by
    intro w hw x hx1 hx2
    rw [hw x (by ow hde), hst x (by ow hser)]
  have hdigs : ∀ w : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → w.mem x = s2b.mem x) →
      w.readBytes num digits.toNat = decimal number.toNat := by
    intro w hw
    rw [hdig]
    have e2' : s2b.readBytes num (decimal number.toNat).length = decimal number.toNat := by
      refine Eq.trans ?_ e2
      exact readBytes_eq_of_mem_eq (by ow hnum hscb) fun x x1 x2 => f3 x (by ow hnum)
    refine Eq.trans ?_ e2'
    exact readBytes_eq_of_mem_eq (by ow hnum hscb) fun x _ _ => hw x (by ow hnum hsd)
  have hidigs : ∀ w : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → w.mem x = s2b.mem x) →
      w.readBytes idx idigits.toNat = decimal index.toNat := by
    intro w hw
    rw [hidig]
    refine Eq.trans ?_ f2
    exact readBytes_eq_of_mem_eq (by ow hidx hscb) fun x _ _ => hw x (by ow hidx hsd)
  have hnameb : ∀ w : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → w.mem x = s2b.mem x) →
      w.readBytes (e + entName) nameLen.toNat = s.readBytes (e + entName) nameLen.toNat :=
    fun w hw => readBytes_eq_of_mem_eq (by ow hen) fun x _ _ => hpic w hw x (by ow hen) (by ow hen)
  have hurib : ∀ w : SvmState,
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) → w.mem x = s2b.mem x) →
      w.readBytes (d + offUri) uriLen.toNat = s.readBytes (d + offUri) uriLen.toNat :=
    fun w hw => readBytes_eq_of_mem_eq (by ow hou) fun x _ _ => hdrop w hw x (by ow hou) (by ow hou)
  -- the bytes, in the order they are written
  have B2 := Built.start s2b data 224
  have B3 := B2.extend (storeU8_wrote h3) (by lw a0) (by lw)
  have B4 := B3.extend (storeU8_wrote h4) (by lw a1) (by lw)
  have W5 := storeU32_wrote h5 (by ow a2)
  rw [u32Bytes_toUInt32, hnt.out] at W5
  have B5 := B4.extend W5 (by lw a2) (by lw)
  have W6 := memcpy_ok h6 (by ow a6) (by ow hen) (by ow a6 hen hde)
  rw [hnameb s5 B5.frame] at W6
  have B6 := B5.extend W6 (by lw a6) (by lw)
  have W7 := VerifyCollection.storeU16_wrote h7 (by ow a6n)
  rw [le16_hash] at W7
  have B7 := B6.extend W7 (by lw a6n) (by simp only [hashSep]; lw)
  have W8 := memcpy_ok h8 (by ow a8n) (by ow hnum hscb) (by ow a8n hnum hsd)
  rw [hdigs s7 B7.frame] at W8
  have B8 := B7.extend W8 (by simp only [hashSep]; lw a8n) (by simp only [hashSep]; lw)
  have W9 := storeU32_wrote h9 (by ow u0)
  rw [u32Bytes_toUInt32, hut.out] at W9
  have B9 := B8.extend W9 (by simp only [hashSep]; lw u0) (by simp only [hashSep]; lw)
  have W10 := memcpy_ok h10 (by ow u4) (by ow hou) (by ow u4 hou hdd)
  rw [hurib s9 B9.frame] at W10
  have B10 := B9.extend W10 (by simp only [hashSep]; lw u4) (by simp only [hashSep]; lw)
  have W11 := memcpy_ok h11 (by ow u4u) (by ow hidx hscb) (by ow u4u hidx hsd)
  rw [hidigs s10 B10.frame] at W11
  have B11 := B10.extend W11 (by simp only [hashSep]; lw u4u) (by simp only [hashSep]; lw)
  have W12 := storeU32_wrote h12 (by ow t0)
  rw [u32Bytes_jso] at W12
  have B12 := B11.extend W12 (by simp only [hashSep]; lw t0) (by simp only [hashSep]; lw)
  have B13 := B12.extend (storeU8_wrote h13) (by simp only [hashSep]; lw t4) (by simp only [hashSep]; lw)
  have B14 := B13.extend (storeU8_wrote h14) (by simp only [hashSep]; lw t5) (by simp only [hashSep]; lw)
  have key := pictureV1_eq (s.readBytes (e + entName) nameLen.toNat)
    (s.readBytes (d + offUri) uriLen.toNat) (decimal number.toNat) (decimal index.toNat)
  rw [readBytes_length, readBytes_length] at key
  rw [key] at B14
  have hcl : len.toNat = (createV1
      (s.readBytes (e + entName) nameLen.toNat ++ hashSep ++ decimal number.toNat)
      (s.readBytes (d + offUri) uriLen.toNat ++ decimal index.toNat ++ dotJson)).length := by
    rw [pictureV1_length, readBytes_length, readBytes_length, hlenN]
  refine ⟨?_, hcl, by omega, ?_, ?_⟩
  · rw [hcl]; exact B14.bytes
  · rw [B14.sp, f4, e4, hsp1]
    apply UInt64.toNat_inj.mp
    have h48 : (48 : UInt64).toNat = 48 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h48]; ow hscb)), h48]
    ow hscb
  · intro x hx1 hx2
    rw [B14.frame x hx1, hst x (by ow hscb)]

/-- `drawPicture` leaves the model of the other programs as it was. -/
theorem drawPicture_handler {p d dropKey hash minted i : UInt64} {s s' : SvmState}
    (h : drawPicture p d dropKey hash minted s = .ok i s') (hsp : 88 ≤ s.stackSp.toNat)
    (hp : s.stackSp.toNat ≤ p.toNat) (hpe : p.toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hd : s.stackSp.toNat ≤ d.toNat) (hde : d.toNat + 560 ≤ 2 ^ 64) :
    s'.cpiHandler = s.cpiHandler :=
  (VerifyDraw.drawPicture_ok h hsp hp hpe hd hde).2.2.2.2.2.1

set_option maxHeartbeats 4000000 in
/-- **The data of an NFT of a drop of pictures, drawn.** `pictureCreateData`, at a stack pointer that
is `data`, with the drop's data at `d` and the pictures account's at `p` above the 224 bytes at
`data`: the draw took a picture `i` below the drop's count that had some left and counted it (its
minted count one more), and the bytes written at `data` are Core's `CreateV1` of that picture's name,
" #" and `number`, and of the drop's URI prefix, `i` and ".json", all as `s` has them. It takes 136
bytes of stack (88 for the draw, 48 for the two numbers), and writes nothing else but the 224 bytes at
`data` and the 4 bytes of the picture's minted count. -/
theorem pictureCreateData_run {data d dropKey : Ptr} {pp : Pictures} {number len : UInt64}
    {s s' : SvmState} (h : pictureCreateData data d dropKey pp number s = .ok len s')
    (hsd : s.stackSp = data) (hsp : 136 ≤ s.stackSp.toNat)
    (hpd : data.toNat + 224 ≤ (AccountView.dataPtr pp.pics).toNat)
    (hpe : (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hdd : data.toNat + 224 ≤ d.toNat) (hde : d.toNat + 560 ≤ 2 ^ 64)
    (hdp : d.toNat + 560 ≤ (AccountView.dataPtr pp.pics).toNat)
    (hnames : ∀ j : Nat, j < (s.readU8 (d + offPictures)).toNat →
      (s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
        + entNameLen)).toNat ≤ 32)
    (huri : (s.readU8 (d + offUriLen)).toNat ≤ 128) :
    ∃ i : UInt64,
      let e := AccountView.dataPtr pp.pics + picHeader + picEntry * i
      (number - 1) < s.readU64 (d + offCap) ∧
      i.toNat < (s.readU8 (d + offPictures)).toNat ∧
      0 < VerifyDraw.leftOf s e ∧
      s'.readU32 (e + entMinted) = s.readU32 (e + entMinted) + 1 ∧
      s'.readBytes data len.toNat = createV1 (pictureName s e number.toNat) (pictureUri s d i.toNat) ∧
      len.toNat = (createV1 (pictureName s e number.toNat) (pictureUri s d i.toNat)).length ∧
      len.toNat ≤ 218 ∧
      s'.stackSp.toNat + 136 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
      ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 136 ∨ s.stackSp.toNat + 224 ≤ x.toNat) →
        (x.toNat < e.toNat + 4 ∨ e.toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x := by
  unfold pictureCreateData at h
  obtain ⟨i, s1, hdraw, h⟩ := bind_ok h
  have hlt := s.stackSp.toNat_lt
  obtain ⟨hmin, hi, hpos, hup, hsp1, hh1, hfr1⟩ := VerifyDraw.drawPicture_ok hdraw (by omega)
    (by rw [hsd]; omega) hpe (by rw [hsd]; omega) hde
  have hN := (s.readU8 (d + offPictures)).toNat_lt
  have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat (by omega) hpe
  rw [UInt64.ofNat_toNat] at ei
  have hdat := data.toNat_lt
  have hsdN : s.stackSp.toNat = data.toNat := by rw [hsd]
  -- the reads of the name and the URI, after the draw, are of `s`
  have eN : ((AccountView.dataPtr pp.pics + picHeader + picEntry * i) + entNameLen).toNat = (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 8 :=
    VerifyNames.toNat_add_ofNat _ 8 (by omega)
  have hnm : s1.readU8 ((AccountView.dataPtr pp.pics + picHeader + picEntry * i) + entNameLen) = s.readU8 ((AccountView.dataPtr pp.pics + picHeader + picEntry * i) + entNameLen) :=
    hfr1 _ (Or.inr (by omega)) (Or.inr (by omega))
  have hur : s1.readU8 (d + offUriLen) = s.readU8 (d + offUriLen) := by
    have e10 : (d + offUriLen).toNat = d.toNat + 10 := by show (d + 10).toNat = _; aw
    exact hfr1 _ (Or.inr (by omega)) (Or.inl (by omega))
  have hnames' := hnames i.toNat hi
  rw [UInt64.ofNat_toNat] at hnames'
  have hs1N : s1.stackSp.toNat + 88 = data.toNat := by omega
  obtain ⟨hb, hl, hl218, hsp2, hfr2⟩ := pictureData_run data d (AccountView.dataPtr pp.pics + picHeader + picEntry * i) i number len s1 s'
    (by rw [hnm]; exact hnames') (by rw [hur]; exact huri) (by omega) (by omega) (by omega)
    (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) h
  have hh2 := pictureData_handler h
  have eD : ((AccountView.dataPtr pp.pics + picHeader + picEntry * i) + entName).toNat = (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 16 :=
    VerifyNames.toNat_add_ofNat _ 16 (by omega)
  have eM : ((AccountView.dataPtr pp.pics + picHeader + picEntry * i) + entMinted).toNat = (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 4 :=
    VerifyNames.toNat_add_ofNat _ 4 (by omega)
  have eU : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
  have hnameEq : pictureName s1 (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat = pictureName s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat := by
    unfold pictureName
    rw [hnm]
    congr 2
    exact readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
      hfr1 x (Or.inr (by omega)) (Or.inr (by omega))
  have huriEq : pictureUri s1 d i.toNat = pictureUri s d i.toNat := by
    unfold pictureUri
    rw [hur]
    congr 2
    exact readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
      hfr1 x (Or.inr (by omega)) (Or.inl (by omega))
  rw [hnameEq, huriEq] at hb hl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have hsp2N : s'.stackSp.toNat + 48 = s1.stackSp.toNat := by
    rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h48]; omega)), h48]
    omega
  refine ⟨i, hmin, hi, hpos, ?_, hb, hl, hl218, by omega, hh2.trans hh1, fun x hx1 hx2 => ?_⟩
  · rw [← hup]
    exact readU32_congr (by omega) fun x x1 x2 =>
      hfr2 x (Or.inr (by omega)) (Or.inr (by omega))
  · rcases hx1 with hx1 | hx1
    · rw [hfr2 x (Or.inl (by omega)) (Or.inl (by omega)), hfr1 x (Or.inl (by omega)) hx2]
    · rw [hfr2 x (Or.inr (by omega)) (Or.inr (by omega)), hfr1 x (Or.inr (by omega)) hx2]

end LeanDrop.VerifyPictureMint
