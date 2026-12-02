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

/-- Address arithmetic as `LeanDrop.VerifyFrame` does it. -/
local macro "aw'" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

set_option maxHeartbeats 4000000 in
/-- **Minting an NFT of a drop of pictures, up to its call.** `mint` on a drop of pictures
(`pp.count ≠ 0`), its pictures account's data at `p` and the drop's at `d`, both above the stack,
the drop's below the pictures account's, the URI prefix no longer than a drop opens with and every
picture's name no longer than 32 bytes: it drew a picture `i` below the drop's count that had some
left, with `number - 1` below the cap, and counted it; it made its call to Core (`coreCreateSigned`)
from a state `u` with the six accounts at `accs` and, 184 bytes above them, the data of Core's
`CreateV1` for the name `pictureName` (the picture's name, " #", `number`) and the URI `pictureUri`
(the drop's URI prefix, `i`, ".json"), and then the check of what Core made. It took 408 bytes of
stack to the call (224 for the data, 88 for the draw, 48 for the two numbers, 48 for the accounts):
112 more than on a drop with none. From the stack pointer up, `u` is as `t` but for the 4 bytes of
the picture's minted count. -/
theorem mint_run_pics {c : ClaimAccounts} {pp : Pictures} {number : UInt64} {t s' : SvmState}
    (h : VerifyFrame.mint c pp number t = .ok () s') (hpp : pp.count ≠ 0)
    (huri : (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128)
    (hsp : 408 ≤ t.stackSp.toNat)
    (hd : t.stackSp.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ (AccountView.dataPtr pp.pics).toNat)
    (hpe : (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hnames : ∀ j : Nat, j < (t.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat →
      (t.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
        + entNameLen)).toNat ≤ 32) :
    ∃ (u v : SvmState) (accs data dataLen i : UInt64),
      let e := AccountView.dataPtr pp.pics + picHeader + picEntry * i
      (number - 1) < t.readU64 (AccountView.dataPtr c.drop + offCap) ∧
      i.toNat < (t.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat ∧
      0 < VerifyDraw.leftOf t e ∧
      u.readU32 (e + entMinted) = t.readU32 (e + entMinted) + 1 ∧
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (t.readU8 (AccountView.dataPtr c.drop + offBump)) u = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      u.stackSp.toNat + 408 = t.stackSp.toNat ∧ accs.toNat = u.stackSp.toNat ∧
      (∀ y : UInt64, t.stackSp.toNat ≤ y.toNat →
        (y.toNat < e.toNat + 4 ∨ e.toNat + 8 ≤ y.toNat) → u.mem y = t.mem y) ∧
      u.readU64 (accs + 0) = c.coreProg ∧ u.readU64 (accs + 8) = c.asset ∧
      u.readU64 (accs + 16) = c.collection ∧ u.readU64 (accs + 24) = c.auth ∧
      u.readU64 (accs + 32) = c.buyer ∧ u.readU64 (accs + 40) = c.sysProg ∧
      u.readBytes data dataLen.toNat = createV1 (pictureName t e number.toNat)
        (pictureUri t (AccountView.dataPtr c.drop) i.toNat) ∧
      u.cpiHandler = t.cpiHandler ∧ accs.toNat + 184 = data.toNat ∧ dataLen.toNat ≤ 218 := by
  unfold VerifyFrame.mint at h
  obtain ⟨bump, t0, h0, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  clear h0
  have hlt := t.stackSp.toNat_lt
  -- the 224 bytes of the instruction's data
  obtain ⟨data, t1, ha, h⟩ := bind_ok h
  obtain ⟨hdata, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 224) ha (by decide) rfl (by omega)
  clear ha
  obtain ⟨kb, t1', hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk
  clear hk
  dsimp only at h
  rw [if_neg (by simpa using hpp)] at h
  obtain ⟨dataLen, t2, hcd, h⟩ := bind_ok h
  have hmemr : ∀ a : UInt64, t1.readU8 a = t.readU8 a := fun a => by
    show t1.mem a = t.mem a; rw [hmem1]
  have hmemb : ∀ (a : UInt64) (k : Nat), t1.readBytes a k = t.readBytes a k :=
    fun a k => VerifyNames.readBytes_congr fun i _ => by rw [hmem1]
  have hmem32 : ∀ a : UInt64, t1.readU32 a = t.readU32 a := fun a => by
    simp only [SvmState.readU32, SvmState.readU8, hmem1]
  have hmem64 : ∀ a : UInt64, t1.readU64 a = t.readU64 a := fun a => by
    simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8, hmem1]
  obtain ⟨i, hmin, hi, hpos, hup, hb, hl, hl218, hsp2, hh2, hfr2⟩ := pictureCreateData_run hcd
    hsp1 (by rw [hsp1]; omega) (by omega) hpe (by omega) (by omega) hd.2
    (fun j hj => by rw [hmemr]; rw [hmemr] at hj; exact hnames j hj) (by rw [hmemr]; exact huri)
  simp only [hmemr, hmem32, hmem64] at hmin hi hpos hup hb hl
  rw [show VerifyDraw.leftOf t1 = VerifyDraw.leftOf t from by
    funext e; unfold VerifyDraw.leftOf; rw [hmem32, hmem32]] at hpos
  rw [show pictureName t1 = pictureName t from by
      funext e n; unfold pictureName; rw [hmemr, hmemb],
    show pictureUri t1 = pictureUri t from by
      funext dd n; unfold pictureUri; rw [hmemr, hmemb]] at hb hl
  clear hcd
  rw [hsp1] at hsp2 hfr2
  have hN := (t.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat_lt
  have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat (by omega) hpe
  rw [UInt64.ofNat_toNat] at ei
  -- the six accounts
  obtain ⟨accs, t3, ha3, h⟩ := bind_ok h
  obtain ⟨haccs, hsp3, hmem3, hh3⟩ := stackAlloc_ok (k := 48) ha3 (by decide) rfl (by omega)
  clear ha3
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, u5, w4, h⟩ := bind_ok h
  obtain ⟨_, u6, w5, h⟩ := bind_ok h
  have hA : accs.toNat + 408 = t.stackSp.toNat := by omega
  have hA2 : accs.toNat + 48 ≤ 2 ^ 64 := by omega
  have T5 : Touch u5 u6 (accs.toNat + 40) (accs.toNat + 48) := storeU64_touch w5 (by aw') (by aw') hA2
  have T4 : Touch u4 u6 (accs.toNat + 32) (accs.toNat + 48) :=
    (storeU64_touch w4 (by aw') (by aw') hA2).trans (T5.mono (by omega) (by omega))
  have T3 : Touch u3 u6 (accs.toNat + 24) (accs.toNat + 48) :=
    (storeU64_touch w3 (by aw') (by aw') hA2).trans (T4.mono (by omega) (by omega))
  have T2 : Touch u2 u6 (accs.toNat + 16) (accs.toNat + 48) :=
    (storeU64_touch w2 (by aw') (by aw') hA2).trans (T3.mono (by omega) (by omega))
  have T1 : Touch u1 u6 (accs.toNat + 8) (accs.toNat + 48) :=
    (storeU64_touch w1 (by aw') (by aw') hA2).trans (T2.mono (by omega) (by omega))
  have T0 : Touch t3 u6 accs.toNat (accs.toNat + 48) :=
    (storeU64_touch w0 (by aw') (by aw') hA2).trans (T1.mono (by omega) (by omega))
  have r0 : u6.readU64 (accs + 0) = c.coreProg :=
    (T1.readU64 (a := accs + 0) (by aw') (by aw')).trans (storeU64_read w0 (by aw'))
  have r1 : u6.readU64 (accs + 8) = c.asset :=
    (T2.readU64 (a := accs + 8) (by aw') (by aw')).trans (storeU64_read w1 (by aw'))
  have r2 : u6.readU64 (accs + 16) = c.collection :=
    (T3.readU64 (a := accs + 16) (by aw') (by aw')).trans (storeU64_read w2 (by aw'))
  have r3 : u6.readU64 (accs + 24) = c.auth :=
    (T4.readU64 (a := accs + 24) (by aw') (by aw')).trans (storeU64_read w3 (by aw'))
  have r4 : u6.readU64 (accs + 32) = c.buyer :=
    (T5.readU64 (a := accs + 32) (by aw') (by aw')).trans (storeU64_read w4 (by aw'))
  have r5 : u6.readU64 (accs + 40) = c.sysProg := storeU64_read w5 (by aw')
  clear w0 w1 w2 w3 w4 w5 T1 T2 T3 T4 T5
  have hsp6 : u6.stackSp.toNat = accs.toNat := by rw [T0.sp, hsp3]
  -- from the stack pointer up, only the drawn picture's count changed
  have hup6 : ∀ y : UInt64, t.stackSp.toNat ≤ y.toNat →
      (y.toNat < (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 4 ∨
        (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 8 ≤ y.toNat) →
      u6.mem y = t.mem y := by
    intro y hy hy2
    rw [T0.frame y (by omega), hmem3, hfr2 y (Or.inr (by omega)) hy2, hmem1]
  have eM : (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted).toNat
      = (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 4 :=
    VerifyNames.toNat_add_ofNat _ 4 (by omega)
  have hupM : u6.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)
      = t.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted) + 1 := by
    rw [← hup]
    exact readU32_congr (by omega) fun x x1 x2 => by
      rw [T0.frame x (by omega), hmem3]
  have hbytes' : u6.readBytes data dataLen.toNat = createV1
      (pictureName t (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat)
      (pictureUri t (AccountView.dataPtr c.drop) i.toNat) := by
    rw [← hb]
    exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
      (T0.frame x (by omega)).trans (by rw [hmem3])
  obtain ⟨_, v, hcall, hchk⟩ := bind_ok h
  exact ⟨u6, v, accs, data, dataLen, i, hmin, hi, hpos, hupM, hcall, hchk, by omega, hsp6.symm, hup6,
    r0, r1, r2, r3, r4, r5, hbytes', T0.handler.trans (hh3.trans (hh2.trans hh1)), by omega, hl218⟩

/-- **Minting an NFT of a drop of pictures keeps every byte above the stack that is clear of the six
accounts Core is given**, but the 4 bytes of the minted count of the picture it drew, `i`. As
`LeanDrop.VerifyFrame.mint_keeps`, with what `mint_run_pics` assumes, and the six accounts' entries
before the pictures account's data. -/
theorem mint_keeps_pics {c : ClaimAccounts} {pp : Pictures} {number : UInt64} {t s' : SvmState}
    (h : VerifyFrame.mint c pp number t = .ok () s') (hpp : pp.count ≠ 0)
    (huri : (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128)
    (hsp : 1000 ≤ t.stackSp.toNat)
    (hd : t.stackSp.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ (AccountView.dataPtr pp.pics).toNat)
    (hpe : (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hnames : ∀ j : Nat, j < (t.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat →
      (t.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
        + entNameLen)).toNat ≤ 32)
    (hbelow : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      A.toNat + 88 ≤ (AccountView.dataPtr pp.pics).toNat) :
    ∃ i : UInt64, i.toNat < (t.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat ∧
      ∀ x : UInt64, t.stackSp.toNat ≤ x.toNat →
      (x.toNat < (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 4 ∨
        (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 8 ≤ x.toNat) →
      (∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
        VerifyFrame.Clear t 0 t.stackSp.toNat A x) →
      s'.mem x = t.mem x := by
  obtain ⟨u6, v, accs, data, dataLen, i, -, hi, -, -, h, hchk, hsp6', hsp6, hup, r0, r1, r2, r3, r4, r5,
    -⟩ := mint_run_pics h hpp huri (by omega) hd hpe hnames
  refine ⟨i, hi, fun x hx hx2 hclear => ?_⟩
  have k0 := hclear c.coreProg (by simp)
  have k1 := hclear c.asset (by simp)
  have k2 := hclear c.collection (by simp)
  have k3 := hclear c.auth (by simp)
  have k4 := hclear c.buyer (by simp)
  have k5 := hclear c.sysProg (by simp)
  clear hclear
  replace hsp6 := hsp6.symm
  have hN := (t.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat_lt
  have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat (by omega) hpe
  rw [UInt64.ofNat_toNat] at ei
  obtain ⟨hspv, -⟩ := VerifyFrame.coreCreateSigned_took h (by rw [hsp6]; omega)
  obtain ⟨hsps, -, hfrs⟩ := VerifyMinted.checkMinted_frame hchk (by omega)
  refine (hfrs x (by omega)).trans ?_
  have hlen : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      t.stackSp.toNat ≤ A.toNat + 80 → A.toNat + 88 ≤ 2 ^ 64 →
      u6.readU64 (A + ABI.accDataLenOffset) = t.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA h1 h2
    have hb := hbelow A hA
    have eA : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by show (A + 80).toNat = _; aw'
    exact readU64_congr (by omega) fun y hy1 hy2 => by
      rw [eA] at hy1 hy2
      exact hup y (by omega) (Or.inl (by omega))
  refine (VerifyFrame.coreCreateSigned_keeps h (by rw [hsp6]; omega) x (by rw [hsp6]; omega) ?_).trans
    (hup x hx hx2)
  intro k hk
  rw [hsp6]
  have key : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      VerifyFrame.Clear t 0 t.stackSp.toNat A x →
      VerifyFrame.Clear u6 (accs.toNat - 576) accs.toNat A x := by
    intro A hA hA'
    have h1 := hA'.entry
    have h2 := hA'.nowrap
    exact hA'.of_len (hlen A hA (by omega) (by omega)) (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0]; exact key _ (by simp) k0
  · rw [r1]; exact key _ (by simp) k1
  · rw [r2]; exact key _ (by simp) k2
  · rw [r3]; exact key _ (by simp) k3
  · rw [r4]; exact key _ (by simp) k4
  · rw [r5]; exact key _ (by simp) k5

open LeanDrop.VerifyFrame (Layout SystemModelled) in
set_option maxHeartbeats 4000000 in
/-- **`payAndMint` on a drop of pictures, around its call to Core**, as
`LeanDrop.VerifyFrame.payAndMint_call_of_layout` is on a drop with none, with what `mint_run_pics`
assumes of the state `s` it begins in, and the accounts it pays before the pictures account's data:
it drew a picture `i` of the drop's that had some left, and counted it; the call is made from `w`
with Core's `CreateV1` of `pictureName` and `pictureUri` at `data`, read in `s`; it took at most 1408
bytes of stack to the call; and above the stack `w` differs from `s` only in the lamports of the
buyer, the treasuries and the asset, and in the 4 bytes of the picture's minted count. -/
theorem payAndMint_call_pics {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count ≠ 0) (L : Layout s c sp)
    (hroom : 1992 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (huri : (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128)
    (hm : (IsSystem s (AccountView.keyPtr c.sysProg) ∧ SystemModelled s) ∨
      (price = 0 ∧ s.readU64 (c.asset + ABI.accLamportsOffset) = 0))
    (hdp : (AccountView.dataPtr c.drop).toNat + 560 ≤ (AccountView.dataPtr pp.pics).toNat)
    (hpay : ∀ A ∈ [c.buyer, c.treasury, sp.t2, sp.t3, sp.t4, c.asset],
      A.toNat + 80 ≤ (AccountView.dataPtr pp.pics).toNat)
    (hpe : (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 ≤ 2 ^ 64)
    (hnames : ∀ j : Nat, j < (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat →
      (s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
        + entNameLen)).toNat ≤ 32) :
    ∃ (w v : SvmState) (accs data dataLen i : UInt64),
      let e := AccountView.dataPtr pp.pics + picHeader + picEntry * i
      (number - 1) < s.readU64 (AccountView.dataPtr c.drop + offCap) ∧
      i.toNat < (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat ∧
      0 < VerifyDraw.leftOf s e ∧
      w.readU32 (e + entMinted) = s.readU32 (e + entMinted) + 1 ∧
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) w = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      w.cpiHandler = s.cpiHandler ∧ 584 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ w.stackSp.toNat + 1408 ∧
      w.stackSp.toNat ≤ data.toNat ∧ data.toNat + 224 ≤ c.buyer.toNat ∧ dataLen.toNat ≤ 218 ∧
      w.readU64 (accs + 0) = c.coreProg ∧ w.readU64 (accs + 8) = c.asset ∧
      w.readU64 (accs + 16) = c.collection ∧ w.readU64 (accs + 24) = c.auth ∧
      w.readU64 (accs + 32) = c.buyer ∧ w.readU64 (accs + 40) = c.sysProg ∧
      w.readBytes data dataLen.toNat = createV1 (pictureName s e number.toNat)
        (pictureUri s (AccountView.dataPtr c.drop) i.toNat) ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) →
        (x.toNat < e.toNat + 4 ∨ e.toNat + 8 ≤ x.toNat) → w.mem x = s.mem x) := by
  have L' := L
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L'
  have hlt := c.auth.toNat_lt
  have q1 := hpay c.buyer (by simp)
  have q2 := hpay c.treasury (by simp)
  have q3 := hpay sp.t2 (by simp)
  have q4 := hpay sp.t3 (by simp)
  have q5 := hpay sp.t4 (by simp)
  have q6 := hpay c.asset (by simp)
  -- the payments and the sweep, if there are any
  obtain ⟨t0, hmint, hsp1, hsp2, hh0, hfr0⟩ : ∃ t0 : SvmState, VerifyFrame.mint c pp number t0 = .ok () s' ∧
      t0.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t0.stackSp.toNat + 1000 ∧
      t0.cpiHandler = s.cpiHandler ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t0.mem x = s.mem x := by
    rcases hm with ⟨hsys, hmodel⟩ | ⟨rfl, hnone⟩
    · obtain ⟨t0, hmint, hsp1, hsp2, -, hh, hfr⟩ :=
        VerifyFrame.payAndMint_to_mint h L (by omega) hstack hsys hmodel
      exact ⟨t0, hmint, hsp1, hsp2, hh, hfr⟩
    · rw [VerifyFrame.payAndMint_free_eq_mint hnone] at h
      exact ⟨s, h, Nat.le_refl _, by omega, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have hd := VerifyFrame.dataPtr_toNat (A := c.drop) (by omega)
  have hdrop : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      t0.mem x = s.mem x := fun x h1 h2 =>
    hfr0 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpics : ∀ x : UInt64, (AccountView.dataPtr pp.pics).toNat ≤ x.toNat → t0.mem x = s.mem x :=
    fun x h1 => hfr0 x (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw'
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw'
  have e8 : (AccountView.dataPtr c.drop + offBump).toNat = c.drop.toNat + 96 := by
    show (c.drop + 88 + 8).toNat = _; aw'
  have e553 : (AccountView.dataPtr c.drop + offPictures).toNat = c.drop.toNat + 641 := by
    show (c.drop + 88 + 553).toNat = _; aw'
  have e16 : (AccountView.dataPtr c.drop + offCap).toNat = c.drop.toNat + 104 := by
    show (c.drop + 88 + 16).toNat = _; aw'
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  have r8 : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hdrop _ (by omega) (by omega)
  have rN : t0.readU8 (AccountView.dataPtr c.drop + offPictures)
      = s.readU8 (AccountView.dataPtr c.drop + offPictures) := hdrop _ (by omega) (by omega)
  have rC : t0.readU64 (AccountView.dataPtr c.drop + offCap)
      = s.readU64 (AccountView.dataPtr c.drop + offCap) :=
    readU64_congr (by omega) fun x h1 h2 => hdrop x (by omega) (by omega)
  -- what is read of the pictures account is as it was
  have hentry : ∀ (j : Nat), j < 256 → ∀ (o : Nat), o + 4 ≤ 48 →
      t0.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j + UInt64.ofNat o)
        = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
          + UInt64.ofNat o) := by
    intro j hj o ho
    have ej := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) j hj hpe
    have eo := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader
      + picEntry * UInt64.ofNat j) o (by omega)
    exact readU32_congr (by omega) fun x x1 x2 => hpics x (by omega)
  have hentry8 : ∀ (j : Nat), j < 256 → ∀ (o : Nat), o < 48 →
      t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j + UInt64.ofNat o)
        = s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
          + UInt64.ofNat o) := by
    intro j hj o ho
    have ej := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) j hj hpe
    have eo := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader
      + picEntry * UInt64.ofNat j) o (by omega)
    exact hpics _ (by omega)
  have hN8 := (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat_lt
  obtain ⟨w, v, accs, data, dataLen, i, hmin, hi, hpos, hup, hcall, hchk, hsw, hacc, hupw, r0, r1, r2,
    r3, r4, r5, hbytes, hhw, hdata, hdl⟩ := mint_run_pics hmint hpp (by rw [r10]; exact huri)
    (by omega) ⟨by omega, hdp⟩ hpe (fun j hj => by
      rw [rN] at hj
      have := hentry8 j (by omega) 8 (by omega)
      rw [show (UInt64.ofNat 8 : UInt64) = entNameLen from rfl] at this
      rw [this]; exact hnames j hj)
  rw [rN] at hi
  rw [rC] at hmin
  rw [r8] at hcall
  have hi256 : i.toNat < 256 := by omega
  have hiof : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  have hleft : VerifyDraw.leftOf t0 (AccountView.dataPtr pp.pics + picHeader + picEntry * i)
      = VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) := by
    unfold VerifyDraw.leftOf
    have a0 := hentry i.toNat hi256 0 (by omega)
    have a4 := hentry i.toNat hi256 4 (by omega)
    rw [hiof] at a0 a4
    rw [show (entSupply : UInt64) = UInt64.ofNat 0 from rfl, show (entMinted : UInt64) = UInt64.ofNat 4 from rfl,
      a0, a4]
  rw [hleft] at hpos
  have hmin4 : t0.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)
      = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted) := by
    have a4 := hentry i.toNat hi256 4 (by omega)
    rw [hiof] at a4; exact a4
  rw [hmin4] at hup
  have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat hi256 hpe
  rw [hiof] at ei
  have hnameEq : pictureName t0 (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat
      = pictureName s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat := by
    unfold pictureName
    have eN := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 8
      (by omega)
    have eD := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 16
      (by omega)
    have hb8 : t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8)
        = s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8) :=
      hpics _ (by omega)
    have hbn : ∀ k : Nat, k ≤ 32 →
        t0.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16) k
          = s.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16) k :=
      fun k hk => readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => hpics x (by omega)
    have hn32 := hnames i.toNat hi
    rw [hiof] at hn32
    show t0.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16)
        (t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8)).toNat
        ++ hashSep ++ decimal number.toNat
      = s.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16)
        (s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8)).toNat
        ++ hashSep ++ decimal number.toNat
    rw [hb8, hbn _ (by exact hn32)]
  have huriEq : pictureUri t0 (AccountView.dataPtr c.drop) i.toNat
      = pictureUri s (AccountView.dataPtr c.drop) i.toNat := by
    unfold pictureUri
    have hbu : t0.readBytes (AccountView.dataPtr c.drop + offUri)
          (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat
        = s.readBytes (AccountView.dataPtr c.drop + offUri)
          (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat :=
      readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => hdrop x (by omega) (by omega)
    rw [r10, hbu]
  rw [hnameEq, huriEq] at hbytes
  refine ⟨w, v, accs, data, dataLen, i, hmin, hi, hpos, hup, hcall, hchk, hhw.trans hh0, by omega,
    by omega, by omega, by omega, by omega, hdl, r0, r1, r2, r3, r4, r5, hbytes,
    fun x hx g1 g2 g3 g4 g5 g6 g7 => (hupw x (by omega) g7).trans (hfr0 x hx g1 g2 g3 g4 g5 g6)⟩

/-- Where a drop of pictures' pictures account is, beside a claim's accounts: its data after the
drop's, after the accounts the claim pays, and with room for its entries; and the names of its
pictures no longer than 32 bytes, as every picture added has (`LeanDrop.VerifyAddPictures.Added`). -/
structure PicsSetting (s : SvmState) (c : ClaimAccounts) (sp : Splits) (pics : AccountView) :
    Prop where
  apart : (AccountView.dataPtr c.drop).toNat + 560 ≤ (AccountView.dataPtr pics).toNat
  payees : ∀ A ∈ [c.buyer, c.treasury, sp.t2, sp.t3, sp.t4, c.asset],
    A.toNat + 80 ≤ (AccountView.dataPtr pics).toNat
  fits : (AccountView.dataPtr pics).toNat + 64 + 48 * 256 ≤ 2 ^ 64
  names : ∀ j : Nat, j < (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat →
    (s.readU8 (AccountView.dataPtr pics + picHeader + picEntry * UInt64.ofNat j
      + entNameLen)).toNat ≤ 32
  /-- and past all that Core may write of the six accounts a claim gives it -/
  clear : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
    A.toNat + 88 + (s.readU64 (A + ABI.accDataLenOffset)).toNat + 10240 ≤
      (AccountView.dataPtr pics).toNat
  /-- and before the buyer's receipt's data, on a drop with a limit per wallet -/
  receipt : ∀ R : AccountView, Follows s (fixedEntry s c) R →
    (AccountView.dataPtr pics).toNat + 64 + 48 * 256 ≤ (AccountView.dataPtr R).toNat

open LeanDrop.VerifyFrame (Setting SystemModelled claim_around_its_calls layout isSystem_of_frame) in
set_option maxHeartbeats 4000000 in
/-- **The NFT a claim on a drop of pictures, not of packs, asks for.** On the machine a claim runs on (`Setting`), on
a drop whose lengths are a drop's and whose pictures account is where `PicsSetting` says, with the
System program as lean-svm models it or a free claim with nothing at the asset's address: a claim on
a drop of pictures that goes through found its pictures account at the entry after Core's
(`PicturesChecked`), drew for its first NFT a picture `i` of the drop's that had some left (with what
the drop had minted below its cap), and called Core to make an asset named the picture's name, " #"
and the NFT's number (one more than the drop had minted), with the URI the drop's URI prefix, `i` and
".json", all as the drop and its pictures account held them when the claim began. -/
theorem claim_names_its_picture (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
        (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 ≠ 0 →
        (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 →
        (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) →
        ∃ pp : Pictures, (∃ t, VerifyPictures.PicturesChecked s t c n
            (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId pp) ∧
          (PicsSetting s c sp pp.pics →
          let d := AccountView.dataPtr c.drop
          let number := (s.readU64 (d + offMinted)).toNat + 1
          ∃ (i : UInt64) (t t' : SvmState) (accs data dataLen : UInt64),
            let e := AccountView.dataPtr pp.pics + picHeader + picEntry * i
            i.toNat < (s.readU8 (d + offPictures)).toNat ∧ 0 < VerifyDraw.leftOf s e ∧
            t.readU32 (e + entMinted) = s.readU32 (e + entMinted) + 1 ∧
            coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
              (s.readU8 (d + offBump)) t = .ok () t' ∧
            t.readBytes data dataLen.toNat = createV1 (pictureName s e number)
              (pictureUri s d i.toNat))) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnz hk hm => ?_⟩
  obtain ⟨pp, t0, s3, -, number, hpr0, hpm, hnum, Lt, hroom, hstack, hlt', wh, hup, -, -, -,
    ⟨tsp1, tsp2, -⟩, -⟩ := hrun sp hsp hs hl
  obtain ⟨s1, hpr⟩ := hpr0
  have P : VerifyPictures.PicturesChecked s s1 c n
      (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId pp := by
    rcases VerifyPictures.claimPictures_run hpr with ⟨-, hr⟩ | ⟨hk', -⟩
    · rcases VerifyPictures.pictureRule_run hr with ⟨h0, -, -⟩ | P
      · exact absurd h0 hnz
      · exact P
    · exact absurd hk hk'
  refine ⟨pp, ⟨s1, P⟩, fun PS => ?_⟩
  have hpp : pp.count ≠ 0 := by rw [P.count_eq]; exact hnz
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hroomS := hs.room
  have hlt := c.auth.toNat_lt
  have hb := PS.payees c.buyer (by simp)
  have hm' : (IsSystem t0 (AccountView.keyPtr c.sysProg) ∧ SystemModelled t0) ∨
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        t0.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    rcases hm with hm | ⟨hfree, hnone⟩
    · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega),
        hm.of_handler wh⟩
    · refine Or.inr ⟨hfree, ?_⟩
      rw [← hnone]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw') fun y hy _ =>
        hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw')
  -- what is read above the buyer is as in `s`
  have hd := VerifyFrame.dataPtr_toNat (A := c.drop) (by omega)
  have hpa := PS.apart
  have hfit := PS.fits
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hup _ (by
    show _ ≤ (c.drop + 88 + 10).toNat; aw')
  have rN : t0.readU8 (AccountView.dataPtr c.drop + offPictures)
      = s.readU8 (AccountView.dataPtr c.drop + offPictures) := hup _ (by
    show _ ≤ (c.drop + 88 + 553).toNat; aw')
  have r8 : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hup _ (by
    show _ ≤ (c.drop + 88 + 8).toNat; aw')
  have hpicsT : ∀ x : UInt64, (AccountView.dataPtr pp.pics).toNat ≤ x.toNat → t0.mem x = s.mem x :=
    fun x hx => hup x (by omega)
  have hN8 := (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat_lt
  obtain ⟨w, v, accs, data, dataLen, i, -, hi, hpos, hupw, hcall, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hbytes, -⟩ := payAndMint_call_pics hpm hpp Lt (by omega) hstack (by rw [r10]; exact hl.uri) hm'
    hpa (fun A hA => PS.payees A hA) hfit (fun j hj => by
      rw [rN] at hj
      have ej := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) j (by omega) hfit
      have eo := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader
        + picEntry * UInt64.ofNat j) 8 (by omega)
      have hb8 : t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
          + UInt64.ofNat 8) = s.readU8 (AccountView.dataPtr pp.pics + picHeader
          + picEntry * UInt64.ofNat j + UInt64.ofNat 8) := hpicsT _ (by omega)
      rw [show (entNameLen : UInt64) = UInt64.ofNat 8 from rfl, hb8]
      exact PS.names j hj)
  rw [rN] at hi
  rw [r8] at hcall
  have hi256 : i.toNat < 256 := by omega
  have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat hi256 hfit
  rw [UInt64.ofNat_toNat] at ei
  have hleft : VerifyDraw.leftOf t0 (AccountView.dataPtr pp.pics + picHeader + picEntry * i)
      = VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) := by
    unfold VerifyDraw.leftOf
    have e0 := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 0
      (by omega)
    have e4 := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 4
      (by omega)
    rw [show (entSupply : UInt64) = UInt64.ofNat 0 from rfl, show (entMinted : UInt64) = UInt64.ofNat 4 from rfl,
      readU32_congr (s := t0) (t := s) (by omega) fun x x1 x2 => hpicsT x (by omega),
      readU32_congr (s := t0) (t := s) (a := AccountView.dataPtr pp.pics + picHeader + picEntry * i
        + UInt64.ofNat 4) (by omega) fun x x1 x2 => hpicsT x (by omega)]
  rw [hleft] at hpos
  have e4 := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 4
    (by omega)
  have hm4 : t0.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)
      = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted) :=
    readU32_congr (s := t0) (t := s) (a := AccountView.dataPtr pp.pics + picHeader + picEntry * i
      + UInt64.ofNat 4) (by omega) fun x x1 x2 => hpicsT x (by omega)
  rw [hm4] at hupw
  have hnameEq : pictureName t0 (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat
      = pictureName s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) number.toNat := by
    unfold pictureName
    have eN := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 8
      (by omega)
    have eD := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 16
      (by omega)
    have hb8 : t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8)
        = s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8) :=
      hpicsT _ (by omega)
    have hbn : ∀ k : Nat, k ≤ 32 →
        t0.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16) k
          = s.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16) k :=
      fun k hk => readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => hpicsT x (by omega)
    have hn32 := PS.names i.toNat hi
    rw [UInt64.ofNat_toNat] at hn32
    show t0.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16)
        (t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8)).toNat
        ++ hashSep ++ decimal number.toNat
      = s.readBytes (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 16)
        (s.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + UInt64.ofNat 8)).toNat
        ++ hashSep ++ decimal number.toNat
    rw [hb8, hbn _ (by exact hn32)]
  have huriEq : pictureUri t0 (AccountView.dataPtr c.drop) i.toNat
      = pictureUri s (AccountView.dataPtr c.drop) i.toNat := by
    unfold pictureUri
    have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
      show (c.drop + 88 + 144).toNat = _; aw'
    have hbu : t0.readBytes (AccountView.dataPtr c.drop + offUri)
          (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat
        = s.readBytes (AccountView.dataPtr c.drop + offUri)
          (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat := by
      have hu := hl.uri
      exact readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => hup x (by omega)
    rw [r10, hbu]
  rw [hnameEq, huriEq, hnum] at hbytes
  exact ⟨i, w, v, accs, data, dataLen, hi, hpos, hupw, hcall, hbytes⟩

open LeanDrop.VerifyFrame (Setting SystemModelled claim_around_its_calls layout isSystem_of_frame Clear
  coreCreateSigned_keeps coreCreateSigned_took) in
set_option maxHeartbeats 8000000 in
/-- **A claim of one NFT on a drop of pictures counts its picture, and only it.** On the machine a
claim runs on, with the pictures account where `PicsSetting` says: a claim of one NFT that goes
through drew a picture `i` that had some left, and when it ends that picture's minted count is one
more than when it began, and every other byte of the pictures' entries is as it was. -/
theorem claim_counts_its_picture (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
        (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 ≠ 0 →
        (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 →
        n = VerifyWrites.fixedOf s c →
        (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) →
        ∃ pp : Pictures, (∃ t, VerifyPictures.PicturesChecked s t c n
            (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId pp) ∧
          (PicsSetting s c sp pp.pics →
          ∃ i : UInt64,
            i.toNat < (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat ∧
            0 < VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) ∧
            s'.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)
              = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted) + 1 ∧
            (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
              = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
            (∀ x : UInt64, (AccountView.dataPtr pp.pics).toNat ≤ x.toNat →
              x.toNat < (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 →
              (x.toNat < (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 4 ∨
                (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 8 ≤ x.toNat) →
              s'.mem x = s.mem x))) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnz hk hone hm => ?_⟩
  obtain ⟨pp, t0, s3, s7, number, hpr0, hpm, hnum, Lt, hroom, hstack, hlt', wh, hup, -, -, -,
    ⟨tsp1, tsp2, -⟩, hfr7, ⟨nc, -, hm7, -⟩, -, -, xs, rd, hlen, -, -, hmints, -⟩ := hrun sp hsp hs hl
  obtain ⟨s1, hpr⟩ := hpr0
  have P : VerifyPictures.PicturesChecked s s1 c n
      (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId pp := by
    rcases VerifyPictures.claimPictures_run hpr with ⟨-, hr⟩ | ⟨hk', -⟩
    · rcases VerifyPictures.pictureRule_run hr with ⟨h0, -, -⟩ | P
      · exact absurd h0 hnz
      · exact P
    · exact absurd hk hk'
  refine ⟨pp, ⟨s1, P⟩, fun PS => ?_⟩
  -- a claim of one: no NFTs after the first
  have hx : xs = [] := by
    rw [hone, UInt64.sub_self] at hlen
    exact List.length_eq_zero_iff.mp (by simpa using hlen)
  subst hx
  cases hmints
  have hpp : pp.count ≠ 0 := by rw [P.count_eq]; exact hnz
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hroomS := hs.room
  have hlt := c.auth.toNat_lt
  have hb := PS.payees c.buyer (by simp)
  have hm' : (IsSystem t0 (AccountView.keyPtr c.sysProg) ∧ SystemModelled t0) ∨
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        t0.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    rcases hm with hm | ⟨hfree, hnone⟩
    · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega),
        hm.of_handler wh⟩
    · refine Or.inr ⟨hfree, ?_⟩
      rw [← hnone]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw') fun y hy _ =>
        hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw')
  have hd := VerifyFrame.dataPtr_toNat (A := c.drop) (by omega)
  have hpa := PS.apart
  have hfit := PS.fits
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hup _ (by
    show _ ≤ (c.drop + 88 + 10).toNat; aw')
  have rN : t0.readU8 (AccountView.dataPtr c.drop + offPictures)
      = s.readU8 (AccountView.dataPtr c.drop + offPictures) := hup _ (by
    show _ ≤ (c.drop + 88 + 553).toNat; aw')
  have hpicsT : ∀ x : UInt64, (AccountView.dataPtr pp.pics).toNat ≤ x.toNat → t0.mem x = s.mem x :=
    fun x hx => hup x (by omega)
  have hN8 := (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat_lt
  obtain ⟨w, v, accs, data, dataLen, i, -, hi, hpos, hupw, hcall, hchk, hhw, hw1, hw2, hw3, -, -, -,
    r0, r1, r2, r3, r4, r5, -, hfrw⟩ := payAndMint_call_pics hpm hpp Lt (by omega) hstack
    (by rw [r10]; exact hl.uri) hm' hpa (fun A hA => PS.payees A hA) hfit (fun j hj => by
      rw [rN] at hj
      have ej := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) j (by omega) hfit
      have eo := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader
        + picEntry * UInt64.ofNat j) 8 (by omega)
      have hb8 : t0.readU8 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
          + UInt64.ofNat 8) = s.readU8 (AccountView.dataPtr pp.pics + picHeader
          + picEntry * UInt64.ofNat j + UInt64.ofNat 8) := hpicsT _ (by omega)
      rw [show (entNameLen : UInt64) = UInt64.ofNat 8 from rfl, hb8]
      exact PS.names j hj)
  rw [rN] at hi
  have hi256 : i.toNat < 256 := by omega
  have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat hi256 hfit
  rw [UInt64.ofNat_toNat] at ei
  have e4 := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 4
    (by omega)
  have e0 := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader + picEntry * i) 0
    (by omega)
  have hleft : VerifyDraw.leftOf t0 (AccountView.dataPtr pp.pics + picHeader + picEntry * i)
      = VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) := by
    unfold VerifyDraw.leftOf
    rw [show (entSupply : UInt64) = UInt64.ofNat 0 from rfl, show (entMinted : UInt64) = UInt64.ofNat 4 from rfl,
      readU32_congr (s := t0) (t := s) (by omega) fun x x1 x2 => hpicsT x (by omega),
      readU32_congr (s := t0) (t := s) (a := AccountView.dataPtr pp.pics + picHeader + picEntry * i
        + UInt64.ofNat 4) (by omega) fun x x1 x2 => hpicsT x (by omega)]
  rw [hleft] at hpos
  have hm4 : t0.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)
      = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted) :=
    readU32_congr (s := t0) (t := s) (a := AccountView.dataPtr pp.pics + picHeader + picEntry * i
      + UInt64.ofNat 4) (by omega) fun x x1 x2 => hpicsT x (by omega)
  rw [hm4] at hupw
  have e4' : (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted).toNat
      = (AccountView.dataPtr pp.pics + picHeader + picEntry * i).toNat + 4 := e4
  -- from the call to the end, the pictures' entries are kept
  obtain ⟨hspv, -⟩ := coreCreateSigned_took hcall (by omega)
  obtain ⟨hsps, -, hfrs⟩ := VerifyMinted.checkMinted_frame hchk (by omega)
  have hlenW : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      w.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := L.six A hA
    have hcl := PS.clear A hA
    have eA : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by show (A + 80).toNat = _; aw'
    refine (readU64_congr (by omega) fun y hy1 hy2 => ?_).trans
      (readU64_congr (by omega) fun y hy1 hy2 => hup y (by rw [eA] at hy1; omega))
    rw [eA] at hy1 hy2
    exact hfrw y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))
  have keepEnd : ∀ x : UInt64, (AccountView.dataPtr pp.pics).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 → s3.mem x = w.mem x := by
    intro x x1 x2
    refine (hfrs x (by omega)).trans ?_
    refine coreCreateSigned_keeps hcall (by omega) x (Or.inr (by omega)) ?_
    intro k hk
    have hAll : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
        Clear w (w.stackSp.toNat - 576) w.stackSp.toNat A x := by
      intro A hA
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := L.six A hA
      have hcl := PS.clear A hA
      rw [← hlenW A hA] at hcl
      exact ⟨by omega, Or.inl (by omega), Or.inr (by omega)⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0]; exact hAll _ (by simp)
    · rw [r1]; exact hAll _ (by simp)
    · rw [r2]; exact hAll _ (by simp)
    · rw [r3]; exact hAll _ (by simp)
    · rw [r4]; exact hAll _ (by simp)
    · rw [r5]; exact hAll _ (by simp)
  -- and the claim's own writes after the call are the drop's counts and the receipt's
  have keep7 : ∀ x : UInt64, (AccountView.dataPtr pp.pics).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr pp.pics).toNat + 64 + 48 * 256 → s'.mem x = s3.mem x := by
    intro x x1 x2
    refine hfr7 x (Or.inr (by omega)) ?_
    by_cases hl0 : (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0
    · exact Or.inl hl0
    · exact Or.inr fun R hR => Or.inl (by have := PS.receipt R hR; omega)
  refine ⟨i, hi, hpos, ?_, ?_, fun x x1 x2 x3 => ?_⟩
  · rw [← hupw]
    exact readU32_congr (by omega) fun x x1 x2 => (keep7 x (by omega) (by omega)).trans
      (keepEnd x (by omega) (by omega))
  · rw [hm7, hnum]
  · rw [keep7 x x1 x2, keepEnd x x1 x2,
      hfrw x (by omega) (Or.inr (by omega)) (Or.inr (by have := PS.payees c.treasury (by simp); omega))
        (Or.inr (by have := PS.payees sp.t2 (by simp); omega))
        (Or.inr (by have := PS.payees sp.t3 (by simp); omega))
        (Or.inr (by have := PS.payees sp.t4 (by simp); omega))
        (Or.inr (by have := PS.payees c.asset (by simp); omega)) x3]
    exact hpicsT x x1

open LeanDrop.VerifyFrame (Setting SystemModelled) in
/-- **The per-picture count, through a claim of one NFT.** With what `claim_counts_its_picture`
assumes: what the drop's pictures have left between them goes down by one, and the drop's count
minted up by one, so their sum is as it was: a drop whose pictures had left between them its cap less
what it had minted still does. The picture drawn had some left, so it has minted no more than its
supply after; and every other picture's supply and minted count are as they were. -/
theorem claim_keeps_what_is_left (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
        (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 ≠ 0 →
        (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 →
        n = VerifyWrites.fixedOf s c →
        (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) →
        ∃ pp : Pictures, (∃ t, VerifyPictures.PicturesChecked s t c n
            (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId pp) ∧
          (PicsSetting s c sp pp.pics →
          let N := (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat
          VerifyDraw.leftSum s' (AccountView.dataPtr pp.pics + picHeader) N
              + (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
            = VerifyDraw.leftSum s (AccountView.dataPtr pp.pics + picHeader) N
              + (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat ∧
          ∃ i : UInt64, i.toNat < N ∧
            (s'.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)).toNat
              ≤ (s'.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entSupply)).toNat ∧
            ∀ j : Nat, j < N → j ≠ i.toNat →
              VerifyDraw.leftOf s' (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j)
                = VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader
                  + picEntry * UInt64.ofNat j))) := by
  obtain ⟨c, hc, k⟩ := claim_counts_its_picture a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnz hk hone hm => ?_⟩
  obtain ⟨pp, hP, k2⟩ := k sp hsp hs hl hnz hk hone hm
  refine ⟨pp, hP, fun PS => ?_⟩
  obtain ⟨i, hi, hpos, hup, hmint, hfr⟩ := k2 PS
  have hfit := PS.fits
  have hN := (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat_lt
  have hi256 : i.toNat < 256 := by omega
  have hiof : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
  -- a picture's two counts, other than the drawn one's minted count, are as they were
  have keep : ∀ (j : Nat), j < 256 → ∀ (o : Nat), o + 4 ≤ 48 → (j ≠ i.toNat ∨ o + 4 ≤ 4) →
      s'.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j + UInt64.ofNat o)
        = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j
          + UInt64.ofNat o) := by
    intro j hj o ho hne
    have ej := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) j hj hfit
    have ei := VerifyDraw.entry_toNat (AccountView.dataPtr pp.pics) i.toNat hi256 hfit
    rw [hiof] at ei
    have eo := VerifyNames.toNat_add_ofNat (AccountView.dataPtr pp.pics + picHeader
      + picEntry * UInt64.ofNat j) o (by omega)
    refine readU32_congr (by omega) fun x x1 x2 => hfr x (by omega) (by omega) ?_
    rcases hne with hne | hne
    · rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left; omega
      · right; omega
    · by_cases hji : j = i.toNat
      · subst hji; left; omega
      · rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
        · left; omega
        · right; omega
  have hleft : ∀ j, j < (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toNat → j ≠ i.toNat →
      VerifyDraw.leftOf s' (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j)
        = VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader + picEntry * UInt64.ofNat j) := by
    intro j hj hne
    unfold VerifyDraw.leftOf
    rw [show (entSupply : UInt64) = UInt64.ofNat 0 from rfl, show (entMinted : UInt64) = UInt64.ofNat 4 from rfl,
      keep j (by omega) 0 (by omega) (Or.inl hne), keep j (by omega) 4 (by omega) (Or.inl hne)]
  have hsup : s'.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entSupply)
      = s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entSupply) := by
    have := keep i.toNat hi256 0 (by omega) (Or.inr (by omega))
    rwa [hiof] at this
  have hmade : (s'.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)).toNat
      = (s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entMinted)).toNat + 1 := by
    rw [hup]
    unfold VerifyDraw.leftOf at hpos
    have hs32 := (s.readU32 (AccountView.dataPtr pp.pics + picHeader + picEntry * i + entSupply)).toNat_lt
    rw [UInt32.toNat_add]
    show (_ + 1) % 2 ^ 32 = _
    omega
  have hdrawn : VerifyDraw.leftOf s' (AccountView.dataPtr pp.pics + picHeader + picEntry * i) + 1
      = VerifyDraw.leftOf s (AccountView.dataPtr pp.pics + picHeader + picEntry * i) := by
    unfold VerifyDraw.leftOf at hpos ⊢
    rw [hsup, hmade]
    omega
  have hsum := VerifyDraw.leftSum_one_fewer (s := s) (s' := s') _ _ i.toNat hi hleft
    (by rw [hiof]; exact hdrawn)
  refine ⟨by omega, i, hi, ?_, hleft⟩
  rw [hsup, hmade]
  unfold VerifyDraw.leftOf at hpos
  omega

end LeanDrop.VerifyPictureMint
