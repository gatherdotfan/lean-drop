import LeanDrop.VerifyNames

/-!
# Text, and the check that bytes are text, verified

An opening is given two prefixes, of the names and of the URIs of the NFTs the drop will mint, and
`LeanDrop.Program` refuses them unless they are text: well-formed UTF-8 (`utf8Loop`, which goes by
`utf8Width`). This file says what text is, in Lean's own terms, and proves that the check accepts
exactly that.

* `Text`: the specification. A list of bytes is text when the byte array of them is valid UTF-8 as
  Lean's core library defines it (`ByteArray.IsValidUTF8`, the proof every `String` carries). It is
  not a definition of ours. `text_iff_chars`: that is, the bytes are the UTF-8 encoding of some list of
  characters, one after another (`String.utf8EncodeChar`, core's encoder of one `Char`).
  `text_iff_string`, `text_iff_fromUTF8`, `text_iff_validateUTF8`: they are the bytes of a `String`;
  `String.fromUTF8?` takes them; core's validator says yes.
* `text_append`, `text_ascii`: text and then text is text, and bytes below `0x80` are text.
* `utf8Width_char`, `utf8Width_ne_zero`, `utf8Width_eq_succ_iff`, `utf8Width_eq_zero_iff`: the fact
  about `utf8Width` alone. Of four bytes, it is the length of the encoding of the character whose
  encoding they begin with, and 0 when they begin with no character's.
* `utf8Loop_sound`: a run of `utf8Loop` that goes through changed nothing, and the `len` bytes at `p`
  are text.
* `utf8Loop_complete`: and if they are text, and there is fuel for them, it goes through. So the
  program refuses nothing that is text.

Nothing is assumed of the addresses. `readBytes` reads byte after byte with 64-bit additions that
wrap, and so does `utf8Loop`, so the two agree whether or not the range wraps around `2^64`.

(`LeanDrop.VerifyChecks` uses `Text` and `utf8Loop_sound` for what an opening's checks establish, which
is why these are here and not in `LeanDrop.VerifyText`, where the theorems about a drop's prefixes
and its NFTs' names are.)
-/

namespace LeanDrop.VerifyUtf8

open LeanSVM
open LeanDrop.Verify (bind_ok require_ok)
open LeanDrop.VerifyNames (readBytes_length readBytes_append loadU8_ok)

/-! ## The specification -/

/-- **These bytes are text**: the byte array of them is valid UTF-8, in the sense of Lean's core
library. `ByteArray.IsValidUTF8 b` is core's `∃ m : List Char, b = m.utf8Encode`, and is what a
`String` carries a proof of about its own bytes. -/
def Text (bs : List UInt8) : Prop := (ByteArray.mk bs.toArray).IsValidUTF8

theorem mk_toArray (bs : List UInt8) : ByteArray.mk bs.toArray = bs.toByteArray := by
  rw [← List.data_toByteArray]

/-- Text is the UTF-8 encoding of some characters, one after another: `String.utf8EncodeChar` is
core's encoder of one `Char`, a Unicode scalar value. -/
theorem text_iff_chars (bs : List UInt8) :
    Text bs ↔ ∃ cs : List Char, bs = cs.flatMap String.utf8EncodeChar := by
  unfold Text
  rw [mk_toArray]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, List.toByteArray_inj.mp hm⟩
  · rintro ⟨cs, rfl⟩
    exact ⟨cs, rfl⟩

/-- Text is the bytes of a `String`. -/
theorem text_iff_string (bs : List UInt8) :
    Text bs ↔ ∃ str : String, str.toByteArray = ByteArray.mk bs.toArray :=
  ⟨fun h => ⟨String.ofByteArray _ h, rfl⟩, fun ⟨str, h⟩ => by unfold Text; rw [← h]; exact str.isValidUTF8⟩

/-- Text is what `String.fromUTF8?` takes. -/
theorem text_iff_fromUTF8 (bs : List UInt8) :
    Text bs ↔ (String.fromUTF8? (ByteArray.mk bs.toArray)).isSome = true := by
  unfold String.fromUTF8? Text
  split <;> simp_all

/-- Text is what core's validator says yes to. -/
theorem text_iff_validateUTF8 (bs : List UInt8) :
    Text bs ↔ (ByteArray.mk bs.toArray).validateUTF8 = true :=
  ByteArray.validateUTF8_eq_true_iff.symm

theorem text_nil : Text [] := (text_iff_chars _).mpr ⟨[], rfl⟩

/-- A character's encoding and then text is text. -/
theorem text_char_append (c : Char) {bs : List UInt8} (h : Text bs) :
    Text (String.utf8EncodeChar c ++ bs) := by
  obtain ⟨cs, rfl⟩ := (text_iff_chars _).mp h
  exact (text_iff_chars _).mpr ⟨c :: cs, rfl⟩

/-- Text that is not empty is a character's encoding and then text. -/
theorem text_uncons {bs : List UInt8} (h : Text bs) (hne : bs ≠ []) :
    ∃ (c : Char) (rest : List UInt8), bs = String.utf8EncodeChar c ++ rest ∧ Text rest := by
  obtain ⟨cs, rfl⟩ := (text_iff_chars _).mp h
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs => exact ⟨c, _, rfl, (text_iff_chars _).mpr ⟨cs, rfl⟩⟩

/-- Text and then text is text. -/
theorem text_append {a b : List UInt8} (ha : Text a) (hb : Text b) : Text (a ++ b) := by
  obtain ⟨cs, rfl⟩ := (text_iff_chars _).mp ha
  obtain ⟨ds, rfl⟩ := (text_iff_chars _).mp hb
  exact (text_iff_chars _).mpr ⟨cs ++ ds, List.flatMap_append.symm⟩

/-! Some bytes that are text, and some that are not: "€", an emoji and nothing at all; an overlong
form, a surrogate, a number above `0x10FFFF`, and a character cut short. The second four are decided
by running core's validator. -/

example : Text [0xE2, 0x82, 0xAC] := (text_iff_chars _).mpr ⟨['€'], by decide⟩
example : Text [0xF0, 0x9F, 0x98, 0x80] := (text_iff_chars _).mpr ⟨['😀'], by decide⟩
example : Text [] := text_nil
example : ¬ Text [0xC0, 0x80] := by rw [text_iff_validateUTF8]; decide
example : ¬ Text [0xED, 0xA0, 0x80] := by rw [text_iff_validateUTF8]; decide
example : ¬ Text [0xF4, 0x90, 0x80, 0x80] := by rw [text_iff_validateUTF8]; decide
example : ¬ Text [0xE2, 0x82] := by rw [text_iff_validateUTF8]; decide

/-! ## One character, as numbers -/

/-- Core's `String.utf8EncodeChar`, of the character whose number is `v`. -/
def encNat (v : Nat) : List UInt8 :=
  if v ≤ 0x7f then [UInt8.ofNat v]
  else if v ≤ 0x7ff then [UInt8.ofNat (v / 64 % 0x20 + 0xc0), UInt8.ofNat (v % 0x40 + 0x80)]
  else if v ≤ 0xffff then
    [UInt8.ofNat (v / 4096 % 0x10 + 0xe0), UInt8.ofNat (v / 64 % 0x40 + 0x80),
      UInt8.ofNat (v % 0x40 + 0x80)]
  else
    [UInt8.ofNat (v / 262144 % 0x08 + 0xf0), UInt8.ofNat (v / 4096 % 0x40 + 0x80),
      UInt8.ofNat (v / 64 % 0x40 + 0x80), UInt8.ofNat (v % 0x40 + 0x80)]

theorem utf8EncodeChar_eq (c : Char) : String.utf8EncodeChar c = encNat c.val.toNat := rfl

/-- A character's number is a Unicode scalar value: below `0x110000` and not a surrogate. -/
theorem char_valid (c : Char) :
    c.val.toNat < 0xD800 ∨ (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid

/-- And every scalar value is a character's number. -/
theorem exists_char (v : Nat) (h : v < 0xD800 ∨ (0xDFFF < v ∧ v < 0x110000)) :
    ∃ c : Char, c.val.toNat = v := ⟨Char.ofNatAux v h, rfl⟩

/-- A byte below `0x80` is the encoding of a character: ASCII is text. -/
theorem text_ascii {bs : List UInt8} (h : ∀ b ∈ bs, b.toNat < 128) : Text bs := by
  induction bs with
  | nil => exact text_nil
  | cons b bs ih =>
    have hb := h b (List.mem_cons_self ..)
    obtain ⟨c, hc⟩ := exists_char b.toNat (by omega)
    have he : String.utf8EncodeChar c = [b] := by
      rw [utf8EncodeChar_eq, hc]
      unfold encNat
      rw [ite_eq_left (by omega), UInt8.ofNat_toNat]
    have := text_char_append c (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    rwa [he] at this

/-- `utf8Width` on four bytes, as numbers. -/
def widthNat (b0 b1 b2 b3 : Nat) : Nat :=
  if b0 < 0x80 then 1
  else if b0 < 0xC2 ∨ b0 > 0xF4 then 0
  else if b1 < (if b0 = 0xE0 then 0xA0 else if b0 = 0xF0 then 0x90 else 0x80) ∨
      b1 > (if b0 = 0xED then 0x9F else if b0 = 0xF4 then 0x8F else 0xBF) then 0
  else if b0 < 0xE0 then 2
  else if b2 < 0x80 ∨ b2 > 0xBF then 0
  else if b0 < 0xF0 then 3
  else if b3 < 0x80 ∨ b3 > 0xBF then 0
  else 4

theorem utf8Width_toNat (b0 b1 b2 b3 : UInt8) :
    (utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64).toNat
      = widthNat b0.toNat b1.toNat b2.toNat b3.toNat := by
  unfold utf8Width widthNat
  simp only [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64, gt_iff_lt, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, ← UInt64.toNat_inj, apply_ite UInt64.toNat, UInt64.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod]

/-- What `utf8Width` says of four bytes, row by row. This is the Unicode Standard's table of
well-formed UTF-8 byte sequences (table 3-7): a width that is not 0 is one of its rows. -/
theorem widthNat_table (a b c d : Nat) :
    (widthNat a b c d = 0) ∨
    (widthNat a b c d = 1 ∧ a < 0x80) ∨
    (widthNat a b c d = 2 ∧ 0xC2 ≤ a ∧ a ≤ 0xDF ∧ 0x80 ≤ b ∧ b ≤ 0xBF) ∨
    (widthNat a b c d = 3 ∧ 0xE0 ≤ a ∧ a ≤ 0xEF ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧ (a = 0xE0 → 0xA0 ≤ b) ∧
      (a = 0xED → b ≤ 0x9F) ∧ 0x80 ≤ c ∧ c ≤ 0xBF) ∨
    (widthNat a b c d = 4 ∧ 0xF0 ≤ a ∧ a ≤ 0xF4 ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧ (a = 0xF0 → 0x90 ≤ b) ∧
      (a = 0xF4 → b ≤ 0x8F) ∧ 0x80 ≤ c ∧ c ≤ 0xBF ∧ 0x80 ≤ d ∧ d ≤ 0xBF) := by
  unfold widthNat
  (repeat' split) <;> omega

/-- And each row has its width. -/
theorem widthNat_one (a b c d : Nat) (h : a < 0x80) : widthNat a b c d = 1 := by
  unfold widthNat
  (repeat' split) <;> omega

theorem widthNat_two (a b c d : Nat) (h : 0xC2 ≤ a ∧ a ≤ 0xDF ∧ 0x80 ≤ b ∧ b ≤ 0xBF) :
    widthNat a b c d = 2 := by
  unfold widthNat
  (repeat' split) <;> omega

theorem widthNat_three (a b c d : Nat) (h : 0xE0 ≤ a ∧ a ≤ 0xEF ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧
    (a = 0xE0 → 0xA0 ≤ b) ∧ (a = 0xED → b ≤ 0x9F) ∧ 0x80 ≤ c ∧ c ≤ 0xBF) :
    widthNat a b c d = 3 := by
  unfold widthNat
  (repeat' split) <;> omega

theorem widthNat_four (a b c d : Nat) (h : 0xF0 ≤ a ∧ a ≤ 0xF4 ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧
    (a = 0xF0 → 0x90 ≤ b) ∧ (a = 0xF4 → b ≤ 0x8F) ∧ 0x80 ≤ c ∧ c ≤ 0xBF ∧ 0x80 ≤ d ∧ d ≤ 0xBF) :
    widthNat a b c d = 4 := by
  unfold widthNat
  (repeat' split) <;> omega

theorem widthNat_le_four (a b c d : Nat) : widthNat a b c d ≤ 4 := by
  rcases widthNat_table a b c d with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> omega

theorem ofNat_eq (n : Nat) (b : UInt8) (h : n = b.toNat) : UInt8.ofNat n = b := by
  subst h; exact UInt8.ofNat_toNat

theorem toNat_of_eq {n : Nat} {b : UInt8} (h : UInt8.ofNat n = b) : b.toNat = n % 256 := by
  rw [← h, UInt8.toNat_ofNat']

/-- Four bytes that begin with the encoding of a scalar value have its length as their width,
whatever comes after it. -/
theorem widthNat_enc (v : Nat) (hv : v < 0xD800 ∨ (0xDFFF < v ∧ v < 0x110000)) (b0 b1 b2 b3 : UInt8)
    (h : encNat v <+: [b0, b1, b2, b3]) :
    widthNat b0.toNat b1.toNat b2.toNat b3.toNat = (encNat v).length := by
  unfold encNat at h ⊢
  by_cases c1 : v ≤ 0x7f
  · rw [ite_eq_left c1] at h ⊢
    simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at h
    have h0 := toNat_of_eq h
    exact widthNat_one _ _ _ _ (by omega)
  · rw [ite_eq_right c1] at h ⊢
    by_cases c2 : v ≤ 0x7ff
    · rw [ite_eq_left c2] at h ⊢
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at h
      have h0 := toNat_of_eq h.1
      have h1 := toNat_of_eq h.2
      exact widthNat_two _ _ _ _ (by omega)
    · rw [ite_eq_right c2] at h ⊢
      by_cases c3 : v ≤ 0xffff
      · rw [ite_eq_left c3] at h ⊢
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at h
        have h0 := toNat_of_eq h.1
        have h1 := toNat_of_eq h.2.1
        have h2 := toNat_of_eq h.2.2
        exact widthNat_three _ _ _ _ (by omega)
      · rw [ite_eq_right c3] at h ⊢
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at h
        have h0 := toNat_of_eq h.1
        have h1 := toNat_of_eq h.2.1
        have h2 := toNat_of_eq h.2.2.1
        have h3 := toNat_of_eq h.2.2.2
        exact widthNat_four _ _ _ _ (by omega)

/-- Four bytes whose width is not 0 begin with the encoding of a scalar value, which is that many of
them. -/
theorem widthNat_pos (b0 b1 b2 b3 : UInt8) (h : widthNat b0.toNat b1.toNat b2.toNat b3.toNat ≠ 0) :
    ∃ v, (v < 0xD800 ∨ (0xDFFF < v ∧ v < 0x110000)) ∧
      encNat v = [b0, b1, b2, b3].take (widthNat b0.toNat b1.toNat b2.toNat b3.toNat) := by
  have l0 := b0.toNat_lt
  have l1 := b1.toNat_lt
  have l2 := b2.toNat_lt
  have l3 := b3.toNat_lt
  rcases widthNat_table b0.toNat b1.toNat b2.toNat b3.toNat with e | ⟨e, r⟩ | ⟨e, r⟩ | ⟨e, r⟩ | ⟨e, r⟩
  · exact absurd e h
  · rw [e]; clear e h
    refine ⟨b0.toNat, by omega, ?_⟩
    unfold encNat
    rw [ite_eq_left (by omega)]
    simp only [List.take_succ_cons, List.take_zero]
    rw [ofNat_eq _ b0 rfl]
  · rw [e]; clear e h
    refine ⟨(b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80), by omega, ?_⟩
    unfold encNat
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [List.take_succ_cons, List.take_zero]
    rw [ofNat_eq _ b0 (by omega), ofNat_eq _ b1 (by omega)]
  · rw [e]; clear e h
    refine ⟨(b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80), by omega, ?_⟩
    unfold encNat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [List.take_succ_cons, List.take_zero]
    rw [ofNat_eq _ b0 (by omega), ofNat_eq _ b1 (by omega), ofNat_eq _ b2 (by omega)]
  · rw [e]; clear e h
    refine ⟨(b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 + (b2.toNat - 0x80) * 64
      + (b3.toNat - 0x80), by omega, ?_⟩
    unfold encNat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [List.take_succ_cons, List.take_zero]
    rw [ofNat_eq _ b0 (by omega), ofNat_eq _ b1 (by omega), ofNat_eq _ b2 (by omega),
      ofNat_eq _ b3 (by omega)]

/-! ## `utf8Width` -/

/-- **`utf8Width` gives a character its length.** If the four bytes begin with the UTF-8 encoding of
a character `c` (the encoding is one to four bytes, and the rest of the four are whatever follows
it), then `utf8Width` of them is the length of that encoding. -/
theorem utf8Width_char (c : Char) (b0 b1 b2 b3 : UInt8)
    (h : String.utf8EncodeChar c <+: [b0, b1, b2, b3]) :
    (utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64).toNat
      = (String.utf8EncodeChar c).length := by
  rw [utf8Width_toNat, utf8EncodeChar_eq]
  exact widthNat_enc _ (char_valid c) b0 b1 b2 b3 h

/-- **And gives nothing else one.** If `utf8Width` of four bytes is not 0, then that many of them,
from the first, are the UTF-8 encoding of a character. -/
theorem utf8Width_ne_zero (b0 b1 b2 b3 : UInt8)
    (h : utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64 ≠ 0) :
    ∃ c : Char, String.utf8EncodeChar c
      = [b0, b1, b2, b3].take (utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64).toNat := by
  have h' : widthNat b0.toNat b1.toNat b2.toNat b3.toNat ≠ 0 := by
    rw [← utf8Width_toNat]
    exact fun hz => h (UInt64.toNat_inj.mp hz)
  obtain ⟨v, hv, he⟩ := widthNat_pos b0 b1 b2 b3 h'
  obtain ⟨c, rfl⟩ := exists_char v hv
  exact ⟨c, by rw [utf8Width_toNat, utf8EncodeChar_eq]; exact he⟩

/-- It is never more than 4. -/
theorem utf8Width_le_four (b0 b1 b2 b3 : UInt8) :
    (utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64).toNat ≤ 4 := by
  rw [utf8Width_toNat]
  exact widthNat_le_four _ _ _ _

/-- **`utf8Width`, in one statement.** Of four bytes, `utf8Width` is `n + 1` exactly when they begin
with the UTF-8 encoding of some character and that encoding is `n + 1` bytes long. -/
theorem utf8Width_eq_succ_iff (b0 b1 b2 b3 : UInt8) (n : Nat) :
    (utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64).toNat = n + 1 ↔
      ∃ c : Char, (String.utf8EncodeChar c).length = n + 1 ∧
        String.utf8EncodeChar c <+: [b0, b1, b2, b3] := by
  constructor
  · intro hw
    have hne : utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64 ≠ 0 := by
      intro hz; rw [hz] at hw; cases hw
    have h4 := utf8Width_le_four b0 b1 b2 b3
    obtain ⟨c, hc⟩ := utf8Width_ne_zero b0 b1 b2 b3 hne
    rw [hw] at hc h4
    refine ⟨c, ?_, ?_⟩
    · rw [hc, List.length_take]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [hc]; exact List.take_prefix _ _
  · rintro ⟨c, hlen, hpre⟩
    rw [utf8Width_char c b0 b1 b2 b3 hpre, hlen]

/-- And it is 0 exactly when the four bytes begin with no character's encoding. -/
theorem utf8Width_eq_zero_iff (b0 b1 b2 b3 : UInt8) :
    utf8Width b0.toUInt64 b1.toUInt64 b2.toUInt64 b3.toUInt64 = 0 ↔
      ∀ c : Char, ¬ String.utf8EncodeChar c <+: [b0, b1, b2, b3] := by
  constructor
  · intro hz c hpre
    have := utf8Width_char c b0 b1 b2 b3 hpre
    rw [hz] at this
    exact String.utf8EncodeChar_ne_nil (List.length_eq_zero_iff.mp this.symm)
  · intro hnone
    apply Classical.byContradiction
    intro hne
    obtain ⟨c, hc⟩ := utf8Width_ne_zero b0 b1 b2 b3 hne
    exact hnone c (by rw [hc]; exact List.take_prefix _ _)

/-! ## Bytes of memory -/

theorem readBytes_take (s : SvmState) (p : UInt64) {m n : Nat} (h : m ≤ n) :
    (s.readBytes p n).take m = s.readBytes p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [readBytes_append]
  exact List.take_left' (readBytes_length s p m)

/-- The four bytes `utf8Loop` loads at `p`. -/
theorem readBytes_four (s : SvmState) (p : UInt64) :
    s.readBytes p 4 = [s.readU8 (p + 0), s.readU8 (p + 1), s.readU8 (p + 2), s.readU8 (p + 3)] := by
  have e0 : p + 0 = p := UInt64.add_zero p
  have e2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : p + 2 + 1 = p + 3 := by rw [UInt64.add_assoc]; rfl
  simp only [SvmState.readBytes, e0, e2, e3]

/-- The `len` bytes at `p` are the first `w` of them and then the `len - w` bytes at `p + w`. -/
theorem readBytes_step (s : SvmState) (p len w : UInt64) (h : w.toNat ≤ len.toNat) :
    s.readBytes p len.toNat = s.readBytes p w.toNat ++ s.readBytes (p + w) (len - w).toNat := by
  have e : len.toNat = w.toNat + (len - w).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]
    omega
  have ew : UInt64.ofNat w.toNat = w := UInt64.ofNat_toNat
  conv => lhs; rw [e]
  rw [readBytes_append, ew]

/-! ## The loop -/

theorem utf8Loop_sound_of_fuel : ∀ (k : Nat) (p : Ptr) (len fuel : UInt64) (s s' : SvmState),
    fuel.toNat = k → utf8Loop p len fuel s = .ok () s' →
    s' = s ∧ Text (s.readBytes p len.toNat) := by
  intro k
  induction k with
  | zero =>
    intro p len fuel s s' hk h
    have hf : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [utf8Loop] at h
    simp only [hf, ↓reduceDIte] at h
    obtain ⟨hc, rfl⟩ := require_ok h
    have hl : len = 0 := by simpa using hc
    subst hl
    exact ⟨rfl, text_nil⟩
  | succ k ih =>
    intro p len fuel s s' hk h
    have hf : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hfuel1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [utf8Loop] at h
    simp only [hf, ↓reduceDIte] at h
    by_cases hl : (len != 0) = true
    · simp only [hl, ite_true] at h
      obtain ⟨b0, s1, h1, h⟩ := bind_ok h
      obtain ⟨hb, hs⟩ := loadU8_ok h1
      subst s1 hb
      obtain ⟨b1, s1, h1, h⟩ := bind_ok h
      obtain ⟨hb, hs⟩ := loadU8_ok h1
      subst s1 hb
      obtain ⟨b2, s1, h1, h⟩ := bind_ok h
      obtain ⟨hb, hs⟩ := loadU8_ok h1
      subst s1 hb
      obtain ⟨b3, s1, h1, h⟩ := bind_ok h
      obtain ⟨hb, hs⟩ := loadU8_ok h1
      subst s1 hb
      obtain ⟨_, s1, h1, h⟩ := bind_ok h
      obtain ⟨hc, hs⟩ := require_ok h1
      subst s1
      clear h1
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      obtain ⟨hw0, hwle⟩ := hc
      have hwle' := UInt64.le_iff_toNat_le.mp hwle
      have h4 := utf8Width_le_four (s.readU8 (p + 0)) (s.readU8 (p + 1)) (s.readU8 (p + 2))
        (s.readU8 (p + 3))
      obtain ⟨c, hc⟩ := utf8Width_ne_zero _ _ _ _ hw0
      obtain ⟨hs, hrest⟩ := ih _ _ _ _ _ hfuel1 h
      refine ⟨hs, ?_⟩
      rw [readBytes_step s p len _ hwle', ← readBytes_take s p h4, readBytes_four, ← hc]
      exact text_char_append c hrest
    · simp only [hl] at h
      obtain ⟨-, rfl⟩ := Verify.pure_ok h
      have hz : len = 0 := by simpa using hl
      subst hz
      exact ⟨rfl, text_nil⟩

/-- **The check is sound.** A run of `utf8Loop` that goes through changed nothing, and the `len`
bytes at `p` are text. Whatever the fuel, and wherever `p` is: nothing is assumed of the range not
wrapping around `2^64`, since `readBytes` wraps as the loop does. -/
theorem utf8Loop_sound {p : Ptr} {len fuel : UInt64} {s s' : SvmState}
    (h : utf8Loop p len fuel s = .ok () s') : s' = s ∧ Text (s.readBytes p len.toNat) :=
  utf8Loop_sound_of_fuel fuel.toNat p len fuel s s' rfl h

theorem utf8Loop_complete_of_fuel : ∀ (k : Nat) (p : Ptr) (len fuel : UInt64) (s : SvmState),
    fuel.toNat = k → Text (s.readBytes p len.toNat) → len.toNat ≤ fuel.toNat →
    utf8Loop p len fuel s = .ok () s := by
  intro k
  induction k with
  | zero =>
    intro p len fuel s hk _ hle
    have hf : fuel = 0 := UInt64.toNat_inj.mp hk
    have hl : len = 0 := UInt64.toNat_inj.mp (by rw [hk] at hle; exact Nat.le_zero.mp hle)
    rw [utf8Loop]
    simp only [hf, ↓reduceDIte, hl]
    rfl
  | succ k ih =>
    intro p len fuel s hk ht hle
    have hf : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hfuel1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [utf8Loop]
    simp only [hf, ↓reduceDIte]
    by_cases hl : (len != 0) = true
    · have hlen : len.toNat ≠ 0 := by
        intro hz
        have : len = 0 := UInt64.toNat_inj.mp hz
        simp [this] at hl
      have hne : s.readBytes p len.toNat ≠ [] := by
        intro he
        have := congrArg List.length he
        rw [readBytes_length] at this
        exact hlen this
      obtain ⟨c, rest, hsplit, hrest⟩ := text_uncons ht hne
      -- the character's encoding is the first bytes at `p`, and no more than four of them
      have hn4 : (String.utf8EncodeChar c).length ≤ 4 := by
        rw [String.length_utf8EncodeChar]; exact c.utf8Size_le_four
      have hnpos : 0 < (String.utf8EncodeChar c).length := by
        rw [String.length_utf8EncodeChar]; exact c.utf8Size_pos
      have hnle : (String.utf8EncodeChar c).length ≤ len.toNat := by
        have := congrArg List.length hsplit
        rw [readBytes_length, List.length_append] at this
        omega
      have henc : s.readBytes p (String.utf8EncodeChar c).length = String.utf8EncodeChar c := by
        rw [← readBytes_take s p hnle, hsplit]
        exact List.take_left' rfl
      have hpre : String.utf8EncodeChar c <+:
          [s.readU8 (p + 0), s.readU8 (p + 1), s.readU8 (p + 2), s.readU8 (p + 3)] := by
        rw [← readBytes_four, ← henc, ← readBytes_take s p hn4]
        exact List.take_prefix _ _
      have hw := utf8Width_char c _ _ _ _ hpre
      simp only [hl, ite_true, Bind.bind, SolanaM.bind, loadU8, rawLoadU8, SolanaM.require]
      generalize utf8Width (s.readU8 (p + 0)).toUInt64 (s.readU8 (p + 1)).toUInt64
        (s.readU8 (p + 2)).toUInt64 (s.readU8 (p + 3)).toUInt64 = w at hw ⊢
      have hw0 : (w != 0) = true := by
        rw [bne_iff_ne]
        intro hz; rw [hz] at hw
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      have hwle : w.toNat ≤ len.toNat := by omega
      have hwle' : decide (w ≤ len) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr hwle)
      -- what is left is text, and there is fuel for it
      have hrest' : Text (s.readBytes (p + w) (len - w).toNat) := by
        have hstep := readBytes_step s p len w hwle
        rw [hw, henc, hsplit] at hstep
        rw [← List.append_cancel_left hstep]
        exact hrest
      have hfuel : (len - w).toNat ≤ (fuel - 1).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hwle), hfuel1]
        omega
      simp only [hw0, hwle', Bool.and_self, ite_true, SolanaM.pure]
      exact ih (p + w) (len - w) (fuel - 1) s hfuel1 hrest' hfuel
    · simp only [hl]
      rfl

/-- **The check is complete.** If the `len` bytes at `p` are text and there is at least as much fuel
as there are bytes, `utf8Loop` goes through, changing nothing. An opening calls it with the length as
the fuel, so it refuses no prefix that is text. -/
theorem utf8Loop_complete (p : Ptr) (len fuel : UInt64) (s : SvmState)
    (ht : Text (s.readBytes p len.toNat)) (hf : len.toNat ≤ fuel.toNat) :
    utf8Loop p len fuel s = .ok () s :=
  utf8Loop_complete_of_fuel fuel.toNat p len fuel s rfl ht hf

/-- So the check, with the fuel an opening gives it, passes exactly when the bytes are text. -/
theorem utf8Loop_iff (p : Ptr) (len : UInt64) (s : SvmState) :
    utf8Loop p len len s = .ok () s ↔ Text (s.readBytes p len.toNat) :=
  ⟨fun h => (utf8Loop_sound h).2, fun h => utf8Loop_complete p len len s h (Nat.le_refl _)⟩

end LeanDrop.VerifyUtf8
