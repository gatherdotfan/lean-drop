import LeanDrop.VerifyHistory
import LeanDrop.VerifyCore

/-!
# A drop's prefixes, and its NFTs' names, are text

An opening refuses a name prefix or a URI prefix that is not text: well-formed UTF-8
(`LeanDrop.VerifyUtf8.Text`, which is Lean's own `ByteArray.IsValidUTF8` of the bytes;
`LeanDrop.VerifyChecks.OpenChecked.name_text` and `uri_text` are that the check was passed). This file
follows that from the instruction's data to the drop's account, and from there to every NFT.

* `text_name`, `text_uri`: a prefix that is text, followed by a decimal numeral, is text; and so is
  that followed by ".json". `nftName_text`, `nftUri_text`: so the name and the URI a claim asks
  Metaplex Core for are text if the drop's two prefixes are.
* `openDrop_records_prefixes`: an opening that goes through leaves in the drop's account, as its two
  prefixes, the bytes that are in the instruction's data when it ends. What is assumed is that the
  drop's 560 bytes and the instruction's data up to the end of the prefixes do not wrap around `2^64`
  and do not overlap.
* `coreCreateCollectionSigned_keeps`: the call an opening makes to Metaplex Core changes no byte
  outside its own 456 bytes of stack and clear of the five accounts it passes, whatever Core does.
* `openDrop_keeps_its_data`: on the machine an opening runs on, an opening that goes through leaves
  every byte from the start of the instruction's data on as it was. The check of the prefixes is made
  before the opening's two calls, and the prefixes are copied after them; this is what joins the two.
* `openDrop_prefixes_are_text`: so the two prefixes the drop records are text.
* `TextPrefixes`, `History.text`: over a drop's whole life (`LeanDrop.VerifyHistory.History`), if the
  opening left prefixes that are text then they are text after any sequence of claims and handings
  back; `History.nfts_are_text`: and so are the name and the URI of the NFT any claim then mints.
  `openDrop_leaves_text_prefixes` is that an opening leaves them so, on the machine an opening runs
  on.

## What is assumed

`openDrop_keeps_its_data` and the theorems after it are about lean-svm's machine, and take what the
other theorems about an opening take of it: `LeanDrop.VerifyPayment.OpenSetting`,
`LeanDrop.VerifyCore.OpenCallSetting`, and `LeanDrop.VerifyFrame.SystemModelled` for the sweep of the
collection's address. And one thing more, which no theorem before needed: that the instruction's data
begins after the whole entry of the last account, Core's program, with the 10240 bytes its data may
grow by. That is where Solana puts it; it is what keeps the bytes a called program may write (those
of the accounts it is given) clear of the instruction's data. Of Metaplex Core nothing is assumed.

`History.text` takes that the opening left text as a hypothesis. It is not derived from `History`
as that is defined: `LeanDrop.VerifyHistory.Opens` assumes of the machine only that the drop's 560
bytes do not wrap, which leaves room for a machine whose stack, or one of whose accounts, lies over
the instruction's data, and there what an opening checks need not be what it copies after its
calls. (No such machine is exhibited here.) `openDrop_leaves_text_prefixes` is the hypothesis, of
an opening on the machine an opening runs on.
-/

namespace LeanDrop.VerifyText

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWrites LeanDrop.VerifyFrame LeanDrop.VerifyHandBack LeanDrop.VerifyHistory
open LeanDrop.VerifyUtf8 (Text text_append text_ascii)
open LeanDrop.VerifyNames (Lengths decimal dotJson decimal_digits readBytes_length
  readBytes_eq_of_mem_eq)
open LeanDrop.VerifyPayment (OpenSetting)
open LeanDrop.VerifyCore (OpenCallSetting nftName nftUri openDrop_around_its_call)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## Names and URIs -/

/-- A decimal numeral is text: its bytes are ASCII digits. -/
theorem text_decimal (n : Nat) : Text (decimal n) :=
  text_ascii fun b hb => by have := decimal_digits n b hb; omega

/-- ".json" is text. -/
theorem text_dotJson : Text dotJson :=
  text_ascii (by decide)

/-- **A prefix that is text, and then a number, is text.** -/
theorem text_name {p : List UInt8} (hp : Text p) (n : Nat) : Text (p ++ decimal n) :=
  text_append hp (text_decimal n)

/-- **And so is that and then ".json".** -/
theorem text_uri {p : List UInt8} (hp : Text p) (n : Nat) : Text (p ++ decimal n ++ dotJson) :=
  text_append (text_name hp n) text_dotJson

/-- **The name a claim gives its NFT is text, if the drop's name prefix is.** `d` is where the drop's
data is, in the state the claim begins in; `LeanDrop.VerifyCore.nftName` is the prefix the drop
records and the NFT's number. -/
theorem nftName_text (s : SvmState) (d : UInt64)
    (h : Text (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat)) :
    Text (nftName s d) :=
  text_name h _

/-- "pack.json" is text. -/
theorem text_packJson : Text VerifyNames.packJson :=
  text_ascii (by decide)

/-- **And its URI is text, if the drop's URI prefix is**: on a drop of packs too, where it is the
prefix and "pack.json". -/
theorem nftUri_text (s : SvmState) (d : UInt64)
    (h : Text (s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat)) :
    Text (nftUri s d) := by
  unfold nftUri
  split
  · exact text_uri h _
  · exact text_append h text_packJson

/-! ## What an opening's checks found -/

/-! ## The prefixes an opening records -/

/-- **An opening records the two prefixes that are in its data.** An opening that goes through leaves
in the drop's account, at `offName` and at `offUri`, as many bytes as it checked the name prefix and
the URI prefix to be long, and they are the bytes at `ixHeader` of the instruction's data and after:
the same bytes that are there in `s'`, the state the opening ends in.

What is assumed: the drop's 560 bytes of data, and the instruction's data up to the end of the two
prefixes, do not wrap around `2^64` and do not overlap, as they do not in an instruction's input,
where the data comes after the accounts.

This is said of the instruction's data as it is when the opening ends, which is after its calls to
the System program and to Metaplex Core. That it is then as it was when the opening began, and was
checked, is `openDrop_keeps_its_data`. -/
theorem openDrop_records_prefixes (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 →
        ixPtr.toNat + 352 + o.nameLen.toNat + o.uriLen.toNat ≤ 2 ^ 64 →
        (ixPtr.toNat + 352 + o.nameLen.toNat + o.uriLen.toNat ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        PicsApart o → PicsApartFrom o (ixPtr.toNat + 352) (o.nameLen.toNat + o.uriLen.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offName) o.nameLen.toNat
          = s'.readBytes (ixPtr + ixHeader) o.nameLen.toNat ∧
        s'.readBytes (AccountView.dataPtr o.drop + offUri) o.uriLen.toNat
          = s'.readBytes (ixPtr + ixHeader + o.nameLen) o.uriLen.toNat) := by
  unfold openDrop at h
  obtain ⟨o, s0, hch, h⟩ := bind_ok h
  obtain ⟨-, ho⟩ := openChecks_ok _ _ _ _ _ _ _ _ hch
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨collBump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨royalty, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  -- the checks of the authority's address and of the collection's, the sweep, and the call to
  -- Metaplex Core
  obtain ⟨yes, s1, -, h⟩ := bind_ok h
  obtain ⟨_, s2, -, h⟩ := bind_ok h
  obtain ⟨yesc, s1, -, h⟩ := bind_ok h
  obtain ⟨_, s2, -, h⟩ := bind_ok h
  obtain ⟨stray, s2, -, h⟩ := bind_ok h
  obtain ⟨s2, -, h⟩ := when_ok h
  obtain ⟨data, s2, -, h⟩ := bind_ok h
  obtain ⟨dataLen, s3, -, h⟩ := bind_ok h
  obtain ⟨accs, s4, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, t0, -, h⟩ := bind_ok h
  obtain ⟨_, t, -, h⟩ := bind_ok h
  -- what it checks of the collection Core made
  obtain ⟨b, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨clen, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨k, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨b, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨t1, -, h⟩ := when_ok h
  -- the writes to the drop's account
  obtain ⟨_, c1, -, h⟩ := bind_ok h   -- the treasury's address
  obtain ⟨_, cs, -, h⟩ := bind_ok h   -- the other treasuries, their shares and how many
  obtain ⟨_, cp, -, h⟩ := bind_ok h   -- the other phases and how many
  obtain ⟨_, c2, -, h⟩ := bind_ok h   -- the creator's
  obtain ⟨_, cr, -, h⟩ := bind_ok h   -- the root of the allowlist
  obtain ⟨_, c3, -, h⟩ := bind_ok h   -- the collection's
  obtain ⟨_, c4, hm1, h⟩ := bind_ok h -- the name prefix
  obtain ⟨_, c5, hm2, h⟩ := bind_ok h -- the URI prefix
  obtain ⟨_, c6, hb1, h⟩ := bind_ok h -- the bump
  obtain ⟨_, c7, hb2, h⟩ := bind_ok h -- the name's length
  obtain ⟨_, c8, hb3, h⟩ := bind_ok h -- the URI's
  obtain ⟨_, cL, hL, h⟩ := bind_ok h  -- the limit per wallet
  obtain ⟨_, sa, hA, h⟩ := bind_ok h  -- the start
  obtain ⟨_, sb0, hB, h⟩ := bind_ok h  -- the stop
  obtain ⟨_, sp8, hP8, h⟩ := bind_ok h -- how many pictures
  obtain ⟨sbx, hpics, h⟩ := when6_ok h -- and the pictures account
  obtain ⟨kb, sk, hk1, h⟩ := bind_ok h -- and the cards per pack
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk1
  obtain ⟨_, sb, hk2, h⟩ := bind_ok h
  obtain ⟨_, w3, h3, h⟩ := bind_ok h
  obtain ⟨_, w4, h4, h⟩ := bind_ok h
  obtain ⟨_, w5, h5, h⟩ := bind_ok h
  obtain ⟨_, w6, h6, h⟩ := bind_ok h
  refine ⟨o, ho, fun hd352 hix hdis hpa hpf => ?_⟩
  unfold PicsApart at hpa
  unfold PicsApartFrom at hpf
  have hn := ho.name_fits
  have hu := ho.uri_fits
  generalize AccountView.dataPtr o.drop = d at *
  have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
  have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
  -- (as remainders: with no bytes to copy, the prefixes may begin exactly at `2^64`)
  have i144 : (ixPtr + ixHeader).toNat = (ixPtr.toNat + 352) % 2 ^ 64 := by
    show (ixPtr + 352).toNat = _; aw
  have i144n : (ixPtr + ixHeader + o.nameLen).toNat
      = (ixPtr.toNat + 352 + o.nameLen.toNat) % 2 ^ 64 := by
    show (ixPtr + 352 + o.nameLen).toNat = _; aw
  -- the two copies
  have W1 := VerifyNames.memcpy_ok hm1 (by omega) (by omega) (by omega)
  have W2 := VerifyNames.memcpy_ok hm2 (by omega) (by omega) (by omega)
  have l1 := W1.bytes
  have l2 := W2.bytes
  have f1 := W1.frame
  have f2 := W2.frame
  rw [readBytes_length] at l1 l2 f1 f2
  -- what is written after them is the bump, the two lengths, the limit, the start, the stop and the
  -- five counts: bytes 8 to 16, 272 to 288 and 0 to 48 of the drop's data
  have L1 : Touch c5 cL d.toNat (d.toNat + 48) :=
    (((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
      (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
      (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
        (by show (d + 10).toNat + 1 ≤ _; aw))).trans
      (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
        (by omega))
  have H2 : Touch cL sb0 (d.toNat + 272) (d.toNat + 288) :=
    (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
      (by omega)).trans
    (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
      (by omega))
  have L2 : Touch sb s' d.toNat (d.toNat + 48) :=
    ((((storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
      (by omega)).trans
    (storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
      (by omega))).trans
    (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
      (by omega))).trans
    (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
      (by omega))).trans
    (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
      (by omega))
  -- and the writes of the pictures: byte 553 and the pictures account's first 64 bytes
  have PF : ∀ x : UInt64, x.toNat ≠ d.toNat + 553 → x.toNat ≠ d.toNat + 554 →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) → sb.mem x = sb0.mem x := by
    intro x hx1 hx4 hx2
    rw [cardsStore_frame hk2 x hx4 hd352]
    have T8 : Touch sb0 sp8 (d.toNat + 553) (d.toNat + 554) :=
      storeU8_touch hP8 (by show _ ≤ (d + 553).toNat; aw) (by show (d + 553).toNat + 1 ≤ _; aw)
    refine Eq.trans ?_ (T8.frame x (by omega))
    by_cases hc : (o.count != 0) = true
    · rw [if_pos hc] at hpics
      have h0 : o.count ≠ 0 := by simpa using hc
      rcases hpa with hpa | ⟨hp64, -⟩
      · exact absurd hpa h0
      rcases hx2 with hx2 | hx2
      · exact absurd hx2 h0
      exact (picsHeader_touch hpics hp64).frame x hx2
    · rw [if_neg hc] at hpics
      obtain ⟨-, rfl⟩ := pure_ok' hpics
      rfl
  -- so every byte clear of those is, at the end, as the second copy left it
  have G : ∀ x : UInt64, (x.toNat < d.toNat ∨ (d.toNat + 48 ≤ x.toNat ∧ x.toNat < d.toNat + 272) ∨
      (d.toNat + 288 ≤ x.toNat ∧ x.toNat ≠ d.toNat + 553 ∧ x.toNat ≠ d.toNat + 554)) →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) → s'.mem x = c5.mem x := fun x hx hx2 =>
    (L2.frame x (by omega)).trans <| (PF x (by omega) (by omega) hx2).trans <| (H2.frame x (by omega)).trans
      (L1.frame x (by omega))
  have pd : ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 560 →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) := fun x h1 h2 => by
    rcases hpa with h0 | ⟨-, h0⟩
    · exact Or.inl h0
    · right; omega
  have pi : ∀ x : UInt64, ixPtr.toNat + 352 ≤ x.toNat →
      x.toNat < ixPtr.toNat + 352 + (o.nameLen.toNat + o.uriLen.toNat) →
      (o.count = 0 ∨ x.toNat < (AccountView.dataPtr o.pics).toNat ∨
        (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat) := fun x h1 h2 => by
    rcases hpf with h0 | h0 | h0
    · exact Or.inl h0
    · right; right; omega
    · right; left; omega
  refine ⟨?_, ?_⟩
  · -- the name prefix: bytes 112 to 144 of the drop's data, which the second copy does not touch
    calc s'.readBytes (d + offName) o.nameLen.toNat
        = c4.readBytes (d + offName) o.nameLen.toNat :=
          readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G x (by omega) (pd x (by omega) (by omega))).trans (f2 x (by omega))
      _ = c3.readBytes (ixPtr + ixHeader) o.nameLen.toNat := l1
      _ = s'.readBytes (ixPtr + ixHeader) o.nameLen.toNat :=
          (readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G x (by omega) (pi x (by omega) (by omega))).trans <|
              (f2 x (by omega)).trans (f1 x (by omega))).symm
  · -- the URI prefix: bytes 144 to 272
    calc s'.readBytes (d + offUri) o.uriLen.toNat
        = c5.readBytes (d + offUri) o.uriLen.toNat :=
          readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => G x (by omega) (pd x (by omega) (by omega))
      _ = c4.readBytes (ixPtr + ixHeader + o.nameLen) o.uriLen.toNat := l2
      _ = s'.readBytes (ixPtr + ixHeader + o.nameLen) o.uriLen.toNat :=
          (readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G x (by omega) (pi x (by omega) (by omega))).trans (f2 x (by omega))).symm

/-! ## The call to Metaplex Core -/

/-- **The call an opening makes to Metaplex Core changes no byte that is outside its own 456 bytes of
stack and clear of the five accounts it passes**, whatever Core does: this is for any model of the
programs called. The five accounts are the ones whose addresses are at `accs`.
(`LeanDrop.VerifyFrame.coreCreateSigned_keeps` and
`LeanDrop.VerifyHandBack.coreUpdateCollectionSigned_keeps` are this for the calls a claim and a
handing back make.) -/
theorem coreCreateCollectionSigned_keeps {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreCreateCollectionSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 456 ≤ s.stackSp.toNat) (x : UInt64)
    (hx : x.toNat < s.stackSp.toNat - 456 ∨ s.stackSp.toNat ≤ x.toNat)
    (hclear : ∀ k ∈ [0, 8, 16, 24, 32],
      Clear s (s.stackSp.toNat - 456) s.stackSp.toNat (s.readU64 (accs + k)) x) :
    s'.mem x = s.mem x := by
  have c0 := hclear 0 (by simp)
  have c8 := hclear 8 (by simp)
  have c16 := hclear 16 (by simp)
  have c24 := hclear 24 (by simp)
  have c32 := hclear 32 (by simp)
  clear hclear
  unfold coreCreateCollectionSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨authority, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨payer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, -, hmem, -⟩ := stackAlloc_ok (k := 456) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : s.stackSp.toNat - 456 = buf.toNat ∧ s.stackSp.toNat = buf.toNat + 456 ∧
      buf.toNat + 456 ≤ 2 ^ 64 := by omega
  obtain ⟨hB1, hB2, hB3⟩ := hB
  rw [hB1, hB2] at c0 c8 c16 c24 c32 hx
  clear hB1 hB2 hb hlt hsp
  -- the four account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  have M : Touch s1 t4 buf.toNat (buf.toNat + 456) :=
    (((writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) hB3).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m3 (n := buf.toNat + 72) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) hB3)
  clear m1 m2 m3 m4
  -- the five account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_run i0 (n := buf.toNat + 104) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, I1⟩ := writeAccountInfo_run i1 (n := buf.toNat + 160) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, I2⟩ := writeAccountInfo_run i2 (n := buf.toNat + 216) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, I3⟩ := writeAccountInfo_run i3 (n := buf.toNat + 272) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, I4⟩ := writeAccountInfo_run i4 (n := buf.toNat + 328) (by aw) (by omega)
  clear i0 i1 i2 i3 i4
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
  have XS : Touch v1 v11 (buf.toNat + 384) (buf.toNat + 456) :=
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
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 456) := M.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 456) := R1.trans (X1.mono (by omega) (by omega))
  have R3 : Touch s1 u3 buf.toNat (buf.toNat + 456) := R2.trans (X2.mono (by omega) (by omega))
  have R4 : Touch s1 u4 buf.toNat (buf.toNat + 456) := R3.trans (X3.mono (by omega) (by omega))
  have R5 : Touch s1 u5 buf.toNat (buf.toNat + 456) := R4.trans (X4.mono (by omega) (by omega))
  have R : Touch s1 v11 buf.toNat (buf.toNat + 456) :=
    (R5.trans (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  -- each info is still there at the call
  replace I0 := (((((I0.push X1 (by omega) (by omega)).push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I1 := ((((I1.push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I2 := (((I2.push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I3 := ((I3.push X4 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I4 := (I4.push XI (by omega) (by omega)).push XS (by omega) (by omega)
  clear X0 X1 X2 X3 X4 XI XS
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h
  have hpre : v11.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  refine Eq.trans ?_ hpre
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hinv).2 x ?_
  have e2 : buf + 104 + 56 + 56 = buf + 104 + 112 := by rw [UInt64.add_assoc (buf + 104)]; rfl
  have e3 : buf + 104 + 56 + 56 + 56 = buf + 104 + 168 := by
    rw [e2, UInt64.add_assoc (buf + 104)]; rfl
  have e4 : buf + 104 + 56 + 56 + 56 + 56 = buf + 104 + 224 := by
    rw [e3, UInt64.add_assoc (buf + 104)]; rfl
  apply five_not_writable
  · exact info_clear_in I0 hmem M c8 (by omega) hx _
  · exact info_clear_in I1 hmem R1 c16 (by omega) hx _
  · rw [e2]; exact info_clear_in I2 hmem R2 c24 (by omega) hx _
  · rw [e3]; exact info_clear_in I3 hmem R3 c32 (by omega) hx _
  · rw [e4]; exact info_clear_in I4 hmem R4 c0 (by omega) hx _

/-! ## An opening leaves its own data alone -/

/-- Where the last of an opening's accounts ends: Core's program's entry, or on a drop of pictures its
pictures account's (the seventh), with the 10240 bytes its data may grow by. Solana puts the
instruction's data after it. -/
def openEnd (s : SvmState) (o : OpenArgs) : Nat :=
  if o.count = 0 then o.coreProg.toNat + 88 + lenOf s o.coreProg + 10240
  else o.pics.toNat + 88 + lenOf s o.pics + 10240

/-- What the instruction's data being after the last account says: it is after Core's program's
entry, and on a drop of pictures after the pictures account's first 64 bytes of data, which are past
the drop's 560 and do not run off the end. -/
theorem openEnd_facts {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o : OpenArgs} (hs : OpenSetting s o ixPtr) (hcs : OpenCallSetting s o ixPtr)
    (ho : OpenChecked s a0 progId ixPtr ixLen o) (he : openEnd s o ≤ ixPtr.toNat) :
    o.coreProg.toNat + 88 + lenOf s o.coreProg + 10240 ≤ ixPtr.toNat ∧
    (o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ ixPtr.toNat ∧
      (AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
      (AccountView.dataPtr o.drop).toNat + 560 ≤ (AccountView.dataPtr o.pics).toNat)) := by
  unfold openEnd at he
  by_cases h0 : o.count = 0
  · rw [if_pos h0] at he
    exact ⟨he, Or.inl h0⟩
  · rw [if_neg h0] at he
    obtain ⟨p1, p2⟩ := hcs.pics_after hs ho h0
    have z1 := hs.sizes o.collection (by simp)
    have z2 := hs.sizes o.authority (by simp)
    have z3 := hs.sizes o.payer (by simp)
    have z4 := hcs.sys_size
    have z5 := hcs.core_size
    have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
    have hlow := hs.low
    have hdl := hs.data_low
    have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
    have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
    have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
    have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
    have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
    have hlen : lenOf s o.pics = 64 + 48 * o.count.toNat := by
      rcases ho.pics with ⟨h0', -⟩ | ⟨-, hc100, -, -, -, -, -, hsize, -⟩
      · exact absurd h0' h0
      · rw [hsize]
        have : (64 + 48 * o.count).toNat = 64 + 48 * o.count.toNat := by
          have : (48 : UInt64).toNat = 48 := rfl
          rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.toNat_ofNat]; omega
        exact this
    have hp := dataPtr_toNat (A := o.pics) (by omega)
    have hd := dataPtr_toNat (A := o.drop) (by omega)
    exact ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩

/-- And so a drop of pictures' pictures account's first 64 bytes are clear of the drop's data
(`PicsApart`). -/
theorem openEnd_apart {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o : OpenArgs} (hs : OpenSetting s o ixPtr) (hcs : OpenCallSetting s o ixPtr)
    (ho : OpenChecked s a0 progId ixPtr ixLen o) (he : openEnd s o ≤ ixPtr.toNat) : PicsApart o := by
  rcases (openEnd_facts hs hcs ho he).2 with h0 | ⟨-, h2, h3⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h2, Or.inr h3⟩

/-- And they are before the instruction's data. -/
theorem openEnd_apart_ix {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o : OpenArgs} (hs : OpenSetting s o ixPtr) (hcs : OpenCallSetting s o ixPtr)
    (ho : OpenChecked s a0 progId ixPtr ixLen o) (he : openEnd s o ≤ ixPtr.toNat) (k : Nat) :
    PicsApartFrom o ixPtr.toNat k := by
  rcases (openEnd_facts hs hcs ho he).2 with h0 | ⟨h1, -, -⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)

/-- **An opening leaves the instruction's data as it was.** On the machine an opening runs on
(`OpenSetting`, `OpenCallSetting`), with the System program as lean-svm models it, and with the
instruction's data after the whole entry of the last account, Core's program (`hafter`: its 88 bytes,
its data, and the 10240 bytes that data may grow by; Solana puts the instruction's data after all the
accounts): an opening that goes through leaves every byte from `ixPtr` on as it was when it began.

An opening writes its stack, which is below the input; it calls the System program, which changes the
lamports of the collection and of the payer; it calls Metaplex Core, which may write only what
lean-svm's bound on a called program lets it, bytes of the five accounts it is given
(`coreCreateCollectionSigned_keeps`); and it writes the drop's data. All of those are before `ixPtr`.
Nothing is assumed of what Core does. -/
theorem openDrop_keeps_its_data (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        ∀ x : UInt64, ixPtr.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  obtain ⟨o, ho, hrun⟩ := openDrop_around_its_call a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs hsys hend x hx => ?_⟩
  obtain ⟨hafter, hpx⟩ := openEnd_facts hs hcs ho hend
  -- where the accounts are: one after another, each ending before the next begins
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hdl := hs.data_low
  have hstack := hs.stack
  have hroom := hcs.room
  have hlt := s.stackSp.toNat_lt
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  obtain ⟨t, t', accs, data, dataLen, hcall, -, ⟨hsp1, hsp2, hsp3⟩, ⟨r0, r1, r2, r3, r4⟩, -, -, -, -, hfr,
    -, -, -, hlast⟩ := hrun hs hsys (by omega)
  -- the length of an account's data is, at the call, what it was: the sweep changed lamports only
  have hclear : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat →
      (A.toNat + 16 ≤ o.collection.toNat ∨ o.collection.toNat ≤ A.toNat) →
      (A.toNat + 16 ≤ o.payer.toNat ∨ o.payer.toNat ≤ A.toNat) →
      A.toNat + 88 + lenOf s A + 10240 ≤ ixPtr.toNat →
      Clear t (t.stackSp.toNat - 456) t.stackSp.toNat A x := by
    intro A h1 hc hp h2
    have e80 : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by show (A + 80).toNat = _; aw
    have e : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
      readU64_congr (by omega) fun y y1 y2 => hfr y (by omega) (by omega) (by omega)
    exact ⟨by rw [e]; omega, Or.inl (by omega), Or.inr (by rw [e]; omega)⟩
  calc s'.mem x = t'.mem x := hlast x (Or.inr (by omega)) (by
        rcases hpx with h0 | ⟨hp1, hp2, -⟩
        · exact Or.inl h0
        · exact Or.inr ⟨hp2, Or.inr (by omega)⟩)
    _ = t.mem x := by
        refine coreCreateCollectionSigned_keeps hcall (by omega) x (Or.inr (by omega)) ?_
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · rw [r0]; exact hclear _ (by omega) (by omega) (by omega) (by omega)
        · rw [r1]; exact hclear _ (by omega) (by omega) (by omega) (by omega)
        · rw [r2]; exact hclear _ (by omega) (by omega) (by omega) (by omega)
        · rw [r3]; exact hclear _ (by omega) (by omega) (by omega) (by omega)
        · rw [r4]; exact hclear _ (by omega) (by omega) (by omega) (by omega)
    _ = s.mem x := hfr x (by omega) (Or.inr (by omega)) (Or.inr (by omega))

/-! ## The prefixes a drop records are text -/

/-- **An opening leaves the drop with prefixes that are text.** On the machine an opening runs on
(what `openDrop_keeps_its_data` assumes, and no more), an opening that goes through leaves the drop's
account recording a name prefix and a URI prefix that are text: the bytes at `offName` and at
`offUri` of its data, as many as the lengths at `offNameLen` and `offUriLen` say.

They are the bytes the opening checked (`OpenChecked.name_text`, `OpenChecked.uri_text`): it checked
them in the instruction's data before its two calls, copied them from there after
(`openDrop_records_prefixes`), and the instruction's data was the same then
(`openDrop_keeps_its_data`); and the lengths it recorded are the lengths it checked
(`LeanDrop.VerifyWrites.openDrop_lengths`). -/
theorem openDrop_prefixes_are_text (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        Text (s'.readBytes (AccountView.dataPtr o.drop + offName)
          (s'.readU8 (AccountView.dataPtr o.drop + offNameLen)).toNat) ∧
        Text (s'.readBytes (AccountView.dataPtr o.drop + offUri)
          (s'.readU8 (AccountView.dataPtr o.drop + offUriLen)).toNat)) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_its_data a0 n progId ixPtr ixLen s s' h
  obtain ⟨o1, ho1, hrec⟩ := openDrop_records_prefixes a0 n progId ixPtr ixLen s s' h
  obtain ⟨o2, ho2, hlen⟩ := openDrop_lengths a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho1
  obtain rfl := openChecked_unique ho ho2
  refine ⟨o, ho, fun hs hcs hsys hend => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have hkeep := hkeep hs hcs hsys hend
  have z1 := hs.sizes o.collection (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hdl := hs.data_low
  have hn := ho.name_fits
  have hu := ho.uri_fits
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  have hpa := openEnd_apart hs hcs ho hend
  obtain ⟨en, eu, -⟩ := hlen (by omega) hpa
  obtain ⟨pn, pu⟩ := hrec (by omega) (by omega) (Or.inr (by omega)) hpa (by
    rcases (openEnd_facts hs hcs ho hend).2 with h0 | ⟨h1, -, -⟩
    · exact Or.inl h0
    · right; left; omega)
  have i144 : (ixPtr + ixHeader).toNat = ixPtr.toNat + 352 := by show (ixPtr + 352).toNat = _; aw
  have i144n : (ixPtr + ixHeader + o.nameLen).toNat = ixPtr.toNat + 352 + o.nameLen.toNat := by
    show (ixPtr + 352 + o.nameLen).toNat = _; aw
  have kn : s'.readBytes (ixPtr + ixHeader) o.nameLen.toNat
      = s.readBytes (ixPtr + ixHeader) o.nameLen.toNat :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 _ => hkeep x (by omega)
  have ku : s'.readBytes (ixPtr + ixHeader + o.nameLen) o.uriLen.toNat
      = s.readBytes (ixPtr + ixHeader + o.nameLen) o.uriLen.toNat :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 _ => hkeep x (by omega)
  rw [en, eu, pn, pu, kn, ku]
  exact ⟨ho.name_text, ho.uri_text⟩

/-! ## The split an opening records -/

set_option maxHeartbeats 4000000 in
/-- **An opening copies the treasuries and the split, and they stay copied.** An opening that goes
through passed its checks, and in the state it ends in, the drop's account holds at `offTreasury` the
32 bytes at `ixTreasury` of the instruction's data, and at `offTreasury2` (bytes 352 to 453 of its
data) the 101 bytes at `ixTreasury2` (bytes 144 to 245): the other three treasuries' addresses, the
four shares and how many treasuries there are. The instruction's data is read as it is when the
opening ends; nothing it writes after the copies is in either place.

What is assumed: the drop's 560 bytes of data and the 245 bytes the instruction's data begins with do
not wrap around `2^64` and do not overlap. -/
theorem openDrop_records_treasuries (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 → ixPtr.toNat + 245 ≤ 2 ^ 64 →
        (ixPtr.toNat + 245 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
        PicsApart o → PicsApartFrom o ixPtr.toNat 345 →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury) 32
          = s'.readBytes (ixPtr + ixTreasury) 32 ∧
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury2) 101
          = s'.readBytes (ixPtr + ixTreasury2) 101 ∧
        (ixPtr.toNat + 345 ≤ 2 ^ 64 →
          (ixPtr.toNat + 345 ≤ (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
          s'.readBytes (AccountView.dataPtr o.drop + offPhase2) 97
            = s'.readBytes (ixPtr + ixPhase2) 97) ∧
        s'.readBytes (AccountView.dataPtr o.drop + offCreator) 32
          = s'.readBytes (ixPtr + ixCreator) 32 ∧
        (ixPtr.toNat + 347 ≤ 2 ^ 64 →
          (ixPtr.toNat + 347 ≤ (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ ixPtr.toNat) →
          s'.readU8 (AccountView.dataPtr o.drop + offCards) = s'.readU8 (ixPtr + ixCards))) := by
  unfold openDrop at h
  obtain ⟨o, s0, hch, h⟩ := bind_ok h
  obtain ⟨-, ho⟩ := openChecks_ok _ _ _ _ _ _ _ _ hch
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨collBump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨royalty, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  -- the checks of the authority's address and of the collection's, the sweep, and the call to
  -- Metaplex Core
  obtain ⟨yes, s1, -, h⟩ := bind_ok h
  obtain ⟨_, s2, -, h⟩ := bind_ok h
  obtain ⟨yesc, s1, -, h⟩ := bind_ok h
  obtain ⟨_, s2, -, h⟩ := bind_ok h
  obtain ⟨stray, s2, -, h⟩ := bind_ok h
  obtain ⟨s2, -, h⟩ := when_ok h
  obtain ⟨data, s2, -, h⟩ := bind_ok h
  obtain ⟨dataLen, s3, -, h⟩ := bind_ok h
  obtain ⟨accs, s4, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, s5, -, h⟩ := bind_ok h
  obtain ⟨_, t0, -, h⟩ := bind_ok h
  obtain ⟨_, t, -, h⟩ := bind_ok h
  -- what it checks of the collection Core made
  obtain ⟨b, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨clen, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨k, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨b, t1, -, h⟩ := bind_ok h
  obtain ⟨_, t1, -, h⟩ := bind_ok h
  obtain ⟨t1, -, h⟩ := when_ok h
  -- the writes to the drop's account
  obtain ⟨_, c1, hc1, h⟩ := bind_ok h  -- the treasury's address
  obtain ⟨_, cs, hcs, h⟩ := bind_ok h  -- the other treasuries, their shares and how many
  obtain ⟨_, cp, hcp, h⟩ := bind_ok h  -- the other phases and how many
  obtain ⟨_, c2, hc2, h⟩ := bind_ok h  -- the creator's
  obtain ⟨_, cr, hcr, h⟩ := bind_ok h  -- the root of the allowlist
  obtain ⟨_, c3, hc3, h⟩ := bind_ok h  -- the collection's
  obtain ⟨_, c4, hm1, h⟩ := bind_ok h  -- the name prefix
  obtain ⟨_, c5, hm2, h⟩ := bind_ok h  -- the URI prefix
  obtain ⟨_, c6, hb1, h⟩ := bind_ok h  -- the bump
  obtain ⟨_, c7, hb2, h⟩ := bind_ok h  -- the name's length
  obtain ⟨_, c8, hb3, h⟩ := bind_ok h  -- the URI's
  obtain ⟨_, cL, hL, h⟩ := bind_ok h   -- the limit per wallet
  obtain ⟨_, sa, hA, h⟩ := bind_ok h   -- the start
  obtain ⟨_, sb0, hB, h⟩ := bind_ok h   -- the stop
  obtain ⟨_, sp8, hP8, h⟩ := bind_ok h  -- how many pictures
  obtain ⟨sbx, hpics, h⟩ := when6_ok h   -- and the pictures account
  obtain ⟨kb, sk, hk1, h⟩ := bind_ok h -- and the cards per pack
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk1
  obtain ⟨_, sb, hk2, h⟩ := bind_ok h
  obtain ⟨_, w3, h3, h⟩ := bind_ok h
  obtain ⟨_, w4, h4, h⟩ := bind_ok h
  obtain ⟨_, w5, h5, h⟩ := bind_ok h
  obtain ⟨_, w6, h6, h⟩ := bind_ok h
  refine ⟨o, ho, fun hd560 hix hdis hpa hpf => ?_⟩
  unfold PicsApart at hpa
  unfold PicsApartFrom at hpf
  have hn := ho.name_fits
  have hu := ho.uri_fits
  generalize AccountView.dataPtr o.drop = d at *
  have e48 : (d + offTreasury).toNat = d.toNat + 48 := by show (d + 48).toNat = _; aw
  have e288 : (d + offCreator).toNat = d.toNat + 288 := by show (d + 288).toNat = _; aw
  have e320 : (d + offRoot).toNat = d.toNat + 320 := by show (d + 320).toNat = _; aw
  have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
  have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
  have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
  have e352 : (d + offTreasury2).toNat = d.toNat + 352 := by show (d + 352).toNat = _; aw
  have i48 : (ixPtr + ixTreasury).toNat = ixPtr.toNat + 48 := by show (ixPtr + 48).toNat = _; aw
  have i144 : (ixPtr + ixTreasury2).toNat = ixPtr.toNat + 144 := by
    show (ixPtr + 144).toNat = _; aw
  have e101 : (101 : UInt64).toNat = 101 := rfl
  -- the two copies, and what is written after them
  obtain ⟨C1, k1⟩ := VerifyAllowlist.pubkeyCopy_run hc1 (by omega)
  have W := VerifyNames.memcpy_ok hcs (by rw [e352, e101]; omega) (by rw [i144, e101]; omega)
    (by rw [e352, i144, e101]; omega)
  have wb := W.bytes
  have wf := W.frame
  rw [readBytes_length, e101] at wb wf
  obtain ⟨C2, k2⟩ := VerifyAllowlist.pubkeyCopy_run hc2 (by omega)
  obtain ⟨CR, -⟩ := VerifyAllowlist.pubkeyCopy_run hcr (by omega)
  obtain ⟨C3, -⟩ := VerifyAllowlist.pubkeyCopy_run hc3 (by omega)
  have M1 := memcpy_touch hm1 (by omega)
  have M2 := memcpy_touch hm2 (by omega)
  rw [e48] at C1
  rw [e288] at C2
  rw [e320] at CR
  rw [e80] at C3
  rw [e112] at M1
  rw [e144] at M2
  have L1 : Touch c5 cL d.toNat (d.toNat + 16) :=
    (((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
      (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
      (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
        (by show (d + 10).toNat + 1 ≤ _; aw))).trans
      (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
        (by omega))
  have H2 : Touch cL sb0 (d.toNat + 272) (d.toNat + 288) :=
    (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
      (by omega)).trans
    (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
      (by omega))
  have L2 : Touch sb s' d.toNat (d.toNat + 48) :=
    ((((storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
      (by omega)).trans
    (storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
      (by omega))).trans
    (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
      (by omega))).trans
    (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
      (by omega))).trans
    (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
      (by omega))
  have e456 : (d + offPhase2).toNat = d.toNat + 456 := by show (d + 456).toNat = _; aw
  have e97 : (97 : UInt64).toNat = 97 := rfl
  have MP := memcpy_touch hcp (by rw [e456, e97]; omega)
  rw [e456, e97] at MP
  -- after the third copy: only bytes 0 to 48, 80 to 352 of the drop's data
  have PF : ∀ x : UInt64, x.toNat ≠ d.toNat + 553 → x.toNat ≠ d.toNat + 554 →
      ((d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 560) ∨
        (ixPtr.toNat ≤ x.toNat ∧ x.toNat < ixPtr.toNat + 345)) → sb.mem x = sb0.mem x := by
    intro x hx1 hx4 hx2
    rw [cardsStore_frame hk2 x hx4 hd560]
    have T8 : Touch sb0 sp8 (d.toNat + 553) (d.toNat + 554) :=
      storeU8_touch hP8 (by show _ ≤ (d + 553).toNat; aw) (by show (d + 553).toNat + 1 ≤ _; aw)
    refine Eq.trans ?_ (T8.frame x (by omega))
    by_cases hc : (o.count != 0) = true
    · rw [if_pos hc] at hpics
      have h0 : o.count ≠ 0 := by simpa using hc
      rcases hpa with hpa | ⟨hp64, hpa⟩
      · exact absurd hpa h0
      refine (picsHeader_touch hpics hp64).frame x ?_
      rcases hpf with h1 | h1 | h1
      · exact absurd h1 h0
      · omega
      · omega
    · rw [if_neg hc] at hpics
      obtain ⟨-, rfl⟩ := pure_ok' hpics
      rfl
  have G' : ∀ x : UInt64, (x.toNat < d.toNat ∨ (d.toNat + 48 ≤ x.toNat ∧ x.toNat < d.toNat + 80) ∨
      (d.toNat + 352 ≤ x.toNat ∧ x.toNat < d.toNat + 553) ∨ d.toNat + 560 ≤ x.toNat) →
      ((d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 560) ∨
        (ixPtr.toNat ≤ x.toNat ∧ x.toNat < ixPtr.toNat + 345)) → s'.mem x = cp.mem x :=
    fun x hx hw =>
    (L2.frame x (by omega)).trans <| (PF x (by omega) (by omega) hw).trans <| (H2.frame x (by omega)).trans <|
      (L1.frame x (by omega)).trans <|
      (M2.frame x (by omega)).trans <| (M1.frame x (by omega)).trans <| (C3.frame x (by omega)).trans <|
      (CR.frame x (by omega)).trans (C2.frame x (by omega))
  -- after the second: and bytes 456 to 553
  have G : ∀ x : UInt64, (x.toNat < d.toNat ∨ (d.toNat + 48 ≤ x.toNat ∧ x.toNat < d.toNat + 80) ∨
      (d.toNat + 352 ≤ x.toNat ∧ x.toNat < d.toNat + 456) ∨ d.toNat + 560 ≤ x.toNat) →
      ((d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + 560) ∨
        (ixPtr.toNat ≤ x.toNat ∧ x.toNat < ixPtr.toNat + 345)) →
      s'.mem x = cs.mem x := fun x hx hw =>
    (G' x (by omega) hw).trans (MP.frame x (by omega))
  refine ⟨?_, ?_, fun hix' hdis' => ?_, ?_, fun hix2 hdis2 => ?_⟩
  · calc s'.readBytes (d + offTreasury) 32
        = c1.readBytes (d + offTreasury) 32 :=
          readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G x (by omega) (by omega)).trans (wf x (by omega))
      _ = t1.readBytes (ixPtr + ixTreasury) 32 := k1 (by omega) (by omega)
      _ = s'.readBytes (ixPtr + ixTreasury) 32 :=
          (readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G x (by omega) (by omega)).trans <| (wf x (by omega)).trans (C1.frame x (by omega))).symm
  · calc s'.readBytes (d + offTreasury2) 101
        = cs.readBytes (d + offTreasury2) 101 :=
          readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => G x (by omega) (by omega)
      _ = c1.readBytes (ixPtr + ixTreasury2) 101 := wb
      _ = s'.readBytes (ixPtr + ixTreasury2) 101 :=
          (readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G x (by omega) (by omega)).trans (wf x (by omega))).symm
  · have i248 : (ixPtr + ixPhase2).toNat = ixPtr.toNat + 248 := by
      show (ixPtr + 248).toNat = _; aw
    have WP := VerifyNames.memcpy_ok hcp (by rw [e456, e97]; omega) (by rw [i248, e97]; omega)
      (by rw [e456, i248, e97]; omega)
    have wpb := WP.bytes
    have wpf := WP.frame
    rw [readBytes_length, e97] at wpb wpf
    calc s'.readBytes (d + offPhase2) 97
        = cp.readBytes (d + offPhase2) 97 :=
          readBytes_eq_of_mem_eq (by omega) fun x x1 x2 => G' x (by omega) (by omega)
      _ = cs.readBytes (ixPtr + ixPhase2) 97 := wpb
      _ = s'.readBytes (ixPtr + ixPhase2) 97 :=
          (readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (G' x (by omega) (by omega)).trans (wpf x (by omega))).symm
  · -- the creator's address: bytes 288 to 320, which nothing written after its copy is at
    have i80 : (ixPtr + ixCreator).toNat = ixPtr.toNat + 80 := by show (ixPtr + 80).toNat = _; aw
    calc s'.readBytes (d + offCreator) 32
        = c2.readBytes (d + offCreator) 32 :=
          readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            (L2.frame x (by omega)).trans <| (PF x (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩)).trans <|
              (H2.frame x (by omega)).trans <| (L1.frame x (by omega)).trans <|
              (M2.frame x (by omega)).trans <| (M1.frame x (by omega)).trans <|
              (C3.frame x (by omega)).trans (CR.frame x (by omega))
      _ = cp.readBytes (ixPtr + ixCreator) 32 := k2 (by omega) (by omega)
      _ = s'.readBytes (ixPtr + ixCreator) 32 :=
          (readBytes_eq_of_mem_eq (by omega) fun x x1 x2 =>
            G' x (by omega) (Or.inr ⟨by omega, by omega⟩)).symm
  · -- the cards per pack: byte 554, written after the pictures from byte 346 of the instruction's
    -- data, and over by nothing but the counts after
    have e554 : (d + offCards).toNat = d.toNat + 554 := by show (d + 554).toNat = _; aw
    have i346 : (ixPtr + ixCards).toNat = ixPtr.toNat + 346 := by show (ixPtr + 346).toNat = _; aw
    show s'.mem (d + offCards) = s'.mem (ixPtr + ixCards)
    rw [L2.frame (d + offCards) (by omega), L2.frame (ixPtr + ixCards) (by omega),
      cardsStore_frame hk2 (ixPtr + ixCards) (by omega) hd560, VerifyNames.storeU8_ok hk2,
      VerifyNames.mem_writeU8, ite_eq_left rfl]
    rfl

/-- **The keys at two lists of addresses, read in two states, are the same lists**, and the second
list has no two the same: then neither has the first. -/
theorem apart_of_bytes {s s' : SvmState} {l l' : List Ptr} (n : Nat)
    (hmap : l.map (fun p => s'.readBytes p 32) = l'.map (fun p => s.readBytes p 32))
    (h : (l'.take n).Pairwise fun p q => ¬ SameKey s p q) :
    (l.take n).Pairwise fun p q => ¬ SameKey s' p q := by
  have h1 : ((l'.take n).map fun p => s.readBytes p 32).Pairwise (fun a b => a ≠ b) :=
    List.pairwise_map.mpr (h.imp fun hk e => hk (sameKey_of_bytes e))
  rw [List.map_take, ← hmap, ← List.map_take] at h1
  exact (List.pairwise_map.mp h1).imp fun hne hk => hne (sameKey_bytes hk)

/-- **An opening leaves a split the drop can pay.** On the machine an opening runs on (what
`openDrop_keeps_its_data` assumes, and no more), an opening that goes through leaves the drop's
account recording a split the program pays by (`DropSplit`): its count of treasuries is 1 to 4, the
shares of those it has are each at least one percent and the others' 0, they add up to 100, and no
two of the treasuries it has are at the same address. So the bytes it leaves at `offTreasury2` pass
the opening's own check of them (`splitStep`, `LeanDrop.Verify.splitStep_succeeds`).

They are the bytes the opening checked (`OpenChecked.split`): it checked them in the instruction's
data before its two calls, copied them from there after (`openDrop_records_treasuries`), and the
instruction's data was the same then (`openDrop_keeps_its_data`). Over the drop's life the split does
not change (`LeanDrop.VerifyHistory.History.split`). -/
theorem openDrop_records_a_split (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        DropSplit s' (AccountView.dataPtr o.drop)) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_its_data a0 n progId ixPtr ixLen s s' h
  obtain ⟨o1, ho1, hrec⟩ := openDrop_records_treasuries a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho1
  refine ⟨o, ho, fun hs hcs hsys hend => ?_⟩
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
  obtain ⟨r1, r2, -⟩ := hrec (by omega) (by omega) (Or.inr (by omega)) (openEnd_apart hs hcs ho hend)
    (openEnd_apart_ix hs hcs ho hend 345)
  have i48 : (ixPtr + ixTreasury).toNat = ixPtr.toNat + 48 := by show (ixPtr + 48).toNat = _; aw
  have i144 : (ixPtr + ixTreasury2).toNat = ixPtr.toNat + 144 := by
    show (ixPtr + 144).toNat = _; aw
  -- in the end the instruction's data is as it began
  have kx1 : s'.readBytes (ixPtr + ixTreasury) 32 = s.readBytes (ixPtr + ixTreasury) 32 :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 _ => hkeep x (by omega)
  have kx2 : s'.readBytes (ixPtr + ixTreasury2) 101 = s.readBytes (ixPtr + ixTreasury2) 101 :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 _ => hkeep x (by omega)
  rw [kx1] at r1
  rw [kx2] at r2
  generalize AccountView.dataPtr o.drop = d at *
  -- the 101 bytes, byte by byte
  have byte : ∀ i : Nat, i < 101 →
      s'.mem (d + offTreasury2 + UInt64.ofNat i) = s.mem (ixPtr + ixTreasury2 + UInt64.ofNat i) := by
    intro i hi
    have := congrArg (fun l => l.getD i 0) r2
    rwa [VerifyCore.readBytes_getD _ _ _ _ hi, VerifyCore.readBytes_getD _ _ _ _ hi] at this
  have hc : s'.readU8 (d + offTreasuries) = s.readU8 (ixPtr + ixTreasuries) := by
    have := byte 100 (by decide)
    have ea : d + offTreasury2 + UInt64.ofNat 100 = d + offTreasuries := by rw [UInt64.add_assoc]; rfl
    have eb : ixPtr + ixTreasury2 + UInt64.ofNat 100 = ixPtr + ixTreasuries := by
      rw [UInt64.add_assoc]; rfl
    rw [ea, eb] at this
    exact this
  have hsh : ∀ k : UInt64, k.toNat < 4 →
      s'.readU8 (d + offShares + k) = s.readU8 (ixPtr + ixShares + k) := by
    intro k hk
    have := byte (96 + k.toNat) (by omega)
    have ea : d + offTreasury2 + UInt64.ofNat (96 + k.toNat) = d + offShares + k := by
      rw [UInt64.add_assoc, UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
      show (352 + (96 + k.toNat) % 2 ^ 64) % 2 ^ 64 = (448 + k.toNat) % 2 ^ 64
      omega
    have eb : ixPtr + ixTreasury2 + UInt64.ofNat (96 + k.toNat) = ixPtr + ixShares + k := by
      rw [UInt64.add_assoc, UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
      show (144 + (96 + k.toNat) % 2 ^ 64) % 2 ^ 64 = (240 + k.toNat) % 2 ^ 64
      omega
    rw [ea, eb] at this
    exact this
  have hs0 : s'.readU8 (d + offShares) = s.readU8 (ixPtr + ixShares) := by
    have := hsh 0 (by decide)
    rwa [UInt64.add_zero, UInt64.add_zero] at this
  -- the four addresses
  have e101 : (101 : Nat) = 32 + (32 + (32 + 5)) := rfl
  rw [e101, VerifyNames.readBytes_append, VerifyNames.readBytes_append,
    VerifyNames.readBytes_append, VerifyNames.readBytes_append, VerifyNames.readBytes_append,
    VerifyNames.readBytes_append] at r2
  obtain ⟨k2, r2⟩ := List.append_inj r2 (by simp [readBytes_length])
  obtain ⟨k3, r2⟩ := List.append_inj r2 (by simp [readBytes_length])
  obtain ⟨k4, -⟩ := List.append_inj r2 (by simp [readBytes_length])
  have ea3 : d + offTreasury2 + UInt64.ofNat 32 = d + offTreasury3 := by rw [UInt64.add_assoc]; rfl
  have ea4 : d + offTreasury2 + UInt64.ofNat 32 + UInt64.ofNat 32 = d + offTreasury4 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  have eb4 : ixPtr + ixTreasury2 + UInt64.ofNat 32 + UInt64.ofNat 32 = ixPtr + ixTreasury2 + 64 := by
    rw [UInt64.add_assoc (ixPtr + ixTreasury2)]; rfl
  rw [ea3] at k3
  rw [ea4, eb4] at k4
  have hmap : (dropTreasuryKeys d).map (fun p => s'.readBytes p 32)
      = (ixTreasuryKeys ixPtr).map (fun p => s.readBytes p 32) := by
    simp only [dropTreasuryKeys, ixTreasuryKeys, List.map_cons, List.map_nil]
    rw [r1, k2, k3, k4]
    rfl
  have hsp := ho.split
  unfold DropSplit
  refine ⟨?_, ?_⟩
  · rw [hc, hs0, hsh 1 (by decide), hsh 2 (by decide), hsh 3 (by decide)]
    exact hsp.split
  · rw [hc]
    exact apart_of_bytes _ hmap hsp.apart

/-- **An opening leaves phases a drop can sell in.** On the machine an opening runs on (what
`openDrop_keeps_its_data` assumes, and no more), an opening that goes through leaves the drop's
account with phases as its checks require (`LeanDrop.VerifyHistory.PhasesValid`): one to three,
each starting after the one before, the stop (if any) after the last one's start, and each one's
price times the cap fitting in 64 bits.

They are the phases the opening checked (`OpenChecked.phases`): it checked them in the instruction's
data before its two calls, copied them from there after (`openDrop_records_treasuries`), and the
instruction's data was the same then (`openDrop_keeps_its_data`); the first phase's start and price,
the stop and the cap it wrote itself (`LeanDrop.VerifyWrites.openDrop_ok`). Over the drop's life
they do not change (`LeanDrop.VerifyHistory.History.terms`). -/
theorem openDrop_records_valid_phases (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        PhasesValid (s'.readBytes (AccountView.dataPtr o.drop) 560)) := by
  obtain ⟨o, ho, hkeep⟩ := openDrop_keeps_its_data a0 n progId ixPtr ixLen s s' h
  obtain ⟨o1, ho1, hrec⟩ := openDrop_records_treasuries a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho1
  obtain ⟨o2, ho2, hw⟩ := openDrop_ok a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho2
  refine ⟨o, ho, fun hs hcs hsys hend => ?_⟩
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
  obtain ⟨-, -, r3, -⟩ := hrec (by omega) (by omega) (Or.inr (by omega)) (openEnd_apart hs hcs ho hend)
    (openEnd_apart_ix hs hcs ho hend 345)
  have r3 := r3 (by omega) (Or.inr (by omega))
  obtain ⟨-, hcap, hprice, -, -, -, hstart, hstop⟩ := hw (by omega) (openEnd_apart hs hcs ho hend)
  have i248 : (ixPtr + ixPhase2).toNat = ixPtr.toNat + 248 := by show (ixPtr + 248).toNat = _; aw
  -- in the end the instruction's data is as it began
  have kx : s'.readBytes (ixPtr + ixPhase2) 97 = s.readBytes (ixPtr + ixPhase2) 97 :=
    readBytes_eq_of_mem_eq (by omega) fun x x1 _ => hkeep x (by omega)
  rw [kx] at r3
  have hv := ho.phases
  generalize AccountView.dataPtr o.drop = d at *
  -- the 97 bytes, as words and a byte
  have q : ∀ off : Nat, off + 8 ≤ 97 →
      (s'.readU64 (d + offPhase2 + UInt64.ofNat off)).toNat
        = (s.readU64 (ixPtr + ixPhase2 + UInt64.ofNat off)).toNat := by
    intro off hoff
    rw [← u64At_readBytes s' _ 97 off hoff, ← u64At_readBytes s _ 97 off hoff, r3]
  have q96 : (s'.mem (d + offPhase2 + UInt64.ofNat 96)).toNat
      = (s.mem (ixPtr + ixPhase2 + UInt64.ofNat 96)).toNat := by
    rw [← byteAt_readBytes s' _ 97 96 (by omega), ← byteAt_readBytes s _ 97 96 (by omega), r3]
  have a0' : ∀ x : UInt64, x + UInt64.ofNat 0 = x := fun x => UInt64.add_zero x
  have q0 := q 0 (by omega)
  have q8 := q 8 (by omega)
  have q48 := q 48 (by omega)
  have q56 := q 56 (by omega)
  rw [a0', a0'] at q0
  rw [UInt64.add_assoc, UInt64.add_assoc] at q8 q48 q56 q96
  unfold PhasesValid phases start stop start2 start3 cap price price2 price3
  rw [byteAt_readBytes s' d 560 552 (by omega), u64At_readBytes s' d 560 272 (by omega),
    u64At_readBytes s' d 560 280 (by omega), u64At_readBytes s' d 560 456 (by omega),
    u64At_readBytes s' d 560 504 (by omega), u64At_readBytes s' d 560 16 (by omega),
    u64At_readBytes s' d 560 24 (by omega), u64At_readBytes s' d 560 464 (by omega),
    u64At_readBytes s' d 560 512 (by omega)]
  have e552 : d + UInt64.ofNat 552 = d + (offPhase2 + UInt64.ofNat 96) := rfl
  have e456 : d + UInt64.ofNat 456 = d + offPhase2 := rfl
  have e504 : d + UInt64.ofNat 504 = d + (offPhase2 + UInt64.ofNat 48) := rfl
  have e464 : d + UInt64.ofNat 464 = d + (offPhase2 + UInt64.ofNat 8) := rfl
  have e512 : d + UInt64.ofNat 512 = d + (offPhase2 + UInt64.ofNat 56) := rfl
  have e272 : d + UInt64.ofNat 272 = d + offStart := rfl
  have e280 : d + UInt64.ofNat 280 = d + offStop := rfl
  have e16 : d + UInt64.ofNat 16 = d + offCap := rfl
  have e24 : d + UInt64.ofNat 24 = d + offPrice := rfl
  rw [e552, e456, e504, e464, e512, e272, e280, e16, e24, q96, q0, q48, q8, q56, hstart, hstop,
    hcap, hprice]
  have f96 : ixPtr + (ixPhase2 + UInt64.ofNat 96) = ixPtr + ixPhases := rfl
  have f48 : ixPtr + (ixPhase2 + UInt64.ofNat 48) = ixPtr + ixPhase3 := rfl
  have f8 : ixPtr + (ixPhase2 + UInt64.ofNat 8) = ixPtr + (ixPhase2 + 8) := rfl
  have f56 : ixPtr + (ixPhase2 + UInt64.ofNat 56) = ixPtr + (ixPhase3 + 8) := rfl
  rw [f96, f48, f8, f56]
  exact hv

/-! ## Over a drop's whole life -/

/-- **The two prefixes a drop records are text**, said of the 560 bytes of its account's data
(`LeanDrop.VerifyHistory`): the name prefix is the bytes from 112 (`offName`), as many as byte 9
(`offNameLen`) says, and the URI prefix the bytes from 144 (`offUri`), as many as byte 10
(`offUriLen`) says. -/
structure TextPrefixes (b : List UInt8) : Prop where
  name : Text ((b.drop 112).take (byteAt b 9))
  uri : Text ((b.drop 144).take (byteAt b 10))

/-- `TextPrefixes` of a drop's bytes is that the two prefixes read from the state they were read in
are text, where the lengths fit (`LeanDrop.VerifyNames.Lengths`, which every drop with a history has:
`History.fits`). -/
theorem textPrefixes_readBytes (s : SvmState) (d : UInt64) (hl : Lengths s d) :
    TextPrefixes (s.readBytes d 560) ↔
      Text (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat) ∧
      Text (s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat) := by
  have hn : (s.mem (d + UInt64.ofNat 9)).toNat ≤ 32 := hl.name
  have hu : (s.mem (d + UInt64.ofNat 10)).toNat ≤ 128 := hl.uri
  have e9 := byteAt_readBytes s d 560 9 (by omega)
  have e10 := byteAt_readBytes s d 560 10 (by omega)
  have en : ((s.readBytes d 560).drop 112).take (s.mem (d + UInt64.ofNat 9)).toNat
      = s.readBytes (d + UInt64.ofNat 112) (s.mem (d + UInt64.ofNat 9)).toNat := by
    rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]
  have eu : ((s.readBytes d 560).drop 144).take (s.mem (d + UInt64.ofNat 10)).toNat
      = s.readBytes (d + UInt64.ofNat 144) (s.mem (d + UInt64.ofNat 10)).toNat := by
    rw [drop_readBytes s d (by omega), take_readBytes _ _ (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    rw [e9, en] at h1
    rw [e10, eu] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [e9, en]; exact h1, by rw [e10, eu]; exact h2⟩

/-- **An opening leaves text.** On the machine an opening runs on (what `openDrop_prefixes_are_text`
assumes), an opening that goes through is a first step of a history
(`LeanDrop.VerifyHistory.Opens`), and the bytes it leaves in the drop's account have prefixes that
are text. -/
theorem openDrop_leaves_text_prefixes (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → SystemModelled s →
        openEnd s o ≤ ixPtr.toNat →
        Opens (s'.readBytes (AccountView.dataPtr o.drop) 560) ∧
        TextPrefixes (s'.readBytes (AccountView.dataPtr o.drop) 560)) := by
  obtain ⟨o, ho, htext⟩ := openDrop_prefixes_are_text a0 n progId ixPtr ixLen s s' h
  obtain ⟨o2, ho2, hlen⟩ := openDrop_lengths a0 n progId ixPtr ixLen s s' h
  obtain rfl := openChecked_unique ho ho2
  refine ⟨o, ho, fun hs hcs hsys hend => ?_⟩
  have hafter := (openEnd_facts hs hcs ho hend).1
  have z1 := hs.sizes o.collection (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have hd := dataPtr_toNat (A := o.drop) (by omega)
  have hd352 : (AccountView.dataPtr o.drop).toNat + 560 ≤ 2 ^ 64 := by omega
  obtain ⟨-, -, hl⟩ := hlen (by omega) (openEnd_apart hs hcs ho hend)
  exact ⟨⟨a0, n, progId, ixPtr, ixLen, s, s', o, h, ho, hd352, openEnd_apart hs hcs ho hend, rfl⟩,
    (textPrefixes_readBytes s' _ hl).mpr (htext hs hcs hsys hend)⟩

/-- **Text stays text.** If the opening of a drop left prefixes that are text, they are text after
any sequence of claims and handings back: the terms of a drop never change
(`LeanDrop.VerifyHistory.History.terms`), and the two prefixes and their lengths are among them.

That the opening left them so is a hypothesis here, and `openDrop_leaves_text_prefixes` is where it
comes from: it is so of an opening on the machine an opening runs on. It is not derived from
`History b0 b` alone: `LeanDrop.VerifyHistory.Opens` assumes of that machine only that the drop's
560 bytes do not wrap around `2^64`, which says nothing of where the stack and the accounts are
against the instruction's data. -/
theorem _root_.LeanDrop.VerifyHistory.History.text {b0 b : List UInt8} (h : History b0 b)
    (h0 : TextPrefixes b0) : TextPrefixes b := by
  have ht := h.terms
  exact ⟨by
      rw [byteAt_of_terms ht 9 (by omega), slice_of_terms ht 112 _ (Or.inr (by omega))]
      exact h0.name,
    by
      rw [byteAt_of_terms ht 10 (by omega), slice_of_terms ht 144 _ (Or.inr (by omega))]
      exact h0.uri⟩

/-- **So every NFT's name and URI are text.** Take a drop whose opening left prefixes that are text,
after any history, and any state `s` in which its account's data, at `d`, holds what that history
left: the state a claim begins in, by what `History` assumes of Solana. The name and the URI that
claim gives its NFT (`LeanDrop.VerifyCore.nftName`, `nftUri`: what `LeanDrop.VerifyFrame.claim_names_the_nft`
says Metaplex Core is asked for) are text. -/
theorem _root_.LeanDrop.VerifyHistory.History.nfts_are_text {b0 b : List UInt8} (h : History b0 b)
    (h0 : TextPrefixes b0) {s : SvmState} {d : UInt64} (hb : s.readBytes d 560 = b) :
    Text (nftName s d) ∧ Text (nftUri s d) := by
  subst hb
  have hl := (fits_readBytes s d).mp h.fits
  obtain ⟨hn, hu⟩ := (textPrefixes_readBytes s d hl).mp (h.text h0)
  exact ⟨nftName_text s d hn, nftUri_text s d hu⟩

end LeanDrop.VerifyText
