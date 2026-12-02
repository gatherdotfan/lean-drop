import LeanDrop.VerifyCore

/-!
# The NFT a claim leaves, whatever Metaplex Core does

Until a claim read back what Core made, everything known of the NFT itself rested on a model of Core
(`LeanDrop.VerifyCore.CoreModelled`: `claim_mints`, `claim_makes_the_nft`). A claim now checks the
asset's account after its call (`LeanDrop.checkMinted`, verified in `LeanDrop.VerifyMinted`), and a
claim whose check fails does not go through. So of a claim that goes through, with nothing assumed of
the program that answers at Core's address:

* `mint_leaves_the_nft`: the minting (`LeanDrop.VerifyFrame.mint`: the instruction's data, the six
  accounts, the call, the check) ends with the asset's account owned by Core's address and holding
  exactly the asset that was asked for.
* `claim_leaves_the_nft`: **the theorem to cite.** In the state `s'` a claim ends in, the asset's
  account is owned by Core's address, its data is `75 + name + URI` bytes long, and those bytes are
  `LeanDrop.VerifyCore.assetV1` of the buyer's address, the collection's address, and the name and the
  URI of the drop's next NFT (`LeanDrop.VerifyCore.nftName`, `nftUri`), all four as they were in the
  state `s` the claim began in. It is of both kinds of claim: one whose treasury has its own account,
  and one whose treasury is the buyer, named twice.
* `claim_leaves_an_nft_of_the_drop`: the same with the collection's address as the drop's account
  records it, and the owner the instruction's first account, which signed.
* `claim_leaves_the_nfts`, `claim_leaves_nfts_of_the_drop`: the same of each NFT of a claim of up to
  five, its sixth account and then the new assets its checks found past all its other accounts, in
  order, numbered one more than the drop had minted and on (`HasNft`, `nameOf`, `uriOf`). A claim of
  more than one NFT calls Core once for each, and for it `LeanDrop.VerifyFrame.ManySetting` is
  assumed: lean-svm's machine lets a called program set the length of any account it is given to any
  number, and bounds what the next call may write by it (see `LeanDrop.VerifyFrame.CallsKeepLengths`).

These three facts are `LeanDrop.VerifyCore.Claimed`'s `owner`, `len` and `data` (and `Minted`'s, and
`LeanDrop.VerifyOwn.Claimed`'s), word for word, without `CoreModelled`, without `CollectionFits`, and
without `LeanDrop.VerifyChecks.DistinctAccounts`: nothing is assumed here of two entries of the input
holding one address.

## Why it holds

`checkMinted` compares the asset's account, as it is after the call, with the buyer's address, the
collection's address and the instruction's data the claim built, as *they* are after the call. So
three things must have come through the call unchanged, and one after it:

* the instruction's data is on the claim's stack, above the 576 bytes the call's wrapper takes, and
  lean-svm lets a called program write no byte of the caller's stack but the lengths in the six
  `SolAccountInfo`s inside those 576 (`LeanDrop.VerifyFrame.coreCreateSigned_keeps`);
* an account's address is bytes 8 to 40 of its entry, and what a called program may write of an
  account it was given begins at byte 40, with its owner
  (`LeanDrop.VerifyFrame.cpiAccountWritable_false`); and the addresses of the buyer and the collection
  are not within the reach of any other account Core was given, each entry ending before the next
  begins (`LeanDrop.VerifyFrame.Layout`);
* and what a claim writes after the check is the drop's two counts and, on a drop with a limit per
  wallet, the buyer's count in the receipt, which is the entry after Metaplex Core's, past all eight
  accounts (`LeanDrop.VerifyFrame.receipt_above`, by way of
  `LeanDrop.VerifyFrame.claim_around_its_calls`). Neither is in the asset's account.

## What is assumed

`LeanDrop.VerifyFrame.Setting`, of the machine, and `LeanDrop.VerifyNames.Lengths`, which is an
invariant of a drop. Of Metaplex Core, nothing. Of the System program, one of two things:

* `LeanDrop.VerifyFrame.SystemModelled`: it is as lean-svm models it; or
* `NoTransfer`: the claim does not call it. There is no one to pay (the drop is free, or the treasury
  is the buyer) and nothing at the new asset's address to sweep. Then nothing is assumed of it.

That is less than `LeanDrop.VerifyFrame.claim_names_the_nft` and `claim_keeps_the_rest` take (they ask
the model unless the drop is free and the address empty; a claim by the drop's own treasury, at any
price, with nothing to sweep, is `NoTransfer` too). It is more than
`LeanDrop.VerifyClaimSends.claim_sends` takes (`AtMostOneTransfer`: at most one call to the System
program), and it cannot be that little. `claim_sends` is about the memory the call to Core is made
with; this is about what is there after it. One call to an arbitrary System program is enough to
break it in lean-svm's machine: a claim that pays gives that program the buyer's account as writable,
and lean-svm's bound on a called program (`cpiAddrWritable`) lets it rewrite the length of the data of
an account it was given. Core is then given the buyer with that length, and the bound on *Core* is
taken from it: with the length made out to be `2^64 - 1`, Core may write every byte of memory but one,
the claim's stack among them. A Core that made an asset with another name and wrote that name over
the instruction's data on the stack would pass the check. (This is about lean-svm's machine. On
Solana the System program does not do that, and no program can write another's stack.)

## What these do not say

That a claim goes through, which takes a Core that makes the asset. Nor what else Core did: the
lamports of the asset and of the buyer, and the collection's counts, are still known only with Core
as modelled (`LeanDrop.VerifyCore.claim_mints`). Nor anything of the account after the claim: these
are about the state the claim ends in, in lean-svm's machine. And "owned by Core's address" is what
the account's entry says of its owner: on Solana only the owner can have written the data, and
lean-svm does not model that.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyNft

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
  LeanDrop.VerifyPayment
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson le32 readBytes_eq_of_mem_eq
  readBytes_length toNat_add_ofNat)
open LeanDrop.VerifyCore (assetV1 nftName nftUri readBytes_split isCore_of_bytes)
open LeanDrop.VerifyMinted (checkMinted_ok)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## The minting -/

/-- **Minting leaves the NFT that was asked for, whatever Core does.** In any state `t` where the
accounts are laid out as a claim's are, the stack is below them with 880 bytes to take, and the drop's
two prefixes are no longer than a drop opens with: if `mint` goes through (the instruction's data, the
six accounts, the call to Metaplex Core, and the check of what Core made), then in the state `s'` it
ends in

* the asset's account is owned by Core's address;
* its data is 75 bytes and the name and the URI long;
* and it is `assetV1`: an asset owned by the buyer, in the collection, with that name and that URI.

The name is the drop's name prefix and `number` in decimal, the URI its URI prefix, `number` and
".json", the prefixes as the drop's account has them in `t`; and the two addresses are the buyer's and
the collection's as they are in `t`. (The two together are no more than 205 bytes.) Nothing is assumed
of the program called: this is for every `cpiHandler`. -/
theorem mint_leaves_the_nft {c : ClaimAccounts} {number : UInt64} {t s' : SvmState}
    {name uri : List UInt8} {sp : Splits} {pp : Pictures} (h : mint c pp number t = .ok () s') (hpp : pp.count = 0) (L : Layout t c sp)
    (hroom : 880 ≤ t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hname : name = t.readBytes (AccountView.dataPtr c.drop + offName)
      (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
    (huri : uri = VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number) :
    IsCore s' (AccountView.ownerPtr c.asset) ∧
    (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat = 75 + name.length + uri.length ∧
    s'.readBytes (AccountView.dataPtr c.asset) (75 + name.length + uri.length)
      = assetV1 (t.readBytes (AccountView.keyPtr c.buyer) 32)
          (t.readBytes (AccountView.keyPtr c.collection) 32) name uri ∧
    name.length + uri.length ≤ 205 := by
  have l1 := L.drop
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- up to the call: the instruction's data and the six accounts, on the stack
  obtain ⟨u, v, accs, data, dataLen, hcall, hchk, hspu, haccs, hupu, r0, r1, r2, r3, r4, r5, hbytes,
    -, hdatapos, hdl⟩ := mint_run h hpp hl (by omega) (by omega)
  rw [← hname, ← huri] at hbytes
  have hlen11 : dataLen.toNat = 11 + name.length + uri.length := by
    have := congrArg List.length hbytes
    rw [readBytes_length] at this
    simp only [createV1, List.length_append, List.length_cons, List.length_nil, le32] at this
    omega
  -- the accounts are in `u` as they were in `t`
  have Lu : Layout u c sp := L.of_frame fun x hx => hupu x (by omega)
  have m1 := Lu.drop
  have m2 := Lu.auth
  have m3 := Lu.treasury
  have m4 := Lu.collection
  have m5 := Lu.asset
  have m6 := Lu.sysProg
  have m7 := Lu.coreProg
  have m8 := Lu.top
  -- the call: Core may write no byte of the stack above the call's own 576, nor any byte of the
  -- buyer's address or of the collection's
  obtain ⟨hspv, -⟩ := coreCreateSigned_took hcall (by omega)
  have hkeep : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 40 ∨
        (c.collection.toNat ≤ x.toNat ∧ x.toNat < c.collection.toNat + 40)) →
      v.mem x = u.mem x := by
    intro x hx hcase
    refine coreCreateSigned_keeps hcall (by omega) x (Or.inr hx) fun k hk => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0]; exact ⟨by omega, by omega, by omega⟩
    · rw [r1]; exact ⟨by omega, by omega, by omega⟩
    · rw [r2]; exact ⟨by omega, by omega, by omega⟩
    · rw [r3]; exact ⟨by omega, by omega, by omega⟩
    · rw [r4]; exact ⟨by omega, by omega, by omega⟩
    · rw [r5]; exact ⟨by omega, by omega, by omega⟩
  -- the check: of the state the call left
  obtain ⟨hown, hlen, hdata, hsps, -, hfrs⟩ := checkMinted_ok hchk (by omega) (by omega)
  -- what the account was compared with is what was sent, but for its first two bytes
  have hcreate : createV1 name uri
      = [0, 0] ++ (le32 name.length ++ name ++ le32 uri.length ++ uri ++ [0]) := by
    simp only [createV1, List.append_assoc]
  rw [hcreate] at hbytes
  have hsent : v.readBytes (data + 2) (dataLen.toNat - 2)
      = le32 name.length ++ name ++ le32 uri.length ++ uri ++ [0] := by
    have hrest : u.readBytes (data + 2)
        (le32 name.length ++ name ++ le32 uri.length ++ uri ++ [0]).length
        = le32 name.length ++ name ++ le32 uri.length ++ uri ++ [0] := (readBytes_split hbytes).2
    have e : (le32 name.length ++ name ++ le32 uri.length ++ uri ++ [0]).length
        = dataLen.toNat - 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, le32]
      omega
    rw [e] at hrest
    rw [← hrest]
    exact readBytes_eq_of_mem_eq (a := data + 2) (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (Or.inl (by revert h2; aw))
  -- and the two addresses are as they were
  have kb : v.readBytes (AccountView.keyPtr c.buyer) 32
      = t.readBytes (AccountView.keyPtr c.buyer) 32 :=
    readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun x h1 h2 =>
      (hkeep x (by revert h1; aw) (Or.inl (by revert h2; aw))).trans (hupu x (by revert h1; aw))
  have kc : v.readBytes (AccountView.keyPtr c.collection) 32
      = t.readBytes (AccountView.keyPtr c.collection) 32 :=
    readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
      (hkeep x (by revert h1; aw) (Or.inr ⟨by revert h1; aw, by revert h2; aw⟩)).trans
        (hupu x (by revert h1; aw))
  rw [kb, kc, hsent] at hdata
  -- the check itself wrote only to the stack
  have hfin : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → s'.mem x = v.mem x :=
    fun x hx => hfrs x (Or.inr (by omega))
  have e64 : (dataLen + 64).toNat = dataLen.toNat + 64 := by aw
  refine ⟨?_, ?_, ?_, by omega⟩
  · exact isCore_of_bytes (s := s') (t := v) (p := c.asset + 40) (q := c.asset + 40)
      (fun i hi => hfin _ (by rw [toNat_add_ofNat _ _ (by aw)]; aw)) hown
  · have e : s'.readU64 (c.asset + ABI.accDataLenOffset)
        = v.readU64 (c.asset + ABI.accDataLenOffset) :=
      readU64_congr (by aw) fun x h1 h2 => hfin x (by revert h1; aw)
    rw [e, hlen, e64]
    omega
  · have e : 75 + name.length + uri.length = dataLen.toNat + 64 := by omega
    rw [e, ← show v.readBytes (AccountView.dataPtr c.asset) (dataLen.toNat + 64)
        = assetV1 (t.readBytes (AccountView.keyPtr c.buyer) 32)
          (t.readBytes (AccountView.keyPtr c.collection) 32) name uri from by
      rw [hdata]; simp only [assetV1, List.append_assoc]]
    exact readBytes_eq_of_mem_eq (a := c.asset + 88) (by aw) fun x h1 h2 =>
      hfin x (by revert h1; aw)

/-! ## Each NFT, whatever Core does -/

/-- An NFT stays where its account's bytes, from its owner to the end of its data, are as they
were. -/
theorem HasNft.of_frame {s t : SvmState} {A : AccountView} {owner coll name uri : List UInt8}
    (h : HasNft s A owner coll name uri) (hn : name.length + uri.length ≤ 205)
    (hnw : A.toNat + 368 ≤ 2 ^ 64)
    (hfr : ∀ x : UInt64, A.toNat + 40 ≤ x.toNat → x.toNat < A.toNat + 368 → t.mem x = s.mem x) :
    HasNft t A owner coll name uri := by
  obtain ⟨hown, hlen, hdata⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · exact isCore_of_bytes (s := t) (t := s) (p := A + 40) (q := A + 40)
      (fun i hi => hfr _ (by rw [toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [toNat_add_ofNat _ _ (by aw)]; aw)) hown
  · have e : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
      readU64_congr (by aw) fun x h1 h2 => hfr x (by revert h1; aw) (by revert h2; aw)
    rw [e, hlen]
  · rw [← hdata]
    exact readBytes_eq_of_mem_eq (a := A + 88) (by aw) fun x h1 h2 =>
      hfr x (by revert h1; aw) (by revert h1 h2; aw)

/-- **`payAndMint` leaves the NFT that was asked for, whatever Core does**, in any state `t` where
the accounts are laid out as a claim's are, the stack is below them with room, the drop's prefixes
are a drop's, and either the System program is as lean-svm models it or the NFT is free with nothing
at the asset's address: in the state it ends in, the asset holds the NFT numbered `number`, with the
buyer's and the collection's addresses and the drop's two prefixes as they are in `t` (the name and
the URI together no more than 205 bytes); and the collection's address is as it was. -/
theorem payAndMint_leaves_the_nft {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {t u : SvmState}
    (h : payAndMint c sp pp number price t = .ok () u) (hpp : pp.count = 0) (L : Layout t c sp)
    (hroom : 1880 ≤ t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hm : (IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
      (price = 0 ∧ t.readU64 (c.asset + ABI.accLamportsOffset) = 0)) :
    HasNft u c.asset (t.readBytes (AccountView.keyPtr c.buyer) 32)
        (t.readBytes (AccountView.keyPtr c.collection) 32)
        (nameOf t (AccountView.dataPtr c.drop) number.toNat)
        (uriOf t (AccountView.dataPtr c.drop) number.toNat) ∧
      (nameOf t (AccountView.dataPtr c.drop) number.toNat).length
        + (uriOf t (AccountView.dataPtr c.drop) number.toNat).length ≤ 205 ∧
      ∀ x : UInt64, c.collection.toNat + 8 ≤ x.toNat → x.toNat < c.collection.toNat + 40 →
        u.mem x = t.mem x := by
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l7 := L.coreProg
  have l8 := L.top
  have l9 := L.sysAfter
  have la := L.asset_fits
  have m2 := L.t2
  have m3 := L.t3
  have m4 := L.t4
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨t0, hmint, hsp1, hsp2, hpre⟩ : ∃ t0 : SvmState, mint c pp number t0 = .ok () u ∧
      t0.stackSp.toNat ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ t0.stackSp.toNat + 1000 ∧
      ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t0.mem x = t.mem x := by
    rcases hm with ⟨hsys, hmodel⟩ | ⟨rfl, hnone⟩
    · obtain ⟨t0, hmint, hsp1, hsp2, -, -, hfr⟩ :=
        payAndMint_to_mint h L (by omega) hstack hsys hmodel
      exact ⟨t0, hmint, hsp1, hsp2, fun x hx => hfr x (by omega)⟩
    · rw [payAndMint_free_eq_mint hnone] at h
      exact ⟨t, h, Nat.le_refl _, by omega, fun _ _ _ _ _ _ _ _ => rfl⟩
  have Lt0 := VerifyCore.Layout.of_lamports L hpre
  -- the buyer's address, the drop's data and the collection's address are as they were
  have hkeep : ∀ x : UInt64, c.buyer.toNat + 8 ≤ x.toNat → x.toNat < c.collection.toNat + 40 →
      (x.toNat < c.buyer.toNat + 40 ∨ c.drop.toNat + 88 ≤ x.toNat) →
      (x.toNat < c.drop.toNat + 648 ∨ c.collection.toNat + 8 ≤ x.toNat) →
      t0.mem x = t.mem x := by
    intro x h1 h2 h3 h4
    refine hpre x (by omega) (by omega) ?_ ?_ ?_ ?_ (by omega)
    · rcases l3 with e | ⟨e1, e2⟩ <;> omega
    · rcases m2 with e | ⟨e1, e2⟩ <;> omega
    · rcases m3 with e | ⟨e1, e2⟩ <;> omega
    · rcases m4 with e | ⟨e1, e2⟩ <;> omega
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = t.readU8 (AccountView.dataPtr c.drop + offNameLen) :=
    hkeep _ (by omega) (by omega) (by omega) (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = t.readU8 (AccountView.dataPtr c.drop + offUriLen) :=
    hkeep _ (by omega) (by omega) (by omega) (by omega)
  have hname : nameOf t (AccountView.dataPtr c.drop) number.toNat
      = t0.readBytes (AccountView.dataPtr c.drop + offName)
        (t0.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat := by
    rw [r9, readBytes_eq_of_mem_eq (s := t0) (t := t)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hkeep x (by omega) (by omega) (by omega) (by omega)]
    rfl
  have huri : uriOf t (AccountView.dataPtr c.drop) number.toNat
      = VerifyFrame.mintUri t0 (AccountView.dataPtr c.drop) number :=
    (VerifyFrame.mintUri_congr (by omega) fun x h1 h2 =>
      hkeep x (by omega) (by omega) (by omega) (by omega)).symm
  obtain ⟨mown, mlen, mdata, mshort⟩ :=
    mint_leaves_the_nft hmint hpp Lt0 (by omega) (by omega) (hl.of_frame r9 r10) hname huri
  have kb : t0.readBytes (AccountView.keyPtr c.buyer) 32
      = t.readBytes (AccountView.keyPtr c.buyer) 32 :=
    readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by revert h2; aw) (by revert h2; aw)
  have kc : t0.readBytes (AccountView.keyPtr c.collection) 32
      = t.readBytes (AccountView.keyPtr c.collection) 32 :=
    readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by revert h1; aw) (by revert h1; aw)
  rw [kb, kc] at mdata
  refine ⟨⟨mown, mlen, mdata⟩, mshort, fun x h1 h2 => ?_⟩
  refine payAndMint_keeps_of_layout h hpp L hroom hstack hl hm x (by omega) (by omega) ?_ ?_ ?_ ?_
    (by omega) ?_
  · rcases l3 with e | ⟨e1, e2⟩ <;> omega
  · rcases m2 with e | ⟨e1, e2⟩ <;> omega
  · rcases m3 with e | ⟨e1, e2⟩ <;> omega
  · rcases m4 with e | ⟨e1, e2⟩ <;> omega
  · intro A hA
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact clear_of (by omega) (by omega) (Or.inl (by omega))
    · exact clear_of (by omega) (by omega) (Or.inl (by omega))
    · exact clear_of (by omega) (by omega) (Or.inl (by omega))
    · exact clear_of (by omega) (by omega) (Or.inr (by omega))
    · exact clear_of (by omega) (by omega) (Or.inr (by omega))
    · exact clear_of (by omega) (by omega) (Or.inl (by omega))

/-- Where a claim's NFTs are, of its other accounts' reach: the collection's address; the stretch
from the end of the collection's reach to the System program's entry, where its first new asset is;
and the reach of each of its other new assets `B` that comes before all of `rest`. -/
def Away (s : SvmState) (c : ClaimAccounts) (xs rest : List AccountView) (x : UInt64) : Prop :=
  (c.collection.toNat + 8 ≤ x.toNat ∧ x.toNat < c.collection.toNat + 40) ∨
    (c.collection.toNat + lenOf s c.collection + 10336 ≤ x.toNat ∧ x.toNat < c.sysProg.toNat) ∨
    ∃ B ∈ xs, (∀ A ∈ rest, B.toNat + lenOf s B + 10336 ≤ A.toNat) ∧ B.toNat ≤ x.toNat ∧
      x.toNat < B.toNat + lenOf s B + 10336

set_option maxHeartbeats 4000000 in
/-- **One more NFT of a claim, whatever Core does** (`LeanDrop.VerifyFrame.Kept.step`'s run): the
new asset `a` holds the NFT numbered one more than the drop had minted, with the buyer's address and
the drop's prefixes as the claim found them and the collection's as it was before this NFT; and no
byte `Away` from the accounts this NFT's calls are given changed. -/
theorem Kept.step_nft {s u u' : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView} {a : AccountView} {rest : List AccountView}
    (hP : Placed s c sp rd limit xs) (hsuf : (a :: rest) <:+ xs)
    (hK : Kept s u c sp (a :: rest))
    (hm : SystemModelled s ∨ (price = 0 ∧ ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop))
    (h : mintOneMore c sp pp a rd price cap limit u = .ok () u') (hpp : pp.count = 0) :
    HasNft u' a (s.readBytes (AccountView.keyPtr c.buyer) 32)
        (u.readBytes (AccountView.keyPtr c.collection) 32)
        (nameOf s (AccountView.dataPtr c.drop)
          ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1))
        (uriOf s (AccountView.dataPtr c.drop)
          ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)) ∧
      (nameOf s (AccountView.dataPtr c.drop)
          ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)).length
        + (uriOf s (AccountView.dataPtr c.drop)
          ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)).length ≤ 205 ∧
      (∀ x : UInt64, Away s c xs (a :: rest) x → u'.mem x = u.mem x) := by
  obtain ⟨-, -, -, -, -, -, t, u1, number, newCollected, hpm, Lt, hroomT, hstkT, hlt, hmt, -, -,
    -, htu, hu', hnum⟩ := Kept.step hP hsuf hK hm hsys hcore hkl hl h hpp
  have hax : a ∈ xs := hsuf.subset (List.mem_cons_self ..)
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := hP.extras.after a hax
  have L1 := hP.layout
  have hlow := hP.low
  have l1 := L1.drop
  have l2 := L1.auth
  have l3 := L1.treasury
  have l4 := L1.collection
  have l5 := L1.asset
  have l7 := L1.coreProg
  have l8 := L1.top
  have l9 := L1.sysAfter
  have m2 := L1.t2
  have m3 := L1.t3
  have m4 := L1.t4
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have hrd2 : limit = 0 ∨ c.coreProg.toNat + lenOf s c.coreProg + 10336 + 88 ≤ rd.toNat ∧
      (∀ A ∈ xs, rd.toNat + 8 + 10240 ≤ A.toNat) := by
    rcases hP.receipt with h0 | ⟨R, r1, rfl, r3, r4, -, -⟩
    · exact Or.inl h0
    · have e := dataPtr_toNat (A := R) (by omega)
      exact Or.inr ⟨by omega, fun A hA => by have := r4 A hA; omega⟩
  have hrdF : ∀ y : UInt64, y.toNat < c.coreProg.toNat + 88 →
      limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
    intro y hy
    rcases hrd2 with h0 | ⟨r1, -⟩
    · exact Or.inl h0
    · right; left; omega
  have hrdA : ∀ A ∈ xs, ∀ y : UInt64, A.toNat ≤ y.toNat →
      limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
    intro A hA y hy
    rcases hrd2 with h0 | ⟨-, r3⟩
    · exact Or.inl h0
    · right; right; have := r3 A hA; omega
  -- the lengths the calls are given are the ones the claim found
  have eL : ∀ X : AccountView,
      X ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3, sp.t4]
        ++ (a :: rest) → X.toNat + 88 ≤ 2 ^ 64 →
      (∀ y : UInt64, X.toNat + 80 ≤ y.toNat → y.toNat < X.toNat + 88 →
        limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat) →
      lenOf t X = lenOf s X := by
    intro X hX hnw hr
    rw [← hK.lens X hX]
    congr 1
    exact readU64_congr (by aw) fun y h1 h2 => by
      have e : (X + ABI.accDataLenOffset).toNat = X.toNat + 80 := by aw
      rw [e] at h1 h2
      exact htu y (hr y h1 h2)
  have eK := eL c.coreProg (by simp) (by omega) fun y _ h2 => hrdF y (by omega)
  have eA := eL a (by simp) (by omega) fun y h1 _ => hrdA a hax y (by omega)
  have eC := eL c.collection (by simp) (by omega) fun y _ h2 => hrdF y (by omega)
  have eAu := eL c.auth (by simp) (by omega) fun y _ h2 => hrdF y (by omega)
  have eB := eL c.buyer (by simp) (by omega) fun y _ h2 => hrdF y (by omega)
  have eS := eL c.sysProg (by simp) (by omega) fun y _ h2 => hrdF y (by omega)
  -- the NFT, as `payAndMint` left it
  obtain ⟨hnft, hshort, -⟩ := payAndMint_leaves_the_nft hpm hpp Lt hroomT hstkT hlt hmt
  dsimp only at hnft hshort
  have kb : t.readBytes (AccountView.keyPtr c.buyer) 32
      = s.readBytes (AccountView.keyPtr c.buyer) 32 :=
    (readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun y _ h2 =>
      htu y (hrdF y (by revert h2; aw))).trans
    (readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun y h1 h2 =>
      hK.keys c.buyer (by simp) y (by revert h1; aw) (by revert h2; aw))
  have kc : t.readBytes (AccountView.keyPtr c.collection) 32
      = u.readBytes (AccountView.keyPtr c.collection) 32 :=
    readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun y _ h2 =>
      htu y (hrdF y (by revert h2; aw))
  have hdrop : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) → t.mem x = s.mem x :=
    fun x h1 h2 h3 => (htu x (hrdF x (by omega))).trans (hK.drop x (by omega) (by omega) (by omega))
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) :=
    hdrop _ (by omega) (by omega) (by omega)
  have r10 : t.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) :=
    hdrop _ (by omega) (by omega) (by omega)
  have hname : ∀ k, nameOf t (AccountView.dataPtr c.drop) k
      = nameOf s (AccountView.dataPtr c.drop) k := fun k => by
    unfold nameOf
    rw [r9, readBytes_eq_of_mem_eq (s := t) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega) (by omega)]
  have e554 : (AccountView.dataPtr c.drop + offCards).toNat = c.drop.toNat + 642 := by
    show (c.drop + 88 + 554).toNat = _; aw
  have r554 : t.readU8 (AccountView.dataPtr c.drop + offCards)
      = s.readU8 (AccountView.dataPtr c.drop + offCards) :=
    hdrop _ (by omega) (by omega) (by omega)
  have huri : ∀ k, uriOf t (AccountView.dataPtr c.drop) k
      = uriOf s (AccountView.dataPtr c.drop) k := fun k => by
    unfold uriOf
    rw [r10, r554, readBytes_eq_of_mem_eq (s := t) (t := s)
      (a := AccountView.dataPtr c.drop + offUri) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega) (by omega)]
  rw [kb, kc, hname, huri, hnum] at hnft
  rw [hname, huri, hnum] at hshort
  -- after the NFT, the claim writes the drop's two counts
  have hu1 : ∀ x : UInt64, c.collection.toNat ≤ x.toNat → u'.mem x = u1.mem x := by
    intro x hx
    rw [hu', writeU64_frame _ _ x _ (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)
        (Or.inr (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)),
      writeU64_frame _ _ x _ (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw)
        (Or.inr (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw))]
  refine ⟨hnft.of_frame hshort (by omega) fun x h1 h2 => hu1 x (by omega), hshort, ?_⟩
  -- every byte `Away`
  have fin : ∀ x : UInt64, c.collection.toNat + 8 ≤ x.toNat → x.toNat < a.toNat →
      (x.toNat < c.collection.toNat + 40 ∨
        c.collection.toNat + lenOf s c.collection + 10336 ≤ x.toNat) →
      (x.toNat < c.sysProg.toNat ∨ c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) → u'.mem x = u.mem x := by
    intro x h1 h2 h3 h4 k2 k3 k4 hr
    rw [hu1 x (by omega)]
    refine (payAndMint_keeps_of_layout hpm hpp Lt hroomT hstkT hlt hmt x (by omega)
      (by dsimp only; omega) (by dsimp only; rcases l3 with e | ⟨e1, e2⟩ <;> omega) k2 k3 k4
      (by dsimp only; omega) ?_).trans (htu x hr)
    intro X hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    · exact clear_of (by rw [eK]; omega) (by omega) (by rw [eK]; omega)
    · exact clear_of (by rw [eA]; omega) (by omega) (by rw [eA]; omega)
    · exact clear_of (by rw [eC]; omega) (by omega) (by rw [eC]; omega)
    · exact clear_of (by rw [eAu]; omega) (by omega) (by rw [eAu]; omega)
    · exact clear_of (by rw [eB]; omega) (by omega) (by rw [eB]; omega)
    · exact clear_of (by rw [eS]; omega) (by omega) (by rw [eS]; omega)
  intro x hx
  rcases hx with ⟨w1, w2⟩ | ⟨w1, w2⟩ | ⟨B, hB, hBa, w1, w2⟩
  · refine fin x w1 (by omega) (Or.inl w2) (Or.inl (by omega)) ?_ ?_ ?_ (hrdF x (by omega))
    · rcases m2 with e | ⟨e1, e2⟩ <;> omega
    · rcases m3 with e | ⟨e1, e2⟩ <;> omega
    · rcases m4 with e | ⟨e1, e2⟩ <;> omega
  · refine fin x (by omega) (by omega) (Or.inr w1) (Or.inl w2) ?_ ?_ ?_ (hrdF x (by omega))
    · rcases m2 with e | ⟨e1, e2⟩ <;> omega
    · rcases m3 with e | ⟨e1, e2⟩ <;> omega
    · rcases m4 with e | ⟨e1, e2⟩ <;> omega
  · obtain ⟨b1, b2, b3, b4, -⟩ := hP.extras.after B hB
    have hb := hBa a (by simp)
    exact fin x (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (hrdA B hB x w1)

/-- **The NFTs past a claim's first, whatever Core does**: from a state where `Kept` holds of the new
assets `rest` still to mint, the `mintOneMore`s at them leave each holding its NFT, numbered one more
than the drop had minted, and on, in order, with the buyer's address and the drop's prefixes as the
claim found them and the collection's as it was before them; and they change no byte `Away` from
them. -/
theorem Kept.nfts {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView}
    (hP : Placed s c sp rd limit xs)
    (hm : SystemModelled s ∨ (price = 0 ∧ ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop)) (hpp : pp.count = 0) :
    ∀ (rest : List AccountView) (u u' : SvmState), rest <:+ xs → Kept s u c sp rest →
      Mints c sp pp rd price cap limit rest u u' →
      (∀ x : UInt64, Away s c xs rest x → u'.mem x = u.mem x) ∧
      ∀ (i : Nat) (hi : i < rest.length),
        HasNft u' (rest[i]'hi) (s.readBytes (AccountView.keyPtr c.buyer) 32)
          (u.readBytes (AccountView.keyPtr c.collection) 32)
          (nameOf s (AccountView.dataPtr c.drop)
            ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i))
          (uriOf s (AccountView.dataPtr c.drop)
            ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i)) ∧
        (nameOf s (AccountView.dataPtr c.drop)
            ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i)).length
          + (uriOf s (AccountView.dataPtr c.drop)
            ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i)).length ≤ 205 := by
  intro rest
  induction rest with
  | nil =>
    intro u u' _ _ hm'
    cases hm'
    exact ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons a rest ih =>
    intro u u' hsuf hK hm'
    cases hm' with
    | cons hstep hrest =>
      rename_i t
      obtain ⟨hK', -, hnum, -⟩ := Kept.step hP hsuf hK hm hsys hcore hkl hl hstep hpp
      obtain ⟨hnft, hshort, hfr⟩ := Kept.step_nft hP hsuf hK hm hsys hcore hkl hl hstep hpp
      obtain ⟨k1, k2⟩ := ih t u' (List.IsSuffix.trans (List.suffix_cons a rest) hsuf) hK' hrest
      have hax : a ∈ xs := hsuf.subset (List.mem_cons_self ..)
      obtain ⟨g1, -, -, -, g5, -, -⟩ := hP.extras.after a hax
      have l7 := hP.layout.coreProg
      have l9 := hP.layout.sysAfter
      have hpair : ∀ A ∈ rest, a.toNat + lenOf s a + 10336 ≤ A.toNat := by
        have hp := hP.extras.apart.sublist hsuf.sublist
        exact fun A hA => List.rel_of_pairwise_cons hp hA
      have hcoll : t.readBytes (AccountView.keyPtr c.collection) 32
          = u.readBytes (AccountView.keyPtr c.collection) 32 :=
        readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
          hfr x (Or.inl ⟨by revert h1; aw, by revert h2; aw⟩)
      refine ⟨fun x hx => (k1 x ?_).trans (hfr x hx), fun i hi => ?_⟩
      · rcases hx with w | w | ⟨B, hB, hBa, w1, w2⟩
        · exact Or.inl w
        · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr ⟨B, hB, fun A hA => hBa A (List.mem_cons_of_mem _ hA), w1, w2⟩)
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          exact ⟨hnft.of_frame hshort (by omega) fun x h1 h2 =>
            k1 x (Or.inr (Or.inr ⟨a, hax, hpair, by omega, by omega⟩)), hshort⟩
        | succ i =>
          simp only [List.getElem_cons_succ]
          have k := k2 i (by simpa using hi)
          rw [hcoll, hnum] at k
          have e : (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + 1 + i
              = (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1) := by
            omega
          rw [e] at k
          exact k

/-! ## A claim -/

/-- A claim that does not call the System program: there is no one to pay, because each of the drop's
treasuries (`sp`, beside the first) is the buyer or is owed nothing (`paidAll` is 0: the drop is free,
or it has one treasury and that is the buyer), and there are no lamports at the new asset's address to
sweep. The price is the one the drop records, and the shares and the lamports are as they are in the
state the claim begins in. (`LeanDrop.VerifyFrame.payAndMint_unpaid_eq_mint`: such a claim's
`payAndMint` is the minting alone.) -/
def NoTransfer (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop :=
  paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) = 0 ∧
    s.readU64 (c.asset + ABI.accLamportsOffset) = 0

/-- **Each NFT a claim leaves, whatever Metaplex Core does.** On the machine a claim runs on
(`Setting`, and `ManySetting` for a claim of more than one NFT), on a drop whose lengths are a drop's,
with the System program as lean-svm models it or a free claim with nothing at its new assets'
addresses (`NoSweep`), and with nothing assumed of Core but what `ManySetting` asks: a claim that goes
through passed its checks, found its other new assets `xs` after all its other accounts, as many as it
had accounts past those of a claim of one (`fixedOf`), and in the state `s'` it ends in, each of its
`xs.length + 1` new assets, its sixth account first and then `xs` in order, holds an NFT
(`HasNft`): owned by Core's address, its data exactly `assetV1` of the buyer's address, the
collection's, and the name and the URI of the drop's NFT numbered `minted + 1 + i` for the `i`th
(`nameOf`, `uriOf`); the addresses, the prefixes and `minted` all as they were in `s`. -/
theorem claim_leaves_the_nfts (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
      (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) →
      ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧ xs.length ≤ 4 ∧
        (xs ≠ [] → ExtrasChecked s c n xs) ∧
        ∀ (i : Nat) (hi : i < xs.length + 1),
          HasNft s' ((c.asset :: xs)[i]'(by simpa using hi))
            (s.readBytes (AccountView.keyPtr c.buyer) 32)
            (s.readBytes (AccountView.keyPtr c.collection) 32)
            (nameOf s (AccountView.dataPtr c.drop)
              ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i))
            (uriOf s (AccountView.dataPtr c.drop)
              ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i)) := by
  obtain ⟨c, hc, hrun⟩ := claim_parts a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hmod => ?_⟩
  obtain ⟨pp, t, s3, s7, number, newCollected, xs, rd, hpp0, hpm, Lt, hroomT, hstkT, hlt, wh, hup, -, -,
    hstep, hm7, -, h7, -, -, hlen, hfew, hmints, hrcp, hmore⟩ := hrun sp hsp hs hl hnp hmany hmod
  have hpp := hpp0 hnp
  obtain ⟨L, hlo, hfirst⟩ := layout_low hc hsp hs
  have hnum := (claimStep_ok _ _ _ _ _ _ _ _ hstep).2.1
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l5 := L.asset
  have l7 := L.coreProg
  have l8 := L.top
  have l9 := L.sysAfter
  have hlt0 := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have hmt : (IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        t.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    rcases hmod with hm | ⟨hp0, hz, -⟩
    · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega),
        hm.of_handler wh⟩
    · refine Or.inr ⟨hp0, ?_⟩
      rw [← hz]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy _ =>
        hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw)
  obtain ⟨hnft, hshort, hcollT⟩ := payAndMint_leaves_the_nft hpm hpp Lt hroomT hstkT hlt hmt
  -- `t` is `s` above the buyer
  have kb : t.readBytes (AccountView.keyPtr c.buyer) 32
      = s.readBytes (AccountView.keyPtr c.buyer) 32 :=
    readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun y h1 _ => hup y (by revert h1; aw)
  have kc : t.readBytes (AccountView.keyPtr c.collection) 32
      = s.readBytes (AccountView.keyPtr c.collection) 32 :=
    readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun y h1 _ => hup y (by revert h1; aw)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hup _ (by omega)
  have r10 : t.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hup _ (by omega)
  have hname : ∀ k, nameOf t (AccountView.dataPtr c.drop) k
      = nameOf s (AccountView.dataPtr c.drop) k := fun k => by
    unfold nameOf
    rw [r9, readBytes_eq_of_mem_eq (s := t) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega) fun x h1 _ => hup x (by omega)]
  have e554 : (AccountView.dataPtr c.drop + offCards).toNat = c.drop.toNat + 642 := by
    show (c.drop + 88 + 554).toNat = _; aw
  have r554 : t.readU8 (AccountView.dataPtr c.drop + offCards)
      = s.readU8 (AccountView.dataPtr c.drop + offCards) := hup _ (by omega)
  have huri : ∀ k, uriOf t (AccountView.dataPtr c.drop) k
      = uriOf s (AccountView.dataPtr c.drop) k := fun k => by
    unfold uriOf
    rw [r10, r554, readBytes_eq_of_mem_eq (s := t) (t := s)
      (a := AccountView.dataPtr c.drop + offUri) (by omega) fun x h1 _ => hup x (by omega)]
  rw [kb, kc, hname, huri, hnum] at hnft
  rw [hname, huri, hnum] at hshort
  -- from `s3` to `s7` the claim wrote the drop's two counts and the receipt, past Core
  have hrdOK : ∀ x : UInt64, x.toNat < c.coreProg.toNat + 88 →
      (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨ x.toNat < rd.toNat ∨
        rd.toNat + 8 ≤ x.toNat := by
    intro x hx
    rcases hrcp with ⟨h0, -⟩ | ⟨-, R, hf, -, -, rfl, -, -⟩
    · exact Or.inl h0
    · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hf
      have e := dataPtr_toNat (A := R) (by omega)
      right; left; omega
  have h37 : ∀ x : UInt64, c.collection.toNat ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
      s7.mem x = s3.mem x := fun x h1 h2 => h7 x (by omega) (hrdOK x h2)
  have hfst : HasNft s7 c.asset (s.readBytes (AccountView.keyPtr c.buyer) 32)
      (s.readBytes (AccountView.keyPtr c.collection) 32)
      (nameOf s (AccountView.dataPtr c.drop)
        ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1))
      (uriOf s (AccountView.dataPtr c.drop)
        ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)) :=
    hnft.of_frame hshort (by omega) fun x h1 h2 => h37 x (by omega) (by omega)
  refine ⟨xs, hlen, hfew, fun hx => (hmore hx).1, fun i hi => ?_⟩
  by_cases hx0 : xs = []
  · subst hx0
    cases hmints
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simpa using hfst
  · obtain ⟨-, hP, hK, hkl, -, hm''⟩ := hmore hx0
    obtain ⟨k1, k2⟩ := Kept.nfts hP hm'' hc.system hc.core hkl hl hpp xs s7 s' (List.suffix_refl xs) hK
      hmints
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      exact hfst.of_frame hshort (by omega) fun x h1 h2 =>
        k1 x (Or.inr (Or.inl ⟨by omega, by omega⟩))
    | succ i =>
      simp only [List.getElem_cons_succ]
      have k := (k2 i (by simpa using hi)).1
      have hcoll7 : s7.readBytes (AccountView.keyPtr c.collection) 32
          = s.readBytes (AccountView.keyPtr c.collection) 32 := by
        rw [← kc]
        exact readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
          (h37 x (by revert h1; aw) (by revert h2; aw)).trans
            (hcollT x (by revert h1; aw) (by revert h2; aw))
      rw [hcoll7, hm7, hnum] at k
      have e : (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + 1 + i
          = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1) := by omega
      rw [e] at k
      exact k

/-- **Each NFT a claim leaves is of the drop's own collection**: `claim_leaves_the_nfts`, with the
collection's address as the drop's account has it when the claim begins, at `offCollection` of its
data, which is what a claim checks the collection it is given against
(`ClaimChecked.collection_recorded`); and the owner the instruction's first account, which signed the
claim. -/
theorem claim_leaves_nfts_of_the_drop (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ c.buyer = a0 ∧ Signed s c.buyer ∧
      ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
      (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) →
      ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧ xs.length ≤ 4 ∧
        (xs ≠ [] → ExtrasChecked s c n xs) ∧
        ∀ (i : Nat) (hi : i < xs.length + 1),
          HasNft s' ((c.asset :: xs)[i]'(by simpa using hi))
            (s.readBytes (AccountView.keyPtr c.buyer) 32)
            (s.readBytes (AccountView.dataPtr c.drop + offCollection) 32)
            (nameOf s (AccountView.dataPtr c.drop)
              ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i))
            (uriOf s (AccountView.dataPtr c.drop)
              ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i)) := by
  obtain ⟨c, hc, k⟩ := claim_leaves_the_nfts a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, hc.buyer.1, hc.signed, fun sp hsp hs hl hnp hmany hm => ?_⟩
  rw [sameKey_bytes hc.collection_recorded]
  exact k sp hsp hs hl hnp hmany hm

/-- **The NFT a claim leaves, whatever Metaplex Core does.** On the machine a claim runs on
(`Setting`, and `ManySetting` for a claim of more than one NFT), on a drop whose lengths are a
drop's (`Lengths`), and with nothing assumed of Core but what `ManySetting` asks: a claim that goes
through passed its checks and, in the state `s'` it ends in, of its first NFT (its sixth account;
`claim_leaves_the_nfts` says it of each),

* the asset's account is owned by Metaplex Core's address;
* its data is 75 bytes and the name and the URI long;
* and its data is exactly `[1] ++ the buyer's address ++ [2] ++ the collection's address ++ the name
  ++ the URI ++ [0]`, the name and the URI each a 32-bit length and its bytes
  (`LeanDrop.VerifyCore.assetV1`): an asset owned by the buyer, its update authority the collection,
  named the drop's name prefix and the NFT's number, with the drop's URI prefix, the number and
  ".json" as its URI (`LeanDrop.VerifyCore.nftName`, `nftUri`), and nothing after them.

The buyer's address, the collection's, the two prefixes and the number, which is one more than the
drop had minted, are all as they were in `s`, the state the claim began in.

This is what `LeanDrop.VerifyCore.Claimed` says of the asset's owner, length and data with Core as
modelled, and it is said here of any program that answers at Core's address: a claim reads the account
back after its call (`LeanDrop.checkMinted`) and does not go through otherwise. It is of both kinds of
claim, the treasury an account of its own or the buyer named twice.

Of the System program it takes that it is as lean-svm models it (`SystemModelled`), or that the claim
does not call it: for a claim of one NFT, `NoTransfer` (no one to pay and nothing to sweep); for any
claim, a free one with nothing at any of its new assets' addresses (`NoSweep`). See the head of this
file for why a claim that calls an arbitrary System program even once is not covered, in lean-svm's
machine. -/
theorem claim_leaves_the_nft (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (n = fixedOf s c ∧ NoTransfer s c sp) ∨
          (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) →
        IsCore s' (AccountView.ownerPtr c.asset) ∧
        (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat
          = 75 + (nftName s (AccountView.dataPtr c.drop)).length
            + (nftUri s (AccountView.dataPtr c.drop)).length ∧
        s'.readBytes (AccountView.dataPtr c.asset)
            (75 + (nftName s (AccountView.dataPtr c.drop)).length
              + (nftUri s (AccountView.dataPtr c.drop)).length)
          = assetV1 (s.readBytes (AccountView.keyPtr c.buyer) 32)
              (s.readBytes (AccountView.keyPtr c.collection) 32)
              (nftName s (AccountView.dataPtr c.drop)) (nftUri s (AccountView.dataPtr c.drop))) := by
  obtain ⟨c, hc, hrun⟩ := claim_one a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hmany⟩ := claim_leaves_the_nfts a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hl hnp hms hm3 => ?_⟩
  rcases (Classical.em (n = fixedOf s c)).symm with hone | hone
  · have hm' : SystemModelled s ∨
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n) := by
      rcases hm3 with hm | ⟨hn, -⟩ | hm
      · exact Or.inl hm
      · exact absurd hn hone
      · exact Or.inr hm
    obtain ⟨xs, -, -, -, hall⟩ := hmany sp hsp hs hl hnp hms hm'
    have k := hall 0 (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero] at k
    obtain ⟨k1, k2, k3⟩ := k
    exact ⟨k1, k2, k3⟩
  have hm : SystemModelled s ∨ NoTransfer s c sp := by
    rcases hm3 with hm | ⟨-, hm⟩ | ⟨hp0, hz, -⟩
    · exact Or.inl hm
    · exact Or.inr hm
    · exact Or.inr ⟨by rw [hp0]; exact paidAll_free s c sp, hz⟩
  obtain ⟨pp, t, s3, number, hpp0, hpm, hnum, Lt, hroom, hstack, hlt', wh, hup, -, hafter, -⟩ :=
    hrun sp hsp hs hl hone
  have hpp := hpp0 hnp
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := (layout_low hc hsp hs).2.2
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the payments and the sweep, if there are any, change only the lamports of six accounts
  obtain ⟨t0, hmint, hsp1, hsp2, hpre⟩ : ∃ t0 : SvmState, mint c pp number t0 = .ok () s3 ∧
      t0.stackSp.toNat ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ t0.stackSp.toNat + 1000 ∧
      ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t0.mem x = s.mem x := by
    rcases hm with hmodel | ⟨hfree, hnone⟩
    · obtain ⟨t0, hmint, hsp1, hsp2, -, -, hfr⟩ := payAndMint_to_mint hpm Lt (by omega) hstack
        (isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega))
        (hmodel.of_handler wh)
      exact ⟨t0, hmint, hsp1, hsp2,
        fun x hx g1 g2 g3 g4 g5 g6 => (hfr x (by omega) g1 g2 g3 g4 g5 g6).trans (hup x hx)⟩
    · have hnone' : t.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
        rw [← hnone]
        exact lamports_congr (by omega) fun y hy _ => hup y (by omega)
      have hfree' : paidAll t c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) = 0 := by
        rw [(VerifyPayment.cuts_of_frame L hup _).2.2.2.2]; exact hfree
      rw [payAndMint_unpaid_eq_mint hfree' hnone'] at hpm
      exact ⟨t, hpm, Nat.le_refl _, by omega, fun x hx _ _ _ _ _ _ => hup x hx⟩
  -- so the accounts are laid out as they were, and the drop's data is as it was
  have Lt0 := VerifyCore.Layout.of_lamports L hpre
  have far : ∀ A ∈ [sp.t2, sp.t3, sp.t4], ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      x.toNat < c.coreProg.toNat + (s.readU64 (c.coreProg + ABI.accDataLenOffset)).toNat + 10336 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) := by
    intro A hA x hx0 hx hxb
    by_cases e : A.toNat = c.buyer.toNat
    · rw [e]; exact hxb
    · have m2 := L.t2
      have m3 := L.t3
      have m4 := L.t4
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl <;> omega
  have hpre8 : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      x.toNat < c.coreProg.toNat + (s.readU64 (c.coreProg + ABI.accDataLenOffset)).toNat + 10336 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t0.mem x = s.mem x :=
    fun x hx hx' g1 g2 g6 => hpre x hx g1 g2 (far _ (by simp) x hx hx' g1)
      (far _ (by simp) x hx hx' g1) (far _ (by simp) x hx hx' g1) g6
  have hdrop : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      t0.mem x = s.mem x := fun x h1 h2 => hpre8 x (by omega) (by omega) (by omega) (by omega)
        (by omega)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hdrop _ (by omega) (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  have hname : nftName s (AccountView.dataPtr c.drop)
      = t0.readBytes (AccountView.dataPtr c.drop + offName)
        (t0.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat := by
    rw [r9, hnum, readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega)]
    rfl
  have huri : nftUri s (AccountView.dataPtr c.drop)
      = VerifyFrame.mintUri t0 (AccountView.dataPtr c.drop) number := by
    have hdd := dataPtr_toNat (A := c.drop) (by omega)
    rw [VerifyFrame.mintUri_congr (s := t0) (t := s) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega)]
    exact (mintUri_of_number hnum).symm
  -- the minting, with its check
  obtain ⟨mown, mlen, mdata, mshort⟩ :=
    mint_leaves_the_nft hmint hpp Lt0 (by omega) (by omega) (hl.of_frame r9 r10) hname huri
  -- the two addresses the check read are the ones the claim began with
  have kb : t0.readBytes (AccountView.keyPtr c.buyer) 32
      = s.readBytes (AccountView.keyPtr c.buyer) 32 :=
    readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun x h1 h2 =>
      hpre8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw)
  have kc : t0.readBytes (AccountView.keyPtr c.collection) 32
      = s.readBytes (AccountView.keyPtr c.collection) 32 :=
    readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
      hpre8 x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
        (by revert h1 h2; aw)
  rw [kb, kc] at mdata
  -- after the check a claim writes the drop's two counts and the receipt's, and the asset's account
  -- is neither
  have hend : ∀ x : UInt64, c.asset.toNat ≤ x.toNat → x.toNat < c.asset.toNat + 10336 →
      s'.mem x = s3.mem x := fun x h1 h2 => hafter x (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · exact isCore_of_bytes (s := s') (t := s3) (p := c.asset + 40) (q := c.asset + 40)
      (fun i hi => hend _ (by rw [toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [toNat_add_ofNat _ _ (by aw)]; aw)) mown
  · have e : s'.readU64 (c.asset + ABI.accDataLenOffset)
        = s3.readU64 (c.asset + ABI.accDataLenOffset) :=
      readU64_congr (by aw) fun x h1 h2 => hend x (by revert h1; aw) (by revert h2; aw)
    rw [e, mlen]
  · rw [← mdata]
    exact readBytes_eq_of_mem_eq (a := c.asset + 88) (by aw) fun x h1 h2 =>
      hend x (by revert h1; aw) (by revert h2; aw)

/-- **A claim leaves an NFT of the drop's own collection, owned by whoever signed for it.**
`claim_leaves_the_nft`, with the collection's address as the drop's account has it when the claim
begins, at `offCollection` of its data, which is what a claim checks the collection it is given
against (`ClaimChecked.collection_recorded`); and the owner the buyer, the instruction's first
account, which signed the claim (`Signed`). So, whatever Core does: the asset's account ends owned by
Core's address, holding an asset whose owner is the claim's signer, whose update authority is the
collection the drop recorded when it opened, and whose name and URI are the drop's for its next
number. -/
theorem claim_leaves_an_nft_of_the_drop (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ c.buyer = a0 ∧ Signed s c.buyer ∧
      ∀ sp : Splits, SplitChecked s c sp → (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        ManySetting s c n →
        (SystemModelled s ∨ (n = fixedOf s c ∧ NoTransfer s c sp) ∨
          (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) →
        IsCore s' (AccountView.ownerPtr c.asset) ∧
        (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat
          = 75 + (nftName s (AccountView.dataPtr c.drop)).length
            + (nftUri s (AccountView.dataPtr c.drop)).length ∧
        s'.readBytes (AccountView.dataPtr c.asset)
            (75 + (nftName s (AccountView.dataPtr c.drop)).length
              + (nftUri s (AccountView.dataPtr c.drop)).length)
          = assetV1 (s.readBytes (AccountView.keyPtr c.buyer) 32)
              (s.readBytes (AccountView.dataPtr c.drop + offCollection) 32)
              (nftName s (AccountView.dataPtr c.drop)) (nftUri s (AccountView.dataPtr c.drop))) := by
  obtain ⟨c, hc, k⟩ := claim_leaves_the_nft a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, hc.buyer.1, hc.signed, fun sp hsp hs hl hnp hms hm => ?_⟩
  rw [sameKey_bytes hc.collection_recorded]
  exact k sp hsp hs hl hnp hms hm

end LeanDrop.VerifyNft
