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
    {name uri : List UInt8} {sp : Splits} (h : mint c number t = .ok () s') (L : Layout t c sp)
    (hroom : 880 ≤ t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hname : name = t.readBytes (AccountView.dataPtr c.drop + offName)
      (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
    (huri : uri = t.readBytes (AccountView.dataPtr c.drop + offUri)
      (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ++ decimal number.toNat
      ++ dotJson) :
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
    -, hdatapos, hdl⟩ := mint_run h hl (by omega) (by omega)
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

/-! ## A claim -/

/-- A claim that does not call the System program: there is no one to pay, because each of the drop's
treasuries (`sp`, beside the first) is the buyer or is owed nothing (`paidAll` is 0: the drop is free,
or it has one treasury and that is the buyer), and there are no lamports at the new asset's address to
sweep. The price is the one the drop records, and the shares and the lamports are as they are in the
state the claim begins in. (`LeanDrop.VerifyFrame.payAndMint_unpaid_eq_mint`: such a claim's
`payAndMint` is the minting alone.) -/
def NoTransfer (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop :=
  paidAll s c sp (s.readU64 (AccountView.dataPtr c.drop + offPrice)) = 0 ∧
    s.readU64 (c.asset + ABI.accLamportsOffset) = 0

/-- **The NFT a claim leaves, whatever Metaplex Core does.** On the machine a claim runs on
(`Setting`), on a drop whose lengths are a drop's (`Lengths`), and with nothing assumed of Core: a
claim that goes through passed its checks and, in the state `s'` it ends in,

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
does not call it (`NoTransfer`: no one to pay and nothing to sweep). See the head of this file for why
a claim that calls an arbitrary System program even once is not covered, in lean-svm's machine. -/
theorem claim_leaves_the_nft (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
        (SystemModelled s ∨ NoTransfer s c sp) →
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
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hm => ?_⟩
  obtain ⟨t, s3, number, hpm, hnum, Lt, hroom, hstack, hlt', wh, hup, -, hafter, -⟩ :=
    hrun sp hsp hs hl
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the payments and the sweep, if there are any, change only the lamports of six accounts
  obtain ⟨t0, hmint, hsp1, hsp2, hpre⟩ : ∃ t0 : SvmState, mint c number t0 = .ok () s3 ∧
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
      have hfree' : paidAll t c sp (s.readU64 (AccountView.dataPtr c.drop + offPrice)) = 0 := by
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
      = t0.readBytes (AccountView.dataPtr c.drop + offUri)
        (t0.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ++ decimal number.toNat
        ++ dotJson := by
    rw [r10, hnum, readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offUri) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega)]
    rfl
  -- the minting, with its check
  obtain ⟨mown, mlen, mdata, mshort⟩ :=
    mint_leaves_the_nft hmint Lt0 (by omega) (by omega) (hl.of_frame r9 r10) hname huri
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
      ∀ sp : Splits, SplitChecked s c sp → (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
        (SystemModelled s ∨ NoTransfer s c sp) →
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
  refine ⟨c, hc, hc.buyer.1, hc.signed, fun sp hsp hs hl hm => ?_⟩
  rw [sameKey_bytes hc.collection_recorded]
  exact k sp hsp hs hl hm

end LeanDrop.VerifyNft
