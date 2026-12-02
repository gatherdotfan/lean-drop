import LeanDrop.VerifyCore
import LeanDrop.VerifyHistory
import LeanDrop.VerifyMany

/-!
# A claim by the drop's own treasury, verified

A claim names eight accounts, and one of them may be named twice: the treasury may be the buyer. Whoever
a drop pays can claim from it too, and then pays the price to no one: `payAndMint` makes the transfer of
the price only when the treasury is not the buyer. Solana writes an account that an instruction names a
second time not as an entry of its own but as 8 bytes, the first of them the place of its first naming;
`claimAccounts` accepts such a reference in the fourth place, the treasury's, and only to the first
account, the buyer's (`LeanDrop.VerifyChecks.ClaimChecked`, `LeanDrop.VerifyFrame.own_iff_repeats`).

Every theorem about a claim that does not speak of the price being paid is about both kinds of claim,
and is stated once: what a claim checks, the counts it leaves in the drop, the rest of the drop that it
keeps, the name and the URI it asks Metaplex Core for, the time, the allowlist, the limit per wallet,
and everything over a drop's whole life (`LeanDrop.VerifyHistory`). The theorems that do speak of it
(`LeanDrop.VerifyPayment.claim_moves_the_lamports`, `claim_collects_what_the_treasury_got`,
`LeanDrop.VerifyCore.claim_makes_the_nft`) are about a claim whose treasury is not its buyer. This file
is those theorems for the other kind, a claim with `c.treasury = c.buyer`:

* `claim_by_the_recorded_treasury`: it is checked like any other. Its buyer's address is the treasury's
  address the drop recorded when it opened, and its buyer signed.
* `claim_moves_the_lamports`: no price moves. With the System program as lean-svm models it, the call
  to Metaplex Core is made in a state where the buyer holds what it held when the claim began and
  whatever was at the new asset's address, the asset holds nothing, and nothing else of the
  instruction's accounts has changed. The price is in none of it, and the buyer need not have held it.
* `claim_moves_nothing`: and with nothing at the new asset's address there is no call to the System
  program at all (`LeanDrop.VerifyFrame.payAndMint_own_eq_mint`), so, with nothing assumed of the
  System program, the call to Core is made with every byte of the instruction's accounts as it was.
* `claim_makes_the_nft`: with Core as modelled, the NFT is as any claim's, and the buyer ends with what
  it had and what was at the asset's address, less what the asset's account now holds: its rent and
  Core's fee. No price is in that either (`Claimed`).
* `claim_counts_the_price`: the drop counts it all the same. `minted` goes up by one and `collected`
  by the price, as for any claim. So on a drop whose treasury has claimed, `collected` is not the
  lamports that moved to the treasury: it is the sum of the prices charged, the price times the number
  minted on a drop of one phase (`LeanDrop.VerifyHistory.History.counts`), of which the treasury's own
  claims moved nothing.
* `claim_is_a_step`: and such a claim is a step of a drop's life as any other is, so everything proven
  of a `LeanDrop.VerifyHistory.History` is proven of histories with such claims in them.
* `checked_setting_can_hold`: what these assume can be so. There is a state of the machine in which a
  claim's checks pass on accounts whose treasury is the buyer, the fourth entry of the input being a
  reference back to the first, and which is the machine a claim runs on (`Setting`) with the System
  program as lean-svm models it.

## What is assumed

What the theorems they mirror assume, and nothing more: `ClaimChecked`, which every claim that goes
through has passed; `Setting`, which is about the machine; `Lengths`, which is an invariant of a drop;
`SystemModelled` where the sweep of the asset's address is spoken of; and for `claim_makes_the_nft`,
`CoreModelled`, `CollectionFits` and `LeanDrop.VerifyChecks.DistinctAccounts` (no two full entries of
the input hold the same address), exactly as `LeanDrop.VerifyCore.claim_makes_the_nft` does and for
the reason given there. Nothing more is assumed for the account named twice. Its second naming is a
reference back and not a full entry, so `DistinctAccounts` says nothing against it; and Metaplex Core
is not given the treasury in either kind of claim, so naming the buyer as the treasury puts no new
account before the model.

## What these do not say

That such a claim goes through, which would take a model of Core that accepts the call. Nor, without
that model, what the buyer holds when the claim ends: Core is given the buyer's account and takes the
asset's rent from it.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyOwn

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
  LeanDrop.VerifyPayment
open LeanDrop.VerifyNames (Lengths)
open LeanDrop.VerifyCore (CoreModelled CollectionFits Minted nftName nftUri assetV1 collCounts
  claim_mints)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## It is checked like any other -/

/-- **A claim whose treasury is its buyer is a claim by the treasury the drop recorded.** A claim that
goes through passed its checks, and when the treasury among its accounts is the buyer's own account,
named a second time: the buyer's address is the treasury's address in the drop's account, as the four
64-bit words `requireRecorded` compares and as 32 bytes; and the buyer signed. It is the one check of
the treasury every claim passes (`ClaimChecked.treasury_recorded`), made of the buyer's account. So no
one claims without paying but the account the drop was opened to pay. -/
theorem claim_by_the_recorded_treasury (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (c.treasury = c.buyer →
        SameKey s (AccountView.dataPtr c.drop + offTreasury) (AccountView.keyPtr c.buyer) ∧
        s.readBytes (AccountView.dataPtr c.drop + offTreasury) 32
          = s.readBytes (AccountView.keyPtr c.buyer) 32 ∧
        Signed s c.buyer) := by
  obtain ⟨c, _, _, _, hc, -⟩ := claim_ok a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun hown => ?_⟩
  have hrec := hc.treasury_recorded
  rw [hown] at hrec
  exact ⟨hrec, sameKey_bytes hrec, hc.signed⟩

/-! ## What moves -/

/-- **What a claim by the first treasury moves: the sweep, and the other treasuries' amounts.** On the
machine a claim runs on (`Setting`), on a drop whose lengths are a drop's (`Lengths`), with the System
program as lean-svm models it: a claim that goes through and whose first treasury is its buyer made
its call to Metaplex Core (`coreCreateSigned`) in a state `t` where, as numbers and against the state
`s` the claim began in:

* the buyer's lamports in `t`, and what it paid the drop's other treasuries (`paidAll`, in which its
  own amount is nothing), are the buyer's in `s` and what was at the asset's address in `s`: the buyer
  was sent whatever lamports the asset's address held, and paid itself nothing;
* each other treasury that is not the buyer has its amount more;
* the asset has no lamports in `t`;
* and every byte of the instruction's accounts outside the lamports of those is in `t` as it was in
  `s`.

On a drop with one treasury the buyer is in the other three places too (`SplitChecked`), it pays no
one (`paidAll` is 0), and the drop's price is in none of this, whatever it is; nothing here says the
buyer held it, as `LeanDrop.VerifyPayment.claim_moves_the_lamports` says of a buyer who pays: this one
need not.

Nothing is assumed about the sums fitting in 64 bits: lean-svm's System program refuses a transfer that
would take the payee's lamports past `2^64`, and then the claim does not go through.

`t` is the state in which the call to Core begins. Of the buyer's lamports and the asset's it says
nothing after that: Core is not modelled here, it is given both accounts, and it takes the rent of the
new asset from the buyer (`claim_makes_the_nft` says what is left with Core as modelled). -/
theorem claim_moves_the_lamports (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        SystemModelled s → c.treasury = c.buyer →
        let d := AccountView.dataPtr c.drop
        let price := VerifyWindow.priceNow s d
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (d + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
            = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
          paidTo c c.treasury (restIn s d price) = 0 ∧
          (sp.t2 ≠ c.buyer → (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + (cutIn s d price 1).toNat) ∧
          (sp.t3 ≠ c.buyer → (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + (cutIn s d price 2).toNat) ∧
          (sp.t4 ≠ c.buyer → (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + (cutIn s d price 3).toNat) ∧
          t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
          ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
            (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
            (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
            (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
            (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
            (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) := by
  obtain ⟨c, hc, hmoves⟩ := VerifyPayment.claim_moves_the_lamports a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm hown => ?_⟩
  obtain ⟨t, t', accs, data, dataLen, hcall, hacc, -, -, h2, h3, h4, hb, hz, -, -, -, -, hfr⟩ :=
    hmoves sp hsp hs hl hnp hmany hm
  refine ⟨t, t', accs, data, dataLen, hcall, hacc, hb, by unfold paidTo; rw [if_pos hown], h2, h3,
    h4, hz, fun x hx g1 g2 g3 g4 g5 => hfr x hx g1 ?_ g2 g3 g4 g5⟩
  rw [hown]; exact g1

/-- **With nothing at the new asset's address, a claim whose buyer pays no one moves nothing at all**,
and nothing is assumed of the System program: there is no call to it
(`LeanDrop.VerifyFrame.payAndMint_unpaid_eq_mint`: each of the drop's treasuries is the buyer or is
owed nothing, `paidAll` being 0, and there is nothing to sweep, whatever the price). That is a claim by
the treasury of a drop with one treasury, or a free claim. On the machine a claim runs on, on a drop
whose lengths are a drop's: a claim that goes through, whose buyer pays no one, and which found no
lamports at the asset's address, made its call to Metaplex Core in a state `t` where every byte of the
instruction's accounts is as it was when the claim began: the lamports of all of them among the
rest. -/
theorem claim_moves_nothing (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) = 0 →
        s.readU64 (c.asset + ABI.accLamportsOffset) = 0 →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hpaid hnone => ?_⟩
  obtain ⟨pp, t0, s3, _s7, number, hpr0, hpm, -, Lt, hroom, hstack, hlt', wh, hup, -⟩ := hrun sp hsp hs hl
  have hpp0 := hpr0.none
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
  have hnone' : t0.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
    rw [← hnone]
    exact lamports_congr (by omega) fun y hy _ => hup y (by omega)
  have hpaid' : paidAll t0 c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) = 0 := by
    rw [(cuts_of_frame L hup _).2.2.2.2]; exact hpaid
  rw [payAndMint_unpaid_eq_mint hpaid' hnone'] at hpm
  obtain ⟨u, v, accs, data, dataLen, hcall, -, -, -, hupu, -, r1, -, -, -, -, -⟩ :=
    mint_run hpm hpp hlt' (by omega) (by omega)
  have hbump : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) :=
    hup _ (by show _ ≤ (c.drop + 88 + 8).toNat; aw)
  rw [hbump] at hcall
  exact ⟨u, v, accs, data, dataLen, hcall, r1, fun x hx => (hupu x (by omega)).trans (hup x hx)⟩

/-! ## With Core as modelled -/

/-- What a claim that goes through leaves, with Core as modelled, when its first treasury is its
buyer: `s` is the state the claim began in and `s'` the state it ended in, `sp` the drop's other
treasuries as the claim's checks found them. It is `LeanDrop.VerifyCore.Claimed` with no amount of its
own in it: the buyer is not the less for its own share, and is the less only for the other treasuries'
(`paidAll`), each of which is the more for its own. On a drop with one treasury that is nothing: no
price is in it, and no treasury is the more.

As there, `owner`, `len` and `data` now hold without the model of Core
(`LeanDrop.VerifyNft.claim_leaves_the_nft`, which is of every kind of claim). -/
structure Claimed (r : UInt64) (s s' : SvmState) (c : ClaimAccounts) (sp : Splits)
    (xs : List AccountView) : Prop where
  /-- What the model's `createAsset` went through on. The asset's address had no data and was the
  System program's; and it held no lamports when Core was called, the claim having sent the buyer
  whatever was there (`LeanDrop.VerifyFrame.claim_sweeps_the_asset`). -/
  asset_was_new : s.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧
    IsSystem s (AccountView.ownerPtr c.asset)
  /-- The collection was Core's, and a collection. -/
  collection_was_cores : IsCore s (AccountView.ownerPtr c.collection) ∧
    s.mem (AccountView.dataPtr c.collection) = 5
  /-- Its update authority was the address of the account the claim was given as the drop's
  authority. -/
  authority : SameKey s (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1)
  /-- The asset is Core's. -/
  owner : IsCore s' (AccountView.ownerPtr c.asset)
  /-- Its data is 75 bytes and its name and its URI. -/
  len : (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat
    = 75 + (nftName s (AccountView.dataPtr c.drop)).length
      + (nftUri s (AccountView.dataPtr c.drop)).length
  /-- And it is an asset owned by the buyer, in the drop's collection, with that name and URI. -/
  data : s'.readBytes (AccountView.dataPtr c.asset)
      (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length)
    = assetV1 (s.readBytes (AccountView.keyPtr c.buyer) 32)
        (s.readBytes (AccountView.keyPtr c.collection) 32)
        (nftName s (AccountView.dataPtr c.drop)) (nftUri s (AccountView.dataPtr c.drop))
  /-- The asset holds its rent and Core's fee. -/
  asset_lamports : s'.readU64 (c.asset + ABI.accLamportsOffset)
    = CoreModel.rent r (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length).toUInt64 + CoreModel.assetFee
  /-- Each of the claim's other new assets, past its first, holds the NFT numbered one more than the
  one before (`LeanDrop.VerifyNft.HasNft`). -/
  extras : ∀ (i : Nat) (hi : i < xs.length), VerifyNft.HasNft s' (xs[i]'hi)
    (s.readBytes (AccountView.keyPtr c.buyer) 32) (s.readBytes (AccountView.keyPtr c.collection) 32)
    (VerifyNft.nameOf s (AccountView.dataPtr c.drop) ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1)))
    (VerifyNft.uriOf s (AccountView.dataPtr c.drop) ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1)))
  /-- and its rent and Core's fee. -/
  extras_lamports : ∀ (i : Nat) (hi : i < xs.length), s'.readU64 (xs[i]'hi + ABI.accLamportsOffset)
    = CoreModel.rent r (75
        + (VerifyNft.nameOf s (AccountView.dataPtr c.drop) ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1))).length
        + (VerifyNft.uriOf s (AccountView.dataPtr c.drop) ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1))).length).toUInt64
      + CoreModel.assetFee
  /-- The buyer has what it had and what was at the new assets' addresses, less what it paid the other
  treasuries for each NFT and what the new assets now hold, and less nothing else: its own share is
  not in this. -/
  buyer_lamports : (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (xs.length + 1) * paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
      + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
      + (xs.map fun A => (s'.readU64 (A + ABI.accLamportsOffset)).toNat).sum
    = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
      + (xs.map fun A => (s.readU64 (A + ABI.accLamportsOffset)).toNat).sum
  /-- and its own share is nothing of what it paid -/
  own : paidTo c c.treasury
    (restIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))) = 0
  /-- Each other treasury that is not the buyer has its amount more for each NFT. -/
  others_lamports :
    (sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        + (xs.length + 1) * (cutIn s (AccountView.dataPtr c.drop)
            (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 1).toNat) ∧
    (sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        + (xs.length + 1) * (cutIn s (AccountView.dataPtr c.drop)
            (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2).toNat) ∧
    (sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        + (xs.length + 1) * (cutIn s (AccountView.dataPtr c.drop)
            (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3).toNat)
  /-- The collection counts one more minted for each NFT, -/
  minted : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + (xs.length + 1)
  /-- and one more held. -/
  held : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + (xs.length + 1)
  /-- Every other byte of the collection's entry is as it was: its address, its owner, its lamports,
  the length of its data, and its data but for those two counts. -/
  collection_rest : ∀ x : UInt64, c.collection.toNat ≤ x.toNat →
    x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x
  /-- And of all its first eight accounts, the seven entries and the reference back between the
  authority's and the collection's, a claim changes only: the asset's owner, lamports, length and data;
  the lamports of the buyer; the collection's two counts; and the drop's `minted` and `collected`.
  There is no first treasury's range to leave out, apart from the buyer's. -/
  rest : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
    x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
    (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 88
      + (75 + (nftName s (AccountView.dataPtr c.drop)).length
        + (nftUri s (AccountView.dataPtr c.drop)).length) ≤ x.toNat) →
    (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
    (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → s'.mem x = s.mem x

/-- A claim whose first treasury is its buyer left `Claimed`. -/
theorem _root_.LeanDrop.VerifyCore.Minted.own {r : UInt64} {s s' : SvmState} {c : ClaimAccounts}
    {sp : Splits} {xs : List AccountView} (M : Minted r s s' c sp xs) (hown : c.treasury = c.buyer) :
    Claimed r s s' c sp xs :=
  ⟨M.asset_was_new, M.collection_was_cores, M.authority, M.owner, M.len, M.data, M.asset_lamports,
    M.extras, M.extras_lamports, M.buyer_lamports, by unfold paidTo; rw [if_pos hown], M.others_lamports, M.minted, M.held,
    M.collection_rest,
    fun x h1 h2 h3 h4 h5 h6 => M.rest x h1 h2 h3 h4 (by rw [hown]; exact h4) h5 h6⟩

/-- **A claim by the first treasury, end to end, with Core as modelled.** On the machine a claim runs
on (`Setting`), on a drop whose lengths are a drop's (`Lengths`), with the System program as lean-svm
models it and Metaplex Core as `LeanDrop.CoreModel` models it (`CoreModelled`), a claim that goes
through passed its checks and, its first treasury being its buyer, left (`Claimed`), in the state `s'`
it ends in and against the state `s` it began in:

* the new asset's account as any claim leaves it: Core's, an asset owned by the buyer, in the drop's
  collection, named the drop's prefix and the NFT's number, with the drop's URI prefix, the number and
  `.json` as its URI (`LeanDrop.VerifyCore.assetV1`), and holding its rent and Core's fee;
* the buyer holding what it had and what was at the asset's address, less what it paid the other
  treasuries and what the asset now holds, as numbers with no subtraction. Its own share is not in
  that equation: on a drop with one treasury it paid for the account Core made, and paid no one the
  price;
* each other treasury the more by its amount;
* the collection counting one more minted and one more held, and otherwise as it was;
* and nothing else changed of the first eight accounts but the drop's two counts.

What is assumed is what `LeanDrop.VerifyCore.claim_makes_the_nft` assumes, for the reasons given
there, and that the first treasury is the buyer in place of that no treasury is: among them
`DistinctAccounts` of the claim's first eight accounts (no two full entries of its input hold the same
address) and `CollectionFits`. Nothing more is assumed for the account named twice: the fourth entry is
then a reference back to the first, which is not a full entry, and Core is given the same six accounts
in every kind of claim, no treasury among them but the buyer.

This is about Core *as modelled*, and about a claim that goes through: it says what such a claim
left, not that a claim goes through. It is of every claim, of one NFT to five, as
`LeanDrop.VerifyCore.claim_mints` is: each NFT is made, each new asset holds its cost, the buyer pays
the other treasuries' parts once for each NFT, and the collection counts as many more as the claim
minted. A claim of more than one NFT takes the drop to have one to four treasuries, as every drop this
program opened has. -/
theorem claim_makes_the_nft (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        (n = fixedOf s c ∨ (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
          (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4)) →
        SystemModelled s → CoreModelled r s → DistinctAccounts s a0 8 →
        CollectionFits s c.collection → c.treasury = c.buyer →
        ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧
          (xs ≠ [] → ExtrasChecked s c n xs) ∧ Claimed r s s' c sp xs) := by
  obtain ⟨c, hc, hmints⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hsys hcorem hdist hfits hown => ?_⟩
  obtain ⟨xs, hlen, hEC, M⟩ := hmints sp hsp hs hl hnp hmany hsys hcorem hdist hfits
  exact ⟨xs, hlen, hEC, M.own hown⟩

/-! ## The drop still counts it -/

/-- **A claim by the first treasury is counted as any other**: the drop's `minted` goes up by the
number of NFTs the claim mints, `k`, one more than the accounts it was given past those of a claim of
one (`fixedOf`), to no more than the cap, and its `collected` by `k` times the price of the claim's
phase (`priceNow`), though that treasury's share was not paid. This is `LeanDrop.VerifyFrame.claim_is_k_steps`, which is about
every claim, said of this kind: that the treasury is the buyer changes nothing in it, and is not used
in its proof.

So `collected` is what the drop's claims would have paid at their phases' prices, and not a count of
lamports that moved: over a drop's life it is the sum of the prices charged
(`LeanDrop.VerifyHistory.History.counts`), and each treasury's lamports went up by its amount for each
claim whose buyer was someone else (`LeanDrop.VerifyPayment.claim_pays_the_split`) and by nothing for
each of its own (`claim_moves_the_lamports`). -/
theorem claim_counts_the_price (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          NoSweep s c n)) → c.treasury = c.buyer →
        (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
          = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
            + ((n - fixedOf s c).toNat + 1) ∧
        (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
          ≤ (s.readU64 (AccountView.dataPtr c.drop + offCap)).toNat ∧
        (s'.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat
          = (s.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat
            + ((n - fixedOf s c).toNat + 1)
              * (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)).toNat) := by
  obtain ⟨c, hc, hm⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hmod _ => ?_⟩
  obtain ⟨-, -, -, h1, h2, h3⟩ := hm sp hsp hs hl hnp hmany hmod
  exact ⟨h1, h2, h3⟩

/-! ## It is a step of a drop's life -/

/-- **A claim by a treasury is a step of a drop's life**, as any claim is:
`LeanDrop.VerifyHistory.Claims` asks nothing of which accounts the treasuries are, so a claim that goes
through with the first treasury its buyer, on the machine a claim runs on, is a `Claims` of what the
drop's account held before it and after. Histories are made of such steps, so `History.terms`,
`History.counts`, `History.is_the_model's`, `History.numbered` and `Steps.sold_out` are theorems about
histories with claims of every kind in them, as they stand. -/
theorem claim_is_a_step {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} {c : ClaimAccounts} {sp : Splits}
    (h : claim a0 n progId ixPtr ixLen s = .ok () s')
    (hc : ClaimChecked s a0 progId c) (_hown : c.treasury = c.buyer) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) (hnp : NoPictures s c) (hmany : ManySetting s c n)
    (hm : SystemModelled s ∨ (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
      NoSweep s c n)) :
    VerifyHistory.Claims (s.readBytes (AccountView.dataPtr c.drop) 560)
      (s'.readBytes (AccountView.dataPtr c.drop) 560) :=
  ⟨a0, n, progId, ixPtr, ixLen, s, s', c, sp, h, hc, hsp, hs, hnp, hmany, hm, rfl, rfl⟩

/-! ## What is assumed can be so

`LeanDrop.VerifyHistory.claims_setting_can_hold` shows that the bounds `Setting` asks of the machine
can hold together. Here is more, for a claim whose treasury is its buyer: a whole input on which a
claim's checks pass with the fourth entry a reference back to the first, on such a machine, and with
everything else `claim_makes_the_nft` assumes. So the theorems of this file are about something: their
hypotheses, all of them at once, are met by a state of lean-svm's machine. (It is not a state in which
a claim goes through. That is a longer run, of the whole of `claim`.) -/

/-- The bytes of an instruction's input that are not zero: seven full entries and, in the fourth
place, the 8 bytes of a reference back to the first, which are zeros. Each entry is where the one
before it ends: 10336 bytes on from an entry with no data, 10896 from the drop's, which has 560 bytes,
8 from the reference, and 10392 from the collection's, which has 49. Each of the seven full entries
has an address of its own: the first byte of it is 1 for the buyer, 2 for the drop, 3 for the
authority, 4 for the collection and 5 for the asset, the System program's is all zeros, and Metaplex
Core's is Core's. The drop has one treasury, the buyer, with all of the price (100 percent). -/
def ownBytes : List (UInt64 × UInt8) :=
  [ -- the buyer, at 0x400000008: a full entry, which signed, with an address that begins with 1
    (17179869192, 0xFF), (17179869193, 1), (17179869200, 1),
    -- the drop: a full entry, writable, with an address that begins with 2, of 560 bytes, opened
    -- ("LEANDROP"), recording the buyer's address as its treasury's and the collection's as its
    -- collection's, and one treasury with a share of 100
    (17179879528, 0xFF), (17179879530, 1), (17179879536, 2), (17179879608, 0x30),
    (17179879609, 0x02),
    (17179879616, 0x4c), (17179879617, 0x45), (17179879618, 0x41), (17179879619, 0x4e),
    (17179879620, 0x44), (17179879621, 0x52), (17179879622, 0x4f), (17179879623, 0x50),
    (17179879664, 1), (17179879696, 4), (17179880064, 100), (17179880068, 1),
    -- the authority, with an address that begins with 3
    (17179890424, 0xFF), (17179890432, 3),
    -- the fourth entry, at 17179900760, is the reference back to account 0: its first byte is 0
    -- the collection, with an address that begins with 4, of 49 bytes; the asset, with one that
    -- begins with 5; the System program, whose address is zeros
    (17179900768, 0xFF), (17179900776, 4), (17179900848, 49), (17179911160, 0xFF),
    (17179911168, 5), (17179921496, 0xFF),
    -- Metaplex Core, and its address
    (17179931832, 0xFF),
    (17179931840, 0xaf), (17179931841, 0x54), (17179931842, 0xab), (17179931843, 0x10),
    (17179931844, 0xbd), (17179931845, 0x97), (17179931846, 0xa5), (17179931847, 0x42),
    (17179931848, 0xa0), (17179931849, 0x9e), (17179931850, 0xf7), (17179931851, 0xb3),
    (17179931852, 0x98), (17179931853, 0x89), (17179931854, 0xdd), (17179931855, 0x0c),
    (17179931856, 0xd3), (17179931857, 0x94), (17179931858, 0xa4), (17179931859, 0xcc),
    (17179931860, 0xe9), (17179931861, 0xdf), (17179931862, 0xa6), (17179931863, 0xcd),
    (17179931864, 0xc9), (17179931865, 0x7e), (17179931866, 0xbe), (17179931867, 0x2d),
    (17179931868, 0x23), (17179931869, 0x5b), (17179931870, 0xa7), (17179931871, 0x48) ]

/-- A machine holding that input, with the stack where lean-svm puts it, the System program as
lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it, at `r` lamports of rent a
byte. -/
def ownMachine (r : UInt64) : SvmState :=
  { mem := fun a => (ownBytes.lookup a).getD 0, cpiHandler := CoreModel.handler r }

/-- The accounts a claim's checks find in it: the treasury is the buyer. -/
def ownAccounts : ClaimAccounts :=
  ⟨17179869192, 17179879528, 17179890424, 17179869192, 17179900768, 17179911160, 17179921496,
    17179931832⟩

theorem ownMachine_mem (r : UInt64) : (ownMachine r).mem = (ownMachine 0).mem := rfl

/-- The entry after a full one is where `nextCursor` steps to: past its 88 bytes of header, its data
and the 10240 bytes the data may grow by, and on to a multiple of 8. -/
theorem follows_full {s : SvmState} {acc next : AccountView} (hfull : Full s acc)
    (h : acc + ((s.readU64 (acc + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
      = next) : Follows s acc next := by
  have hfull' : s.mem acc = ABI.nonDupMarker := hfull
  unfold Follows
  rw [AccountView.nextCursor_exact, ite_eq_left hfull', h]

/-- The entry after a reference back, which is 8 bytes on, by where it is. -/
theorem follows_reference {s : SvmState} {acc next : AccountView} {i : UInt8}
    (hrep : Repeats s acc i) (h : acc + 8 = next) : Follows s acc next :=
  h ▸ follows_repeat hrep

/-- A statement about the bytes of `ownMachine r`, which are the same whatever `r` is: said of
`ownMachine 0`, it is a statement about numerals, which Lean's kernel computes. -/
local macro "compute" r:term : tactic =>
  `(tactic| (
    try unfold Full
    try unfold Signed
    try unfold Writable
    try unfold CollectionFits
    simp only [SvmState.readU8, SvmState.readU64, SvmState.readU32, ownMachine_mem $r]
    decide))

/-- **A claim's checks can pass with the treasury the buyer, on the machine a claim runs on, with
everything else these theorems assume.** For any rent `r`, there are a state of lean-svm's machine and
accounts of which all of these hold at once: `ClaimChecked`, with the treasury the buyer and so the
fourth entry of the input a reference back to the first; `SplitChecked`, of a drop with one treasury,
so that the buyer is in the other three places; `Setting`; `Lengths`; `SystemModelled`;
`CoreModelled`; `DistinctAccounts` of the input's eight entries; and `CollectionFits`. Those are the
hypotheses of `claim_makes_the_nft`, and among them those of every other theorem here.

`DistinctAccounts` is not so of this state for want of full entries: seven of the eight are full, and
they hold seven different addresses. The fourth is the reference back to the buyer, which is not a
full entry, and so is no second entry with the buyer's address.

The state is written out (`ownBytes`), and each of the conditions is computed on it by Lean's kernel:
`decide`, not `native_decide`. -/
theorem checked_setting_can_hold (r : UInt64) :
    ∃ (s : SvmState) (a0 : AccountView) (progId : Ptr) (c : ClaimAccounts) (sp : Splits),
      ClaimChecked s a0 progId c ∧ c.treasury = c.buyer ∧ SplitChecked s c sp ∧ Setting s c sp ∧
      Lengths s (AccountView.dataPtr c.drop) ∧ SystemModelled s ∧ CoreModelled r s ∧
      DistinctAccounts s a0 8 ∧
      CollectionFits s c.collection := by
  have hdist : DistinctAccounts (ownMachine r) 17179869192 8 := by
    refine distinctAccounts_of_entries (l := [17179879528, 17179890424, 17179900760, 17179900768,
      17179911160, 17179921496, 17179931832]) ?_ ?_
    · refine ⟨follows_full ?_ ?_, follows_full ?_ ?_, follows_full ?_ ?_,
        follows_reference (i := 0) ⟨?_, ?_⟩ ?_, follows_full ?_ ?_, follows_full ?_ ?_,
        follows_full ?_ ?_,
        trivial⟩
      all_goals first | decide | compute r
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      and_intros
      all_goals first
        | (intro _ _ hk; exact absurd hk.1 (by compute r))
        | (intro hf _; exact absurd hf (by compute r))
        | (intro _ hf; exact absurd hf (by compute r))
  have hcount : ((ownMachine r).readU8 (AccountView.dataPtr ownAccounts.drop + offTreasuries)).toUInt64
      = 1 := by compute r
  have hlim : ((ownMachine r).readU32 (AccountView.dataPtr ownAccounts.drop + offLimit)).toUInt64
      = 0 := by compute r
  have n2 : ¬ ((ownMachine r).readU8 (AccountView.dataPtr ownAccounts.drop + offTreasuries)).toUInt64
      ≥ 2 := by rw [hcount]; decide
  have n3 : ¬ ((ownMachine r).readU8 (AccountView.dataPtr ownAccounts.drop + offTreasuries)).toUInt64
      ≥ 3 := by rw [hcount]; decide
  have n4 : ¬ ((ownMachine r).readU8 (AccountView.dataPtr ownAccounts.drop + offTreasuries)).toUInt64
      ≥ 4 := by rw [hcount]; decide
  have hpic : ((ownMachine r).readU8 (AccountView.dataPtr ownAccounts.drop + offPictures)).toUInt64
      = 0 := by compute r
  have hfe : fixedEntry (ownMachine r) ownAccounts = ownAccounts.coreProg := if_pos hpic
  refine ⟨ownMachine r, 17179869192, 0, ownAccounts, ⟨17179869192, 17179869192, 17179869192⟩, ?_,
    rfl, ⟨⟨ownAccounts.coreProg, Or.inl ⟨hlim, hfe.symm⟩, ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩,
      Or.inl hpic⟩,
    ?_, ⟨?_, ?_⟩,
    (VerifyCore.modelled_with_handler r (ownMachine 0)).1,
    (VerifyCore.modelled_with_handler r (ownMachine 0)).2, hdist, ?_⟩
  · refine ⟨⟨rfl, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩,
      Or.inr ⟨rfl, 17179900760, follows_full ?_ ?_, ⟨?_, ?_⟩, ?_⟩, ?_,
      ⟨follows_full ?_ ?_, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩, ?_,
      ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals first | decide | compute r
  · unfold others
    rw [if_neg n2]
    trivial
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun h0 => absurd hpic h0⟩
    · intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> compute r
    · decide
    · show 10440 ≤ (0x200001000 : UInt64).toNat
      decide
    · show (0x200001000 : UInt64).toNat ≤ (17179869192 : UInt64).toNat
      decide
    · -- no full entry follows Core's: a claim on this input has no new assets past its first
      intro xs _ ⟨last, prev, hlast, hskip, hx⟩ A hA
      rcases hlast with ⟨-, hl'⟩ | ⟨hl0, -⟩
      · rw [hfe] at hl'
        subst hl'
        rw [hcount] at hskip
        have hp : prev = ownAccounts.coreProg := hskip
        subst hp
        cases xs with
        | nil => simp at hA
        | cons A0 rest =>
          obtain ⟨hf, hfull, -⟩ := hx
          have hnext : Follows (ownMachine r) ownAccounts.coreProg 17179942168 :=
            follows_full (by compute r) (by compute r)
          have e := hf.unique hnext
          subst e
          exact absurd hfull (by compute r)
      · exact absurd hlim hl0
  · compute r
  · compute r
  · compute r

end LeanDrop.VerifyOwn
