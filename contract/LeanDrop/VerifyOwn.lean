import LeanDrop.VerifyCore
import LeanDrop.VerifyHistory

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
  lamports that moved to the treasury: it is the price times the number minted
  (`LeanDrop.VerifyHistory.History.counts`), of which the treasury's own claims moved nothing.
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
  obtain ⟨c, _, _, hc, -⟩ := claim_ok a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun hown => ?_⟩
  have hrec := hc.treasury_recorded
  rw [hown] at hrec
  exact ⟨hrec, sameKey_bytes hrec, hc.signed⟩

/-! ## No price moves -/

/-- **What a claim by the treasury moves: the sweep, and no price.** On the machine a claim runs on
(`Setting`), on a drop whose lengths are a drop's (`Lengths`), with the System program as lean-svm
models it: a claim that goes through and whose treasury is its buyer made its call to Metaplex Core
(`coreCreateSigned`) in a state `t` where, as numbers and against the state `s` the claim began in:

* the buyer's lamports in `t` are the buyer's in `s` and what was at the asset's address in `s`: the
  buyer was sent whatever lamports the asset's address held, and nothing was taken from it;
* the asset has no lamports in `t`;
* and every byte of the instruction's accounts outside the lamports of those two is in `t` as it was
  in `s`.

The drop's price is in none of this, whatever it is; and nothing here says the buyer held it, as
`LeanDrop.VerifyPayment.claim_moves_the_lamports` says of a buyer who pays: this one need not.

Nothing is assumed about the sum fitting in 64 bits: lean-svm's System program refuses a transfer that
would take the payee's lamports past `2^64`, and then the claim does not go through.

`t` is the state in which the call to Core begins. Of the buyer's lamports and the asset's it says
nothing after that: Core is not modelled here, it is given both accounts, and it takes the rent of the
new asset from the buyer (`claim_makes_the_nft` says what is left with Core as modelled). There is no
separate treasury of which to say what it holds when the claim ends. -/
theorem claim_moves_the_lamports (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (Setting s c → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s →
        c.treasury = c.buyer →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
            = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
          t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
          ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
            (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
            (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) := by
  obtain ⟨c, hc, t0, s3, number, hpm, -, hrun⟩ :=
    claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun hs hl hm hown => ?_⟩
  obtain ⟨Lt, hroom, hstack, hlt', wh, hup, -, -⟩ := hrun hs hl
  have hown' : c.treasury.toNat = c.buyer.toNat := by rw [hown]
  have L := layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the sweep; there is no payment
  obtain ⟨t1, hmint, hsp1, hsp2, -, hb, hz, hfr, -⟩ :=
    payAndMint_moves_to_mint hpm Lt (by omega) hstack
      (isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega)) (hm.of_handler wh)
  replace hb := hb hown
  -- the drop's data is as it was
  have hdrop : ∀ k : UInt64, k.toNat < 352 →
      t1.mem (c.drop + 88 + k) = t0.mem (c.drop + 88 + k) :=
    fun k hk => hfr _ (by aw) (by aw) (by aw) (by aw)
  obtain ⟨u, v, accs, data, dataLen, hcall, -, -, -, hupu, -, r1, -, -, -, -, -⟩ := mint_run hmint
    (hlt'.of_frame (hdrop 9 (by decide)) (hdrop 10 (by decide))) (by omega) (by omega)
  have hbump : t1.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) :=
    (hdrop 8 (by decide)).trans (hup _ (by show _ ≤ (c.drop + 88 + 8).toNat; aw))
  rw [hbump] at hcall
  -- minting, up to its call, writes only to the stack: the lamports are as the sweep left them
  have hlamU : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      u.readU64 (A + ABI.accLamportsOffset) = t1.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hupu y (by omega)
  -- and up to its calls a claim writes only below the accounts
  have hlamS : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t0.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  refine ⟨u, v, accs, data, dataLen, hcall, r1, ?_, ?_, fun x hx h1 h2 => ?_⟩
  · rw [hlamU c.buyer (Nat.le_refl _) (by omega), hb, hlamS c.buyer (Nat.le_refl _) (by omega),
      hlamS c.asset (by omega) (by omega)]
  · rw [hlamU c.asset (by omega) (by omega)]; exact hz
  · exact ((hupu x (by omega)).trans (hfr x (by omega) h1 (by omega) h2)).trans (hup x hx)

/-- **With nothing at the new asset's address, a claim by the treasury moves nothing at all**, and
nothing is assumed of the System program: there is no call to it
(`LeanDrop.VerifyFrame.payAndMint_own_eq_mint`: the buyer has no one to pay and there is nothing to
sweep, whatever the price). On the machine a claim runs on, on a drop whose lengths are a drop's: a
claim that goes through, whose treasury is its buyer, and which found no lamports at the asset's
address, made its call to Metaplex Core in a state `t` where every byte of the instruction's accounts
is as it was when the claim began: the lamports of all of them among the rest. -/
theorem claim_moves_nothing (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (Setting s c → Lengths s (AccountView.dataPtr c.drop) → c.treasury = c.buyer →
        s.readU64 (c.asset + ABI.accLamportsOffset) = 0 →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  obtain ⟨c, hc, t0, s3, number, hpm, -, hrun⟩ :=
    claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun hs hl hown hnone => ?_⟩
  obtain ⟨Lt, hroom, hstack, hlt', wh, hup, -, -⟩ := hrun hs hl
  have L := layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have hnone' : t0.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
    rw [← hnone]
    exact lamports_congr (by omega) fun y hy _ => hup y (by omega)
  rw [payAndMint_own_eq_mint hown hnone'] at hpm
  obtain ⟨u, v, accs, data, dataLen, hcall, -, -, -, hupu, -, r1, -, -, -, -, -⟩ :=
    mint_run hpm hlt' (by omega) (by omega)
  have hbump : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) :=
    hup _ (by show _ ≤ (c.drop + 88 + 8).toNat; aw)
  rw [hbump] at hcall
  exact ⟨u, v, accs, data, dataLen, hcall, r1, fun x hx => (hupu x (by omega)).trans (hup x hx)⟩

/-! ## With Core as modelled -/

/-- What a claim that goes through leaves, with Core as modelled, when its treasury is its buyer: `s`
is the state the claim began in and `s'` the state it ended in. It is `LeanDrop.VerifyCore.Claimed`
with no price in it: the buyer is not the less for one, and no treasury is the more.

As there, `owner`, `len` and `data` now hold without the model of Core
(`LeanDrop.VerifyNft.claim_leaves_the_nft`, which is of both kinds of claim). -/
structure Claimed (r : UInt64) (s s' : SvmState) (c : ClaimAccounts) : Prop where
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
  /-- The buyer has what it had and what was at the asset's address, less what the asset now holds,
  and less nothing else: the drop's price is not in this. -/
  buyer_lamports : (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
  /-- The collection counts one more minted, -/
  minted : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + 1
  /-- and one more held. -/
  held : (s'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + 1
  /-- Every other byte of the collection's entry is as it was: its address, its owner, its lamports,
  the length of its data, and its data but for those two counts. -/
  collection_rest : ∀ x : UInt64, c.collection.toNat ≤ x.toNat →
    x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) → s'.mem x = s.mem x
  /-- And of all its accounts, the seven entries and the reference back between the authority's and
  the collection's, a claim changes only: the asset's owner, lamports, length and data; the lamports
  of the buyer; the collection's two counts; and the drop's `minted` and `collected`. There is no
  treasury's range to leave out, apart from the buyer's. -/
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

/-- A claim whose treasury is its buyer left `Claimed`. -/
theorem _root_.LeanDrop.VerifyCore.Minted.own {r : UInt64} {s s' : SvmState} {c : ClaimAccounts}
    (M : Minted r s s' c) (hown : c.treasury = c.buyer) : Claimed r s s' c :=
  ⟨M.asset_was_new, M.collection_was_cores, M.authority, M.owner, M.len, M.data, M.asset_lamports,
    M.buyer_lamports_own hown, M.minted, M.held, M.collection_rest,
    fun x h1 h2 h3 h4 h5 h6 => M.rest x h1 h2 h3 h4 (by rw [hown]; exact h4) h5 h6⟩

/-- **A claim by the treasury, end to end, with Core as modelled.** On the machine a claim runs on
(`Setting`), on a drop whose lengths are a drop's (`Lengths`), with the System program as lean-svm
models it and Metaplex Core as `LeanDrop.CoreModel` models it (`CoreModelled`), a claim that goes
through passed its checks and, its treasury being its buyer, left (`Claimed`), in the state `s'` it
ends in and against the state `s` it began in:

* the new asset's account as any claim leaves it: Core's, an asset owned by the buyer, in the drop's
  collection, named the drop's prefix and the NFT's number, with the drop's URI prefix, the number and
  `.json` as its URI (`LeanDrop.VerifyCore.assetV1`), and holding its rent and Core's fee;
* the buyer holding what it had and what was at the asset's address, less what the asset now holds,
  as numbers with no subtraction. The drop's price is not in that equation: the buyer paid for the
  account Core made, and paid no one the price;
* the collection counting one more minted and one more held, and otherwise as it was;
* and nothing else changed of the instruction's accounts but the drop's two counts.

What is assumed is what `LeanDrop.VerifyCore.claim_makes_the_nft` assumes, for the reasons given
there, and that the treasury is the buyer in place of that it is not: among them `DistinctAccounts`
of the claim's eight accounts (no two full entries of its input hold the same address) and
`CollectionFits`. Nothing more is assumed for the account named twice: the fourth entry is then a
reference back to the first, which is not a full entry, and Core is given the same six accounts in
either kind of claim, the treasury not among them.

This is about Core *as modelled*, and about a claim that goes through: it says what such a claim
left, not that a claim goes through. -/
theorem claim_makes_the_nft (r : UInt64) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (Setting s c → Lengths s (AccountView.dataPtr c.drop) → SystemModelled s → CoreModelled r s →
        DistinctAccounts s a0 8 →
        CollectionFits s c.collection → c.treasury = c.buyer → Claimed r s s' c) := by
  obtain ⟨c, hc, hmints⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  exact ⟨c, hc, fun hs hl hsys hcorem hdist hfits hown =>
    (hmints hs hl hsys hcorem hdist hfits).own hown⟩

/-! ## The drop still counts it -/

/-- **A claim by the treasury is counted as any other**: the drop's `minted` goes up by one, to no
more than the cap, and its `collected` by the drop's price, though no price was paid. This is
`LeanDrop.VerifyWrites.claim_is_the_model's`, which is about every claim, said of this kind: that the
treasury is the buyer changes nothing in it, and is not used in its proof.

So `collected` is what the drop's claims would have paid at its price, and not a count of lamports
that moved: over a drop's life it is the price times the number minted
(`LeanDrop.VerifyHistory.History.counts`), and the treasury's lamports went up by the price for each
claim whose buyer was someone else (`LeanDrop.VerifyPayment.claim_collects_what_the_treasury_got`)
and by nothing for each of its own (`claim_moves_the_lamports`). -/
theorem claim_counts_the_price (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 → c.treasury = c.buyer →
        (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
          = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
        (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
          ≤ (s.readU64 (AccountView.dataPtr c.drop + offCap)).toNat ∧
        (s'.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat
          = (s.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat
            + (s.readU64 (AccountView.dataPtr c.drop + offPrice)).toNat) := by
  obtain ⟨c, hc, hm⟩ := claim_is_the_model's a0 n progId ixPtr ixLen s s' h
  exact ⟨c, hc, fun hd _ => (hm hd).2⟩

/-! ## It is a step of a drop's life -/

/-- **A claim by the treasury is a step of a drop's life**, as any claim is:
`LeanDrop.VerifyHistory.Claims` asks nothing of which account the treasury is, so a claim that goes
through with the treasury its buyer, on the machine a claim runs on, is a `Claims` of what the drop's
account held before it and after. Histories are made of such steps, so `History.terms`,
`History.counts`, `History.is_the_model's`, `History.numbered` and `Steps.sold_out` are theorems about
histories with claims of both kinds in them, as they stand. -/
theorem claim_is_a_step {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} {c : ClaimAccounts} (h : claim a0 n progId ixPtr ixLen s = .ok () s')
    (hc : ClaimChecked s a0 progId c) (_hown : c.treasury = c.buyer) (hs : Setting s c)
    (hm : SystemModelled s ∨ (s.readU64 (AccountView.dataPtr c.drop + offPrice) = 0 ∧
      s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) :
    VerifyHistory.Claims (s.readBytes (AccountView.dataPtr c.drop) 352)
      (s'.readBytes (AccountView.dataPtr c.drop) 352) :=
  ⟨a0, n, progId, ixPtr, ixLen, s, s', c, h, hc, hs, hm, rfl, rfl⟩

/-! ## What is assumed can be so

`LeanDrop.VerifyHistory.claims_setting_can_hold` shows that the bounds `Setting` asks of the machine
can hold together. Here is more, for a claim whose treasury is its buyer: a whole input on which a
claim's checks pass with the fourth entry a reference back to the first, on such a machine, and with
everything else `claim_makes_the_nft` assumes. So the theorems of this file are about something: their
hypotheses, all of them at once, are met by a state of lean-svm's machine. (It is not a state in which
a claim goes through. That is a longer run, of the whole of `claim`.) -/

/-- The bytes of an instruction's input that are not zero: seven full entries and, in the fourth
place, the 8 bytes of a reference back to the first, which are zeros. Each entry is where the one
before it ends: 10336 bytes on from an entry with no data, 10688 from the drop's, which has 352 bytes,
8 from the reference, and 10392 from the collection's, which has 49. Each of the seven full entries
has an address of its own: the first byte of it is 1 for the buyer, 2 for the drop, 3 for the
authority, 4 for the collection and 5 for the asset, the System program's is all zeros, and Metaplex
Core's is Core's. -/
def ownBytes : List (UInt64 × UInt8) :=
  [ -- the buyer, at 0x400000008: a full entry, which signed, with an address that begins with 1
    (17179869192, 0xFF), (17179869193, 1), (17179869200, 1),
    -- the drop: a full entry, writable, with an address that begins with 2, of 352 bytes, opened
    -- ("LEANDROP"), and recording the buyer's address as its treasury's and the collection's as its
    -- collection's
    (17179879528, 0xFF), (17179879530, 1), (17179879536, 2), (17179879608, 0x60),
    (17179879609, 0x01),
    (17179879616, 0x4c), (17179879617, 0x45), (17179879618, 0x41), (17179879619, 0x4e),
    (17179879620, 0x44), (17179879621, 0x52), (17179879622, 0x4f), (17179879623, 0x50),
    (17179879664, 1), (17179879696, 4),
    -- the authority, with an address that begins with 3
    (17179890216, 0xFF), (17179890224, 3),
    -- the fourth entry, at 17179900552, is the reference back to account 0: its first byte is 0
    -- the collection, with an address that begins with 4, of 49 bytes; the asset, with one that
    -- begins with 5; the System program, whose address is zeros
    (17179900560, 0xFF), (17179900568, 4), (17179900640, 49), (17179910952, 0xFF),
    (17179910960, 5), (17179921288, 0xFF),
    -- Metaplex Core, and its address
    (17179931624, 0xFF),
    (17179931632, 0xaf), (17179931633, 0x54), (17179931634, 0xab), (17179931635, 0x10),
    (17179931636, 0xbd), (17179931637, 0x97), (17179931638, 0xa5), (17179931639, 0x42),
    (17179931640, 0xa0), (17179931641, 0x9e), (17179931642, 0xf7), (17179931643, 0xb3),
    (17179931644, 0x98), (17179931645, 0x89), (17179931646, 0xdd), (17179931647, 0x0c),
    (17179931648, 0xd3), (17179931649, 0x94), (17179931650, 0xa4), (17179931651, 0xcc),
    (17179931652, 0xe9), (17179931653, 0xdf), (17179931654, 0xa6), (17179931655, 0xcd),
    (17179931656, 0xc9), (17179931657, 0x7e), (17179931658, 0xbe), (17179931659, 0x2d),
    (17179931660, 0x23), (17179931661, 0x5b), (17179931662, 0xa7), (17179931663, 0x48) ]

/-- A machine holding that input, with the stack where lean-svm puts it, the System program as
lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it, at `r` lamports of rent a
byte. -/
def ownMachine (r : UInt64) : SvmState :=
  { mem := fun a => (ownBytes.lookup a).getD 0, cpiHandler := CoreModel.handler r }

/-- The accounts a claim's checks find in it: the treasury is the buyer. -/
def ownAccounts : ClaimAccounts :=
  ⟨17179869192, 17179879528, 17179890216, 17179869192, 17179900560, 17179910952, 17179921288,
    17179931624⟩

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
fourth entry of the input a reference back to the first; `Setting`; `Lengths`; `SystemModelled`;
`CoreModelled`; `DistinctAccounts` of the input's eight entries; and `CollectionFits`. Those are the
hypotheses of `claim_makes_the_nft`, and among them those of every other theorem here.

`DistinctAccounts` is not so of this state for want of full entries: seven of the eight are full, and
they hold seven different addresses. The fourth is the reference back to the buyer, which is not a
full entry, and so is no second entry with the buyer's address.

The state is written out (`ownBytes`), and each of the conditions is computed on it by Lean's kernel:
`decide`, not `native_decide`. -/
theorem checked_setting_can_hold (r : UInt64) :
    ∃ (s : SvmState) (a0 : AccountView) (progId : Ptr) (c : ClaimAccounts),
      ClaimChecked s a0 progId c ∧ c.treasury = c.buyer ∧ Setting s c ∧
      Lengths s (AccountView.dataPtr c.drop) ∧ SystemModelled s ∧ CoreModelled r s ∧
      DistinctAccounts s a0 8 ∧
      CollectionFits s c.collection := by
  have hdist : DistinctAccounts (ownMachine r) 17179869192 8 := by
    refine distinctAccounts_of_entries (l := [17179879528, 17179890216, 17179900552, 17179900560,
      17179910952, 17179921288, 17179931624]) ?_ ?_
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
  refine ⟨ownMachine r, 17179869192, 0, ownAccounts, ?_, rfl, ?_, ⟨?_, ?_⟩,
    (VerifyCore.modelled_with_handler r (ownMachine 0)).1,
    (VerifyCore.modelled_with_handler r (ownMachine 0)).2, hdist, ?_⟩
  · refine ⟨⟨rfl, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩,
      Or.inr ⟨rfl, 17179900552, follows_full ?_ ?_, ⟨?_, ?_⟩, ?_⟩, ?_,
      ⟨follows_full ?_ ?_, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩, ⟨follows_full ?_ ?_, ?_⟩, ?_,
      ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals first | decide | compute r
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> compute r
    · decide
    · show 1552 ≤ (0x200001000 : UInt64).toNat
      decide
    · show (0x200001000 : UInt64).toNat ≤ (17179869192 : UInt64).toNat
      decide
  · compute r
  · compute r
  · compute r

end LeanDrop.VerifyOwn
