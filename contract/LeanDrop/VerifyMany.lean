import LeanDrop.VerifyReady

/-!
# A claim of up to five NFTs, with Metaplex Core as modelled

A claim mints one NFT at its sixth account and one more at each new asset its checks found past all
its other accounts (`LeanDrop.VerifyWrites.ExtrasChecked`), up to five in all. Of any program at
Core's address, `LeanDrop.VerifyNft.claim_leaves_the_nfts` says what each NFT's account holds when
the claim ends. This file says the rest of what a claim leaves with Core as `LeanDrop.CoreModel`
models it, of every claim, whatever the number of NFTs: `LeanDrop.VerifyCore.Minted` and `Claimed`
for `k` NFTs, `k` one more than the new assets past the first.

* `Kept.made`: the NFTs past the first, one after another, by induction over the
  `LeanDrop.VerifyFrame.Kept.step`s that make them. Each step is one `payAndMint`, of which
  `LeanDrop.VerifyReady.payAndMint_made_of` says what it leaves with both models: the buyer pays the
  treasuries their amounts and Core the NFT's cost, the new asset holds that cost, the collection
  counts one more minted and one more held, and nothing else of the claim's accounts changes.
* `LeanDrop.VerifyCore.claim_mints` (and `claim_mints_where_the_authority_is_not_the_buyer`): a claim
  of `k` NFTs leaves `Minted`, with `k` times the amounts paid, `k` NFT costs, and `k` more in each of
  the collection's two counts.
* `LeanDrop.VerifyCore.claim_makes_the_nft`, `claim_mints_and_pays_the_split`,
  `claim_counts_with_the_collection`: the same, said as before, for `k`.

What is assumed of a claim of more than one NFT beyond what a claim of one takes is that the drop
has one to four treasuries, which every drop this program opened has (`DropSplit`): it is what places
the new assets past the first, after the drop's treasuries. Of Metaplex Core nothing more is assumed: the
model keeps the lengths a claim of several NFTs needs kept
(`LeanDrop.VerifyReady.callsKeepLengths_of_model`).

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyMany

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
  LeanDrop.VerifyPayment LeanDrop.VerifyCore LeanDrop.VerifyReady
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson readBytes_eq_of_mem_eq readBytes_length)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- **The cost of the drop's NFT numbered `n`**, with Core as modelled: the rent of an asset of 75
bytes and its name and URI, at `r` lamports a byte, and Core's fee. The name and the URI are the
drop's prefixes, as its account at `d` has them in `s`, and the number. -/
def nftCost (r : UInt64) (s : SvmState) (d : UInt64) (n : Nat) : UInt64 :=
  CoreModel.rent r (75 + ((s.readU8 (d + offNameLen)).toNat + (decimal n).length)
    + (VerifyNft.uriOf s d n).length).toUInt64 + CoreModel.assetFee

/-- How long the URI of the drop's NFT numbered `n` is: the URI prefix, the number and ".json", or on
a drop of packs the URI prefix and "pack.json". -/
theorem uriOf_length (s : SvmState) (d : UInt64) (n : Nat) :
    (VerifyNft.uriOf s d n).length =
      if (s.readU8 (d + offCards)).toUInt64 = 0 then
        (s.readU8 (d + offUriLen)).toNat + (decimal n).length + 5
      else (s.readU8 (d + offUriLen)).toNat + 9 := by
  unfold VerifyNft.uriOf
  split <;> simp only [List.length_append, readBytes_length] <;> rfl

/-- The cost, by the NFT's name and URI (`LeanDrop.VerifyNft.nameOf`, `uriOf`). -/
theorem nftCost_eq (r : UInt64) (s : SvmState) (d : UInt64) (n : Nat) :
    nftCost r s d n = CoreModel.rent r (75 + (VerifyNft.nameOf s d n).length
      + (VerifyNft.uriOf s d n).length).toUInt64 + CoreModel.assetFee := by
  have hn : (VerifyNft.nameOf s d n).length = (s.readU8 (d + offNameLen)).toNat + (decimal n).length := by
    unfold VerifyNft.nameOf; rw [List.length_append, readBytes_length]
  unfold nftCost
  rw [hn]

/-- An entry `k` entries on from another is one entry. -/
theorem skips_unique {s : SvmState} :
    ∀ (k : Nat) (a r r' : AccountView), Skips s a k r → Skips s a k r' → r = r'
  | 0, _, _, _, h, h' => by
    have e : _ = _ := h
    have e' : _ = _ := h'
    rw [e, e']
  | k + 1, _, _, _, ⟨e, hf, hr⟩, ⟨e', hf', hr'⟩ => by
    have := hf.unique hf'
    subst this
    exact skips_unique k _ _ _ hr hr'

/-- New assets one after another from one entry, as many of them, are the same ones. -/
theorem assetsFrom_unique {s : SvmState} :
    ∀ (xs ys : List AccountView) (p : AccountView), AssetsFrom s p xs → AssetsFrom s p ys →
      xs.length = ys.length → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, _, h => absurd h (by simp)
  | a :: xs, b :: ys, p, ⟨fa, _, _, ha⟩, ⟨fb, _, _, hb⟩, h => by
    have e := fa.unique fb
    subst e
    rw [assetsFrom_unique xs ys a ha hb (by simpa using h)]

/-- **A claim's other new assets are the ones its checks find**: there is one list of them. -/
theorem _root_.LeanDrop.VerifyWrites.ExtrasChecked.unique {s : SvmState} {c : ClaimAccounts}
    {n : UInt64} {xs ys : List AccountView} (hx : ExtrasChecked s c n xs)
    (hy : ExtrasChecked s c n ys) : xs = ys := by
  obtain ⟨⟨l, p, hl, hsk, ha⟩, hcx, -⟩ := hx
  obtain ⟨⟨l', p', hl', hsk', ha'⟩, hcy, -⟩ := hy
  obtain rfl := lastFixed_unique hl hl'
  obtain rfl := skips_unique _ _ _ _ hsk hsk'
  exact assetsFrom_unique xs ys p ha ha' (hcx.trans hcy.symm)

/-- The bytes of a claim's eight accounts that its NFTs past the first leave alone: those from the
buyer's entry up to the end of the reach of Core's, but for the lamports of the buyer and of the
treasury, the reach of the claim's first new asset, the collection's two counts, and the drop's two
counts. -/
def Eight (s : SvmState) (c : ClaimAccounts) (x : UInt64) : Prop :=
  c.buyer.toNat ≤ x.toNat ∧ x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 ∧
    (x.toNat < c.asset.toNat ∨ c.asset.toNat + lenOf s c.asset + 10336 ≤ x.toNat) ∧
    (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) ∧
    (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) ∧
    (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
      (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) ∧
    (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat)

set_option maxHeartbeats 8000000 in
/-- **The NFTs past a claim's first, with both models**: from a state `u` where `Kept` holds of the
new assets `rest` still to mint, and the collection's entry is as the claim found it but for its
counts, the `mintOneMore`s at them leave: every byte `Eight` says as it was; each of the
collection's two counts `rest.length` more; the buyer with what it had and what was at those
assets' addresses, less what it paid the treasuries that are not itself for each, and less what
they now hold; and the `i`th of them holding the cost of the NFT numbered `i + 1` past what the drop
had minted in `u` (`nftCost`). By induction over the steps, each of which is
`LeanDrop.VerifyReady.payAndMint_made_of`. -/
theorem Kept.made {r : UInt64} {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView}
    (hP : Placed s c sp rd limit xs) (hsm : SystemModelled s)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop)) (hpp : pp.count = 0)
    (hcm : CoreModelled r s)
    (hdist : ¬ SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer))
    (hfits : CollectionFits s c.collection) :
    ∀ (rest : List AccountView) (u u' : SvmState), rest <:+ xs → Kept s u c sp rest →
      Mints c sp pp rd price cap limit rest u u' →
      (∀ x : UInt64, c.collection.toNat + 80 ≤ x.toNat →
        x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
        (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
          (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
        u.mem x = s.mem x) →
      (∀ x : UInt64, Eight s c x → u'.mem x = u.mem x) ∧
      (u'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
        = (u.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + rest.length ∧
      (u'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
        = (u.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + rest.length ∧
      (u'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + rest.length * paidAll s c sp price
          + (rest.map fun A => (u'.readU64 (A + ABI.accLamportsOffset)).toNat).sum
        = (u.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (rest.map fun A => (u.readU64 (A + ABI.accLamportsOffset)).toNat).sum ∧
      ∀ (i : Nat) (hi : i < rest.length), u'.readU64 (rest[i]'hi + ABI.accLamportsOffset)
        = nftCost r s (AccountView.dataPtr c.drop)
            ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i) := by
  intro rest
  induction rest with
  | nil =>
    intro u u' _ _ hm' _
    cases hm'
    exact ⟨fun _ _ => rfl, by simp, by simp, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons a rest ih =>
    intro u u' hsuf hK hm' hcollU
    cases hm' with
    | cons hstep hrest =>
      rename_i t1
      obtain ⟨hK', -, hnum', -, -, -, t, u1, number, newCollected, hpm, Lt, hroomT, hstkT, hlt, -,
        hsysT, hhT, -, htu, hu', hnum⟩ := Kept.step hP hsuf hK (Or.inl hsm) hsys hcore hkl hl hstep hpp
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
      have hrdF : ∀ y : UInt64, y.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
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
      -- what the step is given is as the claim found it
      have hkeyT : ∀ A ∈ [c.buyer, c.auth, c.sysProg, c.coreProg], ∀ x : UInt64,
          A.toNat + 8 ≤ x.toNat → x.toNat < A.toNat + 40 → t.mem x = s.mem x := by
        intro A hA x h1 h2
        have hA' : A.toNat ≤ c.coreProg.toNat := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
          rcases hA with rfl | rfl | rfl | rfl <;> omega
        exact (htu x (hrdF x (by omega))).trans (hK.keys A hA x h1 h2)
      have hcoreT : IsCore t (AccountView.keyPtr c.coreProg) :=
        isCore_of_frame hcore (by omega) (hkeyT c.coreProg (by simp))
      have hdistT : ¬ SameKey t (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) :=
        fun hk => hdist ((sameKey_of_frame (by omega) (by omega) (hkeyT c.auth (by simp))
          (hkeyT c.buyer (by simp))).mp hk)
      have hcollT : ∀ x : UInt64, c.collection.toNat + 80 ≤ x.toNat →
          x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
          (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
            (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
          t.mem x = s.mem x :=
        fun x h1 h2 h3 => (htu x (hrdF x (by omega))).trans (hcollU x h1 h2 h3)
      obtain ⟨hfitsT, hccT⟩ := CollectionFits.of_frame (t := t) hfits (by omega) hcollT
      have hcw := hfits.counts_within (by omega)
      obtain ⟨-, -, -, F, hbuy, -, -, -, -, hm1, hh1, hlamA, -, -, -⟩ :=
        payAndMint_made_of (hpp := hpp) (r := r) hpm Lt hroomT hstkT hlt (hsm.of_handler hhT)
          (hcm.of_handler hhT) hsysT hcoreT hdistT hfitsT
      dsimp only at F hbuy hm1 hh1 hlamA
      rw [hccT] at F hm1 hh1
      -- after the NFT, the claim writes the drop's two counts
      have ec : (AccountView.dataPtr c.drop + offCollected).toNat = c.drop.toNat + 128 := by
        show (c.drop + 88 + 40).toNat = _; aw
      have em : (AccountView.dataPtr c.drop + offMinted).toNat = c.drop.toNat + 120 := by
        show (c.drop + 88 + 32).toNat = _; aw
      have hu1 : ∀ x : UInt64, (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) →
          t1.mem x = u1.mem x := by
        intro x hx
        rw [hu', writeU64_frame _ _ x _ (by rw [ec]; omega) (by rw [ec]; omega),
          writeU64_frame _ _ x _ (by rw [em]; omega) (by rw [em]; omega)]
      -- the bytes `Eight` says
      have hE : ∀ x : UInt64, Eight s c x → t1.mem x = u.mem x := by
        intro x ⟨e1, e2, e3, e4, e5, e6, e7⟩
        rw [hd] at e7
        rw [hu1 x (by omega)]
        refine (F x ⟨e1, e4, e5, ?_, ?_, ?_, Or.inl (by show x.toNat < a.toNat + 72; omega)⟩
          (Or.inl (by show x.toNat < a.toNat + 40; omega)) e6).trans
          (htu x (hrdF x e2))
        · rcases m2 with e | ⟨e', -⟩ <;> omega
        · rcases m3 with e | ⟨e', -⟩ <;> omega
        · rcases m4 with e | ⟨e', -⟩ <;> omega
      have hcollT1 : ∀ x : UInt64, c.collection.toNat + 80 ≤ x.toNat →
          x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
          (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
            (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
          t1.mem x = s.mem x := by
        intro x h1 h2 h3
        rw [hE x ⟨by omega, by omega, Or.inl (by omega), Or.inr (by omega),
          by rcases l3 with e | ⟨e', e''⟩ <;> omega, h3, Or.inr (by omega)⟩]
        exact hcollU x h1 h2 h3
      obtain ⟨k1, k2, k3, k4, k5⟩ := ih t1 u' (List.IsSuffix.trans (List.suffix_cons a rest) hsuf)
        hK' hrest hcollT1
      -- the rest of the NFTs leave this one's account alone
      have hpair : ∀ A ∈ rest, a.toNat + lenOf s a + 10336 ≤ A.toNat := by
        have hp := hP.extras.apart.sublist hsuf.sublist
        exact fun A hA => List.rel_of_pairwise_cons hp hA
      obtain ⟨n1, -⟩ := VerifyNft.Kept.nfts hP (Or.inl hsm) hsys hcore hkl hl hpp rest t1 u'
        (List.IsSuffix.trans (List.suffix_cons a rest) hsuf) hK' hrest
      have hlamA' : u'.readU64 (a + ABI.accLamportsOffset) = t1.readU64 (a + ABI.accLamportsOffset) :=
        lamports_congr (by omega) fun x h1 h2 =>
          n1 x (Or.inr (Or.inr ⟨a, hax, hpair, by omega, by omega⟩))
      have hlamA1 : t1.readU64 (a + ABI.accLamportsOffset) = u1.readU64 (a + ABI.accLamportsOffset) :=
        lamports_congr (by omega) fun x h1 h2 => hu1 x (by omega)
      have hlamAt : t.readU64 (a + ABI.accLamportsOffset) = u.readU64 (a + ABI.accLamportsOffset) :=
        lamports_congr (by omega) fun x h1 h2 => htu x (hrdA a hax x (by omega))
      have hlamB1 : t1.readU64 (c.buyer + ABI.accLamportsOffset)
          = u1.readU64 (c.buyer + ABI.accLamportsOffset) :=
        lamports_congr (by omega) fun x h1 h2 => hu1 x (by omega)
      have hlamBt : t.readU64 (c.buyer + ABI.accLamportsOffset)
          = u.readU64 (c.buyer + ABI.accLamportsOffset) :=
        lamports_congr (by omega) fun x h1 h2 => htu x (hrdF x (by omega))
      -- the NFT's cost, and the amounts paid, read in `t`, are as the claim found them
      have hdropT : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
          (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) → t.mem x = s.mem x :=
        fun x h1 h2 h3 => (htu x (hrdF x (by omega))).trans (hK.drop x (by omega) (by omega) (by omega))
      have r9 : t.readU8 (AccountView.dataPtr c.drop + offNameLen)
          = s.readU8 (AccountView.dataPtr c.drop + offNameLen) :=
        hdropT _ (by show _ ≤ (c.drop + 88 + 9).toNat; aw) (by show (c.drop + 88 + 9).toNat < _; aw)
          (by show (c.drop + 88 + 9).toNat < _ ∨ _; aw)
      have r10 : t.readU8 (AccountView.dataPtr c.drop + offUriLen)
          = s.readU8 (AccountView.dataPtr c.drop + offUriLen) :=
        hdropT _ (by show _ ≤ (c.drop + 88 + 10).toNat; aw) (by show (c.drop + 88 + 10).toNat < _; aw)
          (by show (c.drop + 88 + 10).toNat < _ ∨ _; aw)
      have r554 : t.readU8 (AccountView.dataPtr c.drop + offCards)
          = s.readU8 (AccountView.dataPtr c.drop + offCards) :=
        hdropT _ (by show _ ≤ (c.drop + 88 + 554).toNat; aw) (by show (c.drop + 88 + 554).toNat < _; aw)
          (by show (c.drop + 88 + 554).toNat < _ ∨ _; aw)
      have hcost : CoreModel.rent r (75
            + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
              + (decimal number.toNat).length)
            + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length).toUInt64 + CoreModel.assetFee
          = nftCost r s (AccountView.dataPtr c.drop)
              ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1) := by
        unfold nftCost
        rw [VerifyNft.mintUri_eq, uriOf_length, uriOf_length, r9, r10, r554, hnum]
      obtain ⟨er, e1, e2, e3⟩ := amounts_of_shares (s := s) (t := t)
        (d := AccountView.dataPtr c.drop) price fun k hk => by
          have hx : ∀ x : UInt64, x = AccountView.dataPtr c.drop + (offShares + k) →
              t.mem x = s.mem x := by
            intro x hx
            have ex : x.toNat = c.drop.toNat + 88 + 448 + k.toNat := by rw [hx]; aw
            exact hdropT x (by omega) (by omega) (by omega)
          exact hx _ rfl
      have hpaid : paidAll t { c with asset := a } sp price = paidAll s c sp price := by
        show paidAll t c sp price = _
        unfold paidAll; rw [er, e1, e2, e3]
      rw [hcost, hpaid, hlamBt, hlamAt] at hbuy
      rw [hcost] at hlamA
      -- the lamports at the rest of the new assets, before this NFT and after it
      have hsumR : (rest.map fun A => (t1.readU64 (A + ABI.accLamportsOffset)).toNat).sum
          = (rest.map fun A => (u.readU64 (A + ABI.accLamportsOffset)).toNat).sum := by
        have e : (rest.map fun A => (t1.readU64 (A + ABI.accLamportsOffset)).toNat)
            = (rest.map fun A => (u.readU64 (A + ABI.accLamportsOffset)).toNat) :=
          List.map_congr_left fun A hA => by
            rw [hK'.lamports A hA, hK.lamports A (List.mem_cons_of_mem _ hA)]
        rw [e]
      refine ⟨fun x hx => (k1 x hx).trans (hE x hx), ?_, ?_, ?_, fun i hi => ?_⟩
      · -- one more minted
        have ecc1 : t1.readU32 (collCounts s (AccountView.dataPtr c.collection))
            = u1.readU32 (collCounts s (AccountView.dataPtr c.collection)) :=
          readU32_congr (by omega) fun x h1 h2 => hu1 x (by omega)
        have ecct : t.readU32 (collCounts s (AccountView.dataPtr c.collection))
            = u.readU32 (collCounts s (AccountView.dataPtr c.collection)) :=
          readU32_congr (by omega) fun x h1 h2 => htu x (hrdF x (by omega))
        rw [k2, ecc1, hm1, ecct]
        simp only [List.length_cons]; omega
      · have ecc1 : t1.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)
            = u1.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4) :=
          readU32_congr (by aw) fun x h1 h2 => hu1 x (by revert h1 h2; aw)
        have ecct : t.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)
            = u.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4) :=
          readU32_congr (by aw) fun x h1 h2 => htu x (hrdF x (by revert h1 h2; aw))
        rw [k3, ecc1, hh1, ecct]
        simp only [List.length_cons]; omega
      · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        rw [hlamA', hlamA1, hlamA, ← hsumR]
        rw [hlamB1] at k4
        omega
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          rw [hlamA', hlamA1, hlamA]
        | succ i =>
          simp only [List.getElem_cons_succ]
          have e : (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + 1 + i
              = (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1) := by omega
          rw [k5 i (by simpa using hi), hnum', e]

/-! ## A claim of `k` NFTs, with Core as modelled -/

set_option maxHeartbeats 16000000 in
/-- `LeanDrop.VerifyCore.claim_mints`, taking of the input only the one case of `DistinctAccounts` its
proof uses: that the authority account's address is not the buyer's. The model, as Core does, finds
the payer, who is the buyer, among the accounts it was given by its address, and the authority's entry
is given to it before the buyer's: if it held the buyer's address the model would take the asset's
rent from it.

Of any claim, of one NFT to five. A claim of more than one takes the drop to have one to four
treasuries (as every drop this program opened has: `DropSplit`), as that is what places the new
assets past the first. The NFTs past the first are `Kept.made`, each one step of it
`LeanDrop.VerifyReady.payAndMint_made_of`, as the first is. -/
theorem _root_.LeanDrop.VerifyCore.claim_mints_where_the_authority_is_not_the_buyer (r : UInt64)
    (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        (n = fixedOf s c ∨ (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
          (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4)) →
        SystemModelled s → CoreModelled r s →
        ¬ SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) →
        CollectionFits s c.collection →
        ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧
          (xs ≠ [] → ExtrasChecked s c n xs) ∧ Minted r s s' c sp xs) := by
  obtain ⟨c, hc, hrun⟩ := claim_parts a0 n progId ixPtr ixLen s s' h
  obtain ⟨c1, hc1, hnfts⟩ := VerifyNft.claim_leaves_the_nfts a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc1
  obtain ⟨c2, hc2, hmoves⟩ := VerifyPayment.claim_moves_the_lamports a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc2
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hsm hcm hdist hfits => ?_⟩
  have hMS : ManySetting s c n := by
    by_cases h1 : n = fixedOf s c
    · exact Or.inl h1
    · rcases hmany with h2 | hsplit
      · exact absurd h2 h1
      · exact Or.inr ⟨hsplit.1, hsplit.2, hfits, callsKeepLengths_of_model hcm hdist⟩
  obtain ⟨pp, t, s3, s7, number, newCollected, xs, rd, hpp0, hpm, Lt, hroomT, hstkT, hlt, wh, hup, -, -,
    hstep, hm7, -, h7, -, -, hlen, hfew, hmints, hrcp, hmore⟩ := hrun sp hsp hs hl hnp hMS (Or.inl hsm)
  have hpp := hpp0 hnp
  obtain ⟨ys, hys, -, hEC, hall⟩ := hnfts sp hsp hs hl hnp hMS (Or.inl hsm)
  have hyx : ys = xs := by
    by_cases hx0 : xs = []
    · subst hx0
      exact List.length_eq_zero_iff.mp (by rw [hys, ← hlen]; rfl)
    · exact (hEC fun hy => hx0 (List.length_eq_zero_iff.mp (by rw [hlen, ← hys, hy]; rfl))).unique
        (hmore hx0).1
  subst ys
  have hmv := hmoves sp hsp hs hl hnp hMS hsm
  dsimp only at hmv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, T1, T2, T3, T4, -⟩ := hmv
  rw [← hlen] at T1 T2 T3 T4
  -- where things are
  obtain ⟨L, hlo, hfirst⟩ := layout_low hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l7 := L.coreProg
  have l8 := L.top
  have l9 := L.sysAfter
  have m2 := L.t2
  have m3 := L.t3
  have m4 := L.t4
  have hlt0 := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have hcw := hfits.counts_within (by omega)
  have hnum := (claimStep_ok _ _ _ _ _ _ _ _ hstep).2.1
  -- the first NFT: `payAndMint_made_of`, in `t`, which is `s` above the buyer
  have hsysT : IsSystem t (AccountView.keyPtr c.sysProg) :=
    isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega)
  have hcoreT : IsCore t (AccountView.keyPtr c.coreProg) :=
    isCore_of_frame hc.core (by omega) fun y hy _ => hup y (by omega)
  have hdistT : ¬ SameKey t (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) :=
    fun hk => hdist ((sameKey_of_frame (by omega) (by omega) (fun y hy _ => hup y (by omega))
      (fun y hy _ => hup y (by omega))).mp hk)
  obtain ⟨hfitsT, hccT⟩ := CollectionFits.of_frame (t := t) hfits (by omega)
    fun x h1 h2 _ => hup x (by omega)
  obtain ⟨-, -, -, -, hbuy, -, -, -, -, hm1, hh1, hlamA, hW, hC, wauth, F1⟩ :=
    payAndMint_made_of (hpp := hpp) (r := r) hpm Lt hroomT hstkT hlt (hsm.of_handler wh) (hcm.of_handler wh)
      hsysT hcoreT hdistT hfitsT
  obtain ⟨wl, wsys⟩ := hW
  obtain ⟨wcore, wkind⟩ := hC
  rw [hccT] at hm1 hh1 F1
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have r9 : t.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hup _ (by omega)
  have r10 : t.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hup _ (by omega)
  have e554 : (AccountView.dataPtr c.drop + offCards).toNat = c.drop.toNat + 642 := by
    show (c.drop + 88 + 554).toNat = _; aw
  have r554 : t.readU8 (AccountView.dataPtr c.drop + offCards)
      = s.readU8 (AccountView.dataPtr c.drop + offCards) := hup _ (by omega)
  have hmu : (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length
      = (nftUri s (AccountView.dataPtr c.drop)).length := by
    rw [VerifyNft.mintUri_eq, uriOf_length, r10, r554, hnum]
    unfold nftUri
    by_cases hc : (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0
    · rw [if_pos hc, if_pos hc, List.length_append, List.length_append, readBytes_length]; rfl
    · rw [if_neg hc, if_neg hc, List.length_append, readBytes_length]; rfl
  rw [r9, hmu, hnum] at F1
  have hcost : CoreModel.rent r (75
        + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
          + (decimal number.toNat).length)
        + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length).toUInt64 + CoreModel.assetFee
      = nftCost r s (AccountView.dataPtr c.drop)
          ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1) := by
    unfold nftCost
    rw [VerifyNft.mintUri_eq, uriOf_length, uriOf_length, r9, r10, r554, hnum]
  obtain ⟨-, -, -, -, ep⟩ := cuts_of_frame L hup (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
  have tlamB : t.readU64 (c.buyer + ABI.accLamportsOffset) = s.readU64 (c.buyer + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hup x (by omega)
  have tlamA : t.readU64 (c.asset + ABI.accLamportsOffset) = s.readU64 (c.asset + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => hup x (by omega)
  rw [hcost, ep, tlamB, tlamA] at hbuy
  rw [hcost] at hlamA
  -- from `s3` to `s7` the claim wrote the drop's two counts and the receipt, past Core
  have hrdOK : ∀ x : UInt64, x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨ x.toNat < rd.toNat ∨
        rd.toNat + 8 ≤ x.toNat := by
    intro x hx
    rcases hrcp with ⟨h0, -⟩ | ⟨-, R, hf, -, -, rfl, -, -⟩
    · exact Or.inl h0
    · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hf
      have e := dataPtr_toNat (A := R) (by omega)
      right; left; omega
  have h37 : ∀ x : UInt64, x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) → s7.mem x = s3.mem x :=
    fun x h1 h2 => h7 x (by rw [hd]; omega) (hrdOK x h1)
  -- the collection, but for its counts, as the claim found it, in `s7`
  have hcoll7 : ∀ x : UInt64, c.collection.toNat + 80 ≤ x.toNat →
      x.toNat < c.collection.toNat + 88 + lenOf s c.collection →
      (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
      s7.mem x = s.mem x := fun x h1 h2 h3 =>
    (h37 x (by omega) (by omega)).trans ((F1 x (L.off_coll x (by omega) (by omega))
      (Or.inl (by omega)) h3).trans (hup x (by omega)))
  -- the NFTs past the first, from `s7` to `s'`
  have key : (∀ x : UInt64, Eight s c x → s'.mem x = s7.mem x) ∧
      (∀ x : UInt64, c.collection.toNat + lenOf s c.collection + 10336 ≤ x.toNat →
        x.toNat < c.sysProg.toNat → s'.mem x = s7.mem x) ∧
      (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
        = (s7.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + xs.length ∧
      (s'.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
        = (s7.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + xs.length ∧
      (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + xs.length * paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
          + (xs.map fun A => (s'.readU64 (A + ABI.accLamportsOffset)).toNat).sum
        = (s7.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (xs.map fun A => (s.readU64 (A + ABI.accLamportsOffset)).toNat).sum ∧
      ∀ (i : Nat) (hi : i < xs.length), s'.readU64 (xs[i]'hi + ABI.accLamportsOffset)
        = nftCost r s (AccountView.dataPtr c.drop)
            ((s7.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i) := by
    by_cases hx0 : xs = []
    · subst hx0
      cases hmints
      exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, by simp, by simp, by simp,
        fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · obtain ⟨-, hP, hK, hkl, -, -⟩ := hmore hx0
      obtain ⟨E, k2, k3, k4, k5⟩ := Kept.made hP hsm hc.system hc.core hkl hl hpp hcm hdist hfits xs s7 s'
        (List.suffix_refl xs) hK hmints hcoll7
      obtain ⟨A1, -⟩ := VerifyNft.Kept.nfts hP (Or.inl hsm) hc.system hc.core hkl hl hpp xs s7 s'
        (List.suffix_refl xs) hK hmints
      have hsum : (xs.map fun A => (s7.readU64 (A + ABI.accLamportsOffset)).toNat)
          = (xs.map fun A => (s.readU64 (A + ABI.accLamportsOffset)).toNat) :=
        List.map_congr_left fun A hA => by rw [hK.lamports A hA]
      rw [hsum] at k4
      exact ⟨E, fun x h1 h2 => A1 x (Or.inr (Or.inl ⟨h1, h2⟩)), k2, k3, k4, k5⟩
  obtain ⟨P1, P2, P3, P3', P4, P5⟩ := key
  -- the first NFT's account, from `s3` on
  have hA7 : ∀ x : UInt64, c.asset.toNat ≤ x.toNat → x.toNat < c.asset.toNat + lenOf s c.asset + 10336 →
      s'.mem x = s3.mem x := fun x h1 h2 =>
    (P2 x (by omega) (by omega)).trans (h37 x (by omega) (by omega))
  have lamA : s'.readU64 (c.asset + ABI.accLamportsOffset) = nftCost r s (AccountView.dataPtr c.drop)
      ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1) := by
    rw [← hlamA]
    exact lamports_congr (by omega) fun x h1 h2 => hA7 x (by omega) (by omega)
  have lamB : s7.readU64 (c.buyer + ABI.accLamportsOffset) = s3.readU64 (c.buyer + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => h37 x (by omega) (by omega)
  -- the lengths of the first NFT's name and URI
  have hnl : (nftName s (AccountView.dataPtr c.drop)).length
      = (s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
        + (decimal ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)).length := by
    unfold nftName; rw [List.length_append, readBytes_length]
  have h0 := hall 0 (by omega)
  simp only [List.getElem_cons_zero, Nat.add_zero] at h0
  obtain ⟨o1, o2, o3⟩ := h0
  refine ⟨xs, hlen, fun hx => (hmore hx).1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, o1, o2, o3, ?_, fun i hi => ?_,
    fun i hi => ?_, ?_, T1, ⟨T2, T3, T4⟩, ?_, ?_, ?_, ?_⟩
  · rw [← wl]
    exact (readU64_congr (by aw) fun x h1 h2 => hup x (by revert h1; aw)).symm
  · exact isSystem_congr (s := s) (t := t) (p := c.asset + 40) (by aw)
      (fun x h1 h2 => hup x (by revert h1; aw)) wsys
  · exact isCore_of_bytes (s := s) (t := t) (p := c.collection + 40) (q := c.collection + 40)
      (fun i hi => (hup _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)).symm) wcore
  · show s.mem (c.collection + 88) = 5
    rw [← wkind]
    exact (hup _ (by aw)).symm
  · exact (sameKey_congr (s := s) (t := t) (p := c.auth + 8) (q := c.collection + 88 + 1)
      (by aw) (by aw) (fun x h1 h2 => hup x (by revert h1; aw))
      (fun x h1 h2 => hup x (by revert h1; aw))).mp wauth
  · rw [lamA, nftCost_eq]; rfl
  · have k := hall (i + 1) (by omega)
    simp only [List.getElem_cons_succ] at k
    exact k
  · have e : (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + 1 + i
        = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + (i + 1) := by omega
    rw [P5 i hi, hm7, hnum, e, nftCost_eq]
  · -- the buyer
    rw [lamB] at P4
    have hlamA' := lamA
    rw [nftCost_eq] at hlamA'
    rw [Nat.succ_mul]
    have e1 : (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
        = (nftCost r s (AccountView.dataPtr c.drop)
            ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)).toNat := by rw [lamA]
    omega
  · -- one more minted for each NFT
    have e1 : s7.readU32 (collCounts s (AccountView.dataPtr c.collection))
        = s3.readU32 (collCounts s (AccountView.dataPtr c.collection)) :=
      readU32_congr (by omega) fun x h1 h2 => h37 x (by omega) (by omega)
    have e2 : t.readU32 (collCounts s (AccountView.dataPtr c.collection))
        = s.readU32 (collCounts s (AccountView.dataPtr c.collection)) :=
      readU32_congr (by omega) fun x h1 h2 => hup x (by omega)
    rw [P3, e1, hm1, e2]; omega
  · have e1 : s7.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)
        = s3.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4) :=
      readU32_congr (by aw) fun x h1 h2 => h37 x (by revert h1 h2; aw) (by revert h1 h2; aw)
    have e2 : t.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)
        = s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4) :=
      readU32_congr (by aw) fun x h1 h2 => hup x (by revert h1 h2; aw)
    rw [P3', e1, hh1, e2]; omega
  · -- the collection, but for its counts
    intro x h1 h2 h3
    rw [P1 x ⟨by omega, by omega, Or.inl (by omega), Or.inr (by omega),
      by rcases l3 with e | ⟨e', e''⟩ <;> omega, h3, Or.inr (by rw [hd]; omega)⟩]
    exact (h37 x (by omega) (by omega)).trans ((F1 x (L.off_coll x (by omega) (by omega))
      (Or.inl (by omega)) h3).trans (hup x (by omega)))
  · -- the eight accounts
    intro x h1 h2 h3 h4 h5 h6 h7'
    rw [hnl] at h3
    have e7 : s'.mem x = s7.mem x := by
      by_cases hw : c.collection.toNat + lenOf s c.collection + 10336 ≤ x.toNat ∧ x.toNat < c.sysProg.toNat
      · exact P2 x hw.1 hw.2
      · exact P1 x ⟨h1, h2, by omega, h4, h5, h6, h7'⟩
    rw [e7, h37 x h2 (by rw [hd] at h7'; omega)]
    refine (F1 x ⟨h1, h4, h5, ?_, ?_, ?_, by omega⟩ h3 h6).trans (hup x h1)
    · rcases m2 with e | ⟨e', -⟩ <;> omega
    · rcases m3 with e | ⟨e', -⟩ <;> omega
    · rcases m4 with e | ⟨e', -⟩ <;> omega

/-- What a claim of more than one NFT asks beyond a claim of one (`ManySetting`) holds with Core as
modelled, of a drop with one to four treasuries: Core keeps the lengths
(`LeanDrop.VerifyReady.callsKeepLengths_of_model`). -/
theorem manySetting_of_model {r : UInt64} {s : SvmState} {c : ClaimAccounts} {n : UInt64}
    (hmany : n = fixedOf s c ∨ (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
      (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4)) (hcm : CoreModelled r s)
    (hdist : ¬ SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer))
    (hfits : CollectionFits s c.collection) : ManySetting s c n := by
  by_cases h1 : n = fixedOf s c
  · exact Or.inl h1
  · rcases hmany with h2 | hsplit
    · exact absurd h2 h1
    · exact Or.inr ⟨hsplit.1, hsplit.2, hfits, callsKeepLengths_of_model hcm hdist⟩

/-- **A claim, end to end, with Core as modelled, whichever accounts its treasuries are**, and however
many NFTs it mints, one to five: `Minted`, of `k` NFTs, `k` one more than the new assets its checks
found past its first (`xs`, as many as it was given accounts past those of a claim of one,
`fixedOf`). What `claim_makes_the_nft` says of a claim none of whose treasuries is its buyer and
`LeanDrop.VerifyOwn.claim_makes_the_nft` of one whose buyer is each of them, as one theorem, and under
the same assumptions as either. The asset, the collection and what the model went through on are the
same in every case; the lamports are said of each treasury.

Of the input it assumes `DistinctAccounts`, of the claim's first eight accounts: that no two full
entries hold the same address, which is so of every input Solana gives a program and which lean-svm's
memory does not enforce (`LeanDrop.VerifyChecks.DistinctAccounts`). A claim with a receipt, more
treasuries or more new assets has more accounts, and what is so of more is so of the first eight
(`DistinctAccounts.mono`). Of a claim of more than one NFT it assumes that the drop has one to four
treasuries, which every drop this program opened has (its split is one it can pay: `DropSplit`). -/
theorem _root_.LeanDrop.VerifyCore.claim_mints (r : UInt64) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        (n = fixedOf s c ∨ (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
          (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4)) → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 → CollectionFits s c.collection →
        ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧
          (xs ≠ [] → ExtrasChecked s c n xs) ∧ Minted r s s' c sp xs) := by
  obtain ⟨c, hc, hmints⟩ :=
    claim_mints_where_the_authority_is_not_the_buyer r a0 n progId ixPtr ixLen s s' h
  exact ⟨c, hc, fun sp hsp hs hl hnp hmany hsys hcorem hdist hfits =>
    hmints sp hsp hs hl hnp hmany hsys hcorem (hc.authority_is_not_the_buyer hdist) hfits⟩

/-- **A claim, end to end, with Core as modelled.** On the machine a claim runs on (`Setting`), on a
drop whose lengths are a drop's (`Lengths`) and whose split is one it can pay (`DropSplit`), with the
System program as lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it
(`CoreModelled`), a claim that goes through passed its checks and, none of its treasuries being its
buyer (`NoneIsBuyer`), left (`Claimed`), in the state `s'` it ends in and against the state `s` it
began in, for each of the `k` NFTs it minted (one to five: its sixth account, and the new assets `xs`
its checks found past all its other accounts):

* the new asset's account Core's, its data `[1] ++ the buyer's address ++ [2] ++ the collection's
  address ++ the name ++ the URI ++ [0]`, each of the two a 32-bit length and its bytes (`assetV1`):
  an asset owned by the buyer, in the drop's collection, named the drop's prefix and the NFT's number,
  with the drop's URI prefix, the number and `.json` as its URI, the numbers one after another from
  one more than the drop had minted; and its length the length of that;
* each new asset holding its rent and Core's fee; the buyer what it had and what was at the new
  assets' addresses, less the price `k` times and less what the new assets hold, as numbers with no
  subtraction; each treasury the drop has its amount more `k` times, the amounts adding up to the
  price;
* the collection counting `k` more minted and `k` more held, and otherwise as it was.

It also says what the model went through on, which is so of every claim that goes through under it:
the asset's address had no data and was the System program's, the collection was Core's and a
collection, and its update authority was the address of the account given as the drop's authority.

Two things are assumed beside the machine and the models. `DistinctAccounts`, of the claim's first
eight accounts: that no two full entries of its input hold the same address. On Solana none do (the
runtime writes an account named twice in full once, and a claim's checks refuse the mark it leaves in
place of the second anywhere but in the treasuries' places); in lean-svm's machine two entries can,
and the model, as Core does, finds the payer among the accounts it was given by its address. What is
used of it is one case, that the buyer's address is not the authority's
(`LeanDrop.VerifyChecks.ClaimChecked.authority_is_not_the_buyer`): the authority's entry comes first,
so if it held the buyer's address the model would take the asset's rent from it. And
`CollectionFits`: that the collection's data has room for its counts where its name's and its URI's
lengths say they are, which the model does not look at.

That no treasury is the buyer is needed for the lamports and for nothing else: a buyer who is one of
the drop's treasuries pays itself nothing, so there the buyer is not the less for its own amount and
no account is the more for it. That case is `Minted`, of every claim (`claim_mints`), and
`claim_mints_and_pays_the_split`.

This is about Core *as modelled*, and about a claim that goes through: it says what such a claim
left, not that a claim goes through. That each NFT's account is Core's, how long its data is and what
its data is are proven of any program at Core's address by
`LeanDrop.VerifyNft.claim_leaves_the_nfts`, with none of `CoreModelled`, `CollectionFits` or
`DistinctAccounts`. -/
theorem _root_.LeanDrop.VerifyCore.claim_makes_the_nft (r : UInt64) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 →
        CollectionFits s c.collection → DropSplit s (AccountView.dataPtr c.drop) →
        NoneIsBuyer s c sp →
        ∃ xs : List AccountView, xs.length = (n - fixedOf s c).toNat ∧
          (xs ≠ [] → ExtrasChecked s c n xs) ∧ Claimed r s s' c sp xs) := by
  obtain ⟨c, hc, hmints⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hsys hcorem hdist hfits hsplit hne => ?_⟩
  obtain ⟨xs, hlen, hEC, M⟩ := hmints sp hsp hs hl hnp (Or.inr ⟨hsplit.split.1, hsplit.split.2.1⟩) hsys hcorem
    hdist hfits
  exact ⟨xs, hlen, hEC, M.claimed hsplit hsp hne⟩

/-- **A claim pays the split, end to end, with Core as modelled.** On the machine a claim runs on, on
a drop whose lengths are a drop's and whose split is one it can pay (`DropSplit`, which every drop
the program opened has), with the System program as lean-svm models it and Metaplex Core as
`LeanDrop.CoreModel` models it, of the drop's treasuries as the claim's checks found them
(`SplitChecked`): with `price` the price the drop records and `k` the number of NFTs the claim
minted (one more than the accounts it was given past those of a claim of one, `fixedOf`; one to
five), in the state `s'` the claim ends in and against the state `s` it began in,

* the second, third and fourth treasuries are owed their shares of the price rounded down, exactly
  (`Math.cut`), and the first what those leave (`Math.rest`, which is at least its own share rounded
  down: `Math.rest_bounds`); the four add up to the price; and a treasury the drop does not have is
  owed 0;
* each of the drop's treasuries that is not the buyer ends with exactly `k` times its amount more;
* the buyer ends with what it had and what was at the new assets' addresses, less what it owed the
  treasuries that are not itself `k` times (`paidAll`: a treasury that is the buyer is paid nothing)
  and less the NFTs' costs, which are what the new assets now hold, each its rent and Core's fee;
* and the drop's `collected` is more by `k` times the price.

It assumes what `claim_mints` assumes, and the split. -/
theorem _root_.LeanDrop.VerifyCore.claim_mints_and_pays_the_split (r : UInt64) (a0 : AccountView)
    (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 → CollectionFits s c.collection →
        DropSplit s (AccountView.dataPtr c.drop) →
        let d := AccountView.dataPtr c.drop
        let price := VerifyWindow.priceNow s d
        let count := (s.readU8 (d + offTreasuries)).toNat
        let k := (n - fixedOf s c).toNat + 1
        (cutIn s d price 1).toNat = Math.cut price.toNat (shareIn s d 1).toNat ∧
        (cutIn s d price 2).toNat = Math.cut price.toNat (shareIn s d 2).toNat ∧
        (cutIn s d price 3).toNat = Math.cut price.toNat (shareIn s d 3).toNat ∧
        (restIn s d price).toNat
          = Math.rest price.toNat (shareIn s d 1).toNat (shareIn s d 2).toNat (shareIn s d 3).toNat ∧
        (restIn s d price).toNat + (cutIn s d price 1).toNat + (cutIn s d price 2).toNat
          + (cutIn s d price 3).toNat = price.toNat ∧
        (count < 2 → cutIn s d price 1 = 0) ∧ (count < 3 → cutIn s d price 2 = 0) ∧
        (count < 4 → cutIn s d price 3 = 0) ∧
        (c.treasury ≠ c.buyer → (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + k * (restIn s d price).toNat) ∧
        (2 ≤ count → sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 1).toNat) ∧
        (3 ≤ count → sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 2).toNat) ∧
        (4 ≤ count → sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 3).toNat) ∧
        (∃ xs : List AccountView, xs.length + 1 = k ∧ (xs ≠ [] → ExtrasChecked s c n xs) ∧
          (s'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + k * paidAll s c sp price
              + (s'.readU64 (c.asset + ABI.accLamportsOffset)).toNat
              + (xs.map fun A => (s'.readU64 (A + ABI.accLamportsOffset)).toNat).sum
            = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
              + (xs.map fun A => (s.readU64 (A + ABI.accLamportsOffset)).toNat).sum ∧
          s'.readU64 (c.asset + ABI.accLamportsOffset)
            = CoreModel.rent r (75 + (nftName s d).length + (nftUri s d).length).toUInt64
              + CoreModel.assetFee ∧
          ∀ (i : Nat) (hi : i < xs.length), s'.readU64 (xs[i]'hi + ABI.accLamportsOffset)
            = CoreModel.rent r (75
                + (VerifyNft.nameOf s d ((s.readU64 (d + offMinted)).toNat + 1 + (i + 1))).length
                + (VerifyNft.uriOf s d ((s.readU64 (d + offMinted)).toNat + 1 + (i + 1))).length).toUInt64
              + CoreModel.assetFee) ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat
          + k * price.toNat) := by
  obtain ⟨c, hc, hmints⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hcounts⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hl hnp hsys hcorem hdist hfits hsplit => ?_⟩
  obtain ⟨xs, hlen, hEC, M⟩ := hmints sp hsp hs hl hnp (Or.inr ⟨hsplit.split.1, hsplit.split.2.1⟩) hsys hcorem
    hdist hfits
  obtain ⟨a1, a2, a3, a4, asum, u2, u3, u4⟩ := hsplit.amounts
    (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
  have hMS := manySetting_of_model (n := n) (Or.inr ⟨hsplit.split.1, hsplit.split.2.1⟩) hcorem
    (hc.authority_is_not_the_buyer hdist) hfits
  obtain ⟨-, -, -, -, -, hcol⟩ := hcounts sp hsp hs hl hnp hMS (Or.inl hsys)
  obtain ⟨o2, o3, o4⟩ := M.others_lamports
  rw [← hlen] at hcol ⊢
  exact ⟨a1, a2, a3, a4, asum, u2, u3, u4, M.treasury_lamports, fun _ => o2, fun _ => o3,
    fun _ => o4, ⟨xs, rfl, hEC, M.buyer_lamports, M.asset_lamports, M.extras_lamports⟩, hcol⟩

/-! ## The drop's count and the collection's -/

/-- **A claim adds `k` to the drop's count and `k` to the collection's**, `k` being the number of NFTs
it minted, one to five. With Core as modelled, and under what `claim_mints` assumes, whichever
accounts the treasuries are: a claim that goes through leaves the drop's `minted` `k` more
(`LeanDrop.VerifyFrame.claim_is_k_steps`) and the collection's count of the assets minted into it `k`
more, the collection still with room for its counts and keeping them where it did. So if the two were
equal when the claim began, they are equal when it ends.

That is one claim. It is not put together over a drop's life as the drop's own counts are
(`LeanDrop.VerifyHistory`): Core has other instructions than the three this program sends, and they
change a collection outside this program. The count of assets held goes down when an owner burns
their NFT; and once the collection is handed back its new update authority can mint into it.

Through `claim_is_k_steps` this uses the two lemmas about reading back an 8-byte write:
`LeanDrop.Bytes`'s, proved without `bv_decide`, and not lean-svm's. -/
theorem _root_.LeanDrop.VerifyCore.claim_counts_with_the_collection (r : UInt64) (a0 : AccountView)
    (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        (n = fixedOf s c ∨ (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
          (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4)) → SystemModelled s →
        CoreModelled r s → DistinctAccounts s a0 8 →
        CollectionFits s c.collection →
        let k := (n - fixedOf s c).toNat + 1
        CollectionFits s' c.collection ∧
        collCounts s' (AccountView.dataPtr c.collection)
          = collCounts s (AccountView.dataPtr c.collection) ∧
        (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
          = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + k ∧
        (s'.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
          = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + k ∧
        ((s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
            = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat →
          (s'.readU32 (collCounts s' (AccountView.dataPtr c.collection))).toNat
            = (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat)) := by
  obtain ⟨c, hc, hmade⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hcounts⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hsys hcm hdist hfits => ?_⟩
  obtain ⟨xs, hlen, -, M⟩ := hmade sp hsp hs hl hnp hmany hsys hcm hdist hfits
  have L := layout hc hsp hs
  have l2 := L.auth
  have l5 := L.asset
  have hlt := c.auth.toNat_lt
  have hlt' := c.asset.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have hMS := manySetting_of_model hmany hcm (hc.authority_is_not_the_buyer hdist) hfits
  obtain ⟨-, -, -, hmint, -, -⟩ := hcounts sp hsp hs hl hnp hMS (Or.inl hsys)
  obtain ⟨hfits', hcnt'⟩ := CollectionFits.of_frame (t := s') hfits (by omega)
    fun x h1 h2 h3 => M.collection_rest x (by omega) h2 h3
  have hm := M.minted
  rw [hlen] at hm
  refine ⟨hfits', hcnt', hmint, hm, fun heq => ?_⟩
  rw [hcnt', hm, hmint, heq]

/-! ## A good claim -/

set_option maxHeartbeats 4000000 in
/-- **A good claim goes through, and leaves its NFTs.** Under the two models, a claim of which
`Ready.claimReady` is `true` ends in `.ok`, in a state `s'`, and `LeanDrop.VerifyCore.Minted` holds of
`s'` against the state `s` it began in, of its `k` NFTs: each new asset's account is Core's, an asset
owned by the buyer in the drop's collection with the drop's name and URI for its number, holding its
rent and Core's fee; the buyer and each of the drop's treasuries hold what that theorem says; the
collection counts `k` more; and nothing else of the claim's first eight accounts changed but the
drop's two counts. This is `LeanDrop.VerifyReady.claim_goes_through` and
`LeanDrop.VerifyCore.claim_mints` together, the second's assumptions being met by
`LeanDrop.VerifyReady.ready_assumptions` and, for a claim of more than one NFT, by
`Ready.treasuriesAreADrops`. -/
theorem _root_.LeanDrop.VerifyReady.good_claim_mints (r : UInt64) (s : SvmState) (a0 : AccountView)
    (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (hsys : SystemModelled s) (hcore : CoreModelled r s)
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (s' : SvmState) (c : ClaimAccounts) (sp : Splits) (xs : List AccountView),
      claim a0 n progId ixPtr ixLen s = .ok () s' ∧
      ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧ xs.length = (n - fixedOf s c).toNat ∧
      Minted r s s' c sp xs := by
  obtain ⟨s', h⟩ := claim_goes_through r s a0 n progId ixPtr ixLen hsys hcore hready hnp
  obtain ⟨c, hc, hm⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', sp, _, _, _, _, _, _, _, _, ys, _, hc', _, _, _, _, _, _, _, _, _, _, _, hsp, hs, hl, W,
    g7, _, _, _, _, _, _, _, _, _, hdisR, _, _, _, _, hfn, _⟩ := ready_parts hready hnp
  obtain rfl := claimChecked_unique hc hc'
  have hdis := ready_distinct hc hs hdisR
  have hmany : n = fixedOf s c ∨ (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
      (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4) := by
    by_cases hx0 : ys = []
    · left
      rw [hx0] at hfn
      simp only [List.length_nil, Nat.add_zero] at hfn
      exact UInt64.toNat_inj.mp hfn.symm
    · right
      unfold Ready.treasuriesAreADrops Ready.treasuries at g7
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at g7
      rcases g7 with h0 | h0
      · exact absurd h0 hx0
      · exact ⟨h0.1, h0.2⟩
  obtain ⟨xs, hlen, -, M⟩ := hm sp hsp hs hl (hnp c hc) hmany hsys hcore hdis W.fits
  exact ⟨s', c, sp, xs, h, hc, hsp, hlen, M⟩

/-- **And it leaves the NFT**: the claim on the written-out state of `LeanDrop.VerifyReady`, a claim of
one NFT, goes through and leaves `LeanDrop.VerifyCore.Minted`. -/
theorem _root_.LeanDrop.VerifyReady.a_claim_mints :
    ∃ (s s' : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
      (c : ClaimAccounts) (sp : Splits), claim a0 n progId ixPtr ixLen s = .ok () s' ∧
      ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧ Minted 6960 s s' c sp [] := by
  obtain ⟨s', c, sp, xs, h, hc, hsp, hlen, hm⟩ := good_claim_mints 6960 goodMachine 17179869192 8
    17179952505 17179952504 1 (modelled_with_handler 6960 goodMachine).1
    (modelled_with_handler 6960 goodMachine).2 the_good_claim_is_ready
    (noPics_of_drop (d := 17179879528) rfl (by decide +kernel))
  -- a claim of one NFT: the drop, the second entry, has no limit per wallet and one treasury
  have hf : Follows goodMachine 17179869192 17179879528 := rfl
  have hdrop : c.drop = 17179879528 := (hc.buyer.1 ▸ hc.drop.1).unique hf
  have hone : (8 : UInt64) = fixedOf goodMachine c := by
    unfold fixedOf
    rw [hdrop]
    decide +kernel
  rw [← hone, UInt64.sub_self] at hlen
  have hx : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  subst hx
  exact ⟨goodMachine, s', 17179869192, 8, 17179952505, 17179952504, 1, c, sp, h, hc, hsp, hm⟩

end LeanDrop.VerifyMany
