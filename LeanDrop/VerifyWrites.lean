import LeanDrop.VerifyChecks

/-!
# What the instructions write, verified

`LeanDrop.Verify` is about the arithmetic of a claim and of an opening, and `LeanDrop.VerifyChecks`
about the checks an instruction begins with. This file joins them to the instructions themselves, as
lean-svm runs them: what `claim` and `openDrop` leave in the drop's account.

`claim_ok`: a claim that goes through passed its checks, read the drop's four counts from its account,
ran `claimStep` on them, and left in the account's `minted` and `collected` exactly `claimStep`'s two
results. `claim_is_the_model's` puts that together with `LeanDrop.Verify.claimStep_ok`: the counts
before and after are one step of `LeanDrop.Math.claim`.

`openDrop_ok` and `openDrop_opens`: an opening that goes through passed its checks and left the drop as
`LeanDrop.Math.opened` of the cap and price it was given, which is sound.

What these do not say is that the rest of the drop's account (its cap, its price, its prefixes) is the
same after a claim's calls to the system program and Metaplex Core as before them. That is
`LeanDrop.VerifyFrame`.

The one assumption is that the first 48 bytes of the drop account's data do not run off the end of the
64-bit address space, as no account's can.
-/

namespace LeanDrop.VerifyWrites

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks

theorem claimStep_same {minted cap price collected : UInt64} {s s' : SvmState} {r : UInt64 × UInt64}
    (h : claimStep minted cap price collected s = .ok r s') : s = s' := by
  obtain ⟨number, newCollected⟩ := r
  exact (claimStep_ok _ _ _ _ _ _ _ _ h).2.2.2.2.symm

/-! ## Reading back what was written -/

/-- Writing one 8-byte field of an account leaves another, which does not overlap it, as it was. -/
theorem read_other_field (s : SvmState) (d i j v : UInt64)
    (hd : d.toNat + 48 < 18446744073709551616)
    (hi : i.toNat + 8 ≤ 48) (hj : j.toNat + 8 ≤ 48)
    (hij : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (s.writeU64 (d + i) v).readU64 (d + j) = s.readU64 (d + j) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 18446744073709551607 := rfl
  have hdi : (d + i).toNat = d.toNat + i.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hdj : (d + j).toNat = d.toNat + j.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  apply SvmState.readU64_writeU64_disjoint
  · rcases hij with h | h
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, hdi, hdj, h8]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, hdi, hdj, h8]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · apply UInt64.le_iff_toNat_le.mpr; rw [hdi, hmax]; omega
  · apply UInt64.le_iff_toNat_le.mpr; rw [hdj, hmax]; omega

theorem storeU64_ok {p o v : UInt64} {s s' : SvmState} {u : Unit} (h : storeU64 p o v s = .ok u s') :
    s' = s.writeU64 (p + o) v := by
  unfold storeU64 rawStoreU64 at h; cases h; rfl

/-! ## A claim -/

/-- A claim that goes through passed every check; it ran `claimStep` on the four counts in the drop's
account; and it left that function's two results in the account's `minted` and `collected`. -/
theorem claim_ok (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 progId s = .ok () s') :
    ∃ (c : ClaimAccounts) (number newCollected : UInt64),
      ClaimChecked s a0 progId c ∧
      claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
                (s.readU64 (AccountView.dataPtr c.drop + offCap))
                (s.readU64 (AccountView.dataPtr c.drop + offPrice))
                (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
      ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 →
        s'.readU64 (AccountView.dataPtr c.drop + offMinted) = number ∧
        s'.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected) := by
  unfold claim at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨price, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collected, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨⟨number, newCollected⟩, s1, h1, h⟩ := bind_ok h
  obtain rfl := claimStep_same h1
  simp only at h
  obtain ⟨_, s2, _, h⟩ := bind_ok h
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  have e3 := storeU64_ok h3
  have e4 := storeU64_ok h
  subst e3; subst e4
  refine ⟨c, number, newCollected, hc, h1, fun hd => ⟨?_, ?_⟩⟩
  · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-- So a claim that goes through is one step of the model: the counts in the drop's account before and
after it are `LeanDrop.Math.claim`'s. The NFT it mints is number `minted + 1`, at most the cap, and
the account counts one more minted and the price more collected. -/
theorem claim_is_the_model's (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 progId s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 →
        let d := AccountView.dataPtr c.drop
        let cap := s.readU64 (d + offCap)
        let price := s.readU64 (d + offPrice)
        Math.claim (asDrop cap price (s.readU64 (d + offMinted)) (s.readU64 (d + offCollected))) =
          some ((s'.readU64 (d + offMinted)).toNat,
                asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offMinted)).toNat = (s.readU64 (d + offMinted)).toNat + 1 ∧
        (s'.readU64 (d + offMinted)).toNat ≤ cap.toNat ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + price.toNat) := by
  obtain ⟨c, number, newCollected, hc, hstep, hw⟩ := claim_ok a0 progId s s' h
  refine ⟨c, hc, fun hd => ?_⟩
  obtain ⟨hm, hcol⟩ := hw hd
  obtain ⟨hmodel, hnum, hcap, hnc, _⟩ := claimStep_ok _ _ _ _ _ _ _ _ hstep
  simp only
  rw [hm, hcol]
  exact ⟨hmodel, hnum, hcap, hnc⟩

/-! ## An opening -/

/-- An opening that goes through passed every check, and left the drop's account marked open, with the
cap and price it was given, nothing minted and nothing collected. -/
theorem openDrop_ok (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 48 < 18446744073709551616 →
        s'.readU64 (AccountView.dataPtr o.drop + offMagic) = magic ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCap) = o.cap ∧
        s'.readU64 (AccountView.dataPtr o.drop + offPrice) = o.price ∧
        s'.readU64 (AccountView.dataPtr o.drop + offMinted) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCollected) = 0) := by
  unfold openDrop at h
  obtain ⟨o, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, ho⟩ := openChecks_ok _ _ _ _ _ _ _ h1
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- is the collection's update authority the drop's?
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- it must be
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the treasury's address
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the collection's
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the name prefix
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the URI prefix
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the bump
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the name's length
  obtain ⟨_, s1, _, h⟩ := bind_ok h  -- the URI's
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  have e2 := storeU64_ok h2
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  have e3 := storeU64_ok h3
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  have e4 := storeU64_ok h4
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  have e5 := storeU64_ok h5
  have e6 := storeU64_ok h
  subst e2; subst e3; subst e4; subst e5; subst e6
  refine ⟨o, ho, fun hd => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide),
        read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-- So a drop that opens is the model's `opened` drop of the cap and price it was given, which is
sound, and whose whole sale fits in 64 bits: `LeanDrop.Verify.claimStep_succeeds` then says no claim on
it is ever refused for anything but being sold out. -/
theorem openDrop_opens (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 48 < 18446744073709551616 →
        let d := AccountView.dataPtr o.drop
        asDrop (s'.readU64 (d + offCap)) (s'.readU64 (d + offPrice))
               (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected)) =
          Math.opened o.cap.toNat o.price.toNat ∧
        Math.Sound (asDrop (s'.readU64 (d + offCap)) (s'.readU64 (d + offPrice))
                           (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offPrice)).toNat * (s'.readU64 (d + offCap)).toNat < 18446744073709551616) := by
  obtain ⟨o, ho, hw⟩ := openDrop_ok a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hd => ?_⟩
  obtain ⟨_, hcap, hprice, hminted, hcollected⟩ := hw hd
  simp only
  rw [hcap, hprice, hminted, hcollected]
  have heq : asDrop o.cap o.price 0 0 = Math.opened o.cap.toNat o.price.toNat := rfl
  exact ⟨heq, heq ▸ Math.opened_sound _ _, ho.sale_fits⟩

end LeanDrop.VerifyWrites
