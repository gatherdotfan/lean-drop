import LeanDrop.VerifyAddPictures
import LeanDrop.VerifyReady

/-!
# A claim on a drop of pictures

* `claim_checks_its_pictures`: a claim that goes through on a drop of pictures passed the rule on
  pictures (`LeanDrop.pictureRule`): the three accounts after Core's program are the drop's pictures
  account (writable, this program's, of the size for its count, at the address derived from the
  drop's, opened) with every picture added; the SlotHashes sysvar with a slot hash; and the
  Instructions sysvar, by which the claim is alone in its transaction (`Alone`: every top-level
  instruction is this program's, the System program's or Compute Budget's, and the one running is
  this program's). So no claim goes through on a drop of pictures until every picture is added.
* `claim_waits_for_every_picture`: the same of the count added, read in the state the claim began in.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyRandom

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyPictures LeanDrop.VerifyWrites

/-- **A claim on a drop of pictures passed the rule on pictures.** A claim that goes through, on a
drop whose count of pictures (byte 553 of its data) is not 0, found the three accounts after Core's
program as `PicturesChecked` says, `t` being the state the check of the pictures account's address
left, which on a stack with the 88 bytes that check takes differs from `s` in those bytes only. -/
theorem claim_checks_its_pictures (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 ≠ 0 →
        ∃ (pp : Pictures) (t : SvmState),
          PicturesChecked s t c n (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64
            progId pp ∧
          (88 ≤ s.stackSp.toNat → TookC s t 88)) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, -⟩ := claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  refine ⟨c, hc, fun h0' => ?_⟩
  rcases pictureRule_run hpr with ⟨hz, -, -⟩ | P
  · exact absurd hz h0'
  · exact ⟨pp, s1, P, fun hsp => (pictureRule_frame hpr hsp).1⟩

/-- **No claim goes through on a drop of pictures until every picture is added.** On a stack with
room for the 88 bytes the check of the pictures account's address takes, and the pictures account's
data above it: a claim that goes through on a drop of pictures began with the count of pictures added,
in the pictures account (the entry after Core's program), the drop's count of pictures; and the claim
was alone in its transaction. (Until then the program refuses it, with 6009.) -/
theorem claim_waits_for_every_picture (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 ≠ 0 →
        88 ≤ s.stackSp.toNat →
        ∃ pp : Pictures, Follows s c.coreProg pp.pics ∧
          (s.stackSp.toNat ≤ (AccountView.dataPtr pp.pics).toNat →
            (AccountView.dataPtr pp.pics).toNat + 50 ≤ 2 ^ 64 →
            (s.readU8 (AccountView.dataPtr pp.pics + picLoaded)).toUInt64
              = (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64)) := by
  obtain ⟨c, hc, k⟩ := claim_checks_its_pictures a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun h0 hsp => ?_⟩
  obtain ⟨pp, t, P, T⟩ := k h0
  refine ⟨pp, P.pics.1, fun hab hfit => ?_⟩
  have e49 : (AccountView.dataPtr pp.pics + picLoaded).toNat = (AccountView.dataPtr pp.pics).toNat + 49 := by
    show (AccountView.dataPtr pp.pics + 49).toNat = _
    rw [UInt64.toNat_add]; show (_ + 49) % 2 ^ 64 = _; omega
  have e := (T hsp).took.frame (AccountView.dataPtr pp.pics + picLoaded) (Or.inr (by omega))
  rw [← P.loaded]
  show (s.mem _).toUInt64 = (t.mem _).toUInt64
  rw [e]

end LeanDrop.VerifyRandom
