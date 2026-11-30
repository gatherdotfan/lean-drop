import LeanDrop.Math
import LeanDrop.Verify
import LeanDrop.VerifyChecks
-- What each theorem rests on: Lean's own axioms at most, and no `sorryAx` anywhere.
-- The model (LeanDrop.Math): any sequence of claims on a drop
#print axioms LeanDrop.Math.claim_sound
#print axioms LeanDrop.Math.claims_sound
#print axioms LeanDrop.Math.claims_numbers
#print axioms LeanDrop.Math.never_over_cap
#print axioms LeanDrop.Math.collected_is_price_times_minted
#print axioms LeanDrop.Math.numbered_from_one
#print axioms LeanDrop.Math.numbers_distinct
#print axioms LeanDrop.Math.numbers_within_cap
#print axioms LeanDrop.Math.collected_fits
-- The program's own functions (LeanDrop.Verify), as lean-svm runs them
#print axioms LeanDrop.Verify.openStep_ok
#print axioms LeanDrop.Verify.claimStep_ok
#print axioms LeanDrop.Verify.claimStep_succeeds
#print axioms LeanDrop.Verify.claimStep_sold_out
-- The account checks (LeanDrop.VerifyChecks), as lean-svm runs them
#print axioms LeanDrop.VerifyChecks.claimAccounts_ok
#print axioms LeanDrop.VerifyChecks.openChecks_ok
