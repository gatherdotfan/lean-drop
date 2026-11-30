import LeanDrop.Math
import LeanDrop.Verify
import LeanDrop.VerifyChecks
import LeanDrop.VerifyWrites
import LeanDrop.VerifyNames
import LeanDrop.VerifyFrame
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
-- What the instructions write (LeanDrop.VerifyWrites). These also rest on lean-svm's lemmas about reading
-- back an 8-byte write, which lean-svm proved with bv_decide: a SAT solver whose certificates Lean checks
-- by running compiled code (the `_native.bv_decide.ax_*` entries).
#print axioms LeanDrop.VerifyWrites.claim_ok
#print axioms LeanDrop.VerifyWrites.claim_is_the_model's
#print axioms LeanDrop.VerifyWrites.openDrop_ok
#print axioms LeanDrop.VerifyWrites.openDrop_opens
-- The NFT's name and URI (LeanDrop.VerifyNames): the decimal numeral, and the bytes handed to Metaplex Core
#print axioms LeanDrop.VerifyNames.decimal_injective
#print axioms LeanDrop.VerifyNames.decimal_length
#print axioms LeanDrop.VerifyNames.decimal_digits
#print axioms LeanDrop.VerifyNames.decimal_eq_toString
#print axioms LeanDrop.VerifyNames.writeDigits_spec
#print axioms LeanDrop.VerifyNames.createData_spec
#print axioms LeanDrop.VerifyNames.createData_run
#print axioms LeanDrop.VerifyNames.createData_ok
-- That a claim's calls to other programs leave the drop's account alone (LeanDrop.VerifyFrame)
#print axioms LeanDrop.VerifyFrame.coreCreateSigned_keeps
#print axioms LeanDrop.VerifyFrame.systemTransfer_run
#print axioms LeanDrop.VerifyFrame.payAndMint_free_keeps_drop
#print axioms LeanDrop.VerifyFrame.payAndMint_keeps_drop
#print axioms LeanDrop.VerifyFrame.claim_keeps_the_rest
#print axioms LeanDrop.VerifyFrame.claim_keeps_cap_and_price
#print axioms LeanDrop.VerifyFrame.systemModelled_with
