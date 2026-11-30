import LeanDrop.Math
import LeanDrop.Verify
import LeanDrop.VerifyChecks
import LeanDrop.VerifyWrites
import LeanDrop.VerifyNames
import LeanDrop.VerifyReceipts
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
-- The model of one wallet's count on a drop with a limit per wallet
#print axioms LeanDrop.Math.attempts_within_limit
#print axioms LeanDrop.Math.never_over_limit
#print axioms LeanDrop.Math.attempts_from_zero
-- The program's own functions (LeanDrop.Verify), as lean-svm runs them
#print axioms LeanDrop.Verify.openStep_ok
#print axioms LeanDrop.Verify.claimStep_ok
#print axioms LeanDrop.Verify.claimStep_succeeds
#print axioms LeanDrop.Verify.claimStep_sold_out
#print axioms LeanDrop.Verify.receiptStep_ok
#print axioms LeanDrop.Verify.receiptStep_at_limit
#print axioms LeanDrop.Verify.receiptStep_succeeds
-- The account checks (LeanDrop.VerifyChecks), as lean-svm runs them
#print axioms LeanDrop.VerifyChecks.claimAccounts_ok
#print axioms LeanDrop.VerifyChecks.openChecks_ok
-- The limit per wallet (LeanDrop.VerifyReceipts): the seed in hexadecimal, the receipt's address by SHA-256
-- (lean-svm's `Sha256.hash`), the checks of a receipt, and the rule as a claim applies it
#print axioms LeanDrop.VerifyReceipts.hex_injective
#print axioms LeanDrop.VerifyReceipts.writeHex_spec
#print axioms LeanDrop.VerifyReceipts.writeHex_runs
#print axioms LeanDrop.VerifyReceipts.isReceiptKey_ok
#print axioms LeanDrop.VerifyReceipts.isReceiptKey_frame
#print axioms LeanDrop.VerifyReceipts.receiptCount_ok
#print axioms LeanDrop.VerifyReceipts.walletRule_ok
#print axioms LeanDrop.VerifyReceipts.walletRule_frame
-- What the instructions write (LeanDrop.VerifyWrites). These also rest on lean-svm's lemmas about reading
-- back an 8-byte write, which lean-svm proved with bv_decide: a SAT solver whose certificates Lean checks
-- by running compiled code (the `_native.bv_decide.ax_*` entries).
#print axioms LeanDrop.VerifyWrites.claim_ok
#print axioms LeanDrop.VerifyWrites.claim_is_the_model's
#print axioms LeanDrop.VerifyWrites.openDrop_ok
#print axioms LeanDrop.VerifyWrites.openDrop_opens
-- What a claim leaves in the buyer's receipt: this one uses none of those lemmas
#print axioms LeanDrop.VerifyWrites.claim_counts_the_wallet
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
#print axioms LeanDrop.VerifyFrame.receipt_above
#print axioms LeanDrop.VerifyFrame.claim_adds_one_to_the_receipt
#print axioms LeanDrop.VerifyFrame.systemModelled_with
