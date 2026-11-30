import LeanDrop.Math
import LeanDrop.Verify
import LeanDrop.VerifyChecks
import LeanDrop.VerifyWrites
import LeanDrop.VerifyCollection
import LeanDrop.VerifyNames
import LeanDrop.VerifyReceipts
import LeanDrop.VerifyWindow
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
-- The model of a drop's time to start and time to stop
#print axioms LeanDrop.Math.open_at_some_time
#print axioms LeanDrop.Math.open_only_if
#print axioms LeanDrop.Math.not_open_before_start
#print axioms LeanDrop.Math.never_open_after_stop
-- The program's own functions (LeanDrop.Verify), as lean-svm runs them
#print axioms LeanDrop.Verify.openStep_ok
#print axioms LeanDrop.Verify.openStep_fits_core
#print axioms LeanDrop.Verify.openStep_too_many
#print axioms LeanDrop.Verify.claimStep_ok
#print axioms LeanDrop.Verify.claimStep_succeeds
#print axioms LeanDrop.Verify.claimStep_sold_out
#print axioms LeanDrop.Verify.receiptStep_ok
#print axioms LeanDrop.Verify.receiptStep_at_limit
#print axioms LeanDrop.Verify.receiptStep_succeeds
#print axioms LeanDrop.Verify.openWindow_ok
#print axioms LeanDrop.Verify.openWindow_opens
#print axioms LeanDrop.Verify.windowStep_ok
#print axioms LeanDrop.Verify.windowStep_not_started
#print axioms LeanDrop.Verify.windowStep_stopped
#print axioms LeanDrop.Verify.windowStep_succeeds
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
-- The time (LeanDrop.VerifyWindow): asking Solana's clock, and the rule as a claim applies it
#print axioms LeanDrop.VerifyWindow.getClock_run
#print axioms LeanDrop.VerifyWindow.windowRule_ok
#print axioms LeanDrop.VerifyWindow.windowRule_not_started
#print axioms LeanDrop.VerifyWindow.windowRule_stopped
#print axioms LeanDrop.VerifyWindow.windowRule_succeeds
-- What the instructions write (LeanDrop.VerifyWrites). The two about a claim's counts also rest on
-- lean-svm's lemmas about reading back an 8-byte write, which lean-svm proved with bv_decide: a SAT
-- solver whose certificates Lean checks by running compiled code (the `_native.bv_decide.ax_*` entries).
#print axioms LeanDrop.VerifyWrites.claim_ok
#print axioms LeanDrop.VerifyWrites.claim_is_the_model's
-- What an opening does and leaves in the drop's account; what a claim leaves in the buyer's receipt,
-- and that it was made while the drop was open: these use none of those lemmas
#print axioms LeanDrop.VerifyWrites.openDrop_run
#print axioms LeanDrop.VerifyWrites.openDrop_ok
#print axioms LeanDrop.VerifyWrites.openDrop_opens
#print axioms LeanDrop.VerifyWrites.claim_counts_the_wallet
#print axioms LeanDrop.VerifyWrites.claim_was_in_the_window
-- The collection an opening makes (LeanDrop.VerifyCollection): the authority's address by SHA-256
-- (lean-svm's `Sha256.hash`), what an opening checks of the collection once Metaplex Core has made it,
-- and the bytes handed to Core to make it
#print axioms LeanDrop.VerifyCollection.authTag_eq
#print axioms LeanDrop.VerifyCollection.pdaMarker_eq
#print axioms LeanDrop.VerifyCollection.isDropAuthority_ok
#print axioms LeanDrop.VerifyCollection.isDropAuthority_frame
#print axioms LeanDrop.VerifyCollection.openDrop_checks_what_it_made
#print axioms LeanDrop.VerifyCollection.collectionData_spec
#print axioms LeanDrop.VerifyCollection.collectionData_run
#print axioms LeanDrop.VerifyCollection.collectionData_ok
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
