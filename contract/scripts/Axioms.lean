import LeanDrop.Math
import LeanDrop.Verify
import LeanDrop.VerifyChecks
import LeanDrop.Bytes
import LeanDrop.VerifyWrites
import LeanDrop.VerifyCollection
import LeanDrop.VerifyMinted
import LeanDrop.VerifyNames
import LeanDrop.VerifyReceipts
import LeanDrop.VerifyWindow
import LeanDrop.VerifyAllowlist
import LeanDrop.VerifyPictures
import LeanDrop.VerifyDraw
import LeanDrop.VerifyAddPictures
import LeanDrop.VerifyFrame
import LeanDrop.VerifyPayment
import LeanDrop.VerifyHandBack
import LeanDrop.VerifyHistory
import LeanDrop.VerifyCore
import LeanDrop.VerifyUtf8
import LeanDrop.VerifyText
import LeanDrop.VerifyOwn
import LeanDrop.VerifySends
import LeanDrop.VerifyAddress
import LeanDrop.VerifyClaimSends
import LeanDrop.VerifyNft
import LeanDrop.VerifyLife
import LeanDrop.VerifyReady
import LeanDrop.VerifyMany
import LeanDrop.VerifyRandom
import LeanDrop.VerifyPictureMint
import LeanDrop.VerifyPacks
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
-- The model of a price split among a drop's treasuries: each but the first its share rounded down,
-- the first the rest, adding up to the price; the rest within the count less one of the first's own
-- share rounded down; and nothing for a treasury the drop does not have
#print axioms LeanDrop.Math.cuts_le
#print axioms LeanDrop.Math.split_adds_up
#print axioms LeanDrop.Math.rest_bounds
#print axioms LeanDrop.Math.unused_cuts
-- The model of a drop's time to start and time to stop
#print axioms LeanDrop.Math.open_at_some_time
#print axioms LeanDrop.Math.open_only_if
#print axioms LeanDrop.Math.not_open_before_start
#print axioms LeanDrop.Math.never_open_after_stop
-- The model of a drop that is over, which is when its collection may be handed back
#print axioms LeanDrop.Math.over_later
#print axioms LeanDrop.Math.over_mints_no_more
#print axioms LeanDrop.Math.claims_sold_out
-- claims of up to five NFTs (LeanDrop.Math)
#print axioms LeanDrop.Math.claimK_eq_claims
#print axioms LeanDrop.Math.claimK_one
#print axioms LeanDrop.Math.claimK_refused_iff
#print axioms LeanDrop.Math.claimK_sound
#print axioms LeanDrop.Math.claimsK_numbers
#print axioms LeanDrop.Math.claimsK_sound
#print axioms LeanDrop.Math.claims_with_room
#print axioms LeanDrop.Math.collected_is_price_times_minted_k
#print axioms LeanDrop.Math.never_over_cap_k
#print axioms LeanDrop.Math.numbered_from_one_k
#print axioms LeanDrop.Math.numbers_distinct_k
#print axioms LeanDrop.Math.numbers_within_cap_k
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
#print axioms LeanDrop.Verify.handBackStep_ok
#print axioms LeanDrop.Verify.handBackStep_succeeds
#print axioms LeanDrop.Verify.handBackStep_not_over
#print axioms LeanDrop.Verify.handBackStep_succeeds_iff
#print axioms LeanDrop.Verify.over_mints_no_more
#print axioms LeanDrop.Verify.over_no_claim_passes
-- a share of the price, as the program works it out without overflow, is the model's; the check of
-- an opening's split, and what it accepts; and the amounts a split makes, as numbers
#print axioms LeanDrop.Verify.shareOf_toNat
#print axioms LeanDrop.Verify.shareOf_le
#print axioms LeanDrop.Verify.splitStep_ok
#print axioms LeanDrop.Verify.splitStep_succeeds
#print axioms LeanDrop.Verify.split_amounts
-- The account checks (LeanDrop.VerifyChecks), as lean-svm runs them
#print axioms LeanDrop.VerifyChecks.claimAccounts_ok
#print axioms LeanDrop.VerifyChecks.openChecks_ok
#print axioms LeanDrop.VerifyChecks.handBackAccounts_ok
-- the one account a claim may name twice, its treasury as its buyer: what lean-svm's `resolveDup`
-- returns, and the two cases of a claim's fourth entry
#print axioms LeanDrop.VerifyChecks.resolveDup_ok
#print axioms LeanDrop.VerifyChecks.ClaimChecked.paid
#print axioms LeanDrop.VerifyChecks.ClaimChecked.fourth
-- a claim's other treasuries, each the next entry or a reference back to the buyer, and each the one
-- the drop recorded (`splitAccounts`); an opening's check of its split; and what a claim pays by a
-- split the drop can pay (`DropSplit`)
#print axioms LeanDrop.VerifyChecks.pubkeyEq_iff
#print axioms LeanDrop.VerifyChecks.nextTreasury_ok
#print axioms LeanDrop.VerifyChecks.splitAccounts_ok
#print axioms LeanDrop.VerifyChecks.checkSplit_ok
#print axioms LeanDrop.VerifyChecks.DropSplit.amounts
-- No two full entries of an instruction's input hold the same address (`DistinctAccounts`, a
-- definition: Solana's layout of an instruction's accounts, which lean-svm's memory does not enforce,
-- assumed only where Metaplex Core is taken to be as modelled). What follows from it and each
-- instruction's checks: where the instruction's accounts are in its input, that no two of them hold
-- one address, and the cases the theorems about Core as modelled use; and how it is seen of a state
#print axioms LeanDrop.VerifyChecks.EntryAt.unique
#print axioms LeanDrop.VerifyChecks.DistinctAccounts.mono
#print axioms LeanDrop.VerifyChecks.DistinctAccounts.apart
#print axioms LeanDrop.VerifyChecks.DistinctAccounts.pairwise
#print axioms LeanDrop.VerifyChecks.ClaimChecked.entries
#print axioms LeanDrop.VerifyChecks.ClaimChecked.distinct
#print axioms LeanDrop.VerifyChecks.ClaimChecked.distinct_paid
#print axioms LeanDrop.VerifyChecks.ClaimChecked.authority_is_not_the_buyer
#print axioms LeanDrop.VerifyChecks.OpenChecked.entries
#print axioms LeanDrop.VerifyChecks.OpenChecked.distinct
#print axioms LeanDrop.VerifyChecks.OpenChecked.authority_is_not_the_payer
#print axioms LeanDrop.VerifyChecks.HandBackChecked.entries
#print axioms LeanDrop.VerifyChecks.HandBackChecked.distinct
#print axioms LeanDrop.VerifyChecks.HandBackChecked.authority_is_not_core
#print axioms LeanDrop.VerifyChecks.HandBackChecked.authority_is_not_the_creator
#print axioms LeanDrop.VerifyChecks.HandBackChecked.creator_is_not_system
#print axioms LeanDrop.VerifyChecks.InOrder.entryAt
#print axioms LeanDrop.VerifyChecks.distinctAccounts_of_entries
#print axioms LeanDrop.VerifyChecks.distinctAccounts_of_none
-- The limit per wallet (LeanDrop.VerifyReceipts): the seed in hexadecimal, the receipt's address by SHA-256
-- (lean-svm's `Sha256.hash`), the checks of a receipt, and the rule as a claim applies it
#print axioms LeanDrop.VerifyReceipts.hex_injective
#print axioms LeanDrop.VerifyReceipts.writeHex_spec
#print axioms LeanDrop.VerifyReceipts.writeHex_runs
#print axioms LeanDrop.VerifyReceipts.isReceiptKey_ok
#print axioms LeanDrop.VerifyReceipts.isReceiptKey_frame
#print axioms LeanDrop.VerifyReceipts.receiptCount_ok
#print axioms LeanDrop.VerifyReceipts.walletRule_run
#print axioms LeanDrop.VerifyReceipts.walletRule_ok
#print axioms LeanDrop.VerifyReceipts.walletRule_frame
-- The time (LeanDrop.VerifyWindow): asking Solana's clock, and the rule as a claim applies it
#print axioms LeanDrop.VerifyWindow.getClock_run
#print axioms LeanDrop.VerifyWindow.windowRule_ok
#print axioms LeanDrop.VerifyWindow.windowRule_not_started
#print axioms LeanDrop.VerifyWindow.windowRule_stopped
#print axioms LeanDrop.VerifyWindow.windowRule_succeeds
-- and the rule as a handing back applies it, to see that the drop is over
#print axioms LeanDrop.VerifyWindow.handBackRule_run
#print axioms LeanDrop.VerifyWindow.handBackRule_ok
#print axioms LeanDrop.VerifyWindow.handBackRule_eq
#print axioms LeanDrop.VerifyWindow.handBackRule_not_over
#print axioms LeanDrop.VerifyWindow.handBackRule_succeeds
-- The allowlist (LeanDrop.VerifyAllowlist): going up a Merkle tree by SHA-256 (lean-svm's `Sha256.hash`),
-- the rule as a claim applies it, and what it refuses
#print axioms LeanDrop.VerifyAllowlist.merkleUp_run
#print axioms LeanDrop.VerifyAllowlist.merkleUp_ok
#print axioms LeanDrop.VerifyAllowlist.merkleUp_runs
#print axioms LeanDrop.VerifyAllowlist.allowRule_run
#print axioms LeanDrop.VerifyAllowlist.allowRule_frame
#print axioms LeanDrop.VerifyAllowlist.allowRule_ok
#print axioms LeanDrop.VerifyAllowlist.allowRule_eq
#print axioms LeanDrop.VerifyAllowlist.allowRule_passes_or_not_allowed
#print axioms LeanDrop.VerifyAllowlist.allowRule_not_allowed
-- the model of the tree: a wallet on the list has a proof, and a proof that climbs to the root from
-- anywhere else comes with a collision of SHA-256
#print axioms LeanDrop.VerifyAllowlist.climb_proofFor
#print axioms LeanDrop.VerifyAllowlist.listed_wallet_has_proof
#print axioms LeanDrop.VerifyAllowlist.climb_to_root
#print axioms LeanDrop.VerifyAllowlist.allowed_wallet_is_listed
-- copying an address, which the allowlist and an opening both do
#print axioms LeanDrop.VerifyAllowlist.rawLoadU64_ok
#print axioms LeanDrop.VerifyAllowlist.rawStoreU64_ok
#print axioms LeanDrop.VerifyAllowlist.words_bytes
#print axioms LeanDrop.VerifyAllowlist.pubkeyCopy_run
-- Reading back an 8-byte write (LeanDrop.Bytes): lean-svm's two lemmas about it, which lean-svm proved
-- with bv_decide (a SAT solver whose certificates Lean checks by running compiled code, which shows
-- here as `_native.bv_decide.ax_*` entries), proven again without it
#print axioms LeanDrop.Bytes.readU64_writeU64_same
#print axioms LeanDrop.Bytes.readU64_writeU64_disjoint
-- and likewise the one direction of lean-svm's lemma about comparing two ranges (`sol_memcmp_`) that
-- a claim's check of its NFT goes by, "the loop gave 0, so the bytes are the same", and a 32-bit
-- word read back
#print axioms LeanDrop.Bytes.readU32_writeU32_same
#print axioms LeanDrop.Bytes.memcmpLoop_zero
-- What the instructions write (LeanDrop.VerifyWrites). The two about a claim's counts read back what
-- the claim wrote by those two and not by lean-svm's, so no entry in this file lists a bv_decide axiom
#print axioms LeanDrop.VerifyWrites.claim_ok
#print axioms LeanDrop.VerifyWrites.claim_is_the_model's
-- What an opening does and leaves in the drop's account; what a claim leaves in the buyer's receipt,
-- and that it was made while the drop was open
#print axioms LeanDrop.VerifyWrites.openDrop_run
#print axioms LeanDrop.VerifyWrites.openDrop_ok
#print axioms LeanDrop.VerifyWrites.openDrop_opens
#print axioms LeanDrop.VerifyWrites.claim_counts_the_wallet
#print axioms LeanDrop.VerifyWrites.claim_was_in_the_window
-- and that, on a drop with an allowlist, it carried a proof for its buyer
#print axioms LeanDrop.VerifyWrites.claim_was_allowed
-- The treasury, the creator, the allowlist's root, the collection's address and the split (the other
-- three treasuries, the four shares and their count) an opening records, and the copying they are
-- read back through
#print axioms LeanDrop.VerifyWrites.memcpyLoop_touch
#print axioms LeanDrop.VerifyWrites.memcpy_touch
#print axioms LeanDrop.VerifyWrites.openDrop_records_treasury_and_creator
#print axioms LeanDrop.VerifyWrites.openDrop_records_root
#print axioms LeanDrop.VerifyWrites.openDrop_records_collection
#print axioms LeanDrop.VerifyWrites.openDrop_records_the_split
-- The lengths of a drop's two prefixes: an opening leaves them no more than a drop opens with
-- (LeanDrop.VerifyNames.Lengths), which is what the theorems about a claim's minting go by
#print axioms LeanDrop.VerifyNames.Lengths.of_frame
#print axioms LeanDrop.VerifyWrites.openDrop_lengths
-- claims of up to five NFTs (LeanDrop.VerifyWrites)
#print axioms LeanDrop.VerifyWrites.Mints.last
#print axioms LeanDrop.VerifyWrites.claimTail_mints
#print axioms LeanDrop.VerifyWrites.extraAssets_ok
#print axioms LeanDrop.VerifyWrites.extraList_length
#print axioms LeanDrop.VerifyWrites.ge_lower
#print axioms LeanDrop.VerifyWrites.mintOneMore_run
#print axioms LeanDrop.VerifyWrites.nextAsset_ok
#print axioms LeanDrop.VerifyWrites.skipEntries_ok
-- claims of up to five NFTs, every result (LeanDrop.VerifyWrites)
#print axioms LeanDrop.VerifyWrites.ExtrasChecked.unique
#print axioms LeanDrop.VerifyWrites.claim_counts_the_wallet_of_one
-- The collection an opening makes (LeanDrop.VerifyCollection): an address of the program's by SHA-256
-- (lean-svm's `Sha256.hash`), for any tag, and so the authority's ("auth") and the collection's
-- ("coll"); what an opening checks of the collection once Metaplex Core has made it; that the
-- collection account an opening is given is at the program's address for "coll", the drop's address
-- and the bump it gave; and the bytes handed to Core to make it
#print axioms LeanDrop.VerifyCollection.authTag_eq
#print axioms LeanDrop.VerifyCollection.collTag_eq
#print axioms LeanDrop.VerifyCollection.pdaMarker_eq
#print axioms LeanDrop.VerifyCollection.isDropAddress_ok
#print axioms LeanDrop.VerifyCollection.isDropAddress_frame
#print axioms LeanDrop.VerifyCollection.isDropAddress_twice_frame
#print axioms LeanDrop.VerifyCollection.isDropAuthority_ok
#print axioms LeanDrop.VerifyCollection.isDropAuthority_frame
#print axioms LeanDrop.VerifyCollection.openDrop_checks_what_it_made
#print axioms LeanDrop.VerifyCollection.openDrop_checks_its_collection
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
-- A claim's check of the NFT, after its call to Metaplex Core (LeanDrop.VerifyMinted): everything
-- `checkMinted` finds of the state it runs in and all it writes, with nothing assumed; the same in
-- the lengths of a claim; and that it writes only to the 8 bytes of stack it takes. It calls no one,
-- and nothing is assumed of Core
#print axioms LeanDrop.VerifyMinted.checkMinted_run
#print axioms LeanDrop.VerifyMinted.checkMinted_frame
#print axioms LeanDrop.VerifyMinted.checkMinted_ok
-- That a claim's calls to other programs leave the drop's account alone (LeanDrop.VerifyFrame), and
-- so does the check that follows the call to Core, which writes to the stack below the call's own:
-- the minting is the call and then that check (`mint_run`). The calls are the four payments of the
-- split price (`PayStep`, each made only of something and to a treasury that is not the buyer), the
-- sweep and the minting (`payAndMint_steps`); where the other treasuries' entries are
-- (`names_next`, `others_above`), and that the walk a claim's run makes finds the ones its checks
-- describe (`SplitFrom.agree`)
#print axioms LeanDrop.VerifyFrame.coreCreateSigned_keeps
#print axioms LeanDrop.VerifyFrame.coreCreateSigned_took
#print axioms LeanDrop.VerifyFrame.mint_run
#print axioms LeanDrop.VerifyFrame.mint_keeps
#print axioms LeanDrop.VerifyFrame.systemTransfer_run
#print axioms LeanDrop.VerifyFrame.payAndMint_steps
#print axioms LeanDrop.VerifyFrame.payAndMint_eq
#print axioms LeanDrop.VerifyFrame.payStep_of_when
#print axioms LeanDrop.VerifyFrame.payAndMint_unpaid_eq_mint
#print axioms LeanDrop.VerifyFrame.paidAll_free
#print axioms LeanDrop.VerifyFrame.names_next
#print axioms LeanDrop.VerifyFrame.others_above
#print axioms LeanDrop.VerifyFrame.follows_of_frame
#print axioms LeanDrop.VerifyFrame.walk_agree
#print axioms LeanDrop.VerifyFrame.others_offsets
#print axioms LeanDrop.VerifyFrame.SplitFrom.agree
#print axioms LeanDrop.VerifyFrame.Layout.clear_other
#print axioms LeanDrop.VerifyFrame.Layout.payees
#print axioms LeanDrop.VerifyFrame.Layout.six
#print axioms LeanDrop.VerifyFrame.PayStep.run
#print axioms LeanDrop.VerifyFrame.pays_run
#print axioms LeanDrop.VerifyFrame.payAndMint_to_mint
#print axioms LeanDrop.VerifyFrame.payAndMint_free_eq_mint
#print axioms LeanDrop.VerifyFrame.payAndMint_free_keeps_drop
#print axioms LeanDrop.VerifyFrame.payAndMint_keeps_drop
#print axioms LeanDrop.VerifyFrame.claim_keeps_the_rest
#print axioms LeanDrop.VerifyFrame.claim_keeps_cap_and_price
#print axioms LeanDrop.VerifyFrame.receipt_above
#print axioms LeanDrop.VerifyFrame.claim_adds_one_to_the_receipt
#print axioms LeanDrop.VerifyFrame.claim_carried_a_proof
#print axioms LeanDrop.VerifyFrame.systemModelled_with
-- and that whatever lamports are at the new asset's address are sent to the buyer before Metaplex Core
-- is called: with none there a claim makes the calls it made before it swept
#print axioms LeanDrop.VerifyFrame.systemTransfer_all
#print axioms LeanDrop.VerifyFrame.payAndMint_sweeps_the_asset
#print axioms LeanDrop.VerifyFrame.claim_sweeps_the_asset
#print axioms LeanDrop.VerifyFrame.payAndMint_nothing_to_sweep
-- and with the treasury the buyer and none there, no call to the System program at all; that the
-- treasury is the buyer exactly when the fourth entry of the input is a reference back to the first
#print axioms LeanDrop.VerifyFrame.payAndMint_own_eq_mint
#print axioms LeanDrop.VerifyFrame.own_iff_repeats
-- and that a claim keeps the lengths of the drop's prefixes as an opening left them, and asks Metaplex
-- Core for the name and the URI those prefixes and the NFT's number make
#print axioms LeanDrop.VerifyFrame.claim_keeps_lengths
#print axioms LeanDrop.VerifyFrame.claim_names_the_nft
-- How many lamports the calls to the System program move, and to whom (LeanDrop.VerifyPayment), by
-- lean-svm's model of its Transfer: reading back a word a callee wrote, one transfer, one payment and
-- the four, what the payments (each made only to a treasury that is not the buyer) and the sweep have
-- moved when the minting begins, and, of any claim, what they leave each treasury, the buyer and the
-- new asset's address with when Metaplex Core is called, and each treasury with when the claim ends;
-- and, by a split the drop can pay, with none of its treasuries the buyer, that each treasury gets
-- exactly its amount and the buyer pays the price (`claim_pays_the_split`)
#print axioms LeanDrop.VerifyPayment.memReadU64_memWriteU64
#print axioms LeanDrop.VerifyPayment.defaultCpiHandler_transfer_moves
#print axioms LeanDrop.VerifyPayment.transfer_commit
#print axioms LeanDrop.VerifyPayment.systemTransfer_moves
#print axioms LeanDrop.VerifyPayment.payAndMint_moves_to_mint
#print axioms LeanDrop.VerifyPayment.payAndMint_moves
#print axioms LeanDrop.VerifyPayment.claim_moves_the_lamports
#print axioms LeanDrop.VerifyFrame.PayStep.moves
#print axioms LeanDrop.VerifyFrame.Layout.apart
#print axioms LeanDrop.VerifyPayment.pays_moves
#print axioms LeanDrop.VerifyPayment.payAndMint_moves_of_layout
#print axioms LeanDrop.VerifyPayment.cuts_of_frame
#print axioms LeanDrop.VerifyPayment.claim_pays_the_split
-- that what a claim none of whose treasuries is its buyer adds to the drop's `collected` is what it
-- adds to its treasuries' lamports between them, which uses `claim_is_the_model's` above
#print axioms LeanDrop.VerifyPayment.claimChecked_unique
#print axioms LeanDrop.VerifyPayment.claim_collects_what_the_treasury_got
-- and an opening's sweep of its collection's address, which the program signs for; and that on the
-- machine an opening runs on, the check of the collection's address assumes only one thing more
#print axioms LeanDrop.VerifyPayment.systemTransferSigned_call
#print axioms LeanDrop.VerifyPayment.systemTransferSigned_moves
#print axioms LeanDrop.VerifyPayment.openDrop_sweeps_the_collection
#print axioms LeanDrop.VerifyPayment.OpenSetting.collection_setting
-- claims of up to five NFTs (LeanDrop.VerifyPayment)
#print axioms LeanDrop.VerifyPayment.Kept.pays
#print axioms LeanDrop.VerifyPayment.amounts_of_shares
-- Handing the collection back (LeanDrop.VerifyHandBack): what a handing back checked and found, that
-- its call to Metaplex Core and the rest of it leave the drop's account alone, the lengths of its
-- prefixes among the rest, and whose the collection is after
#print axioms LeanDrop.VerifyHandBack.five_not_writable
#print axioms LeanDrop.VerifyHandBack.info_clear_in
#print axioms LeanDrop.VerifyHandBack.coreUpdateCollectionSigned_keeps
#print axioms LeanDrop.VerifyHandBack.handBack_run
#print axioms LeanDrop.VerifyHandBack.handBack_ok
#print axioms LeanDrop.VerifyHandBack.handBack_layout
#print axioms LeanDrop.VerifyHandBack.HandBackLayout.clear
#print axioms LeanDrop.VerifyHandBack.handBack_keeps_the_drop
#print axioms LeanDrop.VerifyHandBack.handBack_keeps_lengths
#print axioms LeanDrop.VerifyHandBack.handBack_gives_the_collection_to_the_recorded_creator
-- A drop's whole life (LeanDrop.VerifyHistory): an opening and then any sequence of claims and handings
-- back that went through, each beginning with the bytes the last one left in the drop's account, which
-- is Solana's rule and is what a history is defined to be. What a drop's bytes are as numbers, and that
-- what each step assumes of the machine can hold
#print axioms LeanDrop.VerifyHistory.u64At_readBytes
#print axioms LeanDrop.VerifyHistory.fits_readBytes
#print axioms LeanDrop.VerifyHistory.claims_setting_can_hold
#print axioms LeanDrop.VerifyHistory.handsBack_setting_can_hold
-- what one step does
#print axioms LeanDrop.VerifyHistory.handBackChecked_unique
#print axioms LeanDrop.VerifyHistory.Claims.terms
#print axioms LeanDrop.VerifyHistory.terms_eq_of_mem
#print axioms LeanDrop.VerifyHistory.HandsBack.same
-- over any history: the terms never change (the split among them), the lengths of the prefixes always
-- fit, and a drop that is open cannot be opened again. `opened_once` uses what an opening leaves, and so
-- `LeanDrop.VerifyWrites.openDrop_ok`
#print axioms LeanDrop.VerifyHistory.History.opening
#print axioms LeanDrop.VerifyHistory.History.terms_and_fits
#print axioms LeanDrop.VerifyHistory.History.terms
#print axioms LeanDrop.VerifyHistory.History.split
#print axioms LeanDrop.VerifyHistory.History.fits
#print axioms LeanDrop.VerifyHistory.History.byte
#print axioms LeanDrop.VerifyHistory.History.slice
#print axioms LeanDrop.VerifyHistory.History.cap_and_price
#print axioms LeanDrop.VerifyHistory.Opens.spec
#print axioms LeanDrop.VerifyHistory.History.opened_once
#print axioms LeanDrop.VerifyHistory.History.steps
#print axioms LeanDrop.VerifyHistory.History.and_then
-- the counts, over any history: these go through `claim_is_the_model's`
#print axioms LeanDrop.VerifyHistory.Claims.counts
#print axioms LeanDrop.VerifyHistory.Claims.not_sold_out
#print axioms LeanDrop.VerifyHistory.History.counts
#print axioms LeanDrop.VerifyHistory.History.sound
#print axioms LeanDrop.VerifyHistory.claims_go_through
#print axioms LeanDrop.VerifyHistory.History.is_the_model's
#print axioms LeanDrop.VerifyHistory.Steps.numbers
#print axioms LeanDrop.VerifyHistory.History.numbered
#print axioms LeanDrop.VerifyHistory.Steps.sold_out
-- The entry point: a run of it that goes through is one of the three instructions, and so one of the
-- three steps
#print axioms LeanDrop.VerifyHistory.parseIxOnly_ok
#print axioms LeanDrop.VerifyHistory.entrypoint_ok
#print axioms LeanDrop.VerifyHistory.entrypoint_step
-- What the calls to Metaplex Core leave if Core is as LeanDrop.CoreModel models it (LeanDrop.VerifyCore).
-- These are about Core as modelled, and about instructions that go through. Of the input they assume
-- one thing, `LeanDrop.VerifyChecks.DistinctAccounts` (above): the model finds an account by its
-- address. That a machine can be so: the System program as lean-svm models it and Core as modelled
-- do not clash
#print axioms LeanDrop.VerifyCore.modelled_with_handler
-- the model's writes, and reading them back as lean-svm reads memory
#print axioms LeanDrop.VerifyCore.write_outside
#print axioms LeanDrop.VerifyCore.write_inside
#print axioms LeanDrop.VerifyCore.apply_outside
#print axioms LeanDrop.VerifyCore.apply_nth
#print axioms LeanDrop.VerifyCore.bytes_eq_readBytes
#print axioms LeanDrop.VerifyCore.readBytes_of_getD
#print axioms LeanDrop.VerifyCore.readU32_of_le32
#print axioms LeanDrop.VerifyCore.readU64_of_le64
#print axioms LeanDrop.VerifyCore.memReadU64_write_le64
-- what lean-svm lets a called program write of an account it was given as writable
#print axioms LeanDrop.VerifyCore.cpiAccountWritable_owner
#print axioms LeanDrop.VerifyCore.cpiAccountWritable_len
#print axioms LeanDrop.VerifyCore.cpiAccountWritable_data
-- a claim: the call it makes to Core in full, the model's `createAsset` when it goes through, what
-- lean-svm commits of what it writes, and the claim end to end: whichever accounts its treasuries are
-- (`claim_mints`), and by a split the drop can pay with none of them the buyer, who then pays each its
-- amount (`claim_mints_and_pays_the_split`). (That the asset's
-- account is Core's, and what it holds, no longer rests on the model: LeanDrop.VerifyNft, below.
-- The lamports and the collection's counts still do)
#print axioms LeanDrop.VerifyFrame.createData_handler
#print axioms LeanDrop.VerifyCore.coreCreateSigned_call
#print axioms LeanDrop.VerifyCore.createAsset_zero
#print axioms LeanDrop.VerifyCore.asset_commit
#print axioms LeanDrop.VerifyCore.coreCreateSigned_made
-- (`claim_mints` assumes `DistinctAccounts` of the claim's input; the theorem it comes from takes
-- the one case of it its proof uses, that the authority account's address is not the buyer's)
#print axioms LeanDrop.VerifyCore.claim_mints_where_the_authority_is_not_the_buyer
#print axioms LeanDrop.VerifyCore.claim_mints
#print axioms LeanDrop.VerifyCore.claim_makes_the_nft
#print axioms LeanDrop.VerifyCore.Layout.of_lamports
#print axioms LeanDrop.VerifyCore.Minted.buyer_lamports_own
#print axioms LeanDrop.VerifyCore.paidAll_none
#print axioms LeanDrop.VerifyCore.Minted.claimed
#print axioms LeanDrop.VerifyCore.claim_mints_and_pays_the_split
-- that the drop's count and the collection's go up together, which uses `claim_is_the_model's` above
#print axioms LeanDrop.VerifyCore.claim_counts_with_the_collection
-- a handing back: the call it makes to Core, the model's `updateCollection` when it goes through,
-- that it changes nothing but the collection's update authority; and, with `DistinctAccounts` of its
-- input, that it found that authority to be the address of the account it was given as the drop's
-- authority, with no second case, and not the creator's
#print axioms LeanDrop.VerifyCore.coreUpdateCollectionSigned_call
#print axioms LeanDrop.VerifyCore.updateCollection_zero
#print axioms LeanDrop.VerifyCore.coreUpdateCollectionSigned_made
#print axioms LeanDrop.VerifyCore.handBack_changes_only_the_authority
#print axioms LeanDrop.VerifyCore.handBack_takes_the_collection_from_its_authority
-- an opening: the call it makes to Core in full, the model's `createCollection` when it goes through,
-- what lean-svm commits of what it writes, the opening around its call, and the opening end to end,
-- with no royalty creators and with some
#print axioms LeanDrop.VerifyCore.createCollection_zero
#print axioms LeanDrop.VerifyCore.coreCreateCollectionSigned_call
#print axioms LeanDrop.VerifyCore.collection_commit
#print axioms LeanDrop.VerifyCore.coreCreateCollectionSigned_made
#print axioms LeanDrop.VerifyCore.collectionData_handler
#print axioms LeanDrop.VerifyCore.openDrop_around_its_call
#print axioms LeanDrop.VerifyCore.collData_plain
#print axioms LeanDrop.VerifyCore.collData_royalties
-- (`openDrop_makes` and the theorems after it assume `DistinctAccounts` of the opening's input; the
-- theorem they come from takes the one case of it its proof uses, that the authority account's
-- address is not the payer's)
#print axioms LeanDrop.VerifyCore.openDrop_makes_where_the_authority_is_not_the_payer
#print axioms LeanDrop.VerifyCore.openDrop_makes
#print axioms LeanDrop.VerifyCore.openDrop_makes_the_collection
#print axioms LeanDrop.VerifyCore.openDrop_makes_the_collection_with_royalties
-- that a collection has room for its counts, which a claim's theorem takes of the state it begins in:
-- an opening leaves it so, with royalties or without, and a handing back keeps it so and keeps the counts
#print axioms LeanDrop.VerifyCore.CollectionFits.counts_within
#print axioms LeanDrop.VerifyCore.CollectionFits.of_lengths
#print axioms LeanDrop.VerifyCore.collectionFits_of_data
#print axioms LeanDrop.VerifyCore.Opened.fits
#print axioms LeanDrop.VerifyCore.Opened.fits_with_royalties
#print axioms LeanDrop.VerifyCore.openDrop_leaves_room_for_the_counts
#print axioms LeanDrop.VerifyCore.openDrop_with_royalties_leaves_room_for_the_counts
#print axioms LeanDrop.VerifyCore.handBack_keeps_room_for_the_counts
-- Text (LeanDrop.VerifyUtf8): the specification is Lean core's own (`ByteArray.IsValidUTF8`, and with
-- it the UTF-8 encoding of a list of `Char`s, the bytes of a `String`, `String.fromUTF8?` and core's
-- validator); what `utf8Width` computes; and that the check of an opening's prefixes, `utf8Loop`,
-- accepts exactly text. These use no lemma of lean-svm's proved with bv_decide
#print axioms LeanDrop.VerifyUtf8.text_iff_chars
#print axioms LeanDrop.VerifyUtf8.text_iff_string
#print axioms LeanDrop.VerifyUtf8.text_iff_fromUTF8
#print axioms LeanDrop.VerifyUtf8.text_iff_validateUTF8
#print axioms LeanDrop.VerifyUtf8.text_append
#print axioms LeanDrop.VerifyUtf8.text_ascii
#print axioms LeanDrop.VerifyUtf8.utf8Width_char
#print axioms LeanDrop.VerifyUtf8.utf8Width_ne_zero
#print axioms LeanDrop.VerifyUtf8.utf8Width_eq_succ_iff
#print axioms LeanDrop.VerifyUtf8.utf8Width_eq_zero_iff
#print axioms LeanDrop.VerifyUtf8.utf8Loop_sound
#print axioms LeanDrop.VerifyUtf8.utf8Loop_complete
#print axioms LeanDrop.VerifyUtf8.utf8Loop_iff
-- A drop's prefixes and its NFTs' names (LeanDrop.VerifyText): a prefix that is text with a number
-- after it, and ".json" after that, is text; an opening records the prefixes that are in its data,
-- its call to Metaplex Core and the rest of it leave that data alone, and so the prefixes a drop
-- records are text; and over a drop's whole life they stay so, and every NFT's name and URI with them.
-- And by the same reading, the split an opening records is one it checked, and so one the drop can
-- pay (`openDrop_records_a_split`)
#print axioms LeanDrop.VerifyText.text_name
#print axioms LeanDrop.VerifyText.text_uri
#print axioms LeanDrop.VerifyText.nftName_text
#print axioms LeanDrop.VerifyText.nftUri_text
#print axioms LeanDrop.VerifyChecks.openChecked_unique
#print axioms LeanDrop.VerifyText.openDrop_records_prefixes
#print axioms LeanDrop.VerifyText.coreCreateCollectionSigned_keeps
#print axioms LeanDrop.VerifyText.openDrop_keeps_its_data
#print axioms LeanDrop.VerifyText.openDrop_prefixes_are_text
#print axioms LeanDrop.VerifyText.textPrefixes_readBytes
#print axioms LeanDrop.VerifyText.openDrop_leaves_text_prefixes
#print axioms LeanDrop.VerifyText.openDrop_records_treasuries
#print axioms LeanDrop.VerifyText.apart_of_bytes
#print axioms LeanDrop.VerifyText.openDrop_records_a_split
#print axioms LeanDrop.VerifyHistory.History.text
#print axioms LeanDrop.VerifyHistory.History.nfts_are_text
-- A claim by the drop's own (first) treasury (LeanDrop.VerifyOwn), which names the buyer's account a
-- second time as the treasury's and pays its share to no one: its buyer is the treasury the drop
-- recorded; what it moves, which is the sweep and what it pays the drop's other treasuries, and
-- nothing at all when it pays nothing and there are no lamports at the new asset's address; with Core as modelled, the NFT it leaves and what its buyer is left with; that the
-- drop counts it as any claim (through `claim_is_the_model's`); that it is a step of a drop's life;
-- and that a state of the machine meets everything these assume, `DistinctAccounts` among it (seven
-- full entries with seven addresses, and the reference back), computed by the kernel (`decide`)
#print axioms LeanDrop.VerifyOwn.claim_by_the_recorded_treasury
#print axioms LeanDrop.VerifyOwn.claim_moves_the_lamports
#print axioms LeanDrop.VerifyOwn.claim_moves_nothing
#print axioms LeanDrop.VerifyCore.Minted.own
#print axioms LeanDrop.VerifyOwn.claim_makes_the_nft
#print axioms LeanDrop.VerifyOwn.claim_counts_the_price
#print axioms LeanDrop.VerifyOwn.claim_is_a_step
#print axioms LeanDrop.VerifyOwn.checked_setting_can_hold
-- What the program asks of Metaplex Core (LeanDrop.VerifySends), with nothing assumed of Core or of
-- any other program: what a call that was made (`Called`) says of the model of the other programs;
-- the call an opening's wrapper and a handing back's make, as lean-svm's `sysInvokeSignedC` is given
-- it; an opening and a handing back end to end, each asking exactly what is stated, of the state it
-- began in; whose the addresses are, an opening's collection being at the address the seeds it sends
-- derive; the data of an opening's call spelled out; and that neither goes through on a machine where
-- no call to Core is answered
#print axioms LeanDrop.VerifySends.Called.answered
#print axioms LeanDrop.VerifySends.Called.committed
#print axioms LeanDrop.VerifySends.called_of_sysInvoke
#print axioms LeanDrop.VerifySends.isCore_bytes
#print axioms LeanDrop.VerifySends.isSystem_bytes
#print axioms LeanDrop.VerifySends.asked_decode
#print axioms LeanDrop.VerifySends.signer_seeds
#print axioms LeanDrop.VerifySends.coreCreateCollectionSigned_sends
#print axioms LeanDrop.VerifySends.coreUpdateCollectionSigned_sends
#print axioms LeanDrop.VerifySends.systemTransferSigned_keeps
#print axioms LeanDrop.VerifySends.openDrop_to_its_call
#print axioms LeanDrop.VerifySends.openDrop_sends
#print axioms LeanDrop.VerifySends.handBack_sends
#print axioms LeanDrop.VerifySends.openDrop_asks_for_its_authority
#print axioms LeanDrop.VerifySends.openDrop_asks_for_its_collection
#print axioms LeanDrop.VerifySends.handBack_asks_for_the_recorded_creator
#print axioms LeanDrop.VerifySends.createCollectionV1_no_creators
#print axioms LeanDrop.VerifySends.createCollectionV1_creators
#print axioms LeanDrop.VerifySends.handBackChecked_unique
#print axioms LeanDrop.VerifySends.openDrop_needs_core
#print axioms LeanDrop.VerifySends.handBack_needs_core
-- The collection a drop records is its own (LeanDrop.VerifyAddress): what an opening leaves alone of
-- the input, the collection account's address and the drop's among it; that the address it records as
-- its collection's is the program's for "coll", the drop's address and the bump, by SHA-256; and over
-- a drop's whole life, that this never changes
#print axioms LeanDrop.VerifyAddress.openDrop_keeps_what_no_callee_may_write
#print axioms LeanDrop.VerifyAddress.openDrop_keeps_the_collection's_address
#print axioms LeanDrop.VerifyAddress.openDrop_keeps_the_drop's_address
#print axioms LeanDrop.VerifyAddress.openDrop_records_its_own_collection
#print axioms LeanDrop.VerifyAddress.recordedCollection_readBytes
#print axioms LeanDrop.VerifyAddress.openDrop_leaves_its_own_collection
#print axioms LeanDrop.VerifyHistory.History.collection
#print axioms LeanDrop.VerifyHistory.History.own_collection
-- claims of up to five NFTs (LeanDrop.VerifyHistory)
#print axioms LeanDrop.VerifyHistory.Steps.fits
-- What a claim asks of Metaplex Core (LeanDrop.VerifyClaimSends), with nothing assumed of Core: the
-- call its wrapper makes, as lean-svm's `sysInvokeSignedC` is given it; that a transfer writes only
-- what the runtime lets a called program write, for any System program; a claim around its calls,
-- and up to its minting; a claim end to end, asking exactly what is stated, of the state it began
-- in, with the System program as modelled or called at most once; the collection it names as the
-- drop recorded it and its data spelled out; that no claim goes through on a machine where no call
-- to Core is answered; and that such a machine can have lean-svm's System program, on which then no
-- claim goes through. (After its call a claim now also writes the answer of its check of the NFT,
-- to its own stack: `AfterCore` says so, and `claim_run`, which is about a claim around the whole of
-- `payAndMint`, says what it writes after that, `AfterMint`)
#print axioms LeanDrop.VerifyClaimSends.coreCreateSigned_sends
#print axioms LeanDrop.VerifyClaimSends.systemTransfer_keeps
#print axioms LeanDrop.VerifyClaimSends.transfer_kept
#print axioms LeanDrop.VerifyClaimSends.Paid.of_state
#print axioms LeanDrop.VerifyClaimSends.claim_run
#print axioms LeanDrop.VerifyClaimSends.payAndMint_before_mint
#print axioms LeanDrop.VerifyClaimSends.claim_sends
#print axioms LeanDrop.VerifyClaimSends.createV1_nft
#print axioms LeanDrop.VerifyClaimSends.claim_asks_for_the_recorded_collection
#print axioms LeanDrop.VerifyClaimSends.claim_needs_core
#print axioms LeanDrop.VerifyClaimSends.onlySystem_modelled
#print axioms LeanDrop.VerifyClaimSends.onlySystem_refuses_core
#print axioms LeanDrop.VerifyClaimSends.claim_fails_with_only_system
-- claims of up to five NFTs, every result (LeanDrop.VerifyClaimSends)
#print axioms LeanDrop.VerifyClaimSends.Kept.last_call
#print axioms LeanDrop.VerifyClaimSends.Mints.last_call
#print axioms LeanDrop.VerifyClaimSends.afterMint_of_writes
#print axioms LeanDrop.VerifyClaimSends.writes_keep
-- The NFT a claim leaves, whatever Metaplex Core does (LeanDrop.VerifyNft): a claim reads the asset's
-- account back after its call and does not go through unless it is the NFT it asked for. So of a
-- claim that goes through, of either kind, with nothing assumed of Core: the asset's account ends
-- owned by Core's address, and holding exactly the asset of the buyer, in the collection, with the
-- drop's name and URI for its next number, all as they were when the claim began; the same with the
-- collection as the drop recorded it and the buyer the signer. Of the System program: as lean-svm
-- models it, or not called
#print axioms LeanDrop.VerifyNft.mint_leaves_the_nft
#print axioms LeanDrop.VerifyNft.claim_leaves_the_nft
#print axioms LeanDrop.VerifyNft.claim_leaves_an_nft_of_the_drop
-- claims of up to five NFTs (LeanDrop.VerifyNft)
#print axioms LeanDrop.VerifyNft.HasNft.of_frame
#print axioms LeanDrop.VerifyNft.Kept.nfts
#print axioms LeanDrop.VerifyNft.Kept.step_nft
#print axioms LeanDrop.VerifyNft.claim_leaves_nfts_of_the_drop
#print axioms LeanDrop.VerifyNft.claim_leaves_the_nfts
#print axioms LeanDrop.VerifyNft.nftName_eq
#print axioms LeanDrop.VerifyNft.nftUri_eq
#print axioms LeanDrop.VerifyNft.payAndMint_leaves_the_nft
-- A drop and its collection over a whole life, with Core as modelled at every step
-- (LeanDrop.VerifyLife): what is read from a collection's data, and that it is what the model reads
-- in memory; what an opening leaves, and what a claim and a handing back each do to the two
-- accounts; that every life is a history; that the collection's two counts are the drop's count;
-- that the collection is what the opening made but for its update authority and its counts, its
-- name, its URI and its royalties among it; whose it is, before a handing back and after; the
-- prefixes text and the collection the drop's own, with nothing more assumed of the opening; every
-- NFT, numbered 1, 2, 3, …; and that what each step assumes of the machine can hold at once
#print axioms LeanDrop.VerifyLife.SameBut.lengths
#print axioms LeanDrop.VerifyLife.SameBut.fixedPart
#print axioms LeanDrop.VerifyLife.reads_collectionV1
#print axioms LeanDrop.VerifyLife.reads_in_memory
#print axioms LeanDrop.VerifyLife.hasRoom_iff_collectionFits
#print axioms LeanDrop.VerifyLife.counts_in_memory
#print axioms LeanDrop.VerifyLife.sameOutside_of_frame
#print axioms LeanDrop.VerifyLife.OpenRun.opens
#print axioms LeanDrop.VerifyLife.OpenRun.records_its_own_collection
#print axioms LeanDrop.VerifyLife.OpenRun.collection
#print axioms LeanDrop.VerifyLife.OpenRun.collection_with_royalties
#print axioms LeanDrop.VerifyLife.OpenRun.reads
#print axioms LeanDrop.VerifyLife.OpenRun.plugins
#print axioms LeanDrop.VerifyLife.OpenRun.authority_is_the_drop's
#print axioms LeanDrop.VerifyLife.ClaimRun.mints
#print axioms LeanDrop.VerifyLife.ClaimRun.collection_was_cores
#print axioms LeanDrop.VerifyLife.ClaimRun.collection_in_range
#print axioms LeanDrop.VerifyLife.ClaimRun.step
#print axioms LeanDrop.VerifyLife.ClaimRun.makes
-- (and what `ClaimRun.makes` says of the asset's account, of one claim with nothing assumed of Core)
#print axioms LeanDrop.VerifyLife.claim_leaves_nftOf
#print axioms LeanDrop.VerifyLife.HandBackRun.collection_was_cores
#print axioms LeanDrop.VerifyLife.HandBackRun.step
#print axioms LeanDrop.VerifyLife.HandBackRun.found
#print axioms LeanDrop.VerifyLife.Life.opening
#print axioms LeanDrop.VerifyLife.Life.invariant
#print axioms LeanDrop.VerifyLife.Life.history
#print axioms LeanDrop.VerifyLife.Life.fits
#print axioms LeanDrop.VerifyLife.Life.room
#print axioms LeanDrop.VerifyLife.Life.counts
#print axioms LeanDrop.VerifyLife.Life.counts_within_cap
#print axioms LeanDrop.VerifyLife.Life.collection
#print axioms LeanDrop.VerifyLife.Life.collection_fixed
#print axioms LeanDrop.VerifyLife.Life.is_a_collection
#print axioms LeanDrop.VerifyLife.Life.collection_length
#print axioms LeanDrop.VerifyLife.Life.name
#print axioms LeanDrop.VerifyLife.Life.uri
#print axioms LeanDrop.VerifyLife.Life.plugins
#print axioms LeanDrop.VerifyLife.OpenRun.stays
#print axioms LeanDrop.VerifyLife.Life.authority_before
#print axioms LeanDrop.VerifyLife.Life.authority_after
#print axioms LeanDrop.VerifyLife.Life.authority
-- and, each step's input having no two full entries with one address (`DistinctAccounts`): a life
-- has one handing back at most, and what that one was given as the drop's authority
#print axioms LeanDrop.VerifyLife.Life.hands_back_once
#print axioms LeanDrop.VerifyLife.HandBackRun.first
#print axioms LeanDrop.VerifyLife.Life.text
#print axioms LeanDrop.VerifyLife.Life.nfts_are_text
#print axioms LeanDrop.VerifyLife.Life.names_are_text
#print axioms LeanDrop.VerifyLife.OpenRun.own_collection
#print axioms LeanDrop.VerifyLife.Life.own_collection
#print axioms LeanDrop.VerifyLife.Life.number_made
#print axioms LeanDrop.VerifyLife.ClaimRun.nft
#print axioms LeanDrop.VerifyLife.Life.nfts
#print axioms LeanDrop.VerifyLife.opening_can_hold
#print axioms LeanDrop.VerifyLife.claim_step_can_hold
#print axioms LeanDrop.VerifyLife.handBack_step_can_hold
-- claims of up to five NFTs, every result (LeanDrop.VerifyLife)
#print axioms LeanDrop.VerifyLife.ClaimRun.counts
#print axioms LeanDrop.VerifyLife.ClaimRun.counts_one
#print axioms LeanDrop.VerifyLife.Life.treasuries
#print axioms LeanDrop.VerifyLife.OpenRun.treasuries
#print axioms LeanDrop.VerifyLife.Opening.treasuries
#print axioms LeanDrop.VerifyLife.extras_eq
#print axioms LeanDrop.VerifyLife.nameOf_readBytes
#print axioms LeanDrop.VerifyLife.treasuries_of_history
#print axioms LeanDrop.VerifyLife.treasuries_readBytes
#print axioms LeanDrop.VerifyLife.uriOf_readBytes
-- claims of up to five NFTs (LeanDrop.VerifyLife)
-- That a good claim goes through (LeanDrop.VerifyReady), with the System program as lean-svm models
-- it and Metaplex Core as modelled: the other direction of everything above. A transfer the System
-- program's model lets through; the call to Core that its model accepts, under the world's
-- conditions; the check of the new account, passing on what it is meant to find; minting, and the
-- four payments of the split price, the sweep and the minting together; what `LeanDrop.Ready.claimReady` says, as
-- propositions; a claim of which it is `true` going through, and leaving the NFT; and a state,
-- written out, of which it is `true`, as Lean's kernel computes it: a claim that goes through
#print axioms LeanDrop.VerifyReady.systemTransfer_goes
#print axioms LeanDrop.VerifyReady.coreCreateSigned_at
#print axioms LeanDrop.VerifyReady.createCall_accepts
#print axioms LeanDrop.VerifyReady.memcmpLoop_same
#print axioms LeanDrop.VerifyReady.checkMinted_goes
#print axioms LeanDrop.VerifyReady.mint_goes
#print axioms LeanDrop.VerifyFrame.Layout.order
-- claims of up to five NFTs (LeanDrop.VerifyFrame)
#print axioms LeanDrop.VerifyFrame.AssetsFrom.full
#print axioms LeanDrop.VerifyFrame.AssetsFrom.placed
#print axioms LeanDrop.VerifyFrame.Kept.first
#print axioms LeanDrop.VerifyFrame.Kept.mints
#print axioms LeanDrop.VerifyFrame.Kept.step
#print axioms LeanDrop.VerifyFrame.Layout.asset_fits
#print axioms LeanDrop.VerifyFrame.Layout.of_lens
#print axioms LeanDrop.VerifyFrame.Layout.off_coll
#print axioms LeanDrop.VerifyFrame.Layout.off_drop
#print axioms LeanDrop.VerifyFrame.Layout.off_entry
#print axioms LeanDrop.VerifyFrame.Layout.off_payee
#print axioms LeanDrop.VerifyFrame.Layout.six_only
#print axioms LeanDrop.VerifyFrame.ManySetting.one
#print axioms LeanDrop.VerifyFrame.Sized.mono
#print axioms LeanDrop.VerifyFrame.Skips.near
#print axioms LeanDrop.VerifyFrame.Skips.past
#print axioms LeanDrop.VerifyFrame.assetsFrom_of_frame
#print axioms LeanDrop.VerifyFrame.claim_adds_k_to_the_receipt
#print axioms LeanDrop.VerifyFrame.claim_is_k_steps
#print axioms LeanDrop.VerifyFrame.claim_one
#print axioms LeanDrop.VerifyFrame.claim_parts
#print axioms LeanDrop.VerifyFrame.claim_steps
#print axioms LeanDrop.VerifyFrame.clear_of
#print axioms LeanDrop.VerifyFrame.collectionFits_of_eq
#print axioms LeanDrop.VerifyFrame.endOf_full
#print axioms LeanDrop.VerifyFrame.endOf_le
#print axioms LeanDrop.VerifyFrame.extras_placed
#print axioms LeanDrop.VerifyFrame.fixedOf_small
#print axioms LeanDrop.VerifyFrame.follows_near
#print axioms LeanDrop.VerifyFrame.isCore_of_frame
#print axioms LeanDrop.VerifyFrame.layout_extra
#print axioms LeanDrop.VerifyFrame.layout_first
#print axioms LeanDrop.VerifyFrame.le_endOf
#print axioms LeanDrop.VerifyFrame.near_bound
#print axioms LeanDrop.VerifyFrame.near_bound2
#print axioms LeanDrop.VerifyFrame.others_length
#print axioms LeanDrop.VerifyFrame.others_mem
#print axioms LeanDrop.VerifyFrame.payAndMint_call_of_layout
#print axioms LeanDrop.VerifyFrame.payAndMint_keeps_lengths
#print axioms LeanDrop.VerifyFrame.payAndMint_keeps_of_layout
#print axioms LeanDrop.VerifyFrame.payAndMint_took_of_layout
#print axioms LeanDrop.VerifyFrame.sameKey_of_frame
#print axioms LeanDrop.VerifyFrame.sized_of_walk
#print axioms LeanDrop.VerifyFrame.skips_of_frame
#print axioms LeanDrop.VerifyFrame.walk_before
#print axioms LeanDrop.VerifyReady.payStep_goes
#print axioms LeanDrop.VerifyReady.pays_go
#print axioms LeanDrop.VerifyReady.payAndMint_goes
#print axioms LeanDrop.VerifyReady.ready_apart
#print axioms LeanDrop.VerifyReady.ready_setting
#print axioms LeanDrop.VerifyReady.ready_distinct
#print axioms LeanDrop.VerifyReady.layout_eight
#print axioms LeanDrop.VerifyReady.walk_of_frame
#print axioms LeanDrop.VerifyReady.splitFrom_of_frame
-- (every claim that goes through has the other treasuries its checks describe, so the theorems above
-- that hold of each `sp` with `SplitChecked` are about every such claim)
#print axioms LeanDrop.VerifyReady.claim_finds_its_split
#print axioms LeanDrop.VerifyReady.ready_parts
#print axioms LeanDrop.VerifyReady.claim_goes_through
#print axioms LeanDrop.VerifyReady.ready_assumptions
#print axioms LeanDrop.VerifyReady.walk_entries
#print axioms LeanDrop.VerifyReady.ready_distinct_all
#print axioms LeanDrop.VerifyReady.ready_distinct_n
#print axioms LeanDrop.VerifyReady.good_claim_mints
#print axioms LeanDrop.VerifyReady.the_good_claim_is_ready
#print axioms LeanDrop.VerifyReady.claim_ready_can_hold
#print axioms LeanDrop.VerifyReady.the_good_claim_pays_and_sweeps
#print axioms LeanDrop.VerifyReady.the_good_claim_goes_through
#print axioms LeanDrop.VerifyReady.a_claim_goes_through
#print axioms LeanDrop.VerifyReady.a_claim_mints
-- and a claim on a drop that splits its price between two treasuries, the second its own entry after
-- Core's: `claimReady` is `true` of it, it pays both, and it goes through
#print axioms LeanDrop.VerifyReady.the_split_claim_is_ready
#print axioms LeanDrop.VerifyReady.the_split_claim_pays_both
#print axioms LeanDrop.VerifyReady.the_split_claim_goes_through
-- claims of up to five NFTs (LeanDrop.VerifyReady)
#print axioms LeanDrop.VerifyReady.Geo.off
#print axioms LeanDrop.VerifyReady.Geo.rd
#print axioms LeanDrop.VerifyReady.Geo.rd_clear
#print axioms LeanDrop.VerifyReady.Geo.watched
#print axioms LeanDrop.VerifyReady.Watched.tail
#print axioms LeanDrop.VerifyReady.along_after
#print axioms LeanDrop.VerifyReady.along_good
#print axioms LeanDrop.VerifyReady.callsKeepLengths_of_model
#print axioms LeanDrop.VerifyReady.claimStep_any
#print axioms LeanDrop.VerifyReady.claimTail_of_mints
#print axioms LeanDrop.VerifyReady.cost_eq
#print axioms LeanDrop.VerifyReady.good_claim_counts
#print axioms LeanDrop.VerifyReady.good_claim_leaves_the_nfts
#print axioms LeanDrop.VerifyReady.inOrder_of_assets
#print axioms LeanDrop.VerifyReady.inOrder_skips_assets
#print axioms LeanDrop.VerifyReady.lastFixed_unique
#print axioms LeanDrop.VerifyReady.len_eq
#print axioms LeanDrop.VerifyReady.mintCost_eq
#print axioms LeanDrop.VerifyReady.mintOneMore_goes
#print axioms LeanDrop.VerifyReady.mints_go
#print axioms LeanDrop.VerifyReady.nextAsset_of
#print axioms LeanDrop.VerifyReady.off6_eq
#print axioms LeanDrop.VerifyReady.payAndMint_made
#print axioms LeanDrop.VerifyReady.ready_apart_extras
#print axioms LeanDrop.VerifyReady.ready_distinct_every
#print axioms LeanDrop.VerifyReady.receiptStep_goes
#print axioms LeanDrop.VerifyReady.signedSized_spec
#print axioms LeanDrop.VerifyReady.skipEntries_of_skips
#print axioms LeanDrop.VerifyReady.the_triple_claim_goes_through
#print axioms LeanDrop.VerifyReady.the_triple_claim_is_of_three
#print axioms LeanDrop.VerifyReady.the_triple_claim_is_ready
#print axioms LeanDrop.VerifyReady.the_triple_claim_mints_three
-- claims of up to five NFTs, every result (LeanDrop.VerifyReady)
#print axioms LeanDrop.VerifyReady.payAndMint_made_of

-- claims of up to five NFTs, every result (LeanDrop.VerifyMany)
#print axioms LeanDrop.VerifyMany.Kept.made
#print axioms LeanDrop.VerifyMany.assetsFrom_unique
#print axioms LeanDrop.VerifyMany.manySetting_of_model
#print axioms LeanDrop.VerifyMany.nftCost_eq
#print axioms LeanDrop.VerifyMany.skips_unique

-- drops that sell in phases, every result
#print axioms LeanDrop.Math.claimAt_eq
#print axioms LeanDrop.Math.claimsAt_append
#print axioms LeanDrop.Math.claimsAt_single
#print axioms LeanDrop.Math.claimsAt_sound
#print axioms LeanDrop.Math.collected_fits_phases
#print axioms LeanDrop.Math.collected_is_sum_of_prices
#print axioms LeanDrop.Math.collected_le_max
#print axioms LeanDrop.Math.collected_one_phase
#print axioms LeanDrop.Math.exists_bound
#print axioms LeanDrop.Math.le_maxPrice
#print axioms LeanDrop.Math.phaseOf_spec
#print axioms LeanDrop.Math.phasePrices_fit
#print axioms LeanDrop.Math.priceAt_mem
#print axioms LeanDrop.Math.priceAt_one
#print axioms LeanDrop.Math.sum_replicate
#print axioms LeanDrop.Verify.phaseAt_eq
#print axioms LeanDrop.Verify.phaseStep_ok
#print axioms LeanDrop.VerifyChecks.checkPhases_ok
#print axioms LeanDrop.VerifyHistory.History.collected_is_sum_of_prices
#print axioms LeanDrop.VerifyHistory.History.collected_le_max
#print axioms LeanDrop.VerifyHistory.History.collected_one_phase
#print axioms LeanDrop.VerifyHistory.History.is_the_model's_one_phase
#print axioms LeanDrop.VerifyHistory.History.never_overflows
#print axioms LeanDrop.VerifyHistory.History.same_prices
#print axioms LeanDrop.VerifyHistory.phasesValid_of_terms
#print axioms LeanDrop.VerifyHistory.phases_readBytes
#print axioms LeanDrop.VerifyHistory.prices_of_terms
#print axioms LeanDrop.VerifyHistory.prices_readBytes
#print axioms LeanDrop.VerifyLife.Life.phases_valid
#print axioms LeanDrop.VerifyLife.Life.sum_collected
#print axioms LeanDrop.VerifyLife.OpenRun.phases
#print axioms LeanDrop.VerifyLife.Opening.phases
#print axioms LeanDrop.VerifyReady.checks_front
#print axioms LeanDrop.VerifyReady.price_eq
#print axioms LeanDrop.VerifyReady.the_phase_claim_collects_the_second_price
#print axioms LeanDrop.VerifyReady.the_phase_claim_is_ready
#print axioms LeanDrop.VerifyReady.the_phase_claim_pays_the_second_price
#print axioms LeanDrop.VerifyText.openDrop_records_valid_phases
#print axioms LeanDrop.VerifyWindow.phaseNow_eq
#print axioms LeanDrop.VerifyWindow.phaseRule_err
#print axioms LeanDrop.VerifyWindow.phaseRule_not_started
#print axioms LeanDrop.VerifyWindow.phaseRule_run
#print axioms LeanDrop.VerifyWindow.phaseRule_stopped
#print axioms LeanDrop.VerifyWindow.priceNow_eq
#print axioms LeanDrop.VerifyWindow.priceNow_mem
#print axioms LeanDrop.VerifyWindow.priceNow_one
#print axioms LeanDrop.VerifyWindow.priceRule_not_started
#print axioms LeanDrop.VerifyWindow.priceRule_stopped
#print axioms LeanDrop.VerifyWindow.priceRule_timeRule_ok
#print axioms LeanDrop.VerifyWindow.rootNow_eq
#print axioms LeanDrop.VerifyWindow.rootNow_le
#print axioms LeanDrop.VerifyWindow.toNat_ne_of_ne
#print axioms LeanDrop.VerifyWrites.claimStep_at
#print axioms LeanDrop.VerifyWrites.claim_front
#print axioms LeanDrop.VerifyWrites.claim_of_parts
#print axioms LeanDrop.VerifyWrites.openDrop_records_phases
#print axioms LeanDrop.VerifyWrites.whenP_ok
-- Drops of pictures: the checks, the draw, adding pictures, and a claim on such a drop
#print axioms LeanDrop.VerifyAddPictures.addLoop_ok
#print axioms LeanDrop.VerifyAddPictures.addLoop_step
#print axioms LeanDrop.VerifyAddPictures.addLoop_zero
#print axioms LeanDrop.VerifyAddPictures.addPictures_after_all
#print axioms LeanDrop.VerifyAddPictures.addPictures_keeps_the_drop
#print axioms LeanDrop.VerifyAddPictures.addPictures_keeps_the_sum
#print axioms LeanDrop.VerifyAddPictures.addPictures_ok
#print axioms LeanDrop.VerifyAddPictures.added_congr
#print axioms LeanDrop.VerifyAddPictures.memcpyLoop_handler'
#print axioms LeanDrop.VerifyAddPictures.memcpy_handler'
#print axioms LeanDrop.VerifyAddPictures.sameKey_congr'
#print axioms LeanDrop.VerifyAddPictures.supplySum_append
#print axioms LeanDrop.VerifyAddPictures.supplySum_congr
#print axioms LeanDrop.VerifyAllowlist.Took.mono
#print axioms LeanDrop.VerifyChecks.Follows.eq_nextOf
#print axioms LeanDrop.VerifyChecks.follows_nextOf
#print axioms LeanDrop.VerifyChecks.openChecked_unique
#print axioms LeanDrop.VerifyChecks.openPictures_checks
#print axioms LeanDrop.VerifyCore.OpenCallSetting.pics_after
#print axioms LeanDrop.VerifyDraw.drawPicture_ok
#print axioms LeanDrop.VerifyDraw.drawPicture_one_fewer
#print axioms LeanDrop.VerifyDraw.entry_succ
#print axioms LeanDrop.VerifyDraw.entry_toNat
#print axioms LeanDrop.VerifyDraw.entry_zero
#print axioms LeanDrop.VerifyDraw.leftSum_congr
#print axioms LeanDrop.VerifyDraw.leftSum_one_fewer
#print axioms LeanDrop.VerifyDraw.left_toNat
#print axioms LeanDrop.VerifyDraw.pickLoop_ok
#print axioms LeanDrop.VerifyDraw.pickLoop_step
#print axioms LeanDrop.VerifyDraw.pickLoop_zero
#print axioms LeanDrop.VerifyFrame.fixedEntry_bounds
#print axioms LeanDrop.VerifyPictures.TookC.mono
#print axioms LeanDrop.VerifyPictures.TookC.refl
#print axioms LeanDrop.VerifyPictures.TookC.trans
#print axioms LeanDrop.VerifyPictures.aloneLoop_ok
#print axioms LeanDrop.VerifyPictures.aloneLoop_step
#print axioms LeanDrop.VerifyPictures.aloneRule_ok
#print axioms LeanDrop.VerifyPictures.isPicturesKey_frame
#print axioms LeanDrop.VerifyPictures.isSystemKey_ok
#print axioms LeanDrop.VerifyPictures.isSystemKey_true
#print axioms LeanDrop.VerifyPictures.keyIs_ok
#print axioms LeanDrop.VerifyPictures.keyIs_true
#print axioms LeanDrop.VerifyPictures.openChecks_took
#print axioms LeanDrop.VerifyPictures.openPictures_ok
#print axioms LeanDrop.VerifyPictures.pictureRule_frame
#print axioms LeanDrop.VerifyPictures.pictureRule_run
#print axioms LeanDrop.VerifyPictures.priceNow_of_took
#print axioms LeanDrop.VerifyPictures.sha256_clock
#print axioms LeanDrop.VerifyPictures.storeU32_clock
#print axioms LeanDrop.VerifyPictures.storeU64_clock
#print axioms LeanDrop.VerifyPictures.storeU8_clock
#print axioms LeanDrop.VerifyPictures.writeBytes_clock
#print axioms LeanDrop.VerifyPictures.writeU32_clock
#print axioms LeanDrop.VerifyPictures.writeU64_clock
#print axioms LeanDrop.VerifyPictures.writeU8_clock
#print axioms LeanDrop.VerifyRandom.claim_checks_its_pictures
#print axioms LeanDrop.VerifyRandom.claim_waits_for_every_picture
#print axioms LeanDrop.VerifyReady.draws_noPics
#print axioms LeanDrop.VerifyReady.noPics_of_drop
#print axioms LeanDrop.VerifyText.openEnd_apart
#print axioms LeanDrop.VerifyText.openEnd_apart_ix
#print axioms LeanDrop.VerifyText.openEnd_facts
#print axioms LeanDrop.VerifyWrites.openDrop_records_pictures
#print axioms LeanDrop.VerifyWrites.picsHeader_touch
#print axioms LeanDrop.VerifyWrites.pictureRule_prev
#print axioms LeanDrop.VerifyWrites.pictureRule_reads
#print axioms LeanDrop.VerifyWrites.when5_ok
#print axioms LeanDrop.VerifyAddPictures.leftSum_of_added
#print axioms LeanDrop.VerifyAddPictures.addPictures_sets_what_is_left
-- A claim on a drop of pictures: its NFT's data, its draw, and the count of its picture
#print axioms LeanDrop.VerifyFrame.PicturesFound.none
#print axioms LeanDrop.VerifyPictureMint.claim_counts_its_picture
#print axioms LeanDrop.VerifyPictureMint.claim_keeps_what_is_left
#print axioms LeanDrop.VerifyPictureMint.claim_names_its_picture
#print axioms LeanDrop.VerifyPictureMint.mint_keeps_pics
#print axioms LeanDrop.VerifyPictureMint.mint_run_pics
#print axioms LeanDrop.VerifyPictureMint.payAndMint_call_pics
#print axioms LeanDrop.VerifyNames.packData_run
#print axioms LeanDrop.VerifyNames.packData_ok
#print axioms LeanDrop.VerifyPictures.packRule_run
#print axioms LeanDrop.VerifyPictures.packRule_frame
#print axioms LeanDrop.VerifyPictures.claimPictures_run
#print axioms LeanDrop.VerifyPictures.claimPictures_frame
#print axioms LeanDrop.VerifyPictures.claimPictures_none
#print axioms LeanDrop.VerifyPictures.claimPictures_count
#print axioms LeanDrop.VerifyWrites.openDrop_records_cards
#print axioms LeanDrop.VerifyWrites.cardsStore_frame
#print axioms LeanDrop.VerifyFrame.mintData_run
#print axioms LeanDrop.VerifyFrame.mintUri_congr
#print axioms LeanDrop.VerifyFrame.PicturesFound.cards
#print axioms LeanDrop.VerifyNft.mintUri_of_number
#print axioms LeanDrop.VerifyText.text_packJson
#print axioms LeanDrop.VerifyReady.ready_cards
#print axioms LeanDrop.VerifyReady.mintUri_length
#print axioms LeanDrop.VerifyLife.cards_readBytes
#print axioms LeanDrop.VerifyPacks.drawCard_ok
#print axioms LeanDrop.VerifyPacks.drawCard_one_fewer
#print axioms LeanDrop.VerifyPacks.drawCard_lt
#print axioms LeanDrop.VerifyPacks.findCards_ok
#print axioms LeanDrop.VerifyPacks.packAccounts_ok
#print axioms LeanDrop.VerifyPacks.checkPack_ok
#print axioms LeanDrop.VerifyPacks.openPack_run
#print axioms LeanDrop.VerifyPacks.openPack_checks_keep
#print axioms LeanDrop.VerifyPacks.openPack_counts_one_more
#print axioms LeanDrop.VerifyPacks.openPack_was_given
#print axioms LeanDrop.VerifyPacks.openCard_draws
#print axioms LeanDrop.VerifyPacks.cardLoop_cards
#print axioms LeanDrop.VerifyPacks.openDrop_records_a_pack
#print axioms LeanDrop.VerifyPacks.handBack_needs_the_creator
