import LeanDrop.Program
import LeanDrop.CoreModel

/-!
# What a claim needs to go through, as something that can be computed

The theorems about an instruction in `LeanDrop.Verify*` begin "if the instruction went through". This
file states the other side, for a claim: a function to `Bool`, `claimReady`, which says of a state of
the machine and a claim's arguments that the claim is good. `LeanDrop.VerifyReady.claim_goes_through`
proves that a claim of which it is `true` goes through, on a machine whose other programs are the
System program as lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it.

It is ordinary Lean, not the on-chain program: it can be run on a real input (`Model.lean` can import
this file, which imports nothing of the proofs), and Lean's kernel can compute it on a state that is
written out (`LeanDrop.VerifyReady.claim_ready_can_hold`).

A claim mints one to five NFTs (`maxPerClaim`): one at its sixth account, and one at each of the new
assets it names after all its other accounts (`extraAssets`). `claimReady` is about all of them: `k`
below is how many, `nfts`.

`claimReady` is two things, and the file is the list of them.

## (a) The claim's own rules

What a claim is *meant* to be refused for: the wrong accounts, a drop that is sold out, a claim
outside the drop's window, a buyer who is not on its allowlist or has had as many as one wallet may,
a new asset past the first that did not sign or is not an account of its own.
On a drop of pictures also: its pictures account not the drop's, or not every picture added, a
sysvar not at its address, and another program in the transaction or calling the claim.
These are not written out again here. `claimChecks` is the program's own checks, the very functions
`LeanDrop.claim` runs before it pays and mints (`claimAccounts`, `pictureRule`, `claimStep` on the
drop's four numbers, `windowRule`, `allowRule`, `walletRule`, `splitAccounts`, `skipEntries`,
`extraAssets`), in
the order it runs them and each from the state the one before left, and (a) is that they all end in
`.ok` (`rulesPass`).

## (b) The world's conditions

Everything else a claim needs, of the accounts `c`, the drop's other treasuries `sp` and the new
assets past the first `xs` that (a) found, each as a test on the state the claim begins in, each with
a name and a line saying what it is. They are of four kinds.

* **The machine's**: where the input and the stack are, and how long an account can be
  (`sizesAreSolanas`, `extrasAreSolanas`, `inputIsLow`, `stackHasRoom`, `stackIsBelowInput`, which
  together are `LeanDrop.VerifyFrame.Setting`). They are so of every input a validator hands a
  program.
* **The drop's pictures**, on a drop of them: the program's own draw finds a picture for each NFT
  (`picturesDraw`, run on the state, so that each NFT's name and URI, and so its rent, are known), and
  each picture drawn has a name no longer than 32 bytes (`drawnNamesFit`). Both hold of every drop of
  pictures this program opened and loaded, whose pictures have left between them what it has left.
* **The drop's**: `prefixesFit`, which every drop this program opened has
  (`LeanDrop.VerifyWrites.openDrop_lengths`, `LeanDrop.VerifyFrame.claim_keeps_lengths`); and for a
  claim of more than one NFT `treasuriesAreADrops`, which every drop this program opened has too
  (`LeanDrop.VerifyText.openDrop_records_a_split`).
* **The claim's world**: the drop's having `k` left (`dropHasRoom`) and the wallet's limit allowing
  `k` (`walletHasRoom`); the buyer's lamports (`buyerHasThePrice`, `buyerHasTheRent`,
  `nothingOverflows`, the price being split among the drop's treasuries as `payees` says, for each
  NFT); the new NFTs' accounts (`assetIsNew`, `extrasAreNew`); the collection's account
  (`collectionIsCores`, `collectionIsACollection`, `collectionAuthority`, `collectionFits`,
  `countsNotFull`); how the transaction marked its accounts (`buyerIsWritable`,
  `treasuriesAreWritable`, `assetIsWritable`, `extrasAreWritable`, `collectionIsWritable`); and that
  its accounts are different accounts (`distinctAddresses`).
* **The real chain's, which neither model asks for**: `assetSigned`, `buyerIsAWallet`,
  `buyerStaysRentExempt`, `treasuriesStayRentExempt`. The theorem does not use them. They are here so
  that `claimReady` can be compared, by test, with the real program beside the real Metaplex Core:
  Solana refuses a transaction for each of them, and the models do not. (That the new assets past the
  first signed is one of the claim's own checks, `nextAsset`, in (a).)

For a claim of one NFT (`k = 1`) each of these says what it said before claims of more were possible.

The numbers are compared as natural numbers, with no wrapping: `buyerHasTheRent` asks that the buyer
hold the rent and the fee as numbers, which is more than the model's own 64-bit comparison asks when
the rent would not fit in 64 bits.
-/

open LeanSVM LeanSVM.CPI

namespace LeanDrop.Ready

/-! ## (a) The claim's own rules -/

/-- The new assets past the first that a claim's checks found (`extraAssets`), when it has `more` of
them: the first `more` of the four, in order. (It is `LeanDrop.VerifyWrites.extraList`.) -/
def extrasOf (ex : Extras) (more : UInt64) : List AccountView :=
  if more ≥ 4 then [ex.a2, ex.a3, ex.a4, ex.a5]
  else if more ≥ 3 then [ex.a2, ex.a3, ex.a4]
  else if more ≥ 2 then [ex.a2, ex.a3]
  else if more ≥ 1 then [ex.a2]
  else []

/-- **A claim's own checks**, as `LeanDrop.claim` runs them before it pays and mints: the accounts
(`claimAccounts`); the drop's four numbers and whether it is sold out (`claimStep`); the time
(`windowRule`); the allowlist (`allowRule`); and the limit per wallet (`walletRule`), whose limit is
read where the program reads it, after the two rules before it; the drop's other treasuries
(`splitAccounts`), which follow Core's entry or the buyer's receipt; and the new assets past the first,
after the last of those (`skipEntries`, then `extraAssets`, which finds each a full entry that signed).
They only read, but for the stack the time, the allowlist and the receipt take. It returns the accounts
the first of them found, the other treasuries, the entry those follow (Core's, or the buyer's receipt
on a drop with a limit per wallet), and the new assets past the first. -/
def claimChecks (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM (ClaimAccounts × Splits × AccountView × List AccountView × Pictures) := do
  let c ← claimAccounts a0 progId
  let d := AccountView.dataPtr c.drop
  let cards := (← loadU8 d offCards).toUInt64
  let pp ← claimPictures c n cards progId
  let prev := if cards != 0 then pp.pics else if pp.count == 0 then c.coreProg else pp.ixs
  let extra : UInt64 := if cards != 0 then 1 else if pp.count == 0 then 0 else 3
  let minted ← loadU64 d offMinted
  let cap ← loadU64 d offCap
  let collected ← loadU64 d offCollected
  let phases := (← loadU8 d offPhases).toUInt64
  let (price, rootOff) ← if phases <= 1 then pure (← loadU64 d offPrice, offRoot) else phaseRule d phases
  let _ ← claimStep minted cap price collected
  if phases <= 1 then
    windowRule d
  allowRule d (AccountView.keyPtr c.buyer) ixPtr ixLen rootOff
  let limit := (← loadU32 d offLimit).toUInt64
  let treasuries := (← loadU8 d offTreasuries).toUInt64
  let (_, _, last) ← walletRule c prev n progId limit (extra + (treasuries - 1))
  let sp ← splitAccounts c last treasuries
  let fixed := (if limit == 0 then 8 else 9) + extra + (treasuries - 1)
  let more := n - fixed
  let lastTreasury ← skipEntries last (treasuries - 1)
  let ex ← extraAssets c lastTreasury more
  return (c, sp, last, extrasOf ex more, pp)

/-- The accounts, the other treasuries, the entry those follow, the new assets past the first and the
accounts for the pictures, that a claim's checks find in the state `s`, if every one of the checks
passes. -/
def checked? (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    Option (ClaimAccounts × Splits × AccountView × List AccountView × Pictures) :=
  match claimChecks a0 n progId ixPtr ixLen s with
  | .ok r _ => some r
  | .err _ _ => none

/-- **(a)**: every one of the claim's own checks passes. -/
def rulesPass (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    Bool :=
  (checked? s a0 n progId ixPtr ixLen).isSome

/-! ## What the conditions are about -/

/-- The lamports of the account whose entry is at `A`, as a number. -/
def lamports (s : SvmState) (A : AccountView) : Nat :=
  (s.readU64 (A + ABI.accLamportsOffset)).toNat

/-- The length of its data, as its entry has it. -/
def dataLen (s : SvmState) (A : AccountView) : Nat :=
  (s.readU64 (A + ABI.accDataLenOffset)).toNat

/-- Did the transaction mark it as writable? -/
def writable (s : SvmState) (A : AccountView) : Bool :=
  s.readU8 (A + ABI.accIsWritableOffset) != 0

/-- Did it sign the transaction? -/
def signed (s : SvmState) (A : AccountView) : Bool :=
  s.readU8 (A + ABI.accIsSignerOffset) != 0

/-- How many NFTs a claim with the new assets `xs` past its first mints: one at its sixth account and
one at each of those. -/
def nfts (xs : List AccountView) : Nat :=
  xs.length + 1

/-- The phase a claim at the time of `s` is in: 1 on a drop of one phase; on a drop of more, the last
phase that has started by then (`phaseAt`), as `phaseRule` finds it. -/
def phase (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  if (s.readU8 (AccountView.dataPtr c.drop + offPhases)).toUInt64 ≤ 1 then 1
  else phaseAt (s.readU8 (AccountView.dataPtr c.drop + offPhases)).toUInt64
    (s.readU64 (AccountView.dataPtr c.drop + offStart))
    (s.readU64 (AccountView.dataPtr c.drop + offPhase2))
    (s.readU64 (AccountView.dataPtr c.drop + offPhase3)) s.unixTimestamp

/-- The price of each NFT, in lamports, for a claim at the time of `s`: its phase's. On a drop of one
phase, the drop's price. -/
def price (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  if phase s c = 3 then s.readU64 (AccountView.dataPtr c.drop + (offPhase3 + 8))
  else if phase s c = 2 then s.readU64 (AccountView.dataPtr c.drop + (offPhase2 + 8))
  else s.readU64 (AccountView.dataPtr c.drop + offPrice)

/-- The share of the price, in whole percent, the drop records for its treasury `k`, counting from 0:
the second, the third and the fourth are 1, 2 and 3. -/
def share (s : SvmState) (c : ClaimAccounts) (k : UInt64) : UInt64 :=
  (s.readU8 (AccountView.dataPtr c.drop + (offShares + k))).toUInt64

/-- What a claim pays the drop's treasury `k` (1, 2 or 3) for each NFT, as `LeanDrop.payAndMint`
works it out: its share of the price, rounded down (`shareOf`). -/
def cut (s : SvmState) (c : ClaimAccounts) (k : UInt64) : UInt64 :=
  shareOf (price s c) (share s c k)

/-- And what it pays the first: what the other three's leave of the price. -/
def rest (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  price s c - cut s c 1 - cut s c 2 - cut s c 3

/-- The drop's four treasuries as the claim was given them, the first and the other three (`sp`),
each with the amount the claim pays it for each NFT. A treasury the drop does not have is the buyer,
and is paid nothing. -/
def payees (s : SvmState) (c : ClaimAccounts) (sp : Splits) : List (AccountView × UInt64) :=
  [(c.treasury, rest s c), (sp.t2, cut s c 1), (sp.t3, cut s c 2), (sp.t4, cut s c 3)]

/-- Does this claim move the amount to the treasury? Not when it is 0, and not when the treasury is
the buyer, who would be paying themselves (`LeanDrop.payAndMint`). -/
def isPaid (c : ClaimAccounts) (p : AccountView × UInt64) : Bool :=
  p.2 != 0 && p.1 != c.buyer

/-- The lamports the buyer pays the treasury `A` of an amount `a`: `a`, or nothing when `A` is the
buyer. -/
def paidTo (c : ClaimAccounts) (A : AccountView) (a : UInt64) : Nat :=
  if A = c.buyer then 0 else a.toNat

/-- The lamports the buyer pays the drop's treasuries between them for each NFT: the price, less what
it would pay itself. -/
def paid (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Nat :=
  paidTo c c.treasury (rest s c) + paidTo c sp.t2 (cut s c 1) + paidTo c sp.t3 (cut s c 2) +
    paidTo c sp.t4 (cut s c 3)

/-- The lamports at the new NFT's address when the claim begins, which the claim sends to the buyer
before Metaplex Core is called. -/
def stray (s : SvmState) (c : ClaimAccounts) : Nat :=
  lamports s c.asset

/-- How many cards a pack of the claim's drop has: 0 on a drop claimed directly. -/
def cardsOf (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64

/-- The number of the claim's NFT `j`, counting from 0: one more than the drop has minted, and `j`
more. As a number: nothing wraps. -/
def numberOf (s : SvmState) (c : ClaimAccounts) (j : Nat) : Nat :=
  (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + j

/-- Where picture `i` of a drop of pictures is, in its pictures account's data. -/
def pictureAt (c : ClaimAccounts) (pp : Pictures) (i : UInt64) : Ptr :=
  AccountView.dataPtr pp.pics + picHeader + picEntry * i

/-- The pictures of `k` NFTs of a drop of pictures, the first of them after `minted`: the program's own
draw (`drawPicture`), each run on the state the one before it left, which has that picture counted.
Shorter than `k` if a draw is refused. -/
def drawsFrom (c : ClaimAccounts) (pp : Pictures) : Nat → UInt64 → SvmState → List UInt64
  | 0, _, _ => []
  | k + 1, minted, s =>
    match drawPicture (AccountView.dataPtr pp.pics) (AccountView.dataPtr c.drop) (AccountView.keyPtr c.drop)
        (AccountView.dataPtr pp.slotHashes + 16) minted s with
    | .ok i s' => i :: drawsFrom c pp k (minted + 1) s'
    | .err _ _ => []

/-- The pictures the claim's NFTs will be, on a drop of pictures (none on a drop with none). The draws
read only the drop's address, cap and count of pictures, the slot hash and the pictures account, none
of which a claim's payments and Core's calls before them change. -/
def draws (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (xs : List AccountView) : List UInt64 :=
  if pp.count == 0 then []
  else drawsFrom c pp (nfts xs) (s.readU64 (AccountView.dataPtr c.drop + offMinted)) s

/-- How many decimal digits `n` has, for `n` of no more than `fuel + 1` digits. -/
def digitsUpTo : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else 1 + digitsUpTo fuel (n / 10)

/-- How many decimal digits a 64-bit number has: 20 at most. -/
def digits (n : UInt64) : Nat :=
  digitsUpTo 19 n.toNat

/-- The length of the account data of the claim's NFT `j`: Core's 75 bytes around a name and a URI,
the name being the drop's name prefix and the NFT's number, and the URI its URI prefix, the number and
`.json` (`LeanDrop.VerifyCore.assetV1`). Each NFT's number, and so its length, is its own. -/
def assetSize (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (ds : List UInt64) (j : Nat) : Nat :=
  if pp.count == 0 then
    if cardsOf s c == 0 then
      75 + ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat + digitsUpTo 19 (numberOf s c j))
        + ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat + digitsUpTo 19 (numberOf s c j) + 5)
    else
      -- on a drop of packs: the name prefix and the number; the URI prefix and "pack.json"
      75 + ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat + digitsUpTo 19 (numberOf s c j))
        + ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat + 9)
  else
    -- on a drop of pictures: the picture drawn's name, " #" and the number; the URI prefix, the
    -- picture's number and ".json"
    75 + ((s.readU8 (pictureAt c pp (ds.getD j 0) + entNameLen)).toNat + 2 + digitsUpTo 19 (numberOf s c j))
      + ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat + digitsUpTo 19 (ds.getD j 0).toNat + 5)

/-- What Metaplex Core takes from the buyer for the claim's NFT `j`: the rent of its account at `r`
lamports a byte, which is `CoreModel.rent r` of its length, and Core's fee, `CoreModel.assetFee`. As
a number: nothing wraps. -/
def mintCost (r : UInt64) (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (ds : List UInt64)
    (j : Nat) : Nat :=
  (128 + assetSize s c pp ds j) * r.toNat + CoreModel.assetFee.toNat

/-- Of each of the claim's NFTs from number `j` on, made at the new assets `as`: the lamports at its
address when the claim begins, which the claim sends the buyer, and what Core takes for it. -/
def costsFrom (r : UInt64) (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (ds : List UInt64) :
    Nat → List AccountView → List (Nat × Nat)
  | _, [] => []
  | j, a :: as => (lamports s a, mintCost r s c pp ds j) :: costsFrom r s c pp ds (j + 1) as

/-- Those of all the claim's NFTs, at its sixth account and at the new assets past it, `xs`, on a
drop of pictures each of the picture `ds` says. -/
def costs (r : UInt64) (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (ds : List UInt64)
    (xs : List AccountView) : List (Nat × Nat) :=
  costsFrom r s c pp ds 0 (c.asset :: xs)

/-- Before each NFT, from a buyer holding `b`, which pays `p` for each NFT: the buyer holds `p`. After
each, the buyer holds what it held, with what was at the NFT's address, less `p` and the NFT's cost. -/
def eachHasThePrice (p : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | b, (st, co) :: more => decide (p ≤ b) && eachHasThePrice p (b + st - p - co) more

/-- For each NFT, the buyer holds, with what was at its address, `p` and the NFT's cost. -/
def eachHasTheRent (p : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | b, (st, co) :: more => decide (p + co ≤ b + st) && eachHasTheRent p (b + st - p - co) more

/-- For each NFT, the buyer's lamports with what was at its address, less `p`, fit in 64 bits. -/
def eachFits (p : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | b, (st, co) :: more => decide (b + st - p < 2 ^ 64) && eachFits p (b + st - p - co) more

/-- What the buyer is left with after all the NFTs. -/
def leftAfter (p : Nat) : Nat → List (Nat × Nat) → Nat
  | b, [] => b
  | b, (st, co) :: more => leftAfter p (b + st - p - co) more

/-- Where the collection's data is. -/
def collData (c : ClaimAccounts) : Ptr :=
  AccountView.dataPtr c.collection

/-- Where the collection keeps its two counts, of the NFTs ever minted into it and of those it holds:
after its name and its URI, each a 32-bit length and its bytes
(`LeanDrop.VerifyCore.collCounts`). -/
def collCounts (s : SvmState) (c : ClaimAccounts) : Ptr :=
  collData c + 41 + (s.readU32 (collData c + 33)).toUInt64
    + (s.readU32 (collData c + 37 + (s.readU32 (collData c + 33)).toUInt64)).toUInt64

/-- The drop's limit per wallet, 0 for none. -/
def limit (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64

/-- How many treasuries the drop records. -/
def treasuries (s : SvmState) (c : ClaimAccounts) : Nat :=
  (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat

/-- Is `p` true of every two of `l`, the earlier first? -/
def allPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (p a) && allPairs p l

/-- The claim's accounts that have an entry of their own in its input: the eight, but the treasury
when it is the buyer, which Solana then writes once; on a drop of pictures, its pictures account and
the two sysvars; the buyer's receipt, when there is one (the entry `last` the other treasuries
follow, when it is not Core's or the Instructions sysvar's); those of the drop's other treasuries
that are not the buyer; and the new assets past the first, `xs`. -/
def entries (c : ClaimAccounts) (sp : Splits) (last : AccountView) (xs : List AccountView)
    (pp : Pictures) : List AccountView :=
  -- on a drop of packs the claim's `Pictures` is its pictures account three times, and counts 0
  let packs := pp.count == 0 && pp.pics != c.coreProg
  [c.buyer, c.drop, c.auth] ++ (if c.treasury == c.buyer then [] else [c.treasury])
    ++ [c.collection, c.asset, c.sysProg, c.coreProg]
    ++ (if packs then [pp.pics] else if pp.count == 0 then [] else [pp.pics, pp.slotHashes, pp.ixs])
    ++ (if last == (if packs then pp.pics else if pp.count == 0 then c.coreProg else pp.ixs) then []
        else [last])
    ++ [sp.t2, sp.t3, sp.t4].filter (· != c.buyer)
    ++ xs

/-! ## (b) The machine's

So of every input a validator hands a program. Together they are `LeanDrop.VerifyFrame.Setting`. -/

/-- No account's data is longer than 10 MiB, which is Solana's limit. -/
def sizesAreSolanas (s : SvmState) (c : ClaimAccounts) (sp : Splits) (pp : Pictures) : Bool :=
  [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4, pp.pics, pp.slotHashes, pp.ixs].all
    fun A => decide (dataLen s A ≤ 10485760)

/-- Of the full entries that signed, one after another from `prev`, `k` at the most: none has more
than 10 MiB of data. -/
def signedSized (s : SvmState) : Nat → AccountView → Bool
  | 0, _ => true
  | k + 1, prev =>
    match nextAsset prev s with
    | .ok a _ => decide (dataLen s a ≤ 10485760) && signedSized s k a
    | .err _ _ => true

/-- Nor has any of the up to four full entries that signed which follow the last of the drop's
treasuries' entries, as many entries on from `last` (Core's, or the receipt's) as the drop has
treasuries past its first (`skipEntries`): where a claim's new assets past its first are
(`extraAssets`). -/
def extrasAreSolanas (s : SvmState) (c : ClaimAccounts) (last : AccountView) : Bool :=
  match skipEntries last ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1) s with
  | .ok prev _ => signedSized s 4 prev
  | .err _ _ => true

/-- The input is low in the address space: Solana puts it at `0x400000000`. -/
def inputIsLow (c : ClaimAccounts) : Bool :=
  decide (c.buyer.toNat ≤ 2 ^ 48)

/-- There are the 10440 bytes of stack a claim of five NFTs takes at the most: 9672 on a drop with no
pictures, and on a drop of pictures 88 more for its pictures account's address and 136 more for each
NFT's draw and name (to be checked by the proofs). -/
def stackHasRoom (s : SvmState) : Bool :=
  decide (10440 ≤ s.stackSp.toNat)

/-- The stack is below the input: Solana puts it at `0x200000000`. -/
def stackIsBelowInput (s : SvmState) (c : ClaimAccounts) : Bool :=
  decide (s.stackSp.toNat ≤ c.buyer.toNat)

/-! ## (b) The drop's -/

/-- The drop's two prefixes are no longer than the 32 and 128 bytes a drop has for them, as those of
every drop this program opened are (`LeanDrop.VerifyNames.Lengths`). -/
def prefixesFit (s : SvmState) (c : ClaimAccounts) : Bool :=
  decide ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ≤ 32) &&
  decide ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128)

/-- A claim of more than one NFT is on a drop with one to four treasuries, as every drop this program
opened is (`LeanDrop.VerifyText.openDrop_records_a_split`). (A claim of one NFT asks nothing.) -/
def treasuriesAreADrops (s : SvmState) (c : ClaimAccounts) (xs : List AccountView) : Bool :=
  xs.isEmpty || (decide (1 ≤ treasuries s c) && decide (treasuries s c ≤ 4))

/-! ## (b) The drop's and the wallet's counts -/

/-- The program's `claimStep` passes `k` times, each on the counts the one before left. -/
def stepsPass (s : SvmState) (cap price : UInt64) : Nat → UInt64 → UInt64 → Bool
  | 0, _, _ => true
  | k + 1, minted, collected =>
    match claimStep minted cap price collected s with
    | .ok (number, newCollected) _ => stepsPass s cap price k number newCollected
    | .err _ _ => false

/-- The drop has as many NFTs left as the claim mints, and what they are paid with fits its count of
lamports collected: the program's `claimStep` passes for each of them, on the counts the one before
left. -/
def dropHasRoom (s : SvmState) (c : ClaimAccounts) (xs : List AccountView) : Bool :=
  stepsPass s (s.readU64 (AccountView.dataPtr c.drop + offCap)) (price s c) (nfts xs)
    (s.readU64 (AccountView.dataPtr c.drop + offMinted))
    (s.readU64 (AccountView.dataPtr c.drop + offCollected))

/-- On a drop with a limit per wallet, the buyer's receipt (the entry `last`) counts few enough that
all the claim's NFTs fit under the limit. -/
def walletHasRoom (s : SvmState) (c : ClaimAccounts) (last : AccountView) (xs : List AccountView) :
    Bool :=
  limit s c == 0 ||
    decide ((s.readU64 (AccountView.dataPtr last)).toNat + nfts xs ≤ (limit s c).toNat)

/-! ## (b) The buyer's lamports -/

/-- Before each NFT the buyer holds what the claim moves of its price, having paid for those before it
and been sent what was at their addresses. -/
def buyerHasThePrice (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) (pp : Pictures)
    (ds : List UInt64) (xs : List AccountView) : Bool :=
  eachHasThePrice (paid s c sp) (lamports s c.buyer) (costs r s c pp ds xs)

/-- And, with whatever was at the NFT's address, which the claim sends the buyer after paying the
treasuries, the rent of the NFT's account and Core's fee beside it. -/
def buyerHasTheRent (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) (pp : Pictures)
    (ds : List UInt64) (xs : List AccountView) : Bool :=
  eachHasTheRent (paid s c sp) (lamports s c.buyer) (costs r s c pp ds xs)

/-- No balance passes 64 bits where the models add to one: each treasury's with what it is paid for
all the NFTs, and the buyer's, for each NFT, with what was at its address. -/
def nothingOverflows (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) (pp : Pictures)
    (ds : List UInt64) (xs : List AccountView) : Bool :=
  (payees s c sp).all (fun p => decide (lamports s p.1 + nfts xs * paidTo c p.1 p.2 < 2 ^ 64)) &&
  eachFits (paid s c sp) (lamports s c.buyer) (costs r s c pp ds xs)

/-! ## (b) The drop's pictures -/

/-- On a drop of pictures, every one of the claim's NFTs is drawn a picture: the program's own draw
(`draws`) finds one for each. It does, for each NFT, when what the pictures have left between them is
what the drop has left, which every drop of pictures this program opened keeps. -/
def picturesDraw (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (xs : List AccountView) : Bool :=
  pp.count == 0 || (draws s c pp xs).length == nfts xs

/-- And the name of each picture drawn is no longer than the 32 bytes a picture has for it, as every
picture added is (`addLoop`). -/
def drawnNamesFit (s : SvmState) (c : ClaimAccounts) (pp : Pictures) (ds : List UInt64) : Bool :=
  ds.all fun i => decide ((s.readU8 (pictureAt c pp i + entNameLen)).toNat ≤ 32)

/-! ## (b) The new NFTs' accounts -/

/-- The new NFT's account holds no data and is the System program's. It may hold lamports: the claim
sends them to the buyer. -/
def assetIsNew (s : SvmState) (c : ClaimAccounts) : Bool :=
  dataLen s c.asset == 0 && CoreModel.isSystem s.mem (AccountView.ownerPtr c.asset)

/-- So is each of the new assets past the first. -/
def extrasAreNew (s : SvmState) (xs : List AccountView) : Bool :=
  xs.all fun A => dataLen s A == 0 && CoreModel.isSystem s.mem (AccountView.ownerPtr A)

/-! ## (b) The collection's account -/

/-- The collection's account is Metaplex Core's. -/
def collectionIsCores (s : SvmState) (c : ClaimAccounts) : Bool :=
  CoreModel.isCore s.mem (AccountView.ownerPtr c.collection)

/-- It holds a collection: its first byte is 5. -/
def collectionIsACollection (s : SvmState) (c : ClaimAccounts) : Bool :=
  s.readU8 (collData c) == 5

/-- The collection's update authority is the address of the account the claim was given as the
drop's authority. -/
def collectionAuthority (s : SvmState) (c : ClaimAccounts) : Bool :=
  CoreModel.keyEq s.mem (AccountView.keyPtr c.auth) (collData c + 1)

/-- The collection's data has room for what every collection of Core's has: 49 bytes, its name and
its URI, the two counts being the last 8 of those (`LeanDrop.VerifyCore.CollectionFits`). -/
def collectionFits (s : SvmState) (c : ClaimAccounts) : Bool :=
  decide (49 + (s.readU32 (collData c + 33)).toNat
      + (s.readU32 (collData c + 37 + (s.readU32 (collData c + 33)).toUInt64)).toNat
    ≤ dataLen s c.collection)

/-- Neither of the collection's two counts reaches the most 32 bits hold by the claim's NFTs: each
with them is at most `0xFFFFFFFF`. (For one NFT: neither is at that most.) -/
def countsNotFull (s : SvmState) (c : ClaimAccounts) (xs : List AccountView) : Bool :=
  decide ((s.readU32 (collCounts s c)).toNat + nfts xs ≤ 0xFFFFFFFF) &&
  decide ((s.readU32 (collCounts s c + 4)).toNat + nfts xs ≤ 0xFFFFFFFF)

/-! ## (b) How the transaction marked its accounts

That the buyer signed is one of the claim's own checks, in (a), and that the drop is writable is
another. -/

/-- The buyer's account is writable: it pays. -/
def buyerIsWritable (s : SvmState) (c : ClaimAccounts) : Bool :=
  writable s c.buyer

/-- Each of the drop's treasuries' accounts is writable, when this claim pays it. -/
def treasuriesAreWritable (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  (payees s c sp).all fun p => !isPaid c p || writable s p.1

/-- The new NFT's account is writable: it is made. -/
def assetIsWritable (s : SvmState) (c : ClaimAccounts) : Bool :=
  writable s c.asset

/-- So is each of the new assets past the first. -/
def extrasAreWritable (s : SvmState) (xs : List AccountView) : Bool :=
  xs.all (writable s)

/-- The collection's account is writable: it counts the NFT. -/
def collectionIsWritable (s : SvmState) (c : ClaimAccounts) : Bool :=
  writable s c.collection

/-! ## (b) Different accounts -/

/-- No two of the claim's accounts that have an entry of their own (`entries`) hold the same address,
the new assets past the first among them. It is so of every input Solana gives a program, and it is
`LeanDrop.VerifyChecks.DistinctAccounts` of the claim's eight accounts
(`LeanDrop.VerifyReady.ready_distinct`), and of all the accounts the claim reads, the receipt, the
other treasuries and the new assets too (`LeanDrop.VerifyReady.ready_distinct_all`,
`LeanDrop.VerifyReady.ready_distinct_n`). -/
def distinctAddresses (s : SvmState) (c : ClaimAccounts) (sp : Splits) (last : AccountView)
    (xs : List AccountView) (pp : Pictures) : Bool :=
  allPairs (fun p q => !CoreModel.keyEq s.mem (AccountView.keyPtr p) (AccountView.keyPtr q))
    (entries c sp last xs pp)

/-! ## (b) The real chain's

Neither model asks for these, and `LeanDrop.VerifyReady.claim_goes_through` does not use them. Solana
does ask for them: they are here so that `claimReady` is something the real program, beside the real
Metaplex Core, can be held to by test. -/

/-- The new NFT's account signed the transaction. **The models do not need it**: `CoreModel` reads
whether the *instruction* names the account as signing, which the program writes, and lean-svm does
not model the runtime's check that a caller may sign for what it names so. On Solana that check
refuses a claim whose new NFT's keypair did not sign. (The new assets past the first the program
itself requires to have signed, `nextAsset`: that is in (a).) -/
def assetSigned (s : SvmState) (c : ClaimAccounts) : Bool :=
  signed s c.asset

/-- The buyer's account is the System program's and holds no data, as a wallet's is. **The models do
not need it**: lean-svm's System program moves lamports out of any account it is given as writable.
Solana's moves them only out of an account that is its own and holds no data, and both the payment of
the price and Core's payment for the new account are such moves out of the buyer's. -/
def buyerIsAWallet (s : SvmState) (c : ClaimAccounts) : Bool :=
  dataLen s c.buyer == 0 && CoreModel.isSystem s.mem (AccountView.ownerPtr c.buyer)

/-- After the claim, all its NFTs, the buyer is left with nothing, or with at least what an account
with no data must hold to stay, `r * 128`. **The models do not need it**: neither refuses a claim for
what it leaves the buyer. Solana refuses a transaction that takes an account from holding that much to
holding less and more than nothing. (This asks a little more than Solana does: an account that held
less to begin with may be left with less still.) -/
def buyerStaysRentExempt (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits)
    (pp : Pictures) (ds : List UInt64) (xs : List AccountView) : Bool :=
  let left := leftAfter (paid s c sp) (lamports s c.buyer) (costs r s c pp ds xs)
  left == 0 || decide (r.toNat * 128 ≤ left)

/-- Each treasury this claim pays ends its first payment with at least what an account of its size
must hold to stay, `r * (128 + the length of its data)` (each payment after adds to it). **The models
do not need it**: neither refuses a payment for what it leaves the payee. Solana refuses a transaction
that adds lamports to an account and leaves it with less than that. -/
def treasuriesStayRentExempt (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  (payees s c sp).all fun p =>
    !isPaid c p || decide (r.toNat * (128 + dataLen s p.1) ≤ lamports s p.1 + p.2.toNat)

/-! ## A good claim -/

/-- **This claim is good**: at `r` lamports of rent a byte, in the state `s`, the claim with these
arguments (those of `LeanDrop.claim`) passes its own rules, (a), and the world is as a claim needs
it, (b), for each of the one to five NFTs it mints. `LeanDrop.VerifyReady.claim_goes_through`: then,
with the System program as lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it,
the claim goes through. -/
def claimReady (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) : Bool :=
  match checked? s a0 n progId ixPtr ixLen with
  -- (a) one of the claim's own rules refuses it
  | none => false
  -- (b) of the accounts, the other treasuries, the entry they follow, and the new assets past the
  -- first, which (a) found
  | some (c, sp, last, xs, pp) =>
    let ds := draws s c pp xs
    -- the machine's
    sizesAreSolanas s c sp pp && extrasAreSolanas s c last && inputIsLow c && stackHasRoom s &&
    stackIsBelowInput s c &&
    -- the drop's
    prefixesFit s c && treasuriesAreADrops s c xs &&
    -- the drop's pictures
    picturesDraw s c pp xs && drawnNamesFit s c pp ds &&
    -- the drop's and the wallet's counts
    dropHasRoom s c xs && walletHasRoom s c last xs &&
    -- the buyer's lamports
    buyerHasThePrice r s c sp pp ds xs && buyerHasTheRent r s c sp pp ds xs &&
    nothingOverflows r s c sp pp ds xs &&
    -- the new NFTs' accounts
    assetIsNew s c && extrasAreNew s xs &&
    -- the collection's account
    collectionIsCores s c && collectionIsACollection s c && collectionAuthority s c &&
    collectionFits s c && countsNotFull s c xs &&
    -- how the transaction marked its accounts
    buyerIsWritable s c && treasuriesAreWritable s c sp && assetIsWritable s c &&
    extrasAreWritable s xs && collectionIsWritable s c &&
    -- different accounts
    distinctAddresses s c sp last xs pp &&
    -- the real chain's, which the models do not need
    assetSigned s c && buyerIsAWallet s c && buyerStaysRentExempt r s c sp pp ds xs &&
    treasuriesStayRentExempt r s c sp

/-! ## A good opening of a pack

`openReady` is to OpenPack what `claimReady` is to a claim, in the same two parts: (a) the program's
own checks, the very functions `LeanDrop.openPack` runs before it calls Core (`packAccounts`,
`checkPack`, and that the drop has a pack sealed), all ending in `.ok`; and (b) what else the opening
needs of the world, each as a test on the state it begins in. Nothing is proven of it yet: `make diff`
holds it to the real program beside the real Metaplex Core, as it does `claimReady`. -/

/-- **An opening's own checks**, as `LeanDrop.openPack` runs them before it calls Core: the accounts,
the cards among them (`packAccounts`), the pack (`checkPack`), and that the drop has fewer packs opened
than minted. Returns the accounts found, and where the cards are listed, on the stack. -/
def openChecks (a0 : AccountView) (n : UInt64) (progId : Ptr) : SolanaM (PackAccounts × Ptr) := do
  let cards ← stackAlloc 40
  let o ← packAccounts a0 n progId cards
  let d := AccountView.dataPtr o.c.drop
  checkPack o.c.asset o.c.buyer o.c.collection d
  let opened ← loadU64 (AccountView.dataPtr o.pp.pics) picOpened
  SolanaM.require (opened < (← loadU64 d offMinted)) errNotAPack
  return (o, cards)

/-- The accounts, and the cards' new assets, an opening's checks find in `s`, if they all pass. -/
def openChecked? (s : SvmState) (a0 : AccountView) (n : UInt64) (progId : Ptr) :
    Option (PackAccounts × List AccountView) :=
  match openChecks a0 n progId s with
  | .ok (o, cards) s' =>
    let k := (s.readU8 (AccountView.dataPtr o.c.drop + offCards)).toNat
    some (o, (List.range k).map fun i => s'.readU64 (cards + 8 * i.toUInt64))
  | .err _ _ => none

/-- The designs of the `k` cards of the pack, the first of them card `count + 1` of `total`: the
program's own draw (`drawCard`), each run on the state the one before it left. Shorter than `k` if a
draw is refused. -/
def cardDrawsFrom (o : PackAccounts) : Nat → UInt64 → UInt64 → SvmState → List UInt64
  | 0, _, _, _ => []
  | k + 1, count, total, s =>
    match drawCard (AccountView.dataPtr o.pp.pics) (AccountView.dataPtr o.c.drop) (AccountView.keyPtr o.c.drop)
        (AccountView.dataPtr o.pp.slotHashes + 16) count total s with
    | .ok i s' => i :: cardDrawsFrom o k (count + 1) total s'
    | .err _ _ => []

/-- The count of cards the drop has minted before this pack's: the packs opened times the cards a pack
has. -/
def cardsBefore (s : SvmState) (o : PackAccounts) : UInt64 :=
  s.readU64 (AccountView.dataPtr o.pp.pics + picOpened) * cardsOf s o.c

/-- The length of the account of the pack's card `j`, of the design `i`: Core's 75 bytes, the design's
name, " #" and the card's number in the drop, and the URI prefix, the design's number and ".json". -/
def cardSize (s : SvmState) (o : PackAccounts) (j : Nat) (i : UInt64) : Nat :=
  75 + ((s.readU8 (pictureAt o.c o.pp i + entNameLen)).toNat + 2 + digitsUpTo 19 ((cardsBefore s o).toNat + 1 + j))
    + ((s.readU8 (AccountView.dataPtr o.c.drop + offUriLen)).toNat + digitsUpTo 19 i.toNat + 5)

/-- Of each card, made at the new assets `xs` of the designs `ds`: the lamports at its address, which
the opening sends the holder, and what Core takes for it. -/
def cardCosts (r : UInt64) (s : SvmState) (o : PackAccounts) (xs : List AccountView) (ds : List UInt64) :
    List (Nat × Nat) :=
  ((xs.zip ds).zipIdx).map fun ((a, i), j) =>
    (lamports s a, (128 + cardSize s o j i) * r.toNat + CoreModel.assetFee.toNat)

/-- What Core sends the holder for the pack it burns: the rent of every byte of its account but one. -/
def burnBack (r : UInt64) (s : SvmState) (o : PackAccounts) : Nat :=
  (dataLen s o.c.asset - 1) * r.toNat

/-- The pack's account is Core's asset with no plugins, as Core made it: 75 bytes, its name and its
URI, and nothing after them but the byte that says no more follows; the model of `BurnV1` takes no
other. -/
def packIsPlain (s : SvmState) (o : PackAccounts) : Bool :=
  let a := AccountView.dataPtr o.c.asset
  let n := (s.readU32 (a + 66)).toNat
  let u := (s.readU32 (a + 70 + (s.readU32 (a + 66)).toUInt64)).toNat
  dataLen s o.c.asset == 75 + n + u &&
    s.readU8 (a + 74 + (s.readU32 (a + 66)).toUInt64 + (s.readU32 (a + 70 + (s.readU32 (a + 66)).toUInt64)).toUInt64) == 0

/-- **This opening is good**: at `r` lamports of rent a byte, in the state `s`, the opening of a pack
with these arguments (those of `LeanDrop.openPack`) passes its own checks, (a), and the world is as it
needs: the program's draw finds a design for each card; the machine's settings as for a claim; the
pack as Core made it, holding what Core sends back; the cards new, writable, of their own addresses;
the collection Core's, a collection, the drop's authority's, with room in its counts; the holder able to
pay each card's rent and fee in turn, with what the burn sent back, and a wallet left rent exempt; and
the accounts that are written writable. -/
def openReady (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64) (progId : Ptr) : Bool :=
  match openChecked? s a0 n progId with
  | none => false
  | some (o, xs) =>
    let c := o.c
    let ds := cardDrawsFrom o xs.length (cardsBefore s o) (s.readU64 (AccountView.dataPtr o.pp.pics + picSum)) s
    let costs := cardCosts r s o xs ds
    let start := lamports s c.buyer + burnBack r s o
    let k := xs.length
    -- the draws, and the designs' names
    ds.length == k && drawnNamesFit s c o.pp ds &&
    -- the machine's
    inputIsLow c && stackHasRoom s && stackIsBelowInput s c &&
    ([c.buyer, c.auth, c.collection, c.asset, c.sysProg, c.coreProg, o.pp.pics, o.pp.slotHashes, o.pp.ixs] ++ xs).all
      (fun A => decide (dataLen s A ≤ 10485760)) &&
    prefixesFit s c &&
    -- the pack: as Core made it, and holding the rent Core sends back
    packIsPlain s o && decide (burnBack r s o ≤ lamports s c.asset) && writable s c.asset &&
    -- the cards' new accounts
    extrasAreNew s xs && extrasAreWritable s xs &&
    -- the collection
    collectionIsCores s c && collectionIsACollection s c && collectionAuthority s c && collectionFits s c &&
    collectionIsWritable s c &&
    decide ((s.readU32 (collCounts s c)).toNat + k ≤ 0xFFFFFFFF) &&
    decide (1 ≤ (s.readU32 (collCounts s c + 4)).toNat) &&
    decide ((s.readU32 (collCounts s c + 4)).toNat + k ≤ 0xFFFFFFFF + 1) &&
    -- the holder's lamports, card after card, with what the burn sent back
    buyerIsWritable s c && eachHasTheRent 0 start costs && eachFits 0 start costs &&
    decide (start < 2 ^ 64) &&
    -- different accounts
    allPairs (fun p q => !CoreModel.keyEq s.mem (AccountView.keyPtr p) (AccountView.keyPtr q))
      ([c.buyer, c.drop, c.auth, c.collection, c.asset, c.sysProg, c.coreProg, o.pp.pics, o.pp.slotHashes,
        o.pp.ixs] ++ xs) &&
    -- the real chain's: the holder a wallet, left with nothing or rent exempt
    buyerIsAWallet s c &&
    (let left := leftAfter 0 start costs
     left == 0 || decide (r.toNat * 128 ≤ left))

end LeanDrop.Ready
