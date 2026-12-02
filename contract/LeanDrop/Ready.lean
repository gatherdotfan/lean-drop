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

`claimReady` is two things, and the file is the list of them.

## (a) The claim's own rules

What a claim is *meant* to be refused for: the wrong accounts, a drop that is sold out, a claim
outside the drop's window, a buyer who is not on its allowlist or has had as many as one wallet may.
These are not written out again here. `claimChecks` is the program's own checks, the very functions
`LeanDrop.claim` runs before it pays and mints (`claimAccounts`, `claimStep` on the drop's four
numbers, `windowRule`, `allowRule`, `walletRule`, `splitAccounts`), in the order it runs them and each
from the state the one before left, and (a) is that they all end in `.ok` (`rulesPass`).

## (b) The world's conditions

Everything else a claim needs, of the accounts `c` and the drop's other treasuries `sp` that (a)
found, each as a test on the state the claim begins in, each with a name and a line saying what it is.
They are of four kinds.

* **The machine's**: where the input and the stack are, and how long an account can be
  (`sizesAreSolanas`, `inputIsLow`, `stackHasRoom`, `stackIsBelowInput`, which together are
  `LeanDrop.VerifyFrame.Setting`). They are so of every input a validator hands a program.
* **The drop's**: `prefixesFit`, which every drop this program opened has
  (`LeanDrop.VerifyWrites.openDrop_lengths`, `LeanDrop.VerifyFrame.claim_keeps_lengths`).
* **The claim's world**: the buyer's lamports (`buyerHasThePrice`, `buyerHasTheRent`,
  `nothingOverflows`, the price being split among the drop's treasuries as `payees` says); the new
  NFT's account (`assetIsNew`); the collection's account (`collectionIsCores`,
  `collectionIsACollection`, `collectionAuthority`, `collectionFits`, `countsNotFull`); how the
  transaction marked its accounts (`buyerIsWritable`, `treasuriesAreWritable`, `assetIsWritable`,
  `collectionIsWritable`); and that its accounts are different accounts (`distinctAddresses`).
* **The real chain's, which neither model asks for**: `assetSigned`, `buyerIsAWallet`,
  `buyerStaysRentExempt`, `treasuriesStayRentExempt`. The theorem does not use them. They are here so
  that `claimReady` can be compared, by test, with the real program beside the real Metaplex Core:
  Solana refuses a transaction for each of them, and the models do not.

The numbers are compared as natural numbers, with no wrapping: `buyerHasTheRent` asks that the buyer
hold the rent and the fee as numbers, which is more than the model's own 64-bit comparison asks when
the rent would not fit in 64 bits.
-/

open LeanSVM LeanSVM.CPI

namespace LeanDrop.Ready

/-! ## (a) The claim's own rules -/

/-- **A claim's own checks**, as `LeanDrop.claim` runs them before it pays and mints: the accounts
(`claimAccounts`); the drop's four numbers and whether it is sold out (`claimStep`); the time
(`windowRule`); the allowlist (`allowRule`); and the limit per wallet (`walletRule`), whose limit is
read where the program reads it, after the two rules before it; and the drop's other treasuries
(`splitAccounts`), which follow Core's entry or the buyer's receipt. They only read, but for the stack
the time, the allowlist and the receipt take. It returns the accounts the first of them found, the
other treasuries the last found, and the entry those follow: Core's, or the buyer's receipt on a drop
with a limit per wallet. -/
def claimChecks (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM (ClaimAccounts × Splits × AccountView) := do
  let c ← claimAccounts a0 progId
  let d := AccountView.dataPtr c.drop
  let minted ← loadU64 d offMinted
  let cap ← loadU64 d offCap
  let price ← loadU64 d offPrice
  let collected ← loadU64 d offCollected
  let _ ← claimStep minted cap price collected
  windowRule d
  allowRule d (AccountView.keyPtr c.buyer) ixPtr ixLen
  let limit := (← loadU32 d offLimit).toUInt64
  let treasuries := (← loadU8 d offTreasuries).toUInt64
  let (_, _, last) ← walletRule c n progId limit (treasuries - 1)
  let sp ← splitAccounts c last treasuries
  return (c, sp, last)

/-- The accounts, the other treasuries and the entry those follow that a claim's checks find in the
state `s`, if every one of the checks passes. -/
def checked? (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    Option (ClaimAccounts × Splits × AccountView) :=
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

/-- The drop's price, in lamports. -/
def price (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  s.readU64 (AccountView.dataPtr c.drop + offPrice)

/-- The share of the price, in whole percent, the drop records for its treasury `k`, counting from 0:
the second, the third and the fourth are 1, 2 and 3. -/
def share (s : SvmState) (c : ClaimAccounts) (k : UInt64) : UInt64 :=
  (s.readU8 (AccountView.dataPtr c.drop + (offShares + k))).toUInt64

/-- What a claim pays the drop's treasury `k` (1, 2 or 3), as `LeanDrop.payAndMint` works it out: its
share of the price, rounded down (`shareOf`). -/
def cut (s : SvmState) (c : ClaimAccounts) (k : UInt64) : UInt64 :=
  shareOf (price s c) (share s c k)

/-- And what it pays the first: what the other three's leave of the price. -/
def rest (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  price s c - cut s c 1 - cut s c 2 - cut s c 3

/-- The drop's four treasuries as the claim was given them, the first and the other three (`sp`),
each with the amount the claim pays it. A treasury the drop does not have is the buyer, and is paid
nothing. -/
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

/-- The lamports the buyer pays the drop's treasuries between them: the price, less what it would
pay itself. -/
def paid (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Nat :=
  paidTo c c.treasury (rest s c) + paidTo c sp.t2 (cut s c 1) + paidTo c sp.t3 (cut s c 2) +
    paidTo c sp.t4 (cut s c 3)

/-- The lamports at the new NFT's address when the claim begins, which the claim sends to the buyer
before Metaplex Core is called. -/
def stray (s : SvmState) (c : ClaimAccounts) : Nat :=
  lamports s c.asset

/-- The number of the NFT this claim mints: one more than the drop has minted. -/
def number (s : SvmState) (c : ClaimAccounts) : UInt64 :=
  s.readU64 (AccountView.dataPtr c.drop + offMinted) + 1

/-- How many decimal digits `n` has, for `n` of no more than `fuel + 1` digits. -/
def digitsUpTo : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n => if n < 10 then 1 else 1 + digitsUpTo fuel (n / 10)

/-- How many decimal digits a 64-bit number has: 20 at most. -/
def digits (n : UInt64) : Nat :=
  digitsUpTo 19 n.toNat

/-- The length of the new NFT's account data: Core's 75 bytes around a name and a URI, the name being
the drop's name prefix and the NFT's number, and the URI its URI prefix, the number and `.json`
(`LeanDrop.VerifyCore.assetV1`). -/
def assetSize (s : SvmState) (c : ClaimAccounts) : Nat :=
  75 + ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat + digits (number s c))
    + ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat + digits (number s c) + 5)

/-- What Metaplex Core takes from the buyer for the new NFT: the rent of its account at `r` lamports
a byte, which is `CoreModel.rent r` of its length, and Core's fee, `CoreModel.assetFee`. As a number:
nothing wraps. -/
def mintCost (r : UInt64) (s : SvmState) (c : ClaimAccounts) : Nat :=
  (128 + assetSize s c) * r.toNat + CoreModel.assetFee.toNat

/-- Where the collection's data is. -/
def collData (c : ClaimAccounts) : Ptr :=
  AccountView.dataPtr c.collection

/-- Where the collection keeps its two counts, of the NFTs ever minted into it and of those it holds:
after its name and its URI, each a 32-bit length and its bytes
(`LeanDrop.VerifyCore.collCounts`). -/
def collCounts (s : SvmState) (c : ClaimAccounts) : Ptr :=
  collData c + 41 + (s.readU32 (collData c + 33)).toUInt64
    + (s.readU32 (collData c + 37 + (s.readU32 (collData c + 33)).toUInt64)).toUInt64

/-- Is `p` true of every two of `l`, the earlier first? -/
def allPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (p a) && allPairs p l

/-- The claim's accounts that have an entry of their own in its input: the eight, but the treasury
when it is the buyer, which Solana then writes once; the buyer's receipt, when there is one (the entry
`last` the other treasuries follow, when it is not Core's); and those of the drop's other treasuries
that are not the buyer. -/
def entries (c : ClaimAccounts) (sp : Splits) (last : AccountView) : List AccountView :=
  [c.buyer, c.drop, c.auth] ++ (if c.treasury == c.buyer then [] else [c.treasury])
    ++ [c.collection, c.asset, c.sysProg, c.coreProg]
    ++ (if last == c.coreProg then [] else [last])
    ++ [sp.t2, sp.t3, sp.t4].filter (· != c.buyer)

/-! ## (b) The machine's

So of every input a validator hands a program. Together they are `LeanDrop.VerifyFrame.Setting`. -/

/-- No account's data is longer than 10 MiB, which is Solana's limit. -/
def sizesAreSolanas (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4].all
    fun A => decide (dataLen s A ≤ 10485760)

/-- The input is low in the address space: Solana puts it at `0x400000000`. -/
def inputIsLow (c : ClaimAccounts) : Bool :=
  decide (c.buyer.toNat ≤ 2 ^ 48)

/-- There are the 2152 bytes of stack a claim takes at the most. -/
def stackHasRoom (s : SvmState) : Bool :=
  decide (2152 ≤ s.stackSp.toNat)

/-- The stack is below the input: Solana puts it at `0x200000000`. -/
def stackIsBelowInput (s : SvmState) (c : ClaimAccounts) : Bool :=
  decide (s.stackSp.toNat ≤ c.buyer.toNat)

/-! ## (b) The drop's -/

/-- The drop's two prefixes are no longer than the 32 and 128 bytes a drop has for them, as those of
every drop this program opened are (`LeanDrop.VerifyNames.Lengths`). -/
def prefixesFit (s : SvmState) (c : ClaimAccounts) : Bool :=
  decide ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ≤ 32) &&
  decide ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ≤ 128)

/-! ## (b) The buyer's lamports -/

/-- The buyer holds what this claim moves of the price. -/
def buyerHasThePrice (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  decide (paid s c sp ≤ lamports s c.buyer)

/-- And, with whatever was at the new NFT's address, which the claim sends the buyer after paying the
treasuries, the rent of the NFT's account and Core's fee beside it. -/
def buyerHasTheRent (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  decide (paid s c sp + mintCost r s c ≤ lamports s c.buyer + stray s c)

/-- No balance passes 64 bits where the models add to one: each treasury's with what it is paid, and
the buyer's with what was at the new NFT's address. -/
def nothingOverflows (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  (payees s c sp).all (fun p => decide (lamports s p.1 + paidTo c p.1 p.2 < 2 ^ 64)) &&
  decide (lamports s c.buyer + stray s c - paid s c sp < 2 ^ 64)

/-! ## (b) The new NFT's account -/

/-- The new NFT's account holds no data and is the System program's. It may hold lamports: the claim
sends them to the buyer. -/
def assetIsNew (s : SvmState) (c : ClaimAccounts) : Bool :=
  dataLen s c.asset == 0 && CoreModel.isSystem s.mem (AccountView.ownerPtr c.asset)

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

/-- Neither of the collection's two counts is at the most 32 bits hold. -/
def countsNotFull (s : SvmState) (c : ClaimAccounts) : Bool :=
  s.readU32 (collCounts s c) != 0xFFFFFFFF && s.readU32 (collCounts s c + 4) != 0xFFFFFFFF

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

/-- The collection's account is writable: it counts the NFT. -/
def collectionIsWritable (s : SvmState) (c : ClaimAccounts) : Bool :=
  writable s c.collection

/-! ## (b) Different accounts -/

/-- No two of the claim's accounts that have an entry of their own (`entries`) hold the same address.
It is so of every input Solana gives a program, and it is `LeanDrop.VerifyChecks.DistinctAccounts` of
the claim's eight accounts (`LeanDrop.VerifyReady.ready_distinct`), and of all the accounts the
claim reads, the receipt and the other treasuries too (`LeanDrop.VerifyReady.ready_distinct_all`). -/
def distinctAddresses (s : SvmState) (c : ClaimAccounts) (sp : Splits) (last : AccountView) : Bool :=
  allPairs (fun p q => !CoreModel.keyEq s.mem (AccountView.keyPtr p) (AccountView.keyPtr q))
    (entries c sp last)

/-! ## (b) The real chain's

Neither model asks for these, and `LeanDrop.VerifyReady.claim_goes_through` does not use them. Solana
does ask for them: they are here so that `claimReady` is something the real program, beside the real
Metaplex Core, can be held to by test. -/

/-- The new NFT's account signed the transaction. **The models do not need it**: `CoreModel` reads
whether the *instruction* names the account as signing, which the program writes, and lean-svm does
not model the runtime's check that a caller may sign for what it names so. On Solana that check
refuses a claim whose new NFT's keypair did not sign. -/
def assetSigned (s : SvmState) (c : ClaimAccounts) : Bool :=
  signed s c.asset

/-- The buyer's account is the System program's and holds no data, as a wallet's is. **The models do
not need it**: lean-svm's System program moves lamports out of any account it is given as writable.
Solana's moves them only out of an account that is its own and holds no data, and both the payment of
the price and Core's payment for the new account are such moves out of the buyer's. -/
def buyerIsAWallet (s : SvmState) (c : ClaimAccounts) : Bool :=
  dataLen s c.buyer == 0 && CoreModel.isSystem s.mem (AccountView.ownerPtr c.buyer)

/-- After the claim the buyer is left with nothing, or with at least what an account with no data
must hold to stay, `r * 128`. **The models do not need it**: neither refuses a claim for what it
leaves the buyer. Solana refuses a transaction that takes an account from holding that much to
holding less and more than nothing. (This asks a little more than Solana does: an account that held
less to begin with may be left with less still.) -/
def buyerStaysRentExempt (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  let left := lamports s c.buyer + stray s c - paid s c sp - mintCost r s c
  left == 0 || decide (r.toNat * 128 ≤ left)

/-- Each treasury this claim pays ends with at least what an account of its size must hold to stay,
`r * (128 + the length of its data)`. **The models do not need it**: neither refuses a payment for
what it leaves the payee. Solana refuses a transaction that adds lamports to an account and leaves it
with less than that. -/
def treasuriesStayRentExempt (r : UInt64) (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Bool :=
  (payees s c sp).all fun p =>
    !isPaid c p || decide (r.toNat * (128 + dataLen s p.1) ≤ lamports s p.1 + p.2.toNat)

/-! ## A good claim -/

/-- **This claim is good**: at `r` lamports of rent a byte, in the state `s`, the claim with these
arguments (those of `LeanDrop.claim`) passes its own rules, (a), and the world is as a claim needs
it, (b). `LeanDrop.VerifyReady.claim_goes_through`: then, with the System program as lean-svm models
it and Metaplex Core as `LeanDrop.CoreModel` models it, the claim goes through. -/
def claimReady (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) : Bool :=
  match checked? s a0 n progId ixPtr ixLen with
  -- (a) one of the claim's own rules refuses it
  | none => false
  -- (b) of the accounts, the other treasuries and the entry they follow, which (a) found
  | some (c, sp, last) =>
    -- the machine's
    sizesAreSolanas s c sp && inputIsLow c && stackHasRoom s && stackIsBelowInput s c &&
    -- the drop's
    prefixesFit s c &&
    -- the buyer's lamports
    buyerHasThePrice s c sp && buyerHasTheRent r s c sp && nothingOverflows s c sp &&
    -- the new NFT's account
    assetIsNew s c &&
    -- the collection's account
    collectionIsCores s c && collectionIsACollection s c && collectionAuthority s c &&
    collectionFits s c && countsNotFull s c &&
    -- how the transaction marked its accounts
    buyerIsWritable s c && treasuriesAreWritable s c sp && assetIsWritable s c &&
    collectionIsWritable s c &&
    -- different accounts
    distinctAddresses s c sp last &&
    -- the real chain's, which the models do not need
    assetSigned s c && buyerIsAWallet s c && buyerStaysRentExempt r s c sp &&
    treasuriesStayRentExempt r s c sp

end LeanDrop.Ready
