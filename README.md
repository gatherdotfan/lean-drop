# Lean Drop

A fixed-price drop of [Metaplex Core](https://developers.metaplex.com/core) NFTs on Solana, **written in
Lean 4** and compiled to sBPF v3 by [lean-svm](https://github.com/aeyakovenko/lean-svm).

Whoever opens a drop sets how many NFTs it will ever mint, what each costs in SOL, where the SOL goes and
which Core collection the NFTs join. Anyone can then claim: they pay the price, and the program has
Metaplex Core create the next numbered NFT in the collection, owned by them.

- **Mints real Core NFTs from Lean.** The program calls Metaplex Core's `CreateV1` itself, signing as
  the collection's authority.
- **Proven counts.** Lean's kernel checks that, over any sequence of claims, a drop never mints more than
  its cap, counts exactly price × minted as collected, and numbers its NFTs 1, 2, 3, … with no number
  issued twice.
- **No admin.** Nothing about a drop can be changed after it opens. A drop opens only on a collection
  that it alone can mint into (see [The collection](#the-collection)).
- **A start and a stop,** if the drop wants them: claims are taken only between the two.
- **A limit per wallet,** if the drop wants one, counted on chain in an account only this program can
  write to.
- **Small.** 9 KB of sBPF, no heap allocation. A claim costs about 14,700 compute units, nearly all of it
  Metaplex Core's, and about 600 more on a drop with a limit per wallet.

> **Experimental and unaudited.** This is a learning project. lean-svm describes itself as for
> educational and research use only, and this program has been tested locally (below) but never audited
> and never run on mainnet. Do not put real funds through it.

## The program

[`LeanDrop/Program.lean`](LeanDrop/Program.lean) has two instructions:

| | | accounts |
|---|---|---|
| 0 | **OpenDrop** `bump, nameLen, uriLen, cap, price, perWallet, start, stop, name, uri` | drop (signer), treasury, collection |
| 1 | **Claim** | buyer (signer), drop, authority, treasury, collection, asset (signer), system program, Metaplex Core, and on a drop with a limit per wallet the buyer's receipt |

A drop is a 352-byte account of the program (its layout is in the file's header), created by whoever
opens it as a new keypair. Its authority is the address `["auth", drop, bump]` of the program.

To set a drop up:

1. Work out the drop's authority from the address the drop will have.
2. Create a Metaplex Core collection whose **update authority is that authority**, with **no plugins**.
3. Create the drop's account and send OpenDrop, in one transaction.

A claim mints NFT number `minted + 1`. Its name is the drop's name prefix followed by the number
(`"Lean Ape #"` gives `Lean Ape #7`), and its URI is the URI prefix, the number and `.json`
(`https://example.com/apes/7.json`). The buyer signs with a new keypair for the asset, and pays the price
to the treasury plus the asset's rent and Core's fee (about 0.0027 SOL in the tests).

### The collection

Core lets a collection's update authority mint into it. It also lets whoever one of the collection's
plugins says: the authority and the delegates of an `UpdateDelegate` plugin can mint into a collection
just as its update authority can. A drop on such a collection would have its cap, its price and its
numbering gone around by whoever set the collection up. So OpenDrop refuses a collection unless:

- **its update authority is the drop's own authority.** The opening works that address out as Solana
  does, by hashing `"auth"`, the drop's address, the bump, the program's address and
  `"ProgramDerivedAddress"`, and compares it with the one the collection records. Only this program can
  sign for that address, and it signs for nothing but a claim's mint;
- **it has no plugins at all.** Its account must end where a collection with none ends. Only the update
  authority or an `UpdateDelegate` can add a plugin later, and there is neither a delegate nor anyone who
  can sign as the authority to add one.

So while the collection is as the drop found it, only claims mint into it. A drop with the wrong bump, or
on a collection it has no authority over, is refused at opening. This is about minting only: see
[Limits](#limits) for what the collection's creator can still do to an NFT after it is claimed.

An earlier version of this program checked neither, and this README said that only claims could mint
into a drop's collection. That was wrong for a collection with an `UpdateDelegate` plugin. A review of
Core's source found it, and [`tests/src/main.rs`](tests/src/main.rs) (`around_the_drop`) shows it against
the real Core: a delegate mints into such a collection with no drop at all.

### A time to start and a time to stop

A drop can be opened with a `start`, a `stop`, both or neither, each in seconds since 1970 as Solana's
clock counts them, and 0 for none.

- A claim before the start is refused with error 6003.
- A claim at or after the stop is refused with error 6004. The drop is open from its start up to, and not
  including, its stop.
- An opening whose stop is not after its start is refused, since such a drop could never be claimed from.
- A drop with neither does not ask the clock at all.

### A limit per wallet

A drop opened with `perWallet` above zero lets one wallet claim that many NFTs and no more. The count is
kept in a **receipt**: an 8-byte account of this program's, one for each wallet and drop.

- **Where it is.** At the address the System program derives from the buyer, a seed and this program
  (`create_with_seed`), the seed being the first 16 bytes of the drop's address in hexadecimal. There is
  exactly one such address for a wallet and a drop.
- **Who makes it.** The buyer, before their first claim, with the System program's
  `CreateAccountWithSeed` in the same transaction. Only the buyer can, since the address is derived from
  theirs and they must sign. If someone has sent lamports to the address first, which would make that
  instruction fail, a transfer of the rent, `AllocateWithSeed` and `AssignWithSeed` do the same.
- **What the program does.** A claim on such a drop takes the receipt as its ninth account. It checks
  that the account is this program's, 8 bytes, and at that address, by hashing as the System program
  does; refuses with error 6002 if the count has reached the limit; and adds one to the count. Only this
  program can write to a receipt, and it has no instruction that lowers a count or closes one.

The program makes no call of its own for any of this. A drop with no limit takes no receipt, and a claim
that gives it one is refused.

### The call into Metaplex Core

lean-svm ships helpers for the System and Token programs only. `coreCreateSigned` in
[`LeanDrop/Program.lean`](LeanDrop/Program.lean) is the same kind of helper for Core's `CreateV1`: it
lays the instruction, its eight accounts and the authority's signer seeds out on the stack and calls
`sol_invoke_signed_c`. The instruction's data, built in `claim`, is `[0, 0, name, uri, 0]`: CreateV1, data
kept in the account, the two strings each as a 32-bit length and its bytes, and no plugins. The two
accounts a drop leaves out (the update authority, since the asset takes its collection's, and the log
wrapper) are passed as Core's own address, which is how Core reads an absent account.

## What is proven

Eight layers, all checked by Lean, with no `sorry` and no axiom of our own. `make proofs` prints what each
theorem rests on: Lean's `propext`, `Quot.sound` and `Classical.choice` at most, except for the layer on
what the instructions write. That one also rests on lean-svm's lemmas for reading back an 8-byte write, which lean-svm proved with
`bv_decide`: a SAT solver whose certificates Lean checks by running compiled code rather than in the kernel
alone (17 bit-level facts, listed as `_native.bv_decide.ax_*`).

**The model** ([`LeanDrop/Math.lean`](LeanDrop/Math.lean)): a drop as four numbers and a claim as a step
from one drop to the next. Of a drop from the moment it opens, through any number of claims, whether they
go through or are refused:

- `never_over_cap`: the count minted never passes the cap.
- `collected_is_price_times_minted`: what it counts as collected is exactly the price times the count
  minted.
- `numbered_from_one`, `numbers_distinct`, `numbers_within_cap`: the NFTs are numbered 1, 2, 3, … in the
  order they are claimed, so no number is issued twice and none is above the cap.

**The program's own functions** ([`LeanDrop/Verify.lean`](LeanDrop/Verify.lean)). Whether a drop may open
is decided by `openStep`, and which NFT a claim mints and the counts it writes by `claimStep`. These
theorems are about those functions as lean-svm runs them, with 64-bit words, not about a copy:

- `openStep_ok`: a drop that opens mints at least one NFT, and selling all of them is an amount that
  fits in 64 bits.
- `claimStep_ok`: a claim that succeeds is exactly the model's claim on the same numbers, so nothing
  wrapped, and everything proven of the model is true of what the program writes.
- `claimStep_succeeds`: on a drop that is not sold out, the arithmetic of a claim always goes through.
  The count of SOL collected can never overflow and stop a sale.
- `claimStep_sold_out`: on a drop that has minted its cap, it never does.

**The account checks** ([`LeanDrop/VerifyChecks.lean`](LeanDrop/VerifyChecks.lean)). Each instruction begins
with checks that only read: `claimAccounts` and `openChecks`. Of those functions as lean-svm runs them:

- `claimAccounts_ok`: a claim's checks change nothing, and if they pass then its eight accounts are the
  instruction's first eight, each a full entry (none is named twice); the buyer signed; the drop is
  writable, this program's, of a drop's size and opened; the two programs are the System program and
  Metaplex Core; and the treasury and the collection are the ones the drop recorded when it opened.
- `openChecks_ok`: likewise for an opening. The drop's own account signed, is this program's, of a drop's
  size and not opened before; the prefixes fit and the data is exactly as long as they say; `openStep`
  passed; and the collection is an account of Metaplex Core's that is marked as a collection and has no
  plugins (`Plain`).

**What the instructions write** ([`LeanDrop/VerifyWrites.lean`](LeanDrop/VerifyWrites.lean)). The layers
above, joined to the instructions themselves:

- `claim_ok`: a claim that goes through passed its checks, read the drop's four counts from its account,
  ran `claimStep` on them, and left exactly that function's two results in the account's `minted` and
  `collected`.
- `claim_is_the_model's`: so the counts before and after a claim are one step of the model. Everything
  proven of the model is true of what the instruction leaves on chain.
- `openDrop_ok`, `openDrop_opens`: an opening that goes through passed its checks and left the drop as the
  model's opened drop: its cap and price as given, nothing minted, nothing collected.

These assume only that the first 48 bytes of the drop account's data do not run off the end of the
64-bit address space.

**The NFT's name and URI** ([`LeanDrop/VerifyNames.lean`](LeanDrop/VerifyNames.lean)). The bytes a claim
hands Metaplex Core are built by `createData`, with the number written by `writeDigits`. Of those functions
as lean-svm runs them:

- `writeDigits_spec`: the digits written are exactly `decimal n`, the decimal numeral of the number with
  no leading zeros, and nothing outside its 20-byte buffer changes.
- `decimal_injective`, `decimal_eq_toString`: two different numbers never get the same numeral, so no
  two NFTs of a drop get the same name; and the numeral is the one Lean's own `toString` gives.
- `createData_spec`: the bytes built are exactly `createV1 name uri`, where the name is the drop's name
  prefix followed by the numeral, the URI is its URI prefix, the numeral and `.json`, and `createV1` is
  the layout of Core's `CreateV1`: `[0, 0]`, each string as a 32-bit length and its bytes, then `0` for
  no plugins. They are at most 216 bytes, and building them leaves the drop's account as it was.
- `createData_ok`: building them never fails.

These assume that no address involved runs off the end of the 64-bit address space, that the prefixes'
recorded lengths are within the 32 and 128 bytes an opening allows, and that the buffer being written, the
drop's account and the stack's scratch space do not overlap.

**A claim changes nothing in a drop but its two counts** ([`LeanDrop/VerifyFrame.lean`](LeanDrop/VerifyFrame.lean)).
Between reading a drop's counts and writing them back, a claim calls two other programs: the System
program, to pay the treasury, and Metaplex Core, to create the NFT.

- `payAndMint_keeps_drop`: neither call, nor the stack writes around them, changes a single byte of the
  drop's 352 bytes of data.
- `claim_keeps_the_rest`, `claim_keeps_cap_and_price`: so a claim that goes through leaves everything
  but `minted` and `collected` exactly as it was: the cap, the price, the treasury, the collection, the
  name and URI prefixes and the bump.
- `coreCreateSigned_keeps`: the part about Metaplex Core holds whatever Core does. Nothing is assumed of
  it.

The reason is the runtime's own rule, as lean-svm models it: a called program can write only to the
accounts it is handed, and of each only its balance, owner, length and data, with at most 10,240 bytes of
growth. The drop is handed to neither call, and accounts sit one after another in the input with that
much room between them.

These assume:

- that the System program's transfer behaves as lean-svm models it (`SystemModelled`). A free drop makes
  no such call and needs no such assumption, and `systemModelled_with` shows the assumption leaves Core
  free to do anything;
- that no account's data is over Solana's limit of 10 MiB, that the stack lies below the input with 1,224
  bytes free, and that the input is below 2^48, as on Solana (`Setting`);
- that the prefix lengths recorded in the drop are within the 32 and 128 bytes an opening allows.

**The time to start and the time to stop** ([`LeanDrop/VerifyWindow.lean`](LeanDrop/VerifyWindow.lean), with
additions to the files above).

- `openWindow_ok`, `open_at_some_time`: a drop only opens with times that leave it open at some moment.
  If it has a stop, it starts before it.
- `windowStep_succeeds_iff`, `windowStep_not_started`, `windowStep_stopped`: the program's check of the
  time passes exactly when the drop is open at that time, refuses with error 6003 before the start, and
  with error 6004 at or after the stop.
- `windowRule_ok`: the time checked is the one the clock gives, and asking it writes only 40 bytes of
  stack.
- `claim_was_in_the_window`: a claim that goes through was made while the drop was open. At the time
  Solana's clock gave, the drop had started, if it has a start, and had not stopped, if it has a stop.
- `never_open_after_stop` (the model): once the time has reached a drop's stop, the drop is never open
  again.
- `openDrop_ok`, `claim_keeps_cap_and_price`: an opening records the start and the stop it was given, and
  no claim changes them.

Two things to know about the time. It is the one lean-svm's model of the clock gives the program, which
the proofs take as it is. And Solana's clock is a signed number that the program reads as unsigned: for
any time from 1970 on the two are the same.

**The limit per wallet** ([`LeanDrop/VerifyReceipts.lean`](LeanDrop/VerifyReceipts.lean), with additions to
the files above).

- `never_over_limit`, `attempts_from_zero` (the model): a wallet's count goes up by one on each attempt
  below the limit and never passes it. After `k` attempts it is `k` or the limit, whichever is less.
- `receiptStep_ok`, `receiptStep_at_limit`: the program's own check is one step of that model, and
  refuses with error 6002 at the limit.
- `writeHex_spec`, `isReceiptKey_ok`: the address check, byte for byte. `writeHex` writes the first 16
  bytes of the drop's address as 32 lower-case hexadecimal digits, and if `isReceiptKey` says yes then the
  receipt's address is the SHA-256, as lean-svm defines it, of the buyer's address, that seed and the
  program's address: how the System program derives a `create_with_seed` address.
- `receiptCount_ok`: a receipt that passes is writable, this program's, 8 bytes, and at that address
  (`ReceiptChecked`).
- `claim_counts_the_wallet`, `claim_adds_one_to_the_receipt`: a claim that goes through on a drop with no
  limit had eight accounts. On a drop with a limit it had nine, the ninth was the buyer's receipt for that
  drop, its count was below the limit, and the claim left exactly one more in it.
- `openDrop_ok`, `claim_keeps_cap_and_price`: an opening records the limit it was given, and no claim
  changes it.

These assume, beyond what the layers above do, that the addresses hashed are not in the 112 bytes of stack
the check uses. They are in the instruction's input, which Solana puts well above the stack.

**Not proven, and tested instead:**

- That only the buyer can make their receipt, and that there is one for a wallet and a drop. That rests on
  SHA-256 and on the System program's rules for `create_with_seed` addresses.

- That the account checks are enough. Each is proven to do what it says; that no misuse gets past them is
  a claim about every possible misuse, which these theorems do not make. The tests try the ones we know.
- That the opening's check of the collection's update authority computes the hash it should
  (`isDropAuthority`). The tests cover it, with the right address, a wrong bump and other authorities.
- That SOL and NFTs really move. The System program and Metaplex Core are trusted, and lean-svm's proof
  model has no description of Core.
- That Metaplex Core reads those bytes as this repository does. `createV1` is our reading of Core's
  source; the tests read every NFT back from Core's account and compare its name and URI.
- That lean-svm's model of the runtime is the validator's: what a called program may write, and what the
  System program's transfer does. The theorems about a claim's calls are about that model.
- The compilation to sBPF. lean-svm validates its own translation, and `make diff` (below) tests it. See
  [What the compiler is trusted for](#what-the-compiler-is-trusted-for).

## Tests

`make test` runs `build/lean_drop.so` in [LiteSVM](https://github.com/LiteSVM/litesvm) (Agave's runtime)
beside the real Metaplex Core program, as it is on mainnet: 112 checks.

The runtime is given the features active on mainnet: LiteSVM's own list of them, made on 2026-10-26, and
the two activated since, which change how a program's memory is mapped and checked
(`virtual_address_space_adjustments` and `account_data_direct_mapping`, live on mainnet from slots
473,472,000 and 473,904,000). A new feature on mainnet has to be added by hand
(`SINCE_LITESVM` in [`tests/src/main.rs`](tests/src/main.rs)).

- **A simple drop**: three NFTs at 0.1 SOL. Each claim's NFT is read back from Core's account: its owner,
  collection, name and URI, what it cost its buyer, what the treasury received, and what the drop and the
  collection count. The fourth claim is refused, and so is minting into the collection around the drop.
- **Names and numbers**: a free drop of twelve, the longest name and URI there can be with a number of
  twenty digits, and a drop with no prefixes.
- **Collections someone else could mint into**: a collection with an `UpdateDelegate` plugin naming its
  creator as a delegate, one whose `UpdateDelegate` authority is the creator, one the creator kept as
  update authority with the drop's authority as delegate, and one with a `Royalties` plugin. No drop opens
  on any of them. And what Core allows on the first: its delegate mints into it directly.
- **A start and a stop**: a drop that starts in 100 seconds and stops in 200. Claims before the start
  and a second before it are refused, one at the start and one a second before the stop go through, and
  one at the stop and one long after are refused. A drop with only a start, one with only a stop, and
  openings refused because the stop is not after the start. The tests set the chain's clock.
- **A limit per wallet**: a drop of ten with two to a wallet. A wallet's first claim makes its receipt, its
  second goes through, its third is refused and costs nothing, and another wallet is not held to its
  count. Refused: a claim before the receipt exists, without it, with another wallet's, with the wallet's
  own for another drop, with an account of the program's at no receipt's address, with a receipt that is
  not writable or of the wrong size, and with a receipt on a drop that has no limit. A receipt whose
  address someone sent a lamport to first is made in three steps and then works.
- **Who can change a claimed NFT**: a known limit. The collection's own keypair renames a buyer's NFT;
  a stranger cannot.
- **What must be refused**: a drop of nothing, a sale that does not fit in 64 bits, prefixes too long, an
  opening without the drop's signature, a second opening, a collection that is not Core's or is an asset;
  claims that pay someone else, name another collection, another drop's authority or a fake Core or system
  program, a buyer who did not sign or cannot pay, an asset address already in use, a drop never opened;
  and openings on a collection whose update authority is another drop's or still its creator's, or with
  the wrong bump.
- **1,500 random claims** on six drops by five buyers, past the point all are sold out. After each: the
  drop's counts, the treasury's balance, the collection's count and the NFT itself agree.

### The compiled program beside the Lean definition

Every theorem here is about the program as a Lean definition. What runs on chain is the sBPF lean-svm
compiled it to, and no theorem says the two agree. `make diff` tests exactly that.

lean-svm's `SolanaM` has a meaning in Lean itself, the one the proofs are about, and Lean can run it.
[`Model.lean`](Model.lean) does: it takes the input a validator would hand the program and runs
`LeanDrop.entrypoint` on it as Lean. [`tests/src/diff.rs`](tests/src/diff.rs) makes random instructions,
a third as they should be and the rest with one or two things done to them (an account replaced, a flag
flipped, an account named twice, one left out or added, the data changed), gives each to
`build/lean_drop.so` in LiteSVM and to the Lean definition, and compares:

- the return code, on every instruction the program accepts or refuses;
- after one that goes through, every byte of the drop's account and every account's lamports;
- for a claim, the bytes the Lean side sent to Metaplex Core against the name and URI of the NFT the real
  Core made.

On 20,000 instructions, tried at ten different times around the drops' starts and stops, the two agreed
on every one: 1,628 went through with the same result and 17,587 were refused with the same error. The
other 785 failed inside the System program or Core or at the
runtime's checks on a call, which the Lean side does not have, and there it is only checked that the Lean
side got as far as the call. Breaking the Lean side on purpose in three ways (another error code, a count
off by one, a letter of the URI) was caught each time. `make diff N=20000` runs as many as asked for;
3,000 take about 15 seconds.

This is a test, not a proof: it says the compiled program did what the Lean says on the instructions
tried.

### What the compiler is trusted for

Every theorem is about the Lean source, and lean-svm turns that source into the program. lean-svm is
young, and it has compiled two kinds of Lean wrongly without saying so:

- **A value that is one thing or another with something inside it**, such as an `Option`, handed on
  through a branch. The commit this repository pinned at first kept only which it was and lost what was
  inside. The commit pinned now refuses to compile it.
- **Arithmetic on `Nat`.** Lean's `Nat` has no largest number, and lean-svm compiles its addition and
  multiplication to 64-bit ones that wrap around. It still does.

Both were found by [LEMMA](https://github.com/DosukaSOL/LEMMA), a fork of lean-svm, and pointed out to us
by a review. The program has never used either: it is written with `UInt64` and its like and with
`SolanaM` results. `make audit` ([`scripts/audit.py`](scripts/audit.py)) fails if that changes, and CI
runs it before anything else. `make diff` is what would catch a wrong compilation that nobody knows of
yet.

## Build

```sh
make            # build/lean_drop.so, after checking every proof
make fixtures   # Metaplex Core from mainnet, for the tests
make test       # the LiteSVM checks (Rust)
make proofs     # what each theorem rests on
make audit      # that the program keeps to what lean-svm compiles faithfully
make diff       # the compiled program beside the Lean definition, on 3,000 random instructions
make onchain PROGRAM=<address>   # is that program this commit's build?
```

Needs Lean 4.36 through [elan](https://github.com/leanprover/elan) (lean-svm is fetched by Lake), and for
the tests Rust and Python 3 (`make fixtures` downloads Metaplex Core from a mainnet RPC node). Deploying,
and `make onchain`, need the Solana CLI 4.x, the first to know sBPF v3.

## Is a deployed program this source?

The proofs are about this source. To check that a program on chain was built from it:

```sh
make onchain PROGRAM=<address> URL=devnet    # or mainnet-beta, or an RPC URL
```

It builds `build/lean_drop.so` from the commit checked out (which checks every proof), dumps what runs at
that address and compares the two byte for byte. A program's account can be larger than its code, so the
bytes past the build must all be zero. It answers "the same program" or "a different program", and fails
on the second.

That only means something if a commit gives the same bytes on every machine. CI
([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) builds on Linux and on macOS on every push and
fails unless the two builds are identical. It also runs every proof, refuses a `sorry`, and on Linux runs
`make test` and `make diff`.

What this does not show is that the bytes do what the source says: that is the compiler's part, which is
listed above as not proven and which `make diff` tests.

## Limits

- The collection's update authority is the drop's authority for good: after the drop, nobody can edit the
  collection or add plugins to it.
- **Whoever created the collection can change a claimed NFT.** Core takes the update authority of an NFT
  in a collection to be the collection's own address, and a collection signs its own creation, so its
  creator holds that key. With it they can change an NFT's name and URI or take it out of the collection.
  They cannot transfer or burn it. The tests show this against the real Core (`after_the_claim`).
- A collection can come to a drop with NFTs already in it: an opening does not look at its counts.
- The collection can have no plugins, not even one that lets nobody mint, such as royalties. A drop's
  collection cannot carry collection-level royalties yet.
- No allowlist, one NFT per claim.
- A limit per wallet is per wallet. Someone with many wallets has that many limits.
- A wallet that makes its receipt the wrong size cannot claim from that drop: no one can resize or close
  a receipt.
- The buyer cannot also be the treasury, and the treasury must be an account that already exists if the
  price is below an account's minimum rent.
- Nothing stops what happens to a collection after its drop opened from outside this program, if Core
  ever lets someone other than the update authority or an `UpdateDelegate` add a plugin or mint. Core is
  an upgradeable program.

## Credits

Built on [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko. The shape of the
program, its proofs and its tests follows [Lean AMM](https://github.com/MidTermDev/lean-amm). Apache-2.0: see
[LICENSE](LICENSE) and [NOTICE](NOTICE).
