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
- **No admin.** Nothing about a drop can be changed after it opens. Only claims can mint into its
  collection.
- **Small.** 7 KB of sBPF, no heap allocation. A claim costs about 14,700 compute units, nearly all of it
  Metaplex Core's.

> **Experimental and unaudited.** This is a learning project. lean-svm describes itself as for
> educational and research use only, and this program has been tested locally (below) but never audited
> and never run on mainnet. Do not put real funds through it.

## The program

[`LeanDrop/Program.lean`](LeanDrop/Program.lean) has two instructions:

| | | accounts |
|---|---|---|
| 0 | **OpenDrop** `bump, nameLen, uriLen, cap, price, name, uri` | drop (signer), treasury, collection |
| 1 | **Claim** | buyer (signer), drop, authority, treasury, collection, asset (signer), system program, Metaplex Core |

A drop is a 272-byte account of the program (its layout is in the file's header), created by whoever
opens it as a new keypair. Its authority is the address `["auth", drop, bump]` of the program.

To set a drop up:

1. Work out the drop's authority from the address the drop will have.
2. Create a Metaplex Core collection whose **update authority is that authority**. Core lets only a
   collection's update authority mint into it, and only this program can sign for that address.
3. Create the drop's account and send OpenDrop, in one transaction.

A claim mints NFT number `minted + 1`. Its name is the drop's name prefix followed by the number
(`"Lean Ape #"` gives `Lean Ape #7`), and its URI is the URI prefix, the number and `.json`
(`https://example.com/apes/7.json`). The buyer signs with a new keypair for the asset, and pays the price
to the treasury plus the asset's rent and Core's fee (about 0.0027 SOL in the tests).

### The call into Metaplex Core

lean-svm ships helpers for the System and Token programs only. `coreCreateSigned` in
[`LeanDrop/Program.lean`](LeanDrop/Program.lean) is the same kind of helper for Core's `CreateV1`: it
lays the instruction, its eight accounts and the authority's signer seeds out on the stack and calls
`sol_invoke_signed_c`. The instruction's data, built in `claim`, is `[0, 0, name, uri, 0]`: CreateV1, data
kept in the account, the two strings each as a 32-bit length and its bytes, and no plugins. The two
accounts a drop leaves out (the update authority, since the asset takes its collection's, and the log
wrapper) are passed as Core's own address, which is how Core reads an absent account.

## What is proven

Two layers, both checked by Lean's kernel, with no `sorry` and no axiom of our own (`make proofs` prints
what each theorem rests on: Lean's `propext`, `Quot.sound` and `Classical.choice` at most).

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

**Not proven, and tested instead:**

- The account checks: which accounts an instruction accepts.
- That SOL and NFTs really move. The System program and Metaplex Core are trusted, and lean-svm's proof
  model has no description of Core.
- The NFT's name and URI: the decimal digits and the bytes handed to Core.
- That `claim` passes `claimStep`'s results on unchanged, which is by reading the code.
- The compilation to sBPF. lean-svm validates its own translation.

## Tests

`make test` runs `build/lean_drop.so` in [LiteSVM](https://github.com/LiteSVM/litesvm) (Agave's runtime)
beside the real Metaplex Core program, dumped from mainnet: 67 checks.

- **A simple drop**: three NFTs at 0.1 SOL. Each claim's NFT is read back from Core's account: its owner,
  collection, name and URI, what it cost its buyer, what the treasury received, and what the drop and the
  collection count. The fourth claim is refused, and so is minting into the collection around the drop.
- **Names and numbers**: a free drop of twelve, the longest name and URI there can be with a number of
  twenty digits, and a drop with no prefixes.
- **What must be refused**: a drop of nothing, a sale that does not fit in 64 bits, prefixes too long, an
  opening without the drop's signature, a second opening, a collection that is not Core's or is an asset;
  claims that pay someone else, name another collection, another drop's authority or a fake Core or system
  program, a buyer who did not sign or cannot pay, an asset address already in use, a drop never opened,
  and drops opened on a collection they have no authority over.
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

On 20,000 instructions the two agreed on every one: 1,858 went through with the same result and 17,269
were refused with the same error. The other 873 failed inside the System program or Core or at the
runtime's checks on a call, which the Lean side does not have, and there it is only checked that the Lean
side got as far as the call. Breaking the Lean side on purpose in three ways (another error code, a count
off by one, a letter of the URI) was caught each time. `make diff N=20000` runs as many as asked for;
3,000 take about 15 seconds.

This is a test, not a proof: it says the compiled program did what the Lean says on the instructions
tried.

## Build

```sh
make            # build/lean_drop.so, after checking every proof
make fixtures   # Metaplex Core from mainnet, for the tests (Solana CLI)
make test       # the LiteSVM checks (Rust)
make proofs     # what each theorem rests on
make diff       # the compiled program beside the Lean definition, on 3,000 random instructions
make onchain PROGRAM=<address>   # is that program this commit's build?
```

Needs Lean 4.36 through [elan](https://github.com/leanprover/elan) (lean-svm is fetched by Lake), Rust,
and the Solana CLI for `make fixtures`. Deploying needs the Solana CLI 4.x, the first to know sBPF v3.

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
fails unless the two builds are identical. It also runs every proof and refuses a `sorry`.

What this does not show is that the bytes do what the source says: that is the compiler's part, which is
listed above as not proven and which `make diff` tests.

## Limits

- The collection's update authority is the drop's authority for good: after the drop, nobody can edit the
  collection or add plugins to it. Set royalties and the like when the collection is created.
- No start time, no allowlist, no limit per wallet, one NFT per claim.
- The buyer cannot also be the treasury, and the treasury must be an account that already exists if the
  price is below an account's minimum rent.
- A drop opened with the wrong bump, or on a collection it has no authority over, opens and then mints
  nothing. No funds are at risk, since a claim that cannot mint does not take the price.

## Credits

Built on [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko. The shape of the
program, its proofs and its tests follows [Lean AMM](https://github.com/MidTermDev/lean-amm). Apache-2.0: see
[LICENSE](LICENSE) and [NOTICE](NOTICE).
