# Lean Drop

A fixed-price drop of [Metaplex Core](https://developers.metaplex.com/core) NFTs on Solana, whose
on-chain program is **written in Lean 4**, compiled to sBPF by
[lean-svm](https://github.com/aeyakovenko/lean-svm), and comes with machine-checked proofs of what it
does.

| | |
|---|---|
| [`contract/`](contract) | The program, its proofs, its tests and the tools around them. Start with [contract/README.md](contract/README.md): what the program does, what is proven about it and what is not, how it is tested, how to build it and how to check a deployed copy against this source. |
| [`web/`](web) | A self-service launchpad on top of the contract: upload one image, up to a hundred drawn at random, or the designs of a pack drop, and get a drop of NFTs and a link to share. It runs on your own machine against devnet. [web/README.md](web/README.md) says what it does and how it uses the contract. |

## In short

- Whoever opens a drop sets how many NFTs it will ever mint, what each costs, when it runs and how many
  one wallet may take. Anyone can then claim: they pay the price and get the next numbered NFT.
- Nothing about a drop can be changed after it opens, and there is no admin.
- Lean's kernel checks, among much else, that over any sequence of instructions a drop never mints
  more than its cap, numbers its NFTs 1, 2, 3, … with none twice, and that the NFT a claim leaves is
  exactly the one asked for, whatever the program at Metaplex Core's address does.
- A drop can instead have up to 100 pictures, each NFT drawn among them as it is minted. Its proofs
  are partial so far, and its draw is not secret: on mainnet a bot could choose its picture
  ([contract/README.md](contract/README.md#random-pictures) says how, and what is proven).
- Or it can sell **packs**: tradable NFTs of 1 to 5 cards each, drawn from up to 100 designs when the
  holder opens the pack. A pack drop never hands its collection back, so every pack can always be
  opened ([contract/README.md](contract/README.md#pack-drops)).

> **Experimental and unaudited.** lean-svm describes itself as for educational and research use only.
> This program has been tested and is deployed on devnet
> (`WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk`), but it has never been audited and never run on
> mainnet. Do not put real funds through it.

## Build and check

Everything is run from `contract/`:

```sh
cd contract
make            # the program, after checking every proof
make test       # the tests, beside the real Metaplex Core
make proofs     # what each theorem rests on
```

CI ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) does the same on Linux and macOS on every
push and fails unless both machines build byte-identical programs.

Apache-2.0: see [LICENSE](LICENSE) and [NOTICE](NOTICE).
