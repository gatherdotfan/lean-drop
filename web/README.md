# Lean Drop: the web app

A self-service launchpad on top of the [contract](../contract): someone uploads one image, fills in a
few fields, and gets a drop of NFTs of that image with a link to share. This file says what the first
version is. It runs on your own machine against Solana devnet (`npm run dev`); it is not published
anywhere yet.

## What the first version is

- **Network:** Solana devnet only, with a banner that says so. No real money anywhere.
- **Name and look:** "Lean Drop", its own simple, neutral design. A short section says what is proven
  about the contract and links to the repository.
- **No fee.** The whole price of every NFT goes to the creator. The contract is used as it is.
- **No database and no server-side state.** Everything the app shows is read from the chain and from
  permanent storage.

## Pages

1. **Create a drop**, in five numbered steps, with the first NFT's print beside every step (on a phone,
   a strip above the step that opens into the full print). A step indicator shows where you are, what
   is done and what is left; a done step can be gone back to, and Next says what is missing until the
   step is complete.
   1. **Picture**: one image, chosen or dropped in.
   2. **Name and description**: the NFTs are named with the name and their number ("Name #7"), and
      the collection takes the name; the description is optional.
   3. **How many and the price**: the supply, and the price of one in SOL (0 for a free drop).
   4. **Extras**, all optional and skippable: split the price with up to three more wallets, sell in
      up to three phases at their own prices, and limits (how many one wallet may claim, when claims
      start and stop).
   5. **Review and create**: everything in plain words, each with a way back to its step, the total if
      every one sells, and what creating costs. Only here is a wallet asked for: the page checks it
      holds enough devnet SOL, then stores the picture and one small metadata file on Arweave and asks
      the wallet to approve one transaction that creates the drop. It ends on the drop's page with a
      link to share.

   The draft, picture included, is kept in the browser (`localStorage`) until the drop is created or
   discarded ("Start over"), so a reload or a closed tab loses nothing; nothing leaves the machine before
   "Create the drop". If the wallet refuses or the network fails, the page stays on the review with the
   draft, and the files already stored on Arweave are kept with it, so trying again does not store
   them twice.
2. **A drop's page** (`/d/<drop address>`), which is the link buyers open. It shows the image, the name,
   the price, how many are left, when claims open or close, the per-wallet limit, and a mint button
   with a choice of how many to mint at once, one to five (no more than are left or than one wallet may
   have). One transaction mints them all, numbered one after another, or none. A drop that sells in
   phases shows the phase it is in and its price, when the next starts and at what price, and every
   phase in its facts.
   It says plainly that the creator can take control of the collection once the drop is over.
3. **My drops.** The drops the connected wallet created, each with how many were minted and how much
   was collected, and a "take back the collection" button once a drop is sold out or past its end.

Not in the first version: allowlists, royalties, a public gallery of all drops, mainnet.

## How it uses the contract

| In the app | In the contract |
|---|---|
| Create | `OpenDrop`, in one transaction with the creation of the drop's account. The treasury and the creator are both the connected wallet. "Sell in phases" adds up to two later phases, each from its own start at its own price. No allowlist, no royalties. |
| Mint | `Claim`, with a new keypair made in the browser for each NFT it mints: the first in the claim's sixth account, the others after all its other accounts. On a drop with a per-wallet limit, the buyer's receipt account is created first, in the same transaction, if it does not exist. |
| Take back the collection | `HandBack`, offered when the drop has minted its cap or its end time has passed. |
| A drop's numbers | Read from the drop's 560-byte account: cap, price, minted, collected, limit, start, stop, the wallets the price is split among, and the phases. |
| My drops | The program's accounts whose recorded creator is the connected wallet. |

The NFT a claim makes is named with the drop's name prefix and its number, and its metadata address is
the URI prefix, the number and `.json`.

## Storage

A drop's picture and its metadata are stored on **Arweave**, for good, even though the drop itself is
on devnet. They go through Turbo (by ar.io / ArDrive), which stores any file of up to 105 KiB without
charge ([`lib/storage.ts`](lib/storage.ts)):

- **The picture, once.** A picture over 100 KB is redrawn smaller in the browser until it fits
  ([`lib/image.ts`](lib/image.ts)), so storing it costs nothing.
- **One metadata file for the whole drop**: the name, the description and the picture's address.
  Every NFT of the drop points at this same file. The drop's URI prefix is
  `https://arweave.net/<file>?n=`, so NFT number 7 has the address `https://arweave.net/<file>?n=7.json`,
  and a gateway answers that with the file whatever the number, since it does not look past the `?`.
  So the file says "Name" and not "Name #7": the number is in each NFT's own name on chain.
- **Signed by a throwaway key.** Each upload is a signed data item, built with the browser's own
  cryptography. The key is made for the one drop and thrown away, so the creator's wallet is asked to
  approve only the transaction that creates the drop.

What to know about it:

- **It is public and permanent.** A picture, a name and a description stored this way cannot be
  removed, and the create page says so before anything is sent.
- **It takes a few minutes to show.** `arweave.net` serves a new file about five minutes after it is
  stored. Until then the creator's browser shows its own copy, and anyone else sees a note that the
  picture is on its way.
- **It rests on Turbo's free tier**: 105 KiB a file and 10 MiB a key at the time of writing. If that
  changed, creating a drop would need a paid upload or another store.

## Built with

Next.js and TypeScript, wallets through the Wallet Standard (`@solana/kit-plugin-wallet`), and
`@solana/kit`. No database and no server-side state. The typefaces (Bricolage Grotesque, Atkinson Hyperlegible Next and JetBrains Mono) are served by the app itself.

```sh
npm install
npm run dev          # http://localhost:3000, against devnet
npm run build
```

A wallet set to devnet is needed to create or mint, with a little devnet SOL from
[the faucet](https://faucet.solana.com). Before it stores anything on Arweave or asks the wallet to sign,
the app checks that the wallet holds enough for what it is about to do (a drop's account and
collection, or a mint's price and NFT), and says how much it holds and how much is needed if it does
not: a transaction the wallet cannot pay for otherwise fails in simulation with a message that does not
say why.

## The client library

[`lib/lean-drop.ts`](lib/lean-drop.ts) is the contract from the client's side, written from the layout
in the contract's source and depending on `@solana/kit` alone, so it runs in the browser and in Node:

- the instructions: opening a drop (with the creation of its account), claiming (with the creation of
  the buyer's receipt on a drop with a per-wallet limit), and taking the collection back;
- the addresses that go with a drop: its authority, its collection, a wallet's receipt;
- reading a drop's account, an NFT and a collection as Core keeps them;
- the program's own errors, by number, in plain words.

[`scripts/e2e.ts`](scripts/e2e.ts) runs it against the program itself and checks every result: it
opens a drop of two with a price, has a buyer and then the drop's own treasury claim, is refused a
third claim, hands the collection back to its creator and to nobody else, and then opens a free drop
with one to a wallet, claims once and is refused the second.

```sh
npm install
npm run typecheck
npm run e2e:local     # in LiteSVM, with the contract's build beside the real Metaplex Core
npm run e2e:devnet    # on devnet, against the deployed program (spends a little devnet SOL)
```

`e2e:local` needs `contract/build/lean_drop.so` and `contract/tests/fixtures/mpl_core.so`, which
`make test` in `contract/` makes; CI runs it after the contract's own tests. `e2e:devnet` pays with
`keys/devnet-deployer.json`, which is not in the repository. It was run on 2026-12-01 against
`WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk`: 15 of 15 checks passed, the first drops this program
opened and the first NFTs it minted on a real cluster.

## What has to exist first

- The contract deployed on devnet, and its address in the app's configuration. It is, at
  `WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk` (see [the contract's README](../contract/README.md#on-devnet)).
- Metaplex Core on devnet, which is there, at the same address as on mainnet.
