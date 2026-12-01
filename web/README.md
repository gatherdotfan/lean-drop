# Lean Drop: the web app

A self-service launchpad on top of the [contract](../contract): someone uploads one image, fills in a
few fields, and gets a drop of NFTs of that image with a link to share. The pages are not built yet:
this file is the agreed specification for the first version. What exists is the piece every page will
sit on, the [client library](#the-client-library), and it has been run against the program on devnet.

## What the first version is

- **Network:** Solana devnet only, with a banner that says so. No real money anywhere.
- **Name and look:** "Lean Drop", its own simple, neutral design. A short section says what is proven
  about the contract and links to the repository.
- **No fee.** The whole price of every NFT goes to the creator. The contract is used as it is.
- **No database and no server-side state.** Everything the app shows is read from the chain and from
  permanent storage.

## Pages

1. **Create a drop.** The creator connects a wallet, uploads an image, and enters:
   - the collection's name and the NFTs' name (the NFTs are named with the name and their number,
     "Name #7");
   - how many NFTs (1 to 1,000 in the app; the contract allows far more);
   - the price of one, in SOL (0 for a free drop);
   - optionally, how many one wallet may claim;
   - optionally, when claims start and when they stop.

   On "Create", the app uploads the image and one metadata file per NFT to permanent storage, then asks
   the wallet to approve one transaction that creates the drop. It ends on the drop's page with a link
   to share.
2. **A drop's page** (`/d/<drop address>`), which is the link buyers open. It shows the image, the name,
   the price, how many are left, when claims open or close, the per-wallet limit, and a mint button.
   It says plainly that the creator can take control of the collection once the drop is over.
3. **My drops.** The drops the connected wallet created, each with how many were minted and how much
   was collected, and a "take back the collection" button once a drop is sold out or past its end.

Not in the first version: allowlists, royalties, a public gallery of all drops, mainnet.

## How it uses the contract

| In the app | In the contract |
|---|---|
| Create | `OpenDrop`, in one transaction with the creation of the drop's account. The treasury and the creator are both the connected wallet. No allowlist, no royalties. |
| Mint | `Claim`, with a new keypair for the NFT made in the browser. On a drop with a per-wallet limit, the buyer's receipt account is created first, in the same transaction, if it does not exist. |
| Take back the collection | `HandBack`, offered when the drop has minted its cap or its end time has passed. |
| A drop's numbers | Read from the drop's 352-byte account: cap, price, minted, collected, limit, start, stop. |
| My drops | The program's accounts whose recorded creator is the connected wallet. |

The NFT a claim makes is named with the drop's name prefix and its number, and its metadata address is
the URI prefix, the number and `.json`. So the app's upload must put file `7.json` under one folder
whose address is the URI prefix.

## Storage

The image and the metadata go to Arweave through Irys, paid by the creator's wallet at creation:

- the image once;
- a folder with `1.json` to `N.json`, each naming the NFT ("Name #7"), pointing at the image and at
  the collection;
- a `collection.json` for the collection itself.

The folder's address ends up as the drop's URI prefix, and the prefixes are fixed for good at the
opening. That is why a drop is capped at 1,000 NFTs in the app: one small file each has to be uploaded
before the drop can open.

On devnet, Irys's devnet node is used, whose uploads are free of real cost and are not kept forever.
The banner says so.

## Built with

Next.js and TypeScript, the standard wallet adapters, and `@solana/kit`. The instruction encoders and
the account decoder for the contract live in one small module, written from the layout in
[`contract/LeanDrop/Program.lean`](../contract/LeanDrop/Program.lean) and checked against the
contract's own tests.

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
