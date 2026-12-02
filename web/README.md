# Lean Drop: the web app

A self-service launchpad on top of the [contract](../contract): someone uploads one image (or up to a
hundred, drawn at random, or the designs of the cards in sealed packs), fills in a few fields, and gets
a drop of NFTs with a link to share. This file says what the first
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
   1. **Picture**: one image, chosen or dropped in; or **several, drawn at random** (see
      [Random pictures](#random-pictures)): up to 100 images, added several at a time, each with its own
      name and supply, its chance beside it, moved up or down and removed (with an undo); or **packs**
      (see [Pack drops](#pack-drops)): how many cards a pack has, 1 to 5, and the card designs, added and
      edited as random pictures are. This step is then called "Cards".
   2. **Name and description**: the NFTs are named with the name and their number ("Name #7"), and
      the collection takes the name; the description is optional.
   3. **How many and the price**: the supply, and the price of one in SOL (0 for a free drop). For a
      drop of several pictures the supply is the sum of the pictures' supplies, shown here and changed
      on step 1. For a drop of packs it is the number of packs, and the designs' supplies must add up
      to the packs times the cards in a pack: the step shows that sum beside the designs', says what is
      off if they differ, and offers the number of packs that makes them agree.
   4. **Extras**, all optional and skippable: split the price with up to three more wallets, sell in
      up to three phases at their own prices, and limits (how many one wallet may claim, when claims
      start and stop).
   5. **Review and create**: everything in plain words, each with a way back to its step, the total if
      every one sells, and what creating costs. Only here is a wallet asked for: the page checks it
      holds enough devnet SOL, then stores the picture and one small metadata file on Arweave and asks
      the wallet to approve one transaction that creates the drop. It ends on the drop's page with a
      link to share.

   The draft, picture included, is kept in the browser (`localStorage`; the pictures of a drop of
   several in IndexedDB, which holds a hundred of them) until the drop is created or discarded
   ("Start over"), so a reload or a closed tab loses nothing; nothing leaves the machine before
   "Create the drop". If the wallet refuses or the network fails, the page stays on the review with the
   draft, and the files already stored on Arweave are kept with it, so trying again does not store
   them twice.
2. **A drop's page** (`/d/<drop address>`), which is the link buyers open. It shows the image, the name,
   the price, how many are left, when claims open or close, the per-wallet limit, and a mint button
   with a choice of how many to mint at once, one to five (no more than are left or than one wallet may
   have). One transaction mints them all, numbered one after another, or none. A drop that sells in
   phases shows the phase it is in and its price, when the next starts and at what price, and every
   phase in its facts.
   It says plainly that the creator can take control of the collection once the drop is over. A drop
   of packs' page sells packs instead, and lists the connected wallet's sealed packs, each with a
   button that opens it (see [Pack drops](#pack-drops)).
3. **My drops.** The drops the connected wallet created, each with how many were minted and how much
   was collected, and a "take back the collection" button on the drop's page once a drop is sold out or
   past its end. A drop of packs shows how many packs were sold and how many opened, and offers no
   take-back: there is none.

Not in the first version: allowlists, royalties, a public gallery of all drops, mainnet.

## Random pictures

A drop can have up to 100 pictures instead of one. Each has a name (up to 32 bytes) and a supply, and
the drop mints as many as the supplies add up to. Each NFT is drawn when it is minted, among the
pictures with any left, weighted by what each has left: a picture with 3 left is three times as likely
as one with 1 left. It is named after its picture and its number in the drop ("Gold #14"), and its
metadata is its picture's. The create page shows each picture's chance as its supply over the total;
the drop's page shows every picture with what it has left, its chance now (what it has left over what
all have left), and a sold-out stamp on a picture that has none left. A mint of several says which
picture each NFT drew, as read back from the NFTs themselves.

**Creating one** stores the pictures and their metadata (see [Storage](#storage)), then asks the
wallet to approve the opening, a transaction that creates the drop's account, its pictures account
and the drop, and then to approve **loading** the pictures into the drop: each picture's name and
supply, in order, in batches of as many as fit in one transaction (about 25 with the longest names,
all 100 with short ones). If the wallet can sign several transactions at once (the Wallet Standard's
`solana:signTransaction` takes several), it is asked once for all the batches, which are then sent one
after another; otherwise it is asked once a batch, and the create page says which ("batch 2 of 4").

**Until every picture is loaded the drop takes no mints** (the contract's error 6009), and its page
says so ("Loading pictures: 50 of 100"). If loading stops part way, because the wallet refused or the
network failed, the batches that landed stay; nothing is stored again. The wallet that created the
drop finishes loading from the create page, which keeps the drop in the draft, or from the drop's
page, which offers it a "Finish loading" button. The list of pictures comes from this browser, or,
from another one, from the collection's metadata on Arweave, which lists every picture with its
supply; only the wallet that opened the drop can load it, and the contract checks the supplies add up.

**A mint must be alone in its transaction.** On a drop of random pictures the contract refuses a claim
(error 6010) whose transaction holds an instruction of any program but this one, the System program
and Compute Budget, or that another program calls. That keeps anyone from wrapping a mint in a program
that undoes it when the draw does not suit them. Some wallets add instructions of their own to every
transaction they sign, as a guard; with such a wallet the mint is refused, and the page says plainly
that the wallet added instructions, that nothing was minted or paid, and to turn that protection off
or use another wallet.

**The draw is not secret.** It is the SHA-256 of the most recent slot hash, the drop's address and the
count minted before it: data on the chain, which the buyer cannot choose but can see. On mainnet, a
bot that sends its mints through Jito bundles could wait for a slot whose draw suits it, and so choose
its picture. That is accepted for now: the app runs on devnet only.

The contract's proofs of random pictures cover only part of it so far (the loading, the draw, and the
checks every mint passes; see the contract's README). A drop of random pictures' page says so and lists
those theorems instead of the ones a drop of one picture has.

## Pack drops

A drop can sell **packs** instead of NFTs claimed directly. A pack is an NFT like any other, in the drop's
collection, which its holder can keep, send or sell. Whoever holds one can **open** it, at any time, for
good: the pack is burned, and its cards are minted to the holder in the same collection. Each pack has the
same number of cards, 1 to 5, set by the creator. The cards are drawn from up to 100 **designs**, each with
a name and a supply, as [random pictures](#random-pictures) are, but when the pack is opened rather than
when it is bought: a design with 3 left is three times as likely as one with 1 left. The designs' supplies
add up to the packs times the cards in a pack, so every card of every pack has one. The drop's supply is
the number of packs; its price, split, phases and limit per wallet (which counts packs) are as on any drop,
and one claim buys up to five packs.

A pack is named after the drop, "Pack" and its number ("Medals Pack #3"). A card is named after its design
and its number among all the drop's cards ("Gold #5"), and its metadata is its design's.

**The pack's picture is drawn by the app**, not uploaded: a sealed foil wrapper with the drop's name, how
many cards it holds and, through a window, the first three designs in halftone
([`lib/pack-art.ts`](lib/pack-art.ts)). The browser draws it on a canvas as a PNG under 100 KB. The create
page shows it as the steps are filled in, the same picture is stored for the packs, and the drop's page
shows the stored one.

**Its collection is never handed back.** A drop of packs names no creator, so nobody, the creator
included, can ever change a pack or a card, and every pack can always be opened. The create page says so
on its review, before anything is stored or signed, and neither the drop's page nor My drops offers a
take-back.

**Opening a pack** is done on the drop's page, under "Your packs": the sealed packs of the drop the
connected wallet holds, each with an Open button. They are found two ways, both used: Core's accounts
asked of the cluster with `getProgramAccounts` and two filters, the owner at byte 1 and the collection at
byte 34 (devnet's public server answered that in about a quarter of a second on 2026-12-02), which also
finds packs bought in another browser or sent to the wallet; and the packs this browser bought, kept in
`localStorage`, read one by one, in case the server refuses that call. Each is kept only if Core holds it
as a pack of this drop, by its URI, owned by the wallet now.

**Whoever opens a pack pays for its cards**: each card's rent and Metaplex Core's fee of 0.0015 SOL, and
the network's fee for the holder's and each card's signature. They get back the pack's rent, all but the
rent of one byte, which Core keeps in the burned pack's account with its fee. On devnet on 2026-12-02 that
came to about 0.002 SOL a card. The page shows what an opening costs, worked out from what the cluster asks
for rent and the drop's longest names, before the wallet is asked, and says what opening will cost before a
pack is bought.

**The opening is alone in its transaction**, with only Compute Budget's instructions beside it, as a mint
of random pictures is: the contract refuses it otherwise (error 6010). A wallet that adds instructions of
its own is told so plainly, and that the pack is still sealed. A pack sent to another wallet opens for that
wallet only: the one that sent it is told it no longer holds it. Then the page **reveals the cards**, read
back from the NFTs themselves: the wrapper tears along its perforation, and the cards are dealt out of it
and turned over one after another. With reduced motion asked for, the cards are simply there, face up.

**A claim of packs** may share its transaction with anything (no draw is made then), and is refused only
until every design is loaded (6009), which goes exactly as for random pictures: in batches, with "Finish
loading" on the create page or the drop's page.

**On mainnet, a holder can choose their cards.** A card is drawn when its pack is opened, from the most
recent slot hash, the drop's address and the count of cards minted before it: data on the chain, which
the holder cannot change but can see. A pack has no deadline, so its holder, or a bot that sends its
openings through Jito bundles, can wait for a slot whose draw suits it and open the pack then, and so
choose its cards. That is accepted for now: the app runs on devnet only.

Pack drops are proven only in part so far (that a pack drop is never handed back, what an opening was given, that each opening counts one pack, and each card's draw; see the contract's README). A drop of packs' page says so and lists those theorems.

## How it uses the contract

| In the app | In the contract |
|---|---|
| Create | `OpenDrop`, in one transaction with the creation of the drop's account. The treasury and the creator are both the connected wallet. "Sell in phases" adds up to two later phases, each from its own start at its own price. No allowlist, no royalties. |
| Create, with several pictures | The same, with the pictures account created in the same transaction (`CreateAccountWithSeed` from the drop's address, seed "pictures"), OpenDrop's byte 345 the number of pictures and the pictures account its seventh account; then `AddPictures`, one transaction a batch, signed by the wallet that opened it. |
| Mint | `Claim`, with a new keypair made in the browser for each NFT it mints: the first in the claim's sixth account, the others after all its other accounts. On a drop with a per-wallet limit, the buyer's receipt account is created first, in the same transaction, if it does not exist. On a drop of random pictures the pictures account, SlotHashes and Instructions come after Core's program, and the transaction holds nothing else but Compute Budget's instructions. The choice of how many to mint goes no higher than fits in one transaction. |
| Create, with packs | The same as with several pictures, with OpenDrop's byte 346 the cards in a pack, no creator (32 zeros), the number of packs as the cap and `<name> Pack #` as the name prefix; then `AddPictures` for the designs. |
| Buy packs | `Claim`, as a mint, with the pictures account alone (read only) after Core's program, and no sysvars. |
| Open a pack | `OpenPack`, `[4]`: the holder, the drop, its authority, the collection, the pack, the System program, Core, the pictures account, SlotHashes, Instructions, then a new keypair made in the browser for each card. Alone in its transaction but for Compute Budget. |
| Take back the collection | `HandBack`, offered when the drop has minted its cap or its end time has passed. Never on a drop of packs. |
| A drop's numbers | Read from the drop's 560-byte account: cap, price, minted, collected, limit, start, stop, the wallets the price is split among, the phases, how many pictures and the cards in a pack; on a drop of random pictures or of packs also from its pictures account: each picture's name, supply and count minted, how many are loaded, and on a drop of packs how many packs are opened. |
| Your packs | Core's accounts with the wallet as owner and the drop's collection, whose URI is the drop's pack URI; and the packs this browser bought. |
| My drops | The program's accounts whose recorded creator is the connected wallet, and the drops of packs whose first treasury it is: a drop of packs records no creator, and the app makes the wallet that creates a drop its treasury. |

The NFT a claim makes is named with the drop's name prefix and its number, and its metadata address is
the URI prefix, the number and `.json`. On a drop of random pictures it is named with its picture's
name and its number, and its metadata address is the URI prefix, the picture's index (from 0) and
`.json`. On a drop of packs a pack is named with the name prefix and its number, and its metadata
address is the URI prefix and `pack.json`; a card is named and addressed as an NFT of random pictures.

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

**A drop of random pictures** stores, with the same throwaway key:

- **each picture**, made smaller in the browser like a single one if it is over 100 KB;
- **one metadata file a picture**: its name (without a number), the description and its picture's
  address;
- **the collection's metadata**: the drop's name, its description, its first picture, and the list of
  every picture with its supply and where its picture and metadata are, which is what loading is
  finished from in another browser;
- **an Arweave path manifest** whose paths `0.json` … `<N-1>.json` point at the pictures' metadata
  files. The drop's URI prefix is `https://arweave.net/<manifest>/`, so an NFT of picture 3 has the
  address `https://arweave.net/<manifest>/3.json`, which the gateway answers with picture 3's
  metadata. This was checked on 2026-12-02 with a manifest of two paths uploaded through
  `lib/storage.ts`: Turbo's own gateway answered its paths at once, and `arweave.net` after about 17
  minutes (a plain file after about 7).

**A drop of packs** stores the same as a drop of random pictures, for its designs, and with them:

- **the pack's art**, the PNG the app drew, under 100 KB;
- **the pack's metadata**: the drop's name and "Pack", the description, the pack's art and how many cards
  a pack has;
- **the collection's metadata** lists the designs as for random pictures, with the pack's art as its
  picture, and says that it is a drop of packs of so many cards, with where the pack's art and metadata
  are;
- **the path manifest** has one more path, `pack.json`, which points at the pack's metadata. So every pack
  is at `https://arweave.net/<manifest>/pack.json`, and a card of design 3 at
  `https://arweave.net/<manifest>/3.json`.

The create page counts the pack's art at its largest, 100 KB, and its metadata against the 10 MiB, as it
counts the designs.

Nothing is stored twice: a retry uses what an earlier try stored, file by file.

What to know about it:

- **It is public and permanent.** A picture, a name and a description stored this way cannot be
  removed, and the create page says so before anything is sent.
- **It takes a few minutes to show.** `arweave.net` serves a new file about five minutes after it is
  stored, and a manifest's paths after about a quarter of an hour. Until then the creator's browser
  shows its own copy (the pictures of a drop of several kept in IndexedDB until Arweave serves them),
  and anyone else sees a note that the pictures are on their way.
- **It rests on Turbo's free tier**: 105 KiB an item and 10 MiB in all for one key, and Turbo says the
  same 10 MiB for one network address (`freeTier` at `upload.ardrive.io/v1/info`, 2026-12-02: item
  107,520 bytes, lifetime 10,485,760 bytes for a key and for an address). Each picture is kept under
  100 KB, so a drop of 100 pictures and their metadata comes to just under 10 MiB; the create page adds
  up what a drop will store and refuses, before anything is stored, a drop that would go past 10 MiB.
  The limit for a network address it cannot check beforehand: a creator whose address has used it up
  is told Arweave's free tier would not take the file, after what was stored before it. If any of this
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

Solana's public devnet server (`api.devnet.solana.com`) turns requests away with HTTP 429 when it is
busy, which a few mints in a row can meet. The app waits and asks again, up to five times over about
fifteen seconds, for requests to that server only ([`lib/patient-fetch.ts`](lib/patient-fetch.ts)):
reads change nothing, and a signed transaction sent twice is the same transaction, taken at most once.
If the server is still busy after that, the page says so plainly and shows what was minted.

The same server sometimes drops the websocket a transaction's confirmation is awaited on, after the
transaction is sent: the wallet's send then fails although the transaction may have landed. Then, and
only then, the app asks over HTTP what became of that transaction (`settle` in
[`lib/chain.ts`](lib/chain.ts)), for up to a minute, and goes on if it went through or explains its
error if it failed, so a mint that landed is never reported as failed.

## The client library

[`lib/lean-drop.ts`](lib/lean-drop.ts) is the contract from the client's side, written from the layout
in the contract's source and depending on `@solana/kit` alone, so it runs in the browser and in Node:

- the instructions: opening a drop (with the creation of its account, and on a drop of random pictures
  or of packs of its pictures account), adding its pictures in batches sized by the transaction they go
  in, claiming (with the creation of the buyer's receipt on a drop with a per-wallet limit, the three
  more accounts of a drop of random pictures, or the pictures account of a drop of packs), opening a
  pack, and taking the collection back;
- what fits: how many NFTs or packs one claim's transaction holds; and what opening a pack costs;
- telling a pack of a drop from its cards, and which design a card is;
- the addresses that go with a drop: its authority, its collection, its pictures account, a wallet's
  receipt;
- reading a drop's account, its pictures account, an NFT and a collection as Core keeps them;
- the program's own errors, by number, in plain words.

[`scripts/e2e.ts`](scripts/e2e.ts) runs it against the program itself and checks every result: it
opens a drop of two with a price, has a buyer and then the drop's own treasury claim, is refused a
third claim, hands the collection back to its creator and to nobody else, and then opens a free drop
with one to a wallet, claims once and is refused the second. Then a drop of three random pictures, 1,
2 and 3 of them: a claim before they are loaded is refused (6009), they are loaded in two batches,
all six are claimed in claims of 1, 3 and 2 with every NFT's name checked against the pictures and the
count of each picture at the end (exactly 1, 2 and 3), and a claim with a Memo instruction added to
its transaction is refused (6010). Then a drop of three packs of two cards from designs of 1, 2 and 3:
the library will not open it with a creator; a claim before the designs are loaded is refused (6009);
two packs are bought in one claim and a third beside a Memo instruction, which a claim of packs takes,
each named "Cards Pack #1" to "#3" at the pack's URI; an opening by someone else is refused, one with a
Memo instruction (6010), and one of another drop's NFT, of the pack just opened and of a card (6011);
pack #3 is sent to another wallet with Core's TransferV1, and its sender can no longer open it; every
pack is opened by its holder, the new holder of #3 included, each into two cards named after their
designs and numbered 1 to 6 across the drop, owned by the holder, the pack burned to one byte and each
opening costing no more than the library says; at the end each design has minted exactly its supply,
the collection counts 9 minted and 6 held, and a hand-back is refused.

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
opened and the first NFTs it minted on a real cluster. It was run again on 2026-12-02, after the
program there was upgraded to the build with random pictures: 34 of 34 checks passed, the drop of three
random pictures among them. And again the same day after the upgrade to the build with pack drops: 55 of
55, the drop of three packs of two cards among them.

To run the app against a local validator with the contract's build:

```sh
solana-test-validator --reset --ledger /tmp/lean-drop-ledger \
  --bpf-program 9yHB57W9V7j4EyWqok1Pst1b4AqWTNxFvCieq6swHW93 ../contract/build/lean_drop.so \
  --bpf-program CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d ../contract/tests/fixtures/mpl_core.so
NEXT_PUBLIC_SOLANA_RPC_URL=http://127.0.0.1:8899 NEXT_PUBLIC_LEAN_DROP_PROGRAM=9yHB57W9V7j4EyWqok1Pst1b4AqWTNxFvCieq6swHW93 npm run dev
```

## What has to exist first

- The contract deployed on devnet, and its address in the app's configuration. It is, at
  `WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk` (see [the contract's README](../contract/README.md#on-devnet)).
- Metaplex Core on devnet, which is there, at the same address as on mainnet.
