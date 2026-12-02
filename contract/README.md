# Lean Drop

A fixed-price drop of [Metaplex Core](https://developers.metaplex.com/core) NFTs on Solana, **written in
Lean 4** and compiled to sBPF v3 by [lean-svm](https://github.com/aeyakovenko/lean-svm).

Whoever opens a drop sets how many NFTs it will ever mint, what each costs in SOL, where the SOL goes and
which Core collection the NFTs join. Anyone can then claim: they pay the price, and the program has
Metaplex Core create the next numbered NFT in the collection, owned by them.

- **Mints real Core NFTs from Lean.** The program calls Metaplex Core's `CreateV1` itself, signing as
  the collection's authority, and does not take Core's word for the result: it reads the NFT back and
  refuses the claim unless it is the one it asked for.
- **Proven counts.** Lean's kernel checks that, over any sequence of instructions, a drop never mints more than
  its cap, counts as collected exactly what each NFT sold for (price × minted, on a drop of one
  phase), and numbers its NFTs 1, 2, 3, … with no number
  issued twice.
- **No admin.** Nothing about a drop can be changed after it opens.
- **The drop makes its own collection,** at an address nobody holds a key for. While the drop runs,
  nobody but the drop can mint into it and nobody can change an NFT in it
  (see [The collection](#the-collection)).
- **The collection can be handed back,** if the opening names a creator: once the drop is sold out or
  past its stop, and not before, that address can take the collection as its own
  (see [Handing the collection back](#handing-the-collection-back)). A drop that names none keeps its
  collection out of everyone's hands for good, and a drop of packs must name none.
- **Royalties,** if the opening asks for them, fixed for good.
- **A split,** if the drop wants one: the price of every claim is shared among up to four wallets, by
  whole percents fixed at the opening.
- **Up to five in one claim,** numbered one after another, each paid for and counted as a claim of one
  would be; a claim gets all it asked for or nothing.
- **A start and a stop,** if the drop wants them: claims are taken only between the two.
- **Phases,** up to three, each from its own start at its own price and with its own allowlist; one
  limit per wallet across them all.
- **A limit per wallet,** if the drop wants one, counted on chain in an account only this program can
  write to.
- **An allowlist,** if the drop wants one: the root of a Merkle tree of wallets is recorded at the
  opening, and each claim proves its buyer is in the tree. The list itself stays off chain.
- **Random pictures,** if the drop wants them: up to 100 pictures, each with its own supply, and each
  NFT drawn among them when it is minted, weighted by what each has left
  (see [Random pictures](#random-pictures)). **The draw can be chosen by a bot on mainnet**: read that
  section before using it there.
- **Packs,** if the drop wants them: it sells packs of 1 to 5 cards, NFTs that can change hands and
  that their holder opens whenever they like, the program then burning the pack and minting its cards,
  each drawn among the drop's designs (see [Pack drops](#pack-drops)). **The draw can be chosen on
  mainnet here too.**
- **Small.** 50 KB of sBPF, no heap allocation. A claim costs about 15,100 compute units, nearly all of it
  Metaplex Core's, and about 600 more on a drop with a limit per wallet.

> **Experimental and unaudited.** lean-svm describes itself as for educational and research use only,
> and this program has been tested locally (below) and deployed on [devnet](#on-devnet) but never
> audited and never run on mainnet. Do not put real funds through it.

## The program

[`LeanDrop/Program.lean`](LeanDrop/Program.lean) has five instructions:

| | | accounts |
|---|---|---|
| 0 | **OpenDrop** `bump, nameLen, uriLen, cap, price, perWallet, start, stop`, the collection's `bump`, name and URI lengths, the number of royalty creators and the royalty, the treasury's address, the creator's and the allowlist's root, the other treasuries' addresses, the four shares and how many treasuries there are, the other two phases and how many phases there are, how many pictures (0 for none), how many cards a pack has (0 for a drop claimed directly); then `name, uri`, the collection's name and URI, and the royalty creators | drop (signer), collection, authority, payer (signer), system program, Metaplex Core, and on a drop of pictures its pictures account |
| 1 | **Claim**, and on a drop with an allowlist `path` and the buyer's proof | buyer (signer), drop, authority, treasury, collection, asset (signer), system program, Metaplex Core, and on a drop of pictures its pictures account, SlotHashes and Instructions, or on a drop of packs its pictures account alone, and on a drop with a limit per wallet the buyer's receipt, and then the drop's other treasuries, if it splits its price, and the other new assets of a claim of several |
| 2 | **HandBack** | creator (signer), drop, authority, collection, system program, Metaplex Core |
| 3 | **AddPictures** `first, count`, and for each picture its name's length, its name and its supply | the wallet that may add them (signer), drop, pictures account |
| 4 | **OpenPack** | holder (signer), drop, authority, collection, pack, system program, Metaplex Core, pictures account, SlotHashes, Instructions, and a new asset (signer) for each card |

A drop is a 560-byte account of the program (its layout is in the file's header), created by whoever
opens it as a new keypair. Its authority is the address `["auth", drop, bump]` of the program.

To set a drop up, in one transaction:

1. Choose a new keypair for the drop. From its address, work out the drop's authority,
   `["auth", drop, bump]`, and its collection, `["coll", drop, bump]`, both addresses of the program.
2. Create the drop's account (560 bytes, owned by the program).
3. Send OpenDrop with the treasury's address, the creator's (or 32 zeros for none), the root of the
   allowlist (or 32 zeros for none), the collection's
   name and URI and, if wanted, royalties: a rate and up to five creators with their shares. The opening
   has Metaplex Core create the collection, and the payer pays its rent. An opening costs about 8,600
   compute units, or 16,500 with royalties.

The treasury and the creator are given as addresses in the instruction's data, not as accounts, so
either can be the wallet that pays for the opening, or the same wallet as the other.

The treasury can claim from its own drop. It names itself as the buyer and as the treasury, and pays
the NFT's rent, Core's fee and the other treasuries' parts, if the drop splits its price: its own part
would go from itself to itself, so the program moves nothing for it. The drop counts the claim like any
other, the price included. No other account of a claim may be named twice, but the drop's other
treasuries, each of which may be the buyer again.

A claim mints NFT number `minted + 1`. Its name is the drop's name prefix followed by the number
(`"Lean Ape #"` gives `Lean Ape #7`), and its URI is the URI prefix, the number and `.json`
(`https://example.com/apes/7.json`). The buyer signs with a new keypair for the asset, and pays the price,
split among the drop's treasuries, plus the asset's rent and Core's fee (about 0.0027 SOL in the tests).

After Core has answered, the claim reads the new account back and goes through only if it is Core's,
holds an asset owned by the buyer in the drop's collection with exactly the name and URI that were
asked for, and nothing more. Anything else is refused with error 6008 and the whole claim undone: no
price paid, nothing counted. So what a claim leaves as its NFT does not rest on what Core is taken to
do: it is proven of whatever program answers at Core's address (`claim_leaves_the_nft`).

Both prefixes must be text, which is to say well-formed UTF-8: `Café №` and `https://例え.jp/🦀/` are
fine, and an opening with any other bytes is refused with error 6007. Core reads a name and a URI as
text and refuses everything else, so a drop opened with such a prefix could never have minted. The
program takes exactly what Rust's `str::from_utf8` takes, which is what Core reads them with.

Anyone can send lamports to an address, and Core will not make an NFT at one that holds any. So a claim
first has the System program send whatever is at the new NFT's address to the buyer, which the asset's
keypair, signing the claim, allows. Sending lamports there does not stop a claim: it gives them to the
buyer. (An earlier version did not do this, and a claim seen before it landed could be made to fail.)

### The collection

An opening makes the drop's collection itself. Metaplex Core creates it, called by the program, at the
program's address `["coll", drop, bump]`, with the name and URI the opening gives and the drop's
authority as its update authority. Nobody holds a key for either address: only the program can sign
for them, and it signs for the collection once, to create it, and for the authority only to mint a
claim's NFT and, once the drop is over, to [hand the collection back](#handing-the-collection-back) to
the creator the opening named, if it named one.

The opening works both addresses out itself, by SHA-256 as Solana does, and refuses accounts at any
other (`InvalidSeeds`). Signing with the seeds would not be enough: Solana lets a program pass on a
signature the transaction already carries, so a collection at an ordinary keypair's address, with the
keypair signing the transaction, would be made as well, and whoever kept that key could change every
NFT in it. Until this check was added the program did not make it for the collection: an opening like
that went through. It was found while proving [what the calls to Core ask](#what-the-calls-to-core-ask),
which could not be finished for the collection's address, and it is now a test and a theorem
(`openDrop_checks_its_collection`).

The program makes the collection, and does not take one made by whoever opens the drop, because Core
lets more than a collection's update authority act on it and on what is in it:

- **Minting.** The authority and delegates of an `UpdateDelegate` plugin can mint into a collection just
  as its update authority can. A drop on a collection with one would have its cap, its price and its
  numbering gone around. The drop's collection has no such plugin, and only its update authority could
  add one.
- **Changing an NFT.** Core takes the update authority of an NFT in a collection to be the collection's
  own address. Whoever can sign as that address can rename the NFT, change its URI or take it out of
  the collection. A collection made with a keypair leaves that key with its maker.
- **What is already in it.** A collection made beforehand can have NFTs in it already. This one is made
  empty.

**Royalties.** If the opening names creators, the collection is made with one plugin: Core's `Royalties`,
with the rate and shares given, no rule set, and no authority. Nobody can change it afterwards, not even
the drop's authority. Core checks the rate and that the shares add up to 100, and refuses otherwise.

**Lamports sent beforehand.** Anyone can send lamports to an address, and Core will not make a
collection at one that holds any. An opening first sends whatever is at the collection's address to the
payer, signing for the address, so sending lamports there does not stop a drop from opening. Nothing
else can be at that address, neither data nor another owner, since only the program can sign for it.

**What the opening checks.** That the authority account it is given is the drop's authority, by working
the address out as Solana does: the SHA-256 of `"auth"`, the drop's address, the bump, the program's
address and `"ProgramDerivedAddress"`. And, after Core's call, that what Core made is Core's, a
collection, has that authority as its update authority, and, when no royalties were asked for, has no
plugins at all.

Both of the first two were once possible here: an earlier version took a collection made beforehand, and
this README said that only claims could mint into it. A review of Core's source found that this was wrong
for a collection with an `UpdateDelegate` plugin, and that a collection's keypair can rename what is in
it. The tests show both against the real Core, on collections made the old way.

### Handing the collection back

An opening can name a **creator**: an address recorded in the drop (bytes 288 to 320 of its account)
that may take the collection once the drop is over. HandBack, signed by that address, has Metaplex Core
make it the collection's update authority, the program signing as the authority it was, and then checks
that Core did. It costs about 7,800 compute units.

A drop is over when it is sold out, or when it has a stop and that time has come. Before that, HandBack
is refused with error 6005. From then on no claim can go through, so the creator takes nothing from the
drop: a sold out drop refuses every claim, and so does one past its stop. A drop with no stop is over
only when it is sold out.

Afterwards the collection is the creator's as any Core collection is its update authority's. They can
change its name and URI, change the name and URI of every NFT in it, including those already claimed,
add plugins, and mint more NFTs into it. What they cannot change is the royalties, which have no
authority. So for a buyer, what the drop promises about its collection holds while the drop runs, and
after that it is the creator who is trusted. **A drop opened with no creator (32 zeros) never hands its
collection to anyone:** nobody can sign for that address, and its NFTs stay as they were claimed. Which
of the two a drop is can be read from its account. A [drop of packs](#pack-drops) is always of the
second kind: its opening must name no creator.

The drop's own account is not changed by a handing back, and nothing about the drop can be changed by
the creator: not its cap, its price or its treasury.

### A time to start and a time to stop

A drop can be opened with a `start`, a `stop`, both or neither, each in seconds since 1970 as Solana's
clock counts them, and 0 for none.

- A claim before the start is refused with error 6003.
- A claim at or after the stop is refused with error 6004. The drop is open from its start up to, and not
  including, its stop.
- An opening whose stop is not after its start is refused, since such a drop could never be claimed from.
- A drop with neither does not ask the clock at all.

### An allowlist

A drop can be opened with the root of a Merkle tree of the wallets that may claim from it. Only the 32
bytes of the root go on chain (bytes 320 to 352 of the drop's account); the list is kept by whoever
runs the drop, who gives each wallet its proof. A root of zeros is no allowlist: anyone may claim.

The tree is made with SHA-256:

- a wallet's **leaf** is the hash of a zero byte followed by its 32-byte address;
- what is **above two hashes** is the hash of a one byte followed by the left one and the right one.

The two different first bytes keep a leaf from ever being read as what is above two others. How the
leaves are arranged is up to whoever builds the tree; [`scripts/allowlist.py`](scripts/allowlist.py)
and the tests put them in the list's order and fill the lowest level up to a power of two with 32
zeros, which is no wallet's leaf.

A claim on such a drop has as its data `1`, a 32-bit `path`, and the **proof**: the hash beside the
buyer's own at each level, lowest first, 32 bytes each and at most 32 of them. Bit `i` of `path` says
which side the buyer's is on at level `i` (0: the left). For a leaf at place `n` of a tree arranged as
above, `path` is `n`. The program hashes its way up from the buyer's leaf, where the buyer is the
wallet that signed the claim, and refuses with error 6006 unless it arrives at the drop's root.

The list says who may claim, not how many: a wallet on it can claim again and again, unless the drop
also has a limit per wallet. A proof of three hashes adds about 700 compute units to a claim.

To run a drop with a list, put the wallets' addresses in a file, one to a line, and:

```
make allowlist LIST=wallets.txt                      # the root, to open the drop with
make allowlist LIST=wallets.txt WALLET=<address>     # that wallet's path, proof and claim data
make allowlist LIST=wallets.txt JSON=proofs.json     # every wallet's, in one file
```

[`scripts/allowlist.py`](scripts/allowlist.py) needs nothing but Python 3. It refuses an empty list
and one that names a wallet twice, and before it prints anything it climbs every wallet's proof the
way the program does and checks that it arrives at the root. `claim_data` is a claim's whole
instruction data, in hex. The order of the lines is part of the tree: keep the file, since the same
wallets in another order have another root, and without the list nobody can make a proof.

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

### The price split among wallets

A drop can split the price of each claim among up to four wallets, its **treasuries**. The opening
gives the first one's address where it gives the treasury's, the other three's after the allowlist's
root (32 zeros for one not used), each treasury's share in whole percent, and how many treasuries
there are, 1 to 4. They are copied into the drop (bytes 352 to 453 of its account) and cannot be
changed.

- **What an opening takes.** Every treasury used has a share of at least 1 percent, the shares add up
  to exactly 100, and the unused ones have 0. No address is named twice. Anything else is refused
  (`InvalidArgument`).
- **What a claim pays.** Each treasury but the first gets its share of the price, rounded down
  (`shareOf`: a hundredth of the price times the share, and the share of what is left of the price
  after the hundredths, rounded down once), and the first gets the rest. So a price of 1,000,001 lamports
  split 70 and 30 pays 700,001 and 300,000: nothing is lost to rounding, and the first treasury gets
  what rounding leaves. Nothing is sent to a treasury whose part is 0.
- **Which accounts.** A claim names the other treasuries after Core's program (and after the receipt on
  a drop with a limit per wallet), in the order the drop recorded them. The program checks each is the
  address recorded, and refuses the claim otherwise.
- **A treasury that buys.** Any treasury can claim from the drop. Its own part goes from itself to
  itself, so the program moves nothing for it, and the others are paid as for anyone. The drop counts
  the whole price as collected, as it does for every claim.

A drop with one treasury, the first, gets the whole price, as every drop did before the split.

### Several NFTs in one claim

A claim can mint up to five NFTs (`maxPerClaim`). For each one more than the first, it names one more
new asset after all its other accounts, a new keypair that signs the claim as the first asset's does.
The NFTs are numbered one after another, from `minted + 1`, and each is paid for and counted as a claim
of one would be: its price is split among the treasuries, the drop counts it as minted and its price as
collected, and on a drop with a limit per wallet the receipt counts it.

A claim gets exactly what it asked for, or nothing. If the drop has fewer left than the claim asks for,
it is refused with error 6001; if the wallet may claim fewer, with error 6002; and nothing is minted,
paid or counted. Every extra asset must sign the claim (`MissingRequiredSignature`) and be an account of
its own, not one the claim names already.

The program finds all the claim's accounts before it calls Core for the first NFT. Core makes an asset
by growing its account, and an account's entry in what Solana gives a program records its length when
the program was called, so walking to the next entry from one that has grown since would land in the
wrong place. The differential test ([below](#the-compiled-program-beside-the-lean-definition)) caught
an early version that did, on claims of three or more.

### Phases

A drop can sell in up to three phases (`maxPhases`), each with a time it starts, a price and an
allowlist of its own. The first is the drop's own: its `start`, its `price` and its allowlist's root.
The opening gives the second and third after the treasuries: for each, its start, its price and its
root (zeros for anyone), 48 bytes, and then how many phases there are, 1 to 3. They are copied into the
drop (bytes 456 to 553 of its account) and cannot be changed.

- **What an opening takes.** Each phase starts after the one before, and if the drop stops, it stops
  after its last phase starts. Each phase's price, times the drop's cap, fits in 64 bits, as the first
  phase's must. Anything else is refused (`InvalidArgument`).
- **Which phase a claim is in.** The last one that has started (`phaseAt`). A phase lasts until the next
  one starts; the last until the drop's stop, if it has one. A claim before the first phase's start is
  refused with error 6003, and one at or after the stop with 6004, as on a drop of one phase.
- **What a claim pays.** The price of the phase it is in, for each NFT it mints, split among the
  treasuries as any price is. On a phase with an allowlist, the claim carries the buyer's proof for
  that phase's root; a wallet on one phase's list is not on another's unless that list has it too.
- **What is counted.** The drop counts what each NFT was sold for, in whichever phase. The limit per
  wallet is one for the whole drop: a wallet that has claimed its limit in one phase can claim no more
  in the next.

A drop of one phase, which is every drop opened with 1 there, does not read the bytes of the others.

On a drop of more than one phase the time is checked as the phase is found, before the counts: a
claim before the first phase's start is refused with 6003 even when the drop is sold out, where a
drop of one phase checks the counts first and refuses with 6001.

### Random pictures

A drop can have up to 100 pictures (`maxPictures`) instead of one name prefix for all its NFTs. Each
picture has a name, 1 to 32 bytes of text, and a supply; the supplies add up to the drop's cap (on a
[drop of packs](#pack-drops), to the cap times the cards per pack). Each
NFT is drawn among the pictures that have any left, weighted by what each has left, when it is minted:
a picture with 3 left is three times as likely as one with 1 left.

> **On mainnet, a bot can choose its picture.** The draw is worked out from data on the chain that the
> buyer cannot change but can see before its claim runs: the most recent slot hash, the drop's address
> and the count minted. Someone who sends claims through Jito bundles, or who runs a validator, can
> simulate the claim at each slot and send it only when the draw gives the picture they want. On a
> drop whose pictures are worth different amounts, that is a way to take the rare ones. This is known
> and accepted for devnet, and **is to be revisited before any mainnet use**: a draw after each mint,
> a reveal once sold out, or a VRF would each close it, at a cost to how a claim works.

**Where the pictures are kept.** In a second account of the program's, the drop's **pictures account**,
at the address the System program derives from the drop's address, the seed `pictures` and this
program (`create_with_seed`). It is 64 + 48 × the number of pictures bytes: a header (`LEANPICS`, the
wallet that may add the pictures, the sum of the supplies added so far, how many pictures there are and
how many have been added) and then, for each picture, its supply, how many of it are minted, and its
name. Only the drop's own keypair can create it, with the System program's `CreateAccountWithSeed`, in
the opening's transaction.

**Opening.** OpenDrop gives the number of pictures (byte 345 of its data) and names the pictures
account as its seventh account. The opening checks the account is this program's, at that address, of
the size for that number and not yet used, that there are no more pictures than the cap, and records
the number in the drop (byte 553) and the payer as the wallet that may add them. A drop of 0 pictures
is a drop as before, and takes no seventh account.

**Adding the pictures** (AddPictures), signed by that wallet, in order, in batches: each batch begins
at the first picture not yet added and gives each picture's name and supply. A batch that begins
anywhere else, goes past the last picture, has a name that is empty, over 32 bytes or not text (6007),
a supply of 0, or supplies that would come to more than the cap, is refused. The last batch must bring
the sum to the cap exactly. Once every picture is added, no batch is taken: the pictures can then
change only by being minted. A batch of 25 with the longest names takes 1,165 bytes of a transaction's
1,232 and about 15,600 compute units; 100 short names fit in one.

**Claiming.** A claim on a drop of pictures gives the pictures account, the SlotHashes sysvar and the
Instructions sysvar after Core's program (and before the receipt, the treasuries and the other new
assets). Until every picture is added it is refused with error 6009. Then, for each NFT, one after
another:

- the draw (`drawPicture`) is the SHA-256 of the most recent slot hash (SlotHashes' first entry), the
  drop's address and the count minted before this NFT, as 8 bytes; its first 8 bytes, read as a number,
  modulo how many the drop has left, pick a place among what is left, and the picture at that place is
  the one drawn;
- the picture's count minted goes up by one;
- the NFT is named with the picture's name, ` #` and its number in the drop (`Gold #14`), and its URI is
  the URI prefix, the picture's index (from 0) and `.json`. So one metadata file serves every NFT of a
  picture.

Everything else is as for any claim: the price, the split, the phases, the limit per wallet and up to
five NFTs, each drawn on its own. A claim of one costs about 15,500 to 16,900 compute units, depending
on how far along the pictures its draw lands, about 1,000 more than on a drop of one picture.

**A claim must be alone.** On a drop of pictures a claim is refused with error 6010 if its transaction
holds an instruction of any program but this one, the System program and Compute Budget, or if it is
not itself one of the transaction's own instructions, which is to say if another program called it.
Without that, a program could make a claim and undo the whole transaction when the draw was not the one
wanted, at no cost but the fee. (That does not stop the choosing above, which needs no program.) Two
claims in one transaction are taken. Some wallets add an instruction of their own to every transaction
they sign; with those, a claim on a drop of pictures is refused.

### Pack drops

A drop is opened either as a drop claimed directly, as every drop above is, or as a drop of **packs**.
A pack is a Metaplex Core NFT in the drop's collection, which its holder can keep, send or sell as any
NFT. Whoever holds one can **open** it, at any time and for good: the program has Core burn the pack and
create its cards in the same collection, owned by the holder. The drop's cap is the number of packs;
each pack has 1 to 5 cards (`maxCards`), the same number for every pack of the drop.

The cards are drawn from the drop's **designs**, which are its pictures as above: up to 100, each with a
name and a supply, added by the same AddPictures. On a drop of packs the supplies add up to the cap
times the cards per pack, so that every card of every pack has a design.

> **On mainnet, a holder can choose their cards.** A card is drawn when its pack is opened, by the same
> draw as a drop of pictures: the most recent slot hash, the drop's address and the count of cards
> minted before it. Whoever opens a pack can work the draw out before sending the opening, and send it
> only when it gives the cards they want: through Jito bundles, by running a validator, or simply by
> simulating it slot after slot. A pack has no deadline, so they can wait as long as they like. On a drop
> whose designs are worth different amounts, that is a way to take the rare ones. As for random
> pictures, this is known and accepted for devnet, and **is to be revisited before any mainnet use**.

**Opening a drop of packs.** OpenDrop gives the number of cards per pack at byte 346 of its data (0 for
a drop claimed directly) and, as for a drop of pictures, the number of designs at byte 345 and the
pictures account as its seventh account. The drop records the cards per pack at byte 554. An opening is
refused (`InvalidArgument`) with more than 5 cards per pack, with cards per pack and no designs, with
more designs than the cap times the cards per pack, or when the packs and their cards together, the cap
times one more than the cards per pack, are more than Core can count in a collection (32 bits): a
collection's count of what was ever minted into it counts the packs and the cards alike. It is also
refused if it names a creator: a drop of packs never hands its collection back (below).

**Adding the designs** is AddPictures, as above, but the last batch must bring the sum of the supplies to
the cap times the cards per pack, and no batch may bring it past that.

**Claiming packs.** A claim on a drop of packs is the claim above in every way: the price, the phases and
their allowlists, the split among the treasuries, the limit per wallet and up to five in one claim. What
it counts and mints is packs: the drop's minted, the receipt's count and the cap are all of packs. It
gives the drop's pictures account after Core's program, and nothing else for the designs: no draw is
made, so it takes neither sysvar and may share its transaction with any other program's instructions.
The pictures account is only read, and need not be writable. Until every design is added a claim is
refused with error 6009. Each pack is named the name prefix and its number (`Pack #7`), as any NFT of a
drop claimed directly, and its URI is the URI prefix and `pack.json`, the same for every pack of the
drop: one metadata file serves them all. A claim of one pack costs about 15,350 compute units.

**Opening a pack** is a fifth instruction, OpenPack, `[4]`. Its accounts are the holder (writable,
signing), the drop (which need not be writable: an opening does not write it), the drop's authority,
the collection, the pack, the System program, Metaplex Core, the drop's pictures account, SlotHashes,
Instructions, and then one new asset for each card of a pack, each a new keypair that signs, exactly as
many as the drop's packs have cards. The program checks, before it calls Core:

- that the drop is a drop of packs, every design added (6009), and the collection the drop's;
- that the pack is Core's, an asset, in the drop's collection, and has exactly the drop's pack URI. While
  the collection is the program's, nobody but the program mints into it or changes what is in it, and it
  gives that URI to packs and to nothing else, so the URI is what tells a pack from a card. The name is
  not checked. Anything else given as the pack (a card, another drop's pack with the same prefixes, an
  NFT of another collection, a pack already opened) is refused with error 6011;
- that the pack's owner is the holder who signed (`IllegalOwner` otherwise). A pack sent to another
  wallet is opened by that wallet, and no longer by whoever sent it;
- that the drop has a pack still sealed: fewer opened than minted (6011 otherwise);
- that the opening is alone in its transaction but for the System program and Compute Budget, and not
  called by another program (6010), as a claim on a drop of pictures must be.

Then Core burns the pack (`BurnV1`, the holder signing as its owner), and for each card, one after
another: whatever is at its address goes to the holder, its design is drawn (`drawCard`: as
`drawPicture`, on the count of cards the drop has minted before it, and modulo the cards left), Core
creates it in the collection, owned by the holder, and the program reads it back (`checkMinted`) as a
claim does. A card is named after its design, ` #` and its number among all the drop's cards (`Ace #14`),
and its URI is the URI prefix, the design's index and `.json`, as an NFT of random pictures. Last, the
pictures account counts one more pack opened (bytes 56 to 64 of it). The cards minted so far are always
the packs opened times the cards per pack, which is the count the draw uses.

Neither the drop's being sold out nor its stop matters to an opening: a pack can be opened after both.
The program finds every account before it calls Core, as a claim does, since the pack's and each card's
accounts change length when Core burns or makes them.

**Lamports.** The holder pays each card's rent and Core's fee, as a buyer does for an NFT. Core leaves the
burned pack as an account of one byte, a 0, still Core's, and sends the holder (as the burn's payer) the
rent of every byte the pack held but one; the rent of that byte and Core's fee of 0.0015 SOL stay in the
pack's old account. The collection counts every pack and every card as minted, and holds one fewer for
each pack burned.

**A drop of packs never hands its collection back.** Its opening must name no creator (32 zeros), and
is refused with `InvalidArgument` otherwise, so the drop's own account shows that there is none; HandBack
on it is refused as on any drop with no creator. So every pack can always be opened, whenever its
holder likes, and nobody can ever change a pack or a card: the collection stays at an address only the
program signs for, and the program changes nothing in it.

**A pack burned instead of opened.** Core lets the owner of any asset burn it, and a holder can burn a
pack through Core itself instead of opening it. That pack can then never be opened (6011), and its cards
are never minted: they stay in the designs' supplies for good, and the drop can then never mint all of
its cards. The tests show it.

**Cost and size.** An opening of a pack of three costs about 50,000 compute units, and one of five about
78,000 on a drop of ten designs and up to about 82,500 on one of a hundred designs with names of 32 bytes and a
URI prefix of 128: within the 200,000 an instruction has without a Compute Budget instruction, and far
within the 1,400,000 a transaction can have. It is 16 accounts and 6 signatures (the holder and five
cards), 953 bytes of a transaction's 1,232 when the holder pays the fee. The largest claim of packs, five
of them with four treasuries and a limit per wallet, is 17 accounts, 1,019 bytes and about 93,300
compute units.

### The call into Metaplex Core

lean-svm ships helpers for the System and Token programs only. `coreCreateSigned` in
[`LeanDrop/Program.lean`](LeanDrop/Program.lean) is the same kind of helper for Core's `CreateV1`: it
lays the instruction, its eight accounts and the authority's signer seeds out on the stack and calls
`sol_invoke_signed_c`. The instruction's data, built in `claim`, is `[0, 0, name, uri, 0]`: CreateV1, data
kept in the account, the two strings each as a 32-bit length and its bytes, and no plugins. The two
accounts a drop leaves out (the update authority, since the asset takes its collection's, and the log
wrapper) are passed as Core's own address, which is how Core reads an absent account.

## What is proven

Twenty-five layers, all checked by Lean, with no `sorry` and no axiom of our own: 775 theorems. Every
theorem rests on Lean's `propext`, `Quot.sound` and `Classical.choice` at most: `make proofs` prints
what each rests on and fails if any names another axiom ([`scripts/axioms.py`](scripts/axioms.py)), and
CI runs it.

**Drops of random pictures are proven only in part.** Every theorem below about a whole claim (what it
writes and leaves alone, the NFT's name, the lamports it moves, what it sends Core, that a good one goes
through, and a drop's whole life through its claims) is of a claim on a drop **with no pictures**: each
takes that as a hypothesis (`NoPictures`). A drop of packs has pictures (its designs), so those are not
about claims of packs either. What is proven of drops of pictures (their opening, the adding of their
pictures, the draw, and the checks every claim on one passes) is in
[its own layer](#random-pictures-proven), and what is proven of drops of packs in
[theirs](#pack-drops-proven), each with what is not proven of them yet. The program's openings,
handings back and every theorem about the model hold of every drop.

Pack drops changed the opening (the cards per pack, byte 554), the claim (the rule on packs, and a
pack's URI) and AddPictures (the supplies add up to the cap times the cards per pack), and added
OpenPack. The theorems those touch are restated, not dropped: an opening's checks include the cards
per pack (`OpenChecked.cards`) and its records the byte (`openDrop_records_cards`); a claim's rule on
pictures is `claimPictures`, the rule on pictures or on packs, and `PicturesFound.none`,
`PicturesFound.cards` say that on a drop with no pictures it is neither; the URI of what a claim mints
is `mintUri` (`nftUri`, `uriOf`, `uriOfBytes` of a drop's bytes), the NFT's own URI or, on a drop of
packs, the URI prefix and `pack.json`, so the claim theorems that name the NFT name the pack on a drop
of packs; AddPictures' total is the cap, or the cap times the cards per pack; the theorems of the
mint of a picture (`claim_names_its_picture`, `claim_counts_its_picture`, `claim_keeps_what_is_left`)
take a drop that is not of packs; and the entry point has a fifth instruction (`entrypoint_ok`).

That includes what a solver would vouch for. lean-svm proves its two lemmas for reading back an 8-byte
write with `bv_decide`, a SAT solver whose certificates Lean checks by running compiled code and not in
the kernel alone, which shows up as 17 more axioms under anything that uses them. Twelve theorems here
did. [`LeanDrop/Bytes.lean`](LeanDrop/Bytes.lean) proves the same two statements again without the
solver, and likewise what is needed of lean-svm's lemma on comparing bytes (`memcmpLoop_zero`), and
nothing here uses lean-svm's.

**The model** ([`LeanDrop/Math.lean`](LeanDrop/Math.lean)): a drop as four numbers and a claim as a step
from one drop to the next. Of a drop from the moment it opens, through any number of claims, whether they
go through or are refused:

- `never_over_cap`: the count minted never passes the cap.
- `collected_is_price_times_minted`: what it counts as collected is exactly the price times the count
  minted.
- `phaseOf_spec`, `collected_is_sum_of_prices`, `collected_le_max`, `collected_fits_phases`: on a drop
  that sells in phases, a claim is in the last phase that has started and is charged its price; what
  the drop counts as collected is exactly the sum of what each NFT was charged, at most the dearest
  phase's price times the count minted, and never past 2^64.
- `numbered_from_one`, `numbers_distinct`, `numbers_within_cap`: the NFTs are numbered 1, 2, 3, … in the
  order they are claimed, so no number is issued twice and none is above the cap.
- `claimK_eq_claims`, `claimK_sound`, `claimK_refused_iff`: a claim of `k` NFTs, one to five, is `k`
  claims of one in a row, refused whole when any of them would be. So all of the above holds of claims
  of several too, and their NFTs are numbered one after another.

**The program's own functions** ([`LeanDrop/Verify.lean`](LeanDrop/Verify.lean)). Whether a drop may open
is decided by `openStep`, and which NFT a claim mints and the counts it writes by `claimStep`. These
theorems are about those functions as lean-svm runs them, with 64-bit words, not about a copy:

- `openStep_ok`: a drop that opens mints at least one NFT, and selling all of them is an amount that
  fits in 64 bits.
- `openStep_fits_core`, `openStep_too_many`: a drop that opens mints at most 4,294,967,295 NFTs, and an
  opening for more is refused. That is the most Metaplex Core can count in a collection, so no claim is
  ever refused by Core for its collection being full.
- `claimStep_ok`: a claim that succeeds is exactly the model's claim on the same numbers, so nothing
  wrapped, and everything proven of the model is true of what the program writes.
- `claimStep_succeeds`: on a drop that is not sold out, the arithmetic of a claim always goes through.
  The count of SOL collected can never overflow and stop a sale.
- `claimStep_sold_out`: on a drop that has minted its cap, it never does.

**The account checks** ([`LeanDrop/VerifyChecks.lean`](LeanDrop/VerifyChecks.lean)). Each instruction begins
with checks that only read: `claimAccounts` and `openChecks`. Of those functions as lean-svm runs them:

- `claimAccounts_ok`: a claim's checks change nothing, and if they pass then its eight accounts are the
  instruction's first eight, each a full entry, none named twice, but for the treasury, which is either
  a full entry too or the buyer named again; the buyer signed; the drop is
  writable, this program's, of a drop's size and opened; the two programs are the System program and
  Metaplex Core; and the treasury and the collection are the ones the drop recorded when it opened.
- `openChecks_ok`: likewise for an opening. Its six accounts are the instruction's first six (seven,
  on a drop of pictures, the seventh being its pictures account), each a full entry; the drop's own account signed, is this program's, of a drop's size and not opened before;
  the payer signed; the two programs are the System program and Metaplex Core; every length fits and the
  data is exactly as long as they say; and `openStep` and `openWindow` passed.
- `handBackAccounts_ok`: and for a handing back. Its six accounts are the instruction's first six, each a
  full entry; the creator signed; the drop is this program's and opened; the two programs are the System
  program and Metaplex Core; and the creator and the collection are the ones the drop recorded when it
  opened (`HandBackChecked`).

**What the instructions write** ([`LeanDrop/VerifyWrites.lean`](LeanDrop/VerifyWrites.lean)). The layers
above, joined to the instructions themselves:

- `claim_ok`: a claim that goes through passed its checks, read the drop's four counts from its account,
  ran `claimStep` on them, and left exactly that function's two results in the account's `minted` and
  `collected` (for a claim of several NFTs, the results of its last `claimStep`, one for each NFT).
- `claim_is_the_model's`: so the counts before and after a claim are one step of the model for each NFT it
  minted. Everything
  proven of the model is true of what the instruction leaves on chain.
- `openDrop_ok`, `openDrop_opens`: an opening that goes through passed its checks and left the drop as the
  model's opened drop: its cap and price as given, nothing minted, nothing collected.
- `openDrop_records_treasury_and_creator`, `openDrop_records_root`: the treasury, the creator and the
  allowlist's root an opening leaves in the drop are
  the 32 bytes each that its instruction data holds for them, as that data is after the call to Core
  that makes the collection. (That the call leaves the instruction's data alone is proven further on:
  `openDrop_keeps_its_data`.) `openDrop_records_collection`: and the collection it records is the
  address of the collection account it was given.

These assume only that the first 48 bytes of the drop account's data, or for an opening the first 288,
do not run off the end of the 64-bit address space.

**The collection** ([`LeanDrop/VerifyCollection.lean`](LeanDrop/VerifyCollection.lean)). Of the opening as
lean-svm runs it:

- `isDropAuthority_ok`: if the check of the authority says yes, the address it was given is the SHA-256
  of `"auth"`, the drop's address, the bump, the program's address and `"ProgramDerivedAddress"`: the
  program's address for those seeds, worked out by hashing as Solana does.
- `isDropAddress_ok`, `openDrop_checks_its_collection`: the same check with `"coll"` for `"auth"`, and
  so the collection account of an opening that goes through is at the SHA-256 of `"coll"`, the drop's
  address, the bump the opening gave, the program's address and `"ProgramDerivedAddress"`.
  [`LeanDrop/VerifyAddress.lean`](LeanDrop/VerifyAddress.lean) carries that to what the drop records
  (`openDrop_records_its_own_collection`: the address the drop keeps as its collection is that hash)
  and through its life (`History.own_collection`: it stays that address, and it is the one every claim
  and every handing back must be given). What is not said: that the hash is off Solana's curve, which
  is what makes it an address nobody has a key for. For one on the curve an opening would need that
  key's signature.
- `openDrop_checks_what_it_made`: an opening that goes through was given such an authority, called
  Metaplex Core, and in the state that call left found the collection to be an account of Core's, marked
  as a collection, with the authority account's address where Core keeps a collection's update authority,
  and, when no royalties were asked for, with no plugins at all (`Plain`).
- `collectionData_spec`: the bytes the program writes for Core are exactly Core's `CreateCollectionV1`
  for the name, URI, royalty and creators given: no plugins without creators, and with creators the one
  plugin `Royalties`, whose authority is no one.

What these do not say is what Metaplex Core does. A call to another program is, in these proofs, any
change at all to what the call may write. So they establish what the opening read after the call, not
that Core made the collection as asked: that is tested. Nor do they say that the authority account's
address is the same after the call as before it, or that the bytes `collectionData` writes are the ones
the call is made with; both are by reading the code.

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

These assume that no address involved runs off the end of the 64-bit address space, and that the buffer
being written, the drop's account and the stack's scratch space do not overlap. They also need the
prefixes' recorded lengths to be within the 32 and 128 bytes a drop has for them (`Lengths`), which is
not assumed of a drop but proven of every drop the program opened:

- `openDrop_lengths`: an opening that goes through leaves the lengths it checked, which are in range.
- `claim_keeps_lengths`, `handBack_keeps_lengths`: a claim or a handing back that goes through on a drop
  whose lengths are in range leaves them in range.
- `claim_names_the_nft`: so, of a whole claim: the bytes it has ready for Core when it calls it are
  `createV1` of the drop's name prefix and the number of the NFT, and of its URI prefix, that number and
  `.json`, the number being one more than the drop had minted.

Each of these is about one instruction that goes through. They are put together, over any number of
instructions, in [A drop's whole life](#a-drops-whole-life) below.

**A claim changes nothing in a drop but its two counts** ([`LeanDrop/VerifyFrame.lean`](LeanDrop/VerifyFrame.lean)).
Between reading a drop's counts and writing them back, a claim calls two other programs: the System
program, to pay each of the drop's treasuries its part and to send the buyer whatever is at the new NFT's address, and Metaplex
Core, to create the NFT. A claim of several NFTs makes those calls again for each.

- `payAndMint_keeps_drop`: none of those calls, nor the stack writes around them, changes a single byte
  of the drop's 560 bytes of data.
- `claim_keeps_the_rest`, `claim_keeps_cap_and_price`: so a claim that goes through leaves everything
  but `minted` and `collected` exactly as it was: the cap, the price, the treasuries and their shares,
  the collection, the name and URI prefixes and the bump.
- `coreCreateSigned_keeps`: the part about Metaplex Core holds whatever Core does. Nothing is assumed of
  it.
- `claim_sweeps_the_asset`: when a claim comes to call Core, the new NFT's account holds no lamports, as
  the program's memory has it: whatever was there, the System program's transfer took all of it. This is
  about lean-svm's model of that transfer, and says what left the address, not that the buyer received
  it; the tests check the buyer's balance.
- `payAndMint_nothing_to_sweep`: with nothing at that address, a claim makes exactly the calls it made
  before it looked.

The reason is the runtime's own rule, as lean-svm models it: a called program can write only to the
accounts it is handed, and of each only its balance, owner, length and data, with at most 10,240 bytes of
growth. The drop is handed to neither call, and accounts sit one after another in the input with that
much room between them.

These assume:

- that the System program's transfer behaves as lean-svm models it (`SystemModelled`). A claim on a free drop
  with nothing at the new NFT's address makes no such call and needs no such assumption, and `systemModelled_with` shows the assumption leaves Core
  free to do anything;
- that no account's data is over Solana's limit of 10 MiB, the new assets of a claim of several
  included, that the stack lies below the input with 10,440 bytes free (360, and 1,880 for each NFT of a
  claim of five: lean-svm counts the stack each call takes and never gives it back; room for a claim
  on a drop of pictures, believed to be 10,320 bytes, is not proven), and that the input
  is below 2^48, as on Solana (`Setting`);
- that the prefix lengths recorded in the drop are in range (`Lengths`), which holds of every drop this
  program opened: see above;
- for a claim of more than one NFT only (`ManySetting`): that the drop has one to four treasuries and its
  collection room for its counts, which every drop this program opened has (`openDrop_records_a_split`,
  `Life.room`), and that each call to Core leaves the lengths of the buyer, the drop's authority, the
  collection, the System program and Core's own account as it found them (`CallsKeepLengths`).
  lean-svm's machine lets a called program set the length of any writable account it is given, and
  bounds what the next call may write by that length. Solana lets only an account's owner change its
  length, which rules this out for all of them but the collection, which Core owns; that Core leaves the
  collection's length alone when it mints into it is taken from the model of Core, which does
  (`CoreModelled.keeps_lengths`), and from the tests. A claim of one NFT calls Core once and assumes
  none of this.

**The lamports a claim moves** ([`LeanDrop/VerifyPayment.lean`](LeanDrop/VerifyPayment.lean)). Against
lean-svm's model of the System program's transfer (`SystemModelled`), and with nothing assumed of Core:

- `systemTransfer_moves`: a transfer that goes through takes exactly the amount from the one account
  and adds exactly it to the other. The one had at least that much and the other does not pass 2^64:
  the model refuses a transfer otherwise, it does not wrap.
- `claim_moves_the_lamports`: of any claim that goes through. When it comes to call Core, each of the
  drop's treasuries that is not the buyer has exactly its part of the price more than when the claim
  began (`restIn` for the first, `cutIn` for the others); the buyer has what it paid them (`paidAll`)
  less, and whatever was at the new NFT's address more; that address holds nothing; and no other
  account's bytes have changed. And **at the end of the claim each such treasury has exactly its part
  more for each NFT the claim minted**, whatever Core did, since Core is not handed the treasuries.
- `claim_pays_the_split`: and those parts are the split the drop was opened with. Each treasury but the
  first gets its share of the price, rounded down (`Math.cut`); the first gets what they leave
  (`Math.rest`); the parts add up to the price exactly (`Math.split_adds_up`); a treasury the drop
  does not have gets 0; and the first gets at least its own share rounded down and at most 3 lamports
  more (`Math.rest_bounds`).
- `claim_collects_what_the_treasury_got`: so on a drop whose split it can pay (`DropSplit`, which every
  opening leaves: `openDrop_records_a_split`) and with none of its treasuries the buyer (`NoneIsBuyer`),
  what a claim adds to the drop's count of SOL collected is what its treasuries gained between them:
  the recorded price, once for each NFT. (A claim by a treasury itself adds the price to the count and moves only the other
  treasuries' parts: see [The treasury's own claims](#the-treasurys-own-claims).)
- `openDrop_sweeps_the_collection`: of an opening. When it comes to call Core, the collection's address
  holds nothing and the payer has what was there.

The buyer's balance after Core's call is not stated, nor the payer's after an opening's: Core is handed
both, takes its rent and fee from them, and is not modelled. And these are about lean-svm's model of a
transfer, which checks that both accounts are writable, that the one can pay and that the other does not
overflow. It does not check that the payer signed, that the System program owns it, or that it holds no
data, all of which the real System program does: a real validator can refuse a transfer the model lets
through, which fails the instruction. It cannot move a different amount.

**The time to start and the time to stop** ([`LeanDrop/VerifyWindow.lean`](LeanDrop/VerifyWindow.lean), with
additions to the files above).

- `openWindow_ok`, `open_at_some_time`: a drop only opens with times that leave it open at some moment.
  If it has a stop, it starts before it.
- `windowStep_succeeds_iff`, `windowStep_not_started`, `windowStep_stopped`: the program's check of the
  time passes exactly when the drop is open at that time, refuses with error 6003 before the start, and
  with error 6004 at or after the stop.
- `windowRule_ok`: the time checked is the one the clock gives, and asking it writes only 40 bytes of
  stack.
- `phaseNow_eq`, `priceNow_eq`, `rootNow_eq`, `priceRule_not_started`, `priceRule_stopped`: on a drop of
  more than one phase the time is checked as the phase is found (`phaseRule`, `priceRule`). The claim
  is priced at, and checked against the allowlist of, the last phase whose start the clock has
  reached; before the first phase's start it is refused with 6003 and at or after the stop with 6004.
- `checkPhases_ok`, `openDrop_records_phases`, `openDrop_records_valid_phases`: an opening records the
  phases it was given, and only phases that each start after the one before, with any stop after the
  last start and each price times the cap within 64 bits.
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
  limit had eight accounts, and one more for each treasury past the first. On a drop with a limit it had
  nine and those, the ninth was the buyer's receipt for that drop, its count was below the limit, and the claim left as many more in it
  as NFTs it minted, no more than the limit (`Math.attempts`). Either way, a claim of several had one more
  account, a new asset, for each NFT past the first.
- `openDrop_ok`, `claim_keeps_cap_and_price`: an opening records the limit it was given, and no claim
  changes it.

These assume, beyond what the layers above do, that the addresses hashed are not in the 112 bytes of stack
the check uses. They are in the instruction's input, which Solana puts well above the stack.

**The allowlist** ([`LeanDrop/VerifyAllowlist.lean`](LeanDrop/VerifyAllowlist.lean), with additions to
the files above). The tree is modelled over lists of bytes with SHA-256 as lean-svm defines it: `leaf`,
`node`, and `climb`, which goes up from a hash by a path and a list of the hashes beside it.

- `merkleUp_ok`: the program's loop is `climb`. After it, the hash in its buffer is `climb` of the hash
  that was there, by the path and the hashes it was given, and it wrote nothing outside its 120 bytes of
  stack.
- `allowRule_ok`: if the rule passes, either the drop's root is zeros and nothing was done, or the data
  is 5 bytes and at most 32 hashes of 32, and climbing from the leaf of the buyer's address by that path
  and those hashes gives exactly the root in the drop. Either way it wrote only its own stack.
- `allowRule_not_allowed`: on a drop with a root, well-formed data whose proof climbs anywhere else is
  refused with error 6006.
- `claim_was_allowed`, `claim_carried_a_proof`: a claim that goes through on a drop with a root carried
  such a proof for its buyer, the instruction's first account, which signed.
- `listed_wallet_has_proof` (the model): in a full tree of `2^n` wallets, the wallet at each place has a
  proof that climbs to the root, the hashes beside its path. Nobody on a list can be locked out by how
  the tree is built.

What these do not say is that only a listed wallet has a proof. That is not a theorem about this
program but the strength of SHA-256: someone who could find two different inputs with the same hash
could make a proof for a wallet that is not on the list. `allowed_wallet_is_listed` is the usual
reduction, for proofs as deep as the tree: a wallet with a proof either is the one at that place in the
list, or two different inputs with the same SHA-256 exist. Since such inputs do exist, by counting, the
statement alone rules nothing out; what it records is that there is no way around the list other than
through the hash.

These assume, as the limit per wallet does, that the drop's root, the buyer's address and the
instruction's data are not in the stack the check uses (they are in the input, above it), and nothing
ties the root an opening records to any list: it is the 32 bytes the opening was given.

**Handing the collection back** ([`LeanDrop/VerifyHandBack.lean`](LeanDrop/VerifyHandBack.lean), with
additions to the files above).

- `handBackStep_succeeds_iff`, `handBackStep_not_over`: the program's check passes exactly when the drop
  is over (it has minted its cap, or it has a stop and the time is at or past it), and refuses with error
  6005 otherwise.
- `over_no_claim_passes`, and `over_mints_no_more` of the model: once a drop is over it mints no more.
  If the check passes at some time, then at that time and at every later one a claim is refused, by the
  cap or by the stop. So a handing back never comes before a claim that would have gone through.
- `handBackRule_ok`: the counts checked are the ones in the drop's account and the time is the one the
  clock gives.
- `handBack_ok`: a handing back that goes through passed its checks (so it was signed by the creator the
  drop recorded, for the collection the drop recorded), was of a drop that was over, and ended with the
  creator's address where Core keeps a collection's update authority. That last part is the program's own
  check after its call to Core, so it assumes nothing about Core.
- `handBack_keeps_the_drop`: it leaves all 560 bytes of the drop's account as they were, whatever Core
  does, since the drop is not among the accounts Core is handed.
- `handBack_gives_the_collection_to_the_recorded_creator`: and the address the collection ends with is
  the one recorded in the drop before the instruction began.

The last two assume the same of memory as a claim's do (no account over 10 MiB, the stack below the
input with 576 bytes free, the input below 2^48: `HandBackSetting`), and are about lean-svm's model of
what a called program may write. None of this needs the System program modelled: a handing back does not
call it.

<a name="a-drops-whole-life"></a>
**A drop's whole life** ([`LeanDrop/VerifyHistory.lean`](LeanDrop/VerifyHistory.lean)). Everything above
is about one instruction. This is about all of them: a drop taken as the 560 bytes of its account, and
its **history** as an opening followed by any number of claims and handings back that went through, in
any order, each one starting from the bytes the last one left.

- `entrypoint_ok`: an instruction that goes through is exactly one of the four, chosen by its first
  byte and with that instruction's number of accounts: an opening (six accounts, or seven on a drop of
  pictures), a claim (8 to 19), a handing back or an adding of pictures (three), run on what the
  validator handed the program. There is no fifth thing the program does.
- `addPictures_keeps_the_drop`: an adding of pictures leaves all 560 bytes of the drop's account as they
  were, so every theorem here about a drop's account holds through them. The histories below are of
  claims on drops with no pictures (`NoPictures`).
- `History.terms`: nothing a drop was opened with ever changes. Every byte but the two counts is as the
  opening left it: the cap, the price, the treasury, the collection, the prefixes, the limit per wallet,
  the start and stop, the creator, the allowlist's root, and the other treasuries and the shares
  (`History.split`).
- `History.counts`, `History.collected_is_sum_of_prices`: at every point of every history, the drop has
  minted no more than its cap, and what it counts as collected is exactly the sum of what each NFT it
  minted was charged, each a price of one of its phases. `History.collected_one_phase`: on a drop of one
  phase that is its price times what it has minted. `History.collected_le_max`,
  `History.never_overflows`: it is at most the dearest phase's price times the count, and never wraps.
- `History.is_the_model's`, `History.numbered`: the drop is where the model says a drop with that cap is
  after as many claims, each at the price of one of its phases (`History.is_the_model's_one_phase`: at
  its one price, on a drop of one phase), and the NFTs its claims minted are numbered 1, 2, 3, … in order, no
  number twice and none above the cap.
- `History.fits`: the prefix lengths stay in range, derived from the history and not assumed.
- `Steps.sold_out`: once a drop has minted its cap, no later instruction changes a byte of it.
- `History.opened_once`: a drop with a history cannot be opened again.

What is taken from Solana and not proven is in the definition of a history itself: that an account's
data stays as it is between instructions, so each one starts from what the last one left. Also taken as
given: an instruction that fails changes nothing; each step runs in memory laid out as a validator lays
it out, with the System program as lean-svm models it unless the claim makes no call to it (the
assumptions of the layers above, and `claims_setting_can_hold` shows they do not contradict each other);
and an instruction that names a drop's account as anything but its drop cannot change it, which is
Solana's rule that only the program owning an account writes its data. Nothing orders the steps in
time, so "no claim after a handing back" is proven only for a drop that is sold out.

<a name="if-core-is-as-modelled"></a>
<a name="the-nft-whatever-core-does"></a>
**The NFT, whatever Core does** ([`LeanDrop/VerifyMinted.lean`](LeanDrop/VerifyMinted.lean),
[`LeanDrop/VerifyNft.lean`](LeanDrop/VerifyNft.lean)). A claim reads its NFT back after Core has
answered (`checkMinted`), so this needs no model of Core at all:

- `checkMinted_run`: if the check passes, the account is Core's, 64 bytes longer than the instruction's
  data, and holds `[1, buyer, 2, collection]` and then the very bytes of the name and URI that were
  sent. Nothing is assumed for this.
- `claim_leaves_the_nft`: of a claim that goes through, of either kind, when it ends: the NFT's account
  is owned by Core's address, and its data is exactly `[1, buyer, 2, collection, name, uri, 0]`, the
  buyer and the collection being the claim's own and the name and URI the drop's prefixes and the next
  number. **For any program answering at Core's address.**
- `claim_leaves_an_nft_of_the_drop`: with the collection as the one the drop recorded, and the buyer as
  the wallet that signed.
- `claim_leaves_the_nfts`, `claim_leaves_nfts_of_the_drop`: the same of each NFT of a claim of several,
  the first at the claim's sixth account and the others at the new assets after all its other accounts,
  in order, each with its own number: one more than the drop had minted, then the next, and so on.

These assume the layout of memory (`Setting`, `Lengths`) and, for a claim that makes any transfer, the
System program as lean-svm models it. That last is again lean-svm's memory and not Solana: there, a
System program that could do anything might enlarge what Core may write until it reached the claim's
own stack, where the bytes it compares with are kept. Only what Core does with lamports, and with the
collection's counts, still rests on the model below.

**If Core is as modelled** ([`LeanDrop/VerifyCore.lean`](LeanDrop/VerifyCore.lean), and
[`LeanDrop/VerifyMany.lean`](LeanDrop/VerifyMany.lean), which carries it from one NFT of a claim to the
next). Every layer above
takes Metaplex Core to do anything at all. This one takes it to do what
[`LeanDrop/CoreModel.lean`](LeanDrop/CoreModel.lean) says (`CoreModelled`; see
[A model of Metaplex Core](#a-model-of-metaplex-core)), and proves what an instruction that goes through
then leaves in its accounts, from the program's first step to its last:

- `claim_makes_the_nft`: a claim of `k` NFTs, one to five, leaves, at each new asset's address, an
  account of Core's holding exactly `[1, buyer, 2, collection, name, uri, 0]`, the name and the URI
  being the drop's prefixes and that NFT's number (which no longer needs the model: see just above). In
  each are the rent for those bytes and Core's fee. If no treasury is the buyer, the buyer has less by
  the price `k` times and by what the new accounts hold, to the lamport, and each treasury has its part
  of the price `k` times more (`claim_mints_and_pays_the_split`); the collection's two counts are `k`
  more each. Every other byte of the accounts the claim names is as it was, apart from the drop's
  own two counts. And for it to have gone through, the NFT's address held nothing and the drop's
  authority was the collection's update authority.
- `claim_counts_with_the_collection`: the drop's count and the collection's go up together, by `k`, so if they
  agreed before a claim they agree after it.
- `handBack_changes_only_the_authority`: a handing back writes the creator's address over the
  collection's update authority and changes nothing else from the stack up: not the rest of the
  collection, and nobody's lamports.
- `openDrop_makes_the_collection`, `openDrop_makes_the_collection_with_royalties`: an opening leaves, at
  the collection's address, an account of Core's holding exactly `[5, authority, name, uri, 0, 0]` and,
  if it was given royalty creators, Core's plugin header, the `Royalties` plugin and its registry after
  that. In it is the rent for those bytes, which the payer paid. Nothing else changed from the stack up
  but the drop's own 560 bytes.
- `modelled_with_handler`: there is such a machine. lean-svm's System program and this model of Core
  answer different calls, so assuming both assumes nothing contradictory.

These assume of memory what the layers above do, and for an opening a little more (`OpenCallSetting`:
1,496 bytes of stack free, the System program's account no larger than 10 MiB, the instruction's data
after the accounts). They also assume two things that are always so on Solana and that lean-svm's
memory does not rule out:

- **No two full accounts of an instruction's input have the same address** (`DistinctAccounts`, in
  [`LeanDrop/VerifyChecks.lean`](LeanDrop/VerifyChecks.lean)). On Solana none do: a transaction lists
  each address once, and the runtime writes an account that an instruction names twice in full once,
  and after that as eight bytes pointing back at it. But lean-svm's memory can hold two full accounts
  with one address, and the model, which finds an account by its address, could then find the wrong
  one. It is stated once, and each case the proofs use follows from it and the instruction's own
  checks: the authority is not the buyer (a claim) or the payer (an opening), and in a handing back it
  is neither Core's own account nor the creator's.
- **The collection's data is long enough to hold its two counts** (`CollectionFits`), which the model
  writes without looking. This is not left as an assumption: an opening leaves it so
  (`openDrop_leaves_room_for_the_counts`, and the same with royalties), a claim keeps it
  (`claim_counts_with_the_collection`) and so does a handing back
  (`handBack_keeps_room_for_the_counts`, which also says both counts are untouched). Over a drop's
  whole life it is `Life.room`, [further on](#a-drop-and-its-collection).

With that assumption a handing back has one way through under the model: the account given as the
authority is at the collection's update authority's address, and that is not yet the creator's
(`handBack_takes_the_collection_from_its_authority`). Without it there is a second, and
`handBack_changes_only_the_authority` says which of the two held: an account bearing Core's own
address where the authority should be, which Core reads as "no authority given", once the creator
already holds the collection. On Solana that would be Core's program account named twice, which the
program refuses (tested).

<a name="the-treasurys-own-claims"></a>
**The treasury's own claims** ([`LeanDrop/VerifyOwn.lean`](LeanDrop/VerifyOwn.lean)). A claim's fourth
account, the treasury, may be the buyer named a second time, which Solana hands a program as eight
bytes saying "the same as the first" (`ClaimChecked` has both cases). Everything proven of the drop's
own account holds of such a claim as it stands: what it writes, the counts, the numbers, the window,
the allowlist, the limit, and every theorem of a drop's whole life, whose histories now include these
claims. What differs is the money:

- `claim_by_the_recorded_treasury`: the buyer of such a claim is the treasury the drop recorded, and
  signed.
- `claim_moves_nothing`: with nothing at the new NFT's address, and nothing to pay the drop's other
  treasuries, the claim reaches its call to Core without having changed one byte of any account: no
  price is taken. This needs no model of the System
  program, which is not called.
- `claim_moves_the_lamports` (this file's): otherwise, when it comes to call Core, the buyer holds what
  it held and what was at the NFT's address, less only the other treasuries' parts.
- `claim_makes_the_nft` (this file's): with Core as modelled, the NFT is made as for any claim, and the
  buyer ends with what it had, plus what was at the new assets' addresses, less what their accounts now
  hold, and less the other treasuries' parts once for each NFT. Its own part is not in that sum.
- `claim_counts_the_price`: the drop still counts one more minted and the price more collected for each
  NFT. So
  what a drop counts as collected is what each NFT was charged, not lamports that moved.
- `checked_setting_can_hold`: the assumptions of these can all hold at once, shown on a written-out
  input with seven full accounts, each with an address of its own, and the eight bytes of the repeat.

`claim_moves_the_lamports` and `payAndMint_moves` in `VerifyPayment.lean` hold of every claim, a
treasury that is the buyer being paid nothing. `claim_collects_what_the_treasury_got` and
`claim_makes_the_nft` in `VerifyCore.lean` assume that no treasury is the buyer, and the split the drop
recorded (`DropSplit`): of a treasury's own claim their conclusions are false, since nobody's lamports
go up by the whole price.

<a name="prefixes-are-text"></a>
**Prefixes are text** ([`LeanDrop/VerifyUtf8.lean`](LeanDrop/VerifyUtf8.lean),
[`LeanDrop/VerifyText.lean`](LeanDrop/VerifyText.lean)). "Text" here is no definition of ours. It is
Lean's own, `ByteArray.IsValidUTF8`, the one a Lean `String` is made of: the bytes are the UTF-8
encoding of some list of Unicode characters (`text_iff_chars`).

- `utf8Loop_iff`: the program's check goes through exactly when the bytes are text. It refuses
  everything that is not (`utf8Loop_sound`) and nothing that is (`utf8Loop_complete`).
- `utf8Width_eq_zero_iff`, `utf8Width_eq_succ_iff`: the table the check reads a character's length from
  is right. It gives 0 exactly when no character's encoding begins those four bytes, and otherwise the
  length of the one that does.
- The opening's checks (`OpenChecked`) now include that both prefixes in the instruction's data are
  text, and `openDrop_prefixes_are_text` says the prefixes an opening records in the drop are text.
- `nftName_text`, `nftUri_text`: so the name and the URI of every NFT, which are a prefix, a number and
  `.json`, are text.
- `History.text`, `History.nfts_are_text`: and they stay so. No instruction changes the prefixes, so
  at every point of a history that began with text prefixes, the next NFT's name and URI are text.

The opening checks its prefixes before it calls the System program and Core, and copies them into the
drop after. So `openDrop_prefixes_are_text` needs those calls to leave the instruction's data alone
(`openDrop_keeps_its_data`). On Solana no called program can write it. In lean-svm's model a called
program may write the accounts it is given, so the theorem assumes, beyond what the opening's other
theorems do, that the data lies after the last account, which is where a validator puts it. And
`History.text` takes the drop's first bytes to have text prefixes, which
`openDrop_leaves_text_prefixes` gives on such a machine: that is not part of what a history is, and
is part of what a [life](#a-drop-and-its-collection) is (`Life.text`).

<a name="what-the-calls-to-core-ask"></a>
**What the calls to Core ask** ([`LeanDrop/VerifySends.lean`](LeanDrop/VerifySends.lean),
[`LeanDrop/VerifyClaimSends.lean`](LeanDrop/VerifyClaimSends.lean)). Other layers
say what bytes the program has built when it comes to a call, and what a call may leave. This one says
what was sent. Of an opening, a claim and a handing back that go through, it gives the one call each
makes to Core as Core reads it (`asked`: the program called, each account named and whether it is writable
and whether it signs, the instruction's data, and the seeds signed with), in terms of the instruction's
own accounts and data, and with nothing assumed of Core:

| | an opening (`openDrop_sends`) | a handing back (`handBack_sends`) |
|---|---|---|
| program | Metaplex Core | Metaplex Core |
| accounts | the collection (writable, signs), the drop's authority, the payer (writable, signs), the System program | the collection (writable), the creator (writable, signs), the drop's authority (signs), the creator again as the new update authority, the System program, Core for "no log wrapper" |
| data | `CreateCollectionV1` of the collection's name, URI, royalty and creators, as the opening was given them | `[16, 0, 0]`: `UpdateCollectionV1`, no new name, no new URI |
| seeds | `"coll"`, the drop's address, the collection's bump: the seeds of the collection named | `"auth"`, the drop's address, the bump the drop recorded |

And a claim (`claim_sends`), whichever of the two kinds it is, since no treasury but the buyer is among
the accounts Core is given:

| | a claim |
|---|---|
| program | Metaplex Core |
| accounts | the new NFT (writable, signs), the collection (writable), the drop's authority (signs), the buyer as payer (writable, signs), the buyer again as owner, Core for "no update authority of its own", the System program, Core for "no log wrapper" |
| data | `CreateV1` of the name and the URI: the drop's prefixes, the next number, and `.json` for the URI; no plugins |
| seeds | `"auth"`, the drop's address, the bump the drop recorded |

A claim of several NFTs makes that call once for each, the first with the claim's sixth account as the
new NFT and the others with the new assets after it; the table is its first.
`claim_sends` also says what the claim did before its first call (`BeforeCore`: the treasuries' parts paid and the NFT's
address swept, where the System program is as modelled) and after its last (`AfterCore`: it wrote the answer
of its check of the NFT on its own stack, the drop's two counts and, on a drop with a limit, the buyer's
receipt, and nothing else; for a claim of several this takes `ManySetting` and the System program as
modelled, or a free claim).
`claim_asks_for_the_recorded_collection`: the collection named is the one the drop recorded.

- `Called`: "sent" means lean-svm's own call went through on that memory and that invocation, so Core
  answered it with success, and what the instruction left is what Core wrote where it may write
  (`Called.answered`, `Called.committed`).
- `openDrop_needs_core`, `claim_needs_core`, `handBack_needs_core`: on a machine where no call to Core
  succeeds, none of the three goes through. A program that skipped the call would not have these
  theorems. `claim_fails_with_only_system`: such a machine exists with the System program as modelled.
- `openDrop_asks_for_its_authority`: the authority an opening names to Core is the program's address
  for `"auth"` and the drop, as a SHA-256. `openDrop_asks_for_its_collection`: and the collection it
  names is the program's address for the very seeds it signs with, `"coll"` and the drop.
  `handBack_asks_for_the_recorded_creator`: the collection and the creator a handing back names are
  the ones the drop recorded.

What these do not say. lean-svm does not model the runtime's check that a program may sign for what it
marks as signing, so "signs" above is what the program asks for, not what the runtime grants. That is
why the opening checks the collection's address itself and does not leave it to the signing. The
authority account a handing back is given is not checked in that way: Core refuses one that is not the
collection's update authority.

Nothing is assumed of the System program for an opening or a handing back. A claim that calls it
more than once (several payments, or a payment and the sweep of its NFT's address), and for that case
alone `claim_sends` takes it to be
as lean-svm models it: in lean-svm's memory a System program that did anything at all could, in the
first call, enlarge what it may write in the second, and write over the address the claim goes on to
call. Solana gives a called program no such reach.

<a name="a-drop-and-its-collection"></a>
**A drop and its collection, through their whole life**
([`LeanDrop/VerifyLife.lean`](LeanDrop/VerifyLife.lean)). [A drop's whole life](#a-drops-whole-life)
follows the drop's own account and takes Core to do anything at all.
[If Core is as modelled](#if-core-is-as-modelled) is about one instruction. This joins them: the drop's
560 bytes and the collection's data together, from an opening through any number of claims and
handings back that went through, in any order, each on a machine where Core and the System program
are as modelled (`Life`). At every point of every such life:

- `Life.history`: it is a history, so everything proven of histories holds.
- `Life.counts`: the collection's own count of NFTs minted, and its count of NFTs held, both equal the
  number the drop has minted.
- `Life.collection_fixed`, `Life.name`, `Life.uri`, `Life.plugins`: the collection is byte for byte
  what the opening made, but for its update authority and those two counts. Its name, its URI and its
  royalties never change (`OpenRun.stays`: they are the ones the opening was given).
- `Life.authority_before`, `Life.authority_after`: the collection's update authority is the one the
  opening gave it, the drop's authority (`OpenRun.authority_is_the_drop's`: the program's address for
  `"auth"` and the drop), until a handing back, and the creator the drop recorded after one. A life
  has at most one handing back (`Life.hands_back_once`): once the collection is the creator's, none
  goes through.
- `Life.nfts`: the NFTs its claims made, one to five each, are as many as the drop has minted, no more than its cap, and
  the `i`-th made is exactly Core's asset `[1, buyer, 2, collection, name, uri, 0]`
  with the drop's prefixes and the number `i`: 1, 2, 3, … in the order claimed.
- `Life.text`, `Life.own_collection`: the prefixes are text and the collection recorded is the
  program's address for `"coll"` and the drop, with nothing assumed of the opening: a life's opening
  runs on a machine that gives both, where a history's needed them as hypotheses.
- `opening_can_hold`, `claim_step_can_hold`, `handBack_step_can_hold`: what each kind of step assumes
  of the machine, `DistinctAccounts` among it, can hold all at once. (These are not runs that go through: none is exhibited in Lean,
  which would mean working SHA-256 out in the kernel. `make diff` makes such runs.)

Three things are taken from outside the proofs. That Core is as modelled, which is tested. That the
drop's account stays as it is between the program's instructions, which is Solana's rule. And that
the **collection's** account does too, which is not Solana's rule alone: Core owns the collection and
changes it whenever its own rules let someone ask. So read all of the above as: of a collection that
nothing but this program's instructions has changed (AddPictures does not touch it). Two things can change one otherwise. An
owner who burns their NFT has Core take one from the count held (the count minted and the drop's
numbering are untouched: a test does it), so "held equals minted" is of a drop none of whose NFTs has
been burnt. And after a handing back the creator can have Core change anything. Whether any other
instruction of Core's lets someone who is not the update authority touch a collection is a question
about Core that nothing here answers.

<a name="a-good-claim-goes-through"></a>
**A good claim goes through** ([`LeanDrop/Ready.lean`](LeanDrop/Ready.lean),
[`LeanDrop/VerifyReady.lean`](LeanDrop/VerifyReady.lean)). Every layer above says what an instruction
that went through did. None says that one will go through, so none would catch a way of stopping
claims, such as the one this program once had: anyone could block a claim by sending a lamport to the
address of the NFT it was about to make (found by testing; fixed since). This layer is the other
direction.

`claimReady` is a condition Lean can compute on a claim and the state it starts in. It is the
claim's own checks passing (the program's own functions, run: its accounts, not sold out, in its
window, on the allowlist, under the wallet's limit) and then a list of named facts about the world,
each a small function of its own:

- the buyer holds what it pays the treasuries, the new NFT's rent and Core's fee, and nothing overflows;
- the new NFT's address holds no account yet (lamports sent there do not matter: the claim sweeps them
  to the buyer);
- the collection is Core's, is a collection, has the drop's authority as its update authority, has room
  for its counts, and neither count is full;
- the transaction marks the accounts a claim writes as writable, and names no account twice where it
  must not;
- the memory is laid out as a validator lays it out;
- and four the models do not need but the real chain does: the new NFT's key signed, the buyer is an
  ordinary wallet, and neither the buyer nor any treasury it pays is left below the rent-exempt minimum.

- `claim_goes_through`: with the System program as lean-svm models it and Core as modelled, **a claim
  for which `claimReady` is true goes through.** Nothing else is assumed. It covers every kind of
  claim on a drop with no pictures: with one treasury or a split among up to four, a treasury of its own or the buyer, with or without a limit per wallet, with or without an
  allowlist, of one NFT or up to five. It is not proven of claims on drops of pictures, which
  `make diff` tests instead. `good_claim_mints` adds what it then leaves of each (`Minted`).
- `a_claim_goes_through`, `the_good_claim_goes_through`: and there is one. On a written-out input
  (a drop with a price, a separate treasury, and lamports someone had sent to the NFT's address, so
  that all three calls are made), Lean's kernel computes `claimReady` to be true, and so a run of
  `claim` that goes through is exhibited inside Lean: the first.
- `the_split_claim_is_ready`, `the_split_claim_pays_both`, `the_split_claim_goes_through`: and one on a
  drop that splits its price 60 and 40 between two treasuries, where the kernel computes that the claim
  is ready, pays 600 and 400 of a price of 1,000, and goes through.
- `the_triple_claim_is_ready`, `the_triple_claim_is_of_three`, `the_triple_claim_goes_through`,
  `the_triple_claim_mints_three`: and one claim of three NFTs, which the kernel computes to be ready, to
  go through, and to mint NFTs numbered 1, 2 and 3, leaving the drop's count at 3.
- `the_phase_claim_is_ready`, `the_phase_claim_pays_the_second_price`,
  `the_phase_claim_collects_the_second_price`: and one in a drop's second phase, which the kernel
  computes to be ready, to pay the treasury the second phase's price of 2,000 and not the drop's own
  1,000, and to count 2,000 collected.
- `claim_finds_its_split`: every claim that goes through has its other treasuries as the program found
  them, so the theorems that take them (`∀ sp, SplitChecked …`) are about every claim, not none.

So, under the two models, nothing can stop a claim that passes its own rules but one of the listed
facts being false, and each is the buyer's to make true (their balance, a fresh key for the NFT), the
transaction's (its flags), or this program's (the collection's state, which only its instructions
change while the drop runs). That the real Metaplex Core and the real runtime let every such claim
through is tested and not proven: `make diff` evaluates `claimReady` on every random claim and fails if
the real chain refuses one it calls good (below).

<a name="random-pictures-proven"></a>
**Random pictures** ([`LeanDrop/VerifyPictures.lean`](LeanDrop/VerifyPictures.lean),
[`LeanDrop/VerifyAddPictures.lean`](LeanDrop/VerifyAddPictures.lean),
[`LeanDrop/VerifyDraw.lean`](LeanDrop/VerifyDraw.lean),
[`LeanDrop/VerifyRandom.lean`](LeanDrop/VerifyRandom.lean),
[`LeanDrop/VerifyPictureMint.lean`](LeanDrop/VerifyPictureMint.lean)). Of those functions and
instructions as lean-svm runs them:

- `openPictures_ok`, `openDrop_records_pictures`: an opening of a drop of pictures had seven accounts,
  the seventh its pictures account, this program's, at the address the System program derives from the
  drop's with the seed `pictures` (`isPicturesKey`), of the size for the number of pictures; and it
  records that number in the drop.
- `addPictures_ok`: an adding of pictures that goes through was signed by the wallet the pictures
  account records, for a drop of pictures and its own pictures account; it began at the first picture
  not yet added, had at least one and went no further than the last; each picture it wrote has a supply
  of at least 1, none minted, and a name of 1 to 32 bytes that is text; the supplies added so far come
  to no more than the cap, and to the cap exactly once every picture is in. It writes only those
  pictures, the sum and the count added, and never the drop's account (`addPictures_keeps_the_drop`).
- `addPictures_after_all`: once every picture is in, no adding goes through.
  `addPictures_sets_what_is_left`: and what all the pictures have left between them is then the cap.
- `pickLoop_ok`, `drawPicture_ok`: the draw goes through only on a drop not sold out; the picture it
  picks is one of the drop's and had some left; it adds one to that picture's count minted and writes
  nothing else but its own 88 bytes of stack. `drawPicture_one_fewer`: so what the pictures have left
  between them goes down by exactly one, the picture drawn never mints more than its supply, and no
  other picture changes.
- `aloneRule_ok`: if the rule passes, every top-level instruction of the transaction is this
  program's, the System program's or Compute Budget's, and the one running is this program's own.
- `claim_checks_its_pictures`, `claim_waits_for_every_picture`: a claim that goes through on a drop of
  pictures that is not of packs was given its own pictures account, writable, with every picture added when the claim began,
  and the SlotHashes and Instructions sysvars, and was alone in its transaction.
- `pictureData_run`, `pictureCreateData_run`: the data a claim on a drop of pictures builds for an NFT
  is Core's `CreateV1` of the name `<the picture's name> #<number>` and the URI
  `<the drop's URI prefix><the picture's index>.json` (`pictureName`, `pictureUri`).
- `mint_run_pics`, `mint_keeps_pics`, `payAndMint_call_pics`: minting an NFT of a drop of pictures
  draws its picture, counts it, and calls Core with that data; it takes 408 bytes of stack to the call
  (112 more than on a drop with none: 88 for the draw, 48 for the two numbers, less the 24 a drop with
  none takes for its one), and writes nothing above the stack but the lamports a claim moves and the 4
  bytes of the drawn picture's count.
- `claim_names_its_picture`: so a claim on a drop of pictures (not of packs) asks Core, for its first NFT, for an
  asset with that name and URI, of a picture that had some left, read as the drop and its pictures
  account were when the claim began.
- `claim_counts_its_picture`, `claim_keeps_what_is_left`: a claim of one NFT on a drop of pictures (not
  of packs) adds
  one to the drawn picture's count, one to the drop's count minted, and changes no other byte of the
  pictures; so what the pictures have left between them and what the drop has minted add up to what
  they did, and a drop whose pictures had left its cap less what it had minted still does; and the
  picture drawn has minted no more than its supply.
  These take where the pictures account is as given (`PicsSetting`: after the claim's accounts and
  before a receipt's data, with room for its entries, and every picture's name no longer than 32
  bytes, as every picture added has).

**Not proven yet of drops of pictures**, and tested instead (`make test`, `make diff`):

- what a whole claim on one writes and leaves alone beyond the pictures, and the lamports it moves;
- of a claim of more than one NFT: what it asks Core for past the first, and its counts of pictures;
- that the stack a whole claim on one takes, 10,320 bytes at the most for five NFTs, fits in the room
  assumed (10,440): it is proven of each NFT's minting (408 to its call);
- that no picture ever mints more than its supply over a drop's whole life: it is proven of each draw,
  of the last adding of pictures and of each claim of one NFT, and not yet of claims of several or of
  histories;
- that a claim on one for which `claimReady` is true goes through, and a written-out claim on one that
  Lean's kernel computes to go through;
- that a claim before every picture is added is refused with 6009 in particular: what is proven is that
  no claim goes through before then;
- anything about how random the draw is. See [Random pictures](#random-pictures): it is not secret.

<a name="pack-drops-proven"></a>
**Pack drops** ([`LeanDrop/VerifyPacks.lean`](LeanDrop/VerifyPacks.lean), with the restated theorems
of the layers above). Of those functions and instructions as lean-svm runs them:

- `openDrop_records_cards`, `openDrop_records_a_pack`: an opening checks the cards per pack it is given
  to be at most 5, and records them at byte 554; on a drop of packs it has designs and names no
  creator, and on the machine an opening runs on the drop then records a creator of 32 zeros.
  `handBack_needs_the_creator`: a handing back that goes through was signed by the creator the drop
  records, so on a drop of packs by the System program's address, for which no wallet holds a key: no
  drop of packs is ever handed back.
- `addPictures_ok`, `addPictures_keeps_the_sum`, `addPictures_sets_what_is_left`: on a drop of packs
  the supplies added come to no more than the cap times the cards per pack, and to exactly that once
  every design is in.
- `packRule_run`, `claimPictures_run`, `claim_checks_its_pictures`, `claim_waits_for_every_picture`: a
  claim on a drop of packs was given the drop's pictures account after Core's program, this program's,
  at its address, with every design added; it takes no sysvar, and the pack's URI is the URI prefix
  and `pack.json` (`packData_run`, `mint_run`).
- `packAccounts_ok`, `findCards_ok`, `checkPack_ok`, `openPack_run`: an opening of a pack step by step:
  its accounts, its cards, the pack, the count of packs opened, Core's burn, the cards, and the count
  written back.
- `openPack_was_given`: an opening of a pack that goes through was signed by the holder, its first
  account; was given an open drop of this program's that is of packs, the drop's collection, the
  System program and Core; on its drop's designs, every one added and the opening alone in its
  transaction (`PicturesChecked`); exactly one new account for each card of a pack, each a full entry
  that signed, listed in 40 bytes of stack; and a pack that is a Core asset of the drop's collection
  whose URI is the drop's URI prefix and `pack.json`, owned by the holder (`HoldsPack`), as the
  accounts were when the opening began.
- `openPack_checks_keep`: up to Core's burn, an opening writes only its stack.
  `openPack_counts_one_more`: an opening goes through only with fewer packs opened than minted, and
  leaves the count opened one more: so it goes up by one each opening and never passes what was minted.
- `drawCard_ok`, `drawCard_one_fewer`: a card's draw picks a design of the drop's that had some left,
  counts it and writes nothing else but its stack; so the designs have one fewer left between them.
  `openCard_draws`, `cardLoop_cards`, `drawCard_lt`: an opening draws each of its cards, on the count
  of cards minted before it, and a draw goes through only while that count is below the designs'
  supplies added up.

**Not proven yet of drops of packs**, and tested instead (`make test`, `make diff`):

- what Core's burn and the cards' calls write: that they leave the drop, the pictures account's other
  bytes and the cards' accounts as the tests see them, and that the cards are the assets
  `openCard` asks for; each card's draw is proven in the state it is made in, not against the state
  the opening began in;
- that the count of cards minted is always the packs opened times the cards per pack, and so that no
  design mints past its supply over a drop's whole life;
- that the drop's minted count is unchanged by an opening (it is read, and the opening does not write
  the drop, but Core's calls are not yet proven to leave it);
- that an opening for which the program's own checks pass goes through (`openReady`), and a
  written-out opening that Lean's kernel computes to go through;
- that a claim of packs for which `claimReady` is true goes through: `claim_goes_through` is of drops
  with no pictures;
- that opening a pack is refused with 6011 in particular when the pack is not one: what is proven is
  what an opening that goes through was given;
- that an opening is never refused for its drop's being sold out or stopped: `openPack_run` lays out
  every step an opening runs, and none of them reads the drop's start, stop, phases or cap, but no
  theorem says that the outcome does not depend on them;
- anything about how random the draw is. See [Pack drops](#pack-drops): it is not secret.

**Not proven, and tested instead:**

- That only the buyer can make their receipt, and that there is one for a wallet and a drop. That rests on
  SHA-256 and on the System program's rules for `create_with_seed` addresses.

- That the account checks are enough. Each is proven to do what it says; that no misuse gets past them is
  a claim about every possible misuse, which these theorems do not make. The tests try the ones we know.
- That the real Metaplex Core is the model of it. What an opening and a handing back leave in Core's
  accounts, and what a claim leaves there beyond the NFT itself (lamports, the collection's counts), is
  proven of the model ([above](#if-core-is-as-modelled)), which is our reading of Core. The NFT a
  claim leaves is proven of [any Core](#the-nft-whatever-core-does). That the real Core does the same is tested: `make diff` compares every account after every
  instruction that goes through, and the tests read each NFT and each collection back from the real Core.
  Where the real Core refuses a call, nothing is proven of it.
- That Lean's text is Rust's. The check is proven against Lean's definition of well-formed UTF-8, and
  Core reads names with Rust's `str::from_utf8`. Both follow the Unicode Standard's table; the tests
  compare the program with Rust's on 24 kinds of bytes that are not text and on 600 random prefixes.
- That lean-svm's model of the runtime is the validator's: what a called program may write, and what the
  System program's transfer does. The theorems about an instruction's calls are about that model; the
  tests check balances on the real System program.
- The compilation to sBPF. lean-svm validates its own translation, and `make diff` (below) tests it. See
  [What the compiler is trusted for](#what-the-compiler-is-trusted-for).

## Tests

`make test` runs `build/lean_drop.so` in [LiteSVM](https://github.com/LiteSVM/litesvm) (Agave's runtime)
beside the real Metaplex Core program, as it is on mainnet: 432 checks.

The runtime is given the features active on mainnet: LiteSVM's own list of them, made on 2026-10-26, and
the two activated since, which change how a program's memory is mapped and checked
(`virtual_address_space_adjustments` and `account_data_direct_mapping`, live on mainnet from slots
473,472,000 and 473,904,000). A new feature on mainnet has to be added by hand
(`SINCE_LITESVM` in [`tests/src/main.rs`](tests/src/main.rs)).

`make features` checks that this is still so: it asks a mainnet RPC node which of the features the tests
know of are activated, and fails if mainnet has one on that the tests do not. A workflow
([`.github/workflows/features.yml`](../.github/workflows/features.yml)) runs it every week. Today mainnet has
254 of the 287 known features on, and the tests the same 254. It can only ask about features this
version of Agave's crates knows: one newer than those is not seen until the crates are updated.

- **A simple drop**: three NFTs at 0.1 SOL. Each claim's NFT is read back from Core's account: its owner,
  collection, name and URI, what it cost its buyer, what the treasury received, and what the drop and the
  collection count. The fourth claim is refused, and so is minting into the collection around the drop.
- **Names and numbers**: a free drop of twelve, the longest name and URI there can be with a number of
  twenty digits, and a drop with no prefixes.
- **Prefixes are text**: a drop named in accented letters, another script and an emoji mints NFTs so
  named. The first and last character of each length go through. Refused with error 6007, as the name
  prefix and as the URI prefix: 24 kinds of bytes that are not text (a continuation byte alone, the
  overlong forms, the surrogates, anything past U+10FFFF, characters cut short), and a prefix that ends
  in the middle of a character which the next field goes on with. Then 600 openings with prefixes of
  random characters and random bytes: each goes through exactly when Rust's `str::from_utf8` takes
  both. And what Core itself does with a name that is not text, for the collection and for an NFT: it
  refuses.
- **The collection**: the opening made it, Core's, at the program's address, with the name and URI
  given, the drop's authority as its update authority, empty and with no plugins. Refused: an opening that
  names the creator, or another drop's authority, as the update authority; one on a collection made
  beforehand, on another drop's collection, or with the wrong bump; and one whose collection is at a
  keypair's address with the keypair signing the transaction, which the runtime would let through. An opening whose collection's address
  someone sent a lamport to, or 5 SOL, goes through, and the payer has what was sent. With royalties of 5% to two
  creators the collection has one plugin, `Royalties`, with no authority, and a claim on it goes through;
  shares that do not add up to 100, or six creators, are refused. And what Core allows on a collection
  made by someone else: its delegate mints into it directly.
- **A start and a stop**: a drop that starts in 100 seconds and stops in 200. Claims before the start
  and a second before it are refused, one at the start and one a second before the stop go through, and
  one at the stop and one long after are refused. A drop with only a start, one with only a stop, and
  openings refused because the stop is not after the start. The tests set the chain's clock.
- **Handing the collection back**: a drop of two whose creator is also its treasury. Refused: handing
  back with none or one of the two minted, by someone else once it is sold out, without the creator's
  signature, with another drop's collection or authority, or another program in Core's place; and the
  creator renaming the collection before it is theirs. Once it is sold out the creator takes the
  collection: Core has them as its update authority, the drop's account and the rest of the collection,
  royalties included, are as they were, and the creator can then rename the collection and an NFT in it.
  A second handing back is refused by Core, and with Core's own account as the authority by the
  program. A drop with a stop is handed back at its stop, with one of ten minted, and not a second
  before; one with no stop is not, thirty years on. A sold out drop that names no creator is handed to
  nobody. One wallet that pays for an opening and is its creator takes the collection back.
- **An allowlist**: a drop with a list of five wallets records the root of their tree. Wallets on the
  list claim with their proofs, more than once. Refused: a wallet not on the list with no proof, with
  another wallet's, or with the proof of a place in the tree no wallet has; and a wallet on the list with
  another path, another wallet's proof, a bit of its proof changed, a level short or a level too many, a
  byte missing, or more hashes than a claim may carry. A list of one wallet, whose proof is empty. A list
  and a limit together. A list of a thousand, where the 777th claims with ten hashes. On a drop with no
  list, anyone claims, with a proof in the data or none. And `scripts/allowlist.py` on a list of seven:
  the same root and the same claim data as the tree the tests make, a drop opened with its root takes a
  claim with its data from that wallet and from no other, and it refuses a wallet not on the list, a
  wallet named twice and an empty list.
- **Phases**: a drop in three phases, the first a presale with a list. Nobody claims before it; in it
  a wallet not on its list is refused, even with the listed wallet's proof, and the listed wallet pays
  the presale's price; once the second phase starts anyone claims at its price, then at the third's,
  and the drop counts the 0.06 SOL the three sold for; at the stop the last phase ends. Openings
  refused: a second phase that starts with the first or before it, a third before the second, a stop
  before the last phase starts, a price that times the supply does not fit, and four phases. A free
  first phase pays nothing and a paid one after it 0.1 SOL.
- **Random pictures**: a drop of three pictures, of 1, 2 and 3. A claim before any picture is added, and
  with one of three added, is refused with 6009. Batches refused: one that begins past or before the
  first picture not yet added, goes past the last, is empty, has a name empty, of 33 bytes, not text or
  cut in the middle of a character (6007), a supply of 0, supplies over the cap, a last batch that
  comes to less or more than the cap, data cut short or a byte too long, from another wallet, unsigned,
  with another drop's pictures account or one not writable, and for a drop with no pictures; none of
  them changes the pictures account. Once all are in, no further batch is taken. Openings refused:
  without the pictures account, of 101 pictures, of more pictures than the cap, with the account of the
  wrong size, never made, at another address or another drop's, and a seventh account on a drop with no
  pictures. Claims of 1, 2 and 3 sell it out, each NFT read back from Core with its drawn picture's name
  and number and its picture's URI, and each picture minting exactly its supply. Claims refused: without
  the three accounts, with Clock or a look-alike account in place of a sysvar, the two sysvars the other
  way round, another drop's pictures account, one not writable; with another program's instruction
  before it, after it, or SPL Token's (6010); and called through another program
  ([`LeanDrop/Relay.lean`](LeanDrop/Relay.lean), built for the tests and never deployed: 6010). With
  Compute Budget's instruction and a System transfer it goes through, and so do two claims in one
  transaction. On a drop of ten pictures of 1 to 10, every NFT is the picture the draw says, no picture
  ever passes its supply, claims of five draw several pictures, and sold out each has minted exactly its
  supply. A drop of 100 pictures with names of 32 bytes is loaded in four batches of 25, each fitting
  in a transaction, and twenty claims on it draw 19 different pictures. With a split, three phases and a
  limit, its rules hold as on a drop of one picture. The largest claim, five NFTs on a drop of pictures
  with four treasuries and a limit, is 19 accounts and 1,085 bytes of a transaction's 1,232, and goes
  through in 94,297 compute units.
- **Pack drops**: a drop of 4 packs of 3 cards, of three designs of 5, 4 and 3, records its cards per
  pack. Openings refused: packs of 6 cards or of 255, packs with no designs, more designs than the cap
  times the cards, and packs and cards Core could not count in 32 bits (one at that limit opens, and so
  does one pack of five cards of five designs), and an opening of packs that names a creator, where the
same opening with no packs opens. Designs refused: a last batch that comes to the cap and
  not the cap times the cards, one short of it, one past it. A claim of a pack before every design is
  added is refused with 6009. Then a claim mints `Pack #1` at `ar://packs/pack.json`, the buyer's, and no
  card is drawn; refused without the pictures account or with another drop's; a claim of a pack with a
  Memo instruction beside it goes through; a claim of two sells it out. Opening the first pack: its three
  cards are the designs the draw says, named after them and numbered 1 to 3, the holder's; the pack is
  burned, one byte of Core's holding a byte's rent and Core's fee; the holder is out the cards' rent and
  fees and has the pack's rent back but a byte's; the collection has minted 7 and holds 6, and the drop
  is unchanged. Openings refused: by someone else (`IllegalOwner`); of a card, another drop's pack with
  the same prefixes, the pack already burned, a wallet (6011); with a card fewer or a card more, a card
  that did not sign or named twice; with a Memo instruction, through another program (6010); with
  Clock for SlotHashes, another drop's pictures account or collection, the pictures account not
  writable, no holder's signature; on a drop claimed directly (6011) or one whose designs are not all
  added (6009); and none of them changes anything. A pack sent through Core to another wallet is opened
  by it, cards 4 to 6, and no longer by the sender. Once every pack is opened, each design has minted
  exactly its supply, and handing back is refused, whoever asks, and the collection is the drop's
  authority's still. A pack is opened after the drop's stop and a hundred years on, and the last pack of
  a sold out drop opens. A pack burned through Core directly can never be opened, and once the other
  pack of its drop is opened the drop is sold out with one card of its design never minted, for good. With a split, two phases, an allowlist and a
  limit of three, the receipt counts packs. Eleven packs of five on ten designs of 1 to 10, claimed
  and opened at random: every card the design drawn, numbered 1 to 55 once each, no design past its
  supply, each at exactly its supply at the end, the collection 66 minted and 55 held. The largest
  claim of packs, five with four treasuries and a limit, is 17 accounts, 1,019 bytes and about 93,300
  compute units; the largest opening, five cards on a drop of 100 designs with names of 32 bytes and a URI
  prefix of 128, is 16 accounts and 6 signatures, 953 bytes, and about 80,000 to 82,500 compute units (the draws, and so
  how far each walks the designs, change with the keys, which are new each run).
- **Lamports sent to a new NFT's address beforehand**: on a drop with a price and on a free one, a claim
  whose new address someone sent a lamport to, or 5 SOL, goes through, and its buyer ends with exactly
  what was sent more than after a claim nobody interfered with.
- **The treasury claims from its own drop**: it gets the NFT and is out the NFT's rent and Core's fee
  and nothing else, where another wallet is out the price as well; the drop and the collection count
  the claim like any other. Refused: a buyer who is not the treasury named in its place, and the drop,
  the collection or the new NFT named twice. On a drop with a limit and an allowlist the treasury claims
  with its receipt and its proof, once. And from a free drop.
- **A limit per wallet**: a drop of ten with two to a wallet. A wallet's first claim makes its receipt, its
  second goes through, its third is refused and costs nothing, and another wallet is not held to its
  count. Refused: a claim before the receipt exists, without it, with another wallet's, with the wallet's
  own for another drop, with an account of the program's at no receipt's address, with a receipt that is
  not writable or of the wrong size, and with a receipt on a drop that has no limit. A receipt whose
  address someone sent a lamport to first is made in three steps and then works.
- **A claim does not take Core's word**: Core's address is given to a stand-in
  ([`LeanDrop/StandIn.lean`](LeanDrop/StandIn.lean), built for the tests and never deployed) that says
  yes to everything and leaves at the NFT's address whatever the test tells it to. With the right NFT
  the claim goes through. With any of 17 others it is refused with error 6008 and nothing is counted:
  no account at all, an account that is no asset, another owner, an update authority of its own, no
  collection or another one, another name, number or URI, a length that does not match, a byte more or
  fewer, something after the URI.
- **Who can change a claimed NFT**: nobody, while the collection is the program's. Renaming one is refused for whoever opened the drop and paid
  for its collection, for its owner, and for a stranger. And what Core allows on a collection made with a
  keypair: that key alone renames an NFT in it. What an owner can do is burn their own NFT: the
  collection then holds one fewer and has minted as many as before, and the next claim is the next
  number.
- **The cap and Core's count**: Core counts a collection's NFTs in 32 bits. With a drop's accounts written
  as they would be at the end of the largest drop there can be, its last NFT, number 4,294,967,295, is
  minted, and the drop is then sold out. With the drop's own cap written one higher, Core refuses the mint.
- **What must be refused**: a drop of nothing, of more NFTs than Core can count, a sale that does not fit
  in 64 bits, prefixes too long, an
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
`LeanDrop.entrypoint` on it as Lean, with lean-svm's model of the System program and this repository's
model of Metaplex Core ([`LeanDrop/CoreModel.lean`](LeanDrop/CoreModel.lean)) answering its calls.
[`tests/src/diff.rs`](tests/src/diff.rs) makes random instructions,
a third as they should be and the rest with one or two things done to them (an account replaced, a flag
flipped, an account named twice, one left out or added, the data changed), gives each to
`build/lean_drop.so` in LiteSVM, beside the real System program and the real Core, and to the Lean
definition, and compares:

- the return code, on every instruction the program accepts or refuses;
- of every claim, whether `claimReady` called it good, and if it did, that the real chain let it
  through: the test of [a good claim goes through](#a-good-claim-goes-through) beside the real Core;
- after one that goes through, **every account the instruction names**: its owner, its lamports, its
  length and every byte of its data. That is the drop, and it is also everything the two other programs
  did: the NFT Core made, the collection and its counts, the collection an opening made with its
  royalties, the update authority a handing back wrote, Core's fee, the rent, the price paid.

So the one test checks two things: that the compiled program does what the Lean definition says, and
that the two models say what the real System program and the real Core do, on the calls this program
makes.

On 20,000 instructions, tried at ten different times around the drops' starts and stops, the two sides
agreed on every one: 1,318 went through and left every account the same (372 openings, 709 claims, 68
of them by the drop's own treasury, and 237 handings back) and 17,359 were refused with the same
error, some 660 of them claims the allowlist turned away and some 100 openings whose prefixes were not
text. One opening in three has prefixes of
characters of several bytes, a third of those with bytes that are no character. One claim in eight is
made on an address someone has sent lamports to. (The counts move a little
from run to run: the keys are new each time.) The other 1,323 failed inside the System program or Core
or at the runtime's checks on a call. There the Lean side must have got as far as the call, and may
have gone on: the models refuse less than the real programs do (see
[A model of Metaplex Core](#a-model-of-metaplex-core)). Breaking the Lean side on purpose was caught
each time it could be: another error code, a count off by one, a letter of the URI, Core's fee off by a
lamport, the rent off by a byte, a byte of the royalties' registry, the collection's count of NFTs held.
`make diff N=20000` runs as many as asked for; 3,000 take about half a minute.

Of the claims, 271 in 6,000 instructions were called good by `claimReady`, and the real chain let
every one of them through; and every claim that went through had been called good. With one of
`claimReady`'s conditions taken out on purpose (that the buyer can pay the NFT's rent and Core's fee),
the test failed at once: the real chain refused 12 claims it then called good.

Drops of random pictures are tried as their own kinds: openings of them, additions of pictures, and
claims on them with the draw's SlotHashes and the Instructions sysvar given to both sides. On 3,000
instructions, the two sides agreed on every one: 10 openings of drops of pictures, 87 additions and 136
claims on such drops went through and left every account the same, the NFT's drawn picture included;
`claimReady` called all 136 of those claims good and the real chain refused none of them.

Drops of packs are tried as their own kinds too: openings of them, claims of packs, openings of packs
(most by a pack's holder, some of a card, another drop's pack or any account, by someone else, with a
card's address sent lamports, beside Compute Budget's or a Memo's instruction, and then with one or two
things broken as above), and handings back of drops of packs, sold out or past their stop, with every
pack opened or some still sealed. An opening
of a pack is called good by `openReady` (in [`LeanDrop/Ready.lean`](LeanDrop/Ready.lean)), which is to
an opening what `claimReady` is to a claim, but of which nothing is proven yet. On 3,000 instructions the
two sides agreed on every one: 8 openings of drops of packs, 49 claims of packs and 94 openings of packs
went through and left every account the same, the burned pack and each card's drawn design included;
all 176 handings back of drops of packs were refused, with the same error on both sides; `claimReady`
called all 49 of those claims good and `openReady` all 94 of those openings, and the real chain refused
none of them. Most openings of drops of packs name no creator, and the others are refused. With one of `openReady`'s conditions taken out on purpose (that the
cards' addresses hold no account yet), the real chain refused 2 openings it called good.

Where the real chain fails inside a call and the Lean side was refused by the program itself after it,
the two still agree if a call of the Lean side's went through first (the model reports whether one did):
a claim of several, or an opening of a pack, can be refused after its first call, by the models going
on where the real runtime stopped.

This is a test, not a proof: it says the compiled program did what the Lean says on the instructions
tried.

### A model of Metaplex Core

lean-svm models the System program and not Core, and until this model every theorem here took Core to do
anything at all. [`LeanDrop/CoreModel.lean`](LeanDrop/CoreModel.lean) says what Core does with the four
instructions this program sends it, and with nothing else:

- **`CreateCollectionV1`**, with no plugins or one `Royalties` plugin with no rule set and no authority.
  The collection's address must hold nothing. What is made is `[5, update authority, name, uri, 0, 0]`
  and, with royalties, Core's plugin header, the plugin as given and its registry; the payer pays its
  rent. Royalties over 100%, shares that do not add up to 100 and a creator named twice are refused.
- **`CreateV1`**, of an NFT into a collection, with no plugins. The NFT's address must hold nothing, and
  the authority must be the collection's update authority. What is made is
  `[1, owner, 2, collection, name, uri, 0]`; the payer pays its rent and Core's fee of 0.0015 SOL, both
  of which stay in the NFT's account; and the collection counts one more minted and one more held.
- **`UpdateCollectionV1`**, with no new name or URI: the new update authority's address is written over
  the old, and nothing else changes.
- **`BurnV1`**, by its owner, of an NFT with no plugins in a collection, with no compression proof. What
  is left is Core's account of one byte, a 0; the rent of the other bytes is sent to the payer, and
  whatever else the account held, Core's fee among it, stays; the collection holds one fewer and has
  minted as many as before. That is Core's `close_program_account` and `decrement_size`, as its source
  has them, and as the real Core does in the tests.

It is our reading of Core, tested and not proven: nothing in this repository is a theorem about the
program at `CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`. What it is good for is this:

- **Where the real Core goes through, the model does exactly the same**, as far as `make diff` has
  tried: every byte, every lamport.
- **Where the real Core refuses, the model may go through.** Core and the runtime check more than is
  modelled (the runtime checks, before Core runs, that the caller may sign for what it marks as
  signing, which lean-svm does not model). So what rests on the model is about calls that go through.
- **It is only tested on what this program sends.** A handing back always names its creator both as
  the one paying and as the new authority, so the test cannot tell whether the model takes the new
  authority from the right one of the two; and it says nothing true of plugins, or of instructions,
  that a drop never uses.
- The rent an account needs is the cluster's to set, and is a parameter of the model (the tests take
  it from LiteSVM).

What the program's first three instructions leave behind when Core is as this model says is proven (not yet OpenPack's, nor the changes pack drops made to the opening and the claim):
see [If Core is as modelled](#if-core-is-as-modelled).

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
make features   # do the tests run under the features mainnet has on now?
make test       # the LiteSVM checks (Rust)
make proofs     # what each theorem rests on: Lean's three axioms at most, or it fails
make audit      # that the program keeps to what lean-svm compiles faithfully
make diff       # the compiled program beside the Lean definition, on 3,000 random instructions
make onchain PROGRAM=<address>   # is that program this commit's build, and can it be replaced?
make allowlist LIST=wallets.txt  # a drop's allowlist: its root and its wallets' proofs
```

Needs Lean 4.36 through [elan](https://github.com/leanprover/elan) (lean-svm is fetched by Lake), and for
the tests Rust and Python 3 (`make fixtures` downloads Metaplex Core from a mainnet RPC node). Deploying,
and `make onchain`, need the Solana CLI 4.x, the first to know sBPF v3.

## On devnet

The program is deployed on Solana **devnet**, for testing, at

    WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk

It was first deployed on 2026-12-01 from commit `22cd495`, and upgraded on 2026-12-02 to the program
with random pictures and then to the program with pack drops, as this commit builds it: 50,120 bytes,
sha256 `ae9baca5f3c8278c867b2b4ae8e20c6fde01fe84b61101509f228dff86e0457b`. With this commit checked
out, `make onchain PROGRAM=WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk URL=devnet` answers "the same
program".

It is a test deployment and **can be replaced**: its upgrade authority is the wallet that deployed it,
`Bk9KUk33akWpSNEvvqGcLukZPvsbc3qj7ptCUVPErxWS`, and it will be upgraded as the program changes. What
runs there at any moment is whatever `make onchain` says it is, on the commit it names, and nothing
here promises more. It is not on mainnet.

## Is a deployed program this source, and can it be replaced?

The proofs are about this source. To check that a program on chain was built from it, and whether anyone
can put another program in its place:

```sh
make onchain PROGRAM=<address> URL=devnet            # or mainnet-beta, or an RPC URL
make onchain PROGRAM=<address> URL=devnet FINAL=1    # and fail unless it can never be replaced
```

It builds `build/lean_drop.so` from the commit checked out (which checks every proof), dumps what runs at
that address and compares the two byte for byte. A program's account can be larger than its code, so the
bytes past the build must all be zero. It answers "the same program" or "a different program", and fails
on the second.

That only means something if a commit gives the same bytes on every machine. CI
([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)) builds on Linux and on macOS on every push and
fails unless the two builds are identical. It also runs every proof, refuses a `sorry`, and on Linux runs
`make test` and `make diff`.

**Who can replace it.** A program deployed in the usual way has an upgrade authority, and whoever holds
that key can put another program at the same address at any time. Until that authority is removed, a
match says what runs there now, and nothing about tomorrow. `make onchain` prints the authority, or that
there is none ([`scripts/authority.py`](scripts/authority.py) reads it over RPC), and with `FINAL=1` fails
unless there is none. `solana program set-upgrade-authority <address> --final` removes it, for good.

**The explorers' "verified build".** Explorers mark a program as verified when
[solana-verify](https://github.com/solana-foundation/solana-verifiable-build) can rebuild it from its
repository: it runs `cargo build-sbf` in a Docker image, in a folder that must hold a `Cargo.lock`, and
compares the result with what is on chain. This program is not Rust, but solana-verify takes any image
(`--base-image`), so this folder has one ([`verify/Dockerfile`](verify/Dockerfile)): the pinned Lean
toolchain, and a `cargo` that runs `make` and puts the program where solana-verify looks for it.
[`Cargo.toml`](Cargo.toml) and [`Cargo.lock`](Cargo.lock) are stubs for solana-verify to find the
program by; they build nothing.

A workflow ([`../.github/workflows/verified-build.yml`](../.github/workflows/verified-build.yml)) builds
that image, has solana-verify 0.5.2 build the program in it, and fails unless the result is byte for
byte the program a plain `make` builds from a checkout of its own. It passes, and the program it builds
is the one deployed on devnet. The image is built there and published nowhere, so the explorers' mark
itself is not had yet: that needs the image where the verifying service can fetch it, and the deployed
program submitted to it.

Short of the mark, what it stands for can be checked by anyone, in its three parts:

- **A commit gives the same bytes on any machine**: CI, as above.
- **The deployed bytes are those bytes**: `make onchain`, as above. So that this need not rest on this
  repository's script, it ends with the program's hash as solana-verify computes it: the SHA-256 of the
  code without the zeros after it ([`scripts/program-hash.py`](scripts/program-hash.py)).
  `solana-verify get-program-hash -u <url> <address>` prints the same for the address, `make` prints
  it for the build, and CI puts it in the summary of every run.
- **Nobody can put another program there afterwards**: `FINAL=1`, as above.

What this does not show is that the bytes do what the source says: that is the compiler's part, which is
listed above as not proven and which `make diff` tests.

## Limits

- While a drop runs, nobody can change its collection or an NFT in it. That rules out a drop whose NFTs
  are revealed or corrected while it is still minting.
- **After a handing back, the creator is trusted.** They can rename the collection and every NFT in it,
  change their URIs, add plugins, and mint more NFTs into the collection than the drop's cap. The cap,
  the numbering and "nobody can change a claimed NFT" are promises of the drop while it runs, and for
  good only on a drop opened with no creator. Royalties stay fixed either way.
- A creator cannot be named or changed after the opening, and a drop with no stop that never sells out
  never hands its collection back.
- The opening does not check the treasuries' addresses or the creator's, only that no treasury is named
  twice: a wrong treasury is a drop that
  pays the wrong address, or one no claim can go through on (if it is one of the claim's other accounts).
- Royalties are the only plugin a drop's collection can have.
- At most five NFTs per claim, so the program's stack and a transaction's accounts stay within Solana's limits.
- "Text" means well-formed UTF-8 and nothing more. A prefix can still hold control characters,
  characters that do not show, or letters that look like others.
- An allowlist cannot be changed after the opening, and it is only as good as the tree it is the root
  of: the program checks a proof against the root and knows nothing of the list. That only listed
  wallets have proofs rests on SHA-256, as it does for every Merkle tree. The list itself is nowhere
  on chain: whoever runs the drop has to keep it and hand out the proofs
  ([`scripts/allowlist.py`](scripts/allowlist.py)).
- A wallet on the allowlist can claim as often as it likes unless the drop also limits each wallet.
- A limit per wallet is per wallet. Someone with many wallets has that many limits.
- A wallet that makes its receipt the wrong size cannot claim from that drop: no one can resize or close
  a receipt.
- Each treasury must be an account that already exists if its part of the price is below an account's
  minimum rent.
- What a drop counts as collected includes the parts its treasuries paid themselves when they claimed,
  for which no lamports moved.
- **The draw of a drop of random pictures is not secret and can be chosen on mainnet** by whoever can
  pick the slot its claim lands in, a Jito bundle's sender for one (see
  [Random pictures](#random-pictures)). To be revisited before any mainnet use.
- A drop of pictures has at most 100, each name at most 32 bytes. Its pictures cannot be changed once
  added, and a drop whose pictures are never all added never takes a claim; only the wallet that paid for
  the opening can add them.
- A claim on a drop of pictures must be alone in its transaction but for the System program and Compute
  Budget. A wallet that adds an instruction of its own to what it signs cannot claim from one.
- **The cards of a pack can be chosen on mainnet** by whoever opens it, who can wait for the slot whose
  draw they want, with no deadline (see [Pack drops](#pack-drops)). To be revisited before any mainnet
  use.
- A drop of packs names no creator and never hands its collection back: nobody can ever rename its
  collection, change a pack or a card, add plugins or mint into it outside the drop.
- A pack burned through Core instead of opened leaves its cards in the designs' supplies, never minted;
  such a drop never mints all its cards.
- A pack is told from a card by its URI alone, which holds because the collection stays the program's.
- A claim of five on a drop of pictures with four treasuries and a limit per wallet fits in a
  transaction with an allowlist proof of at most four hashes (an allowlist of at most 16 wallets);
  with fewer NFTs, treasuries or no limit there is room for more.
- A claim accepts exactly the asset Core makes today, byte for byte. If an upgrade of Core ever kept
  a new asset differently, even by one more byte, every claim would be refused with error 6008 until
  this program was changed: it fails closed.
- All of this is what Metaplex Core does today. Core is an upgradeable program, and what it lets a
  collection's update authority, plugins or address do could change. (`scripts/authority.py` on Core's
  address shows its upgrade authority.)

## Credits

Built on [lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko. The shape of the
program, its proofs and its tests follows [Lean AMM](https://github.com/MidTermDev/lean-amm). Apache-2.0: see
[LICENSE](../LICENSE) and [NOTICE](../NOTICE).
