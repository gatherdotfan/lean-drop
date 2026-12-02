import LeanSVM

/-!
# Lean Drop: the program

A fixed-price drop of Metaplex Core NFTs, compiled to sBPF v3 by lean-svm. Whoever opens a drop sets
how many NFTs it will ever mint (the cap), what each costs in SOL, where the SOL goes, and which Core
collection the NFTs join. Anyone can then claim: they pay the price to the treasury and the program has
Metaplex Core create the next NFT, numbered, in the collection, owned by them. Nothing about a drop can
be changed after it opens, and no key can mint outside it, pause it or take from it.

The numbers of a claim (which NFT, the counts after) come from `claimStep`, and the conditions a drop
opens under from `openStep`. `LeanDrop.Verify` proves, of those functions as lean-svm runs them, that
they are the model in `LeanDrop.Math`, where it is proven that over any sequence of claims the count
minted never passes the cap, the SOL counted is exactly price × minted, and the NFTs are numbered
1, 2, 3, … with no number issued twice.

## Accounts and instructions

Drop account (560 bytes, owned by the program; created by whoever opens the drop, as a new keypair):

    [0..8]     magic "LEANDROP"
    [8]        bump of the authority  ["auth", drop, bump]
    [9]        length of the name prefix (at most 32)
    [10]       length of the URI prefix (at most 128)
    [12..16]   how many NFTs one wallet may claim (0: as many as it likes)
    [16..24]   cap: how many NFTs the drop will ever mint
    [24..32]   price of one, in lamports
    [32..40]   minted so far
    [40..48]   collected so far, in lamports
    [48..80]   treasury (the first of up to four: see [352..453])
    [80..112]  collection
    [112..144] name prefix            [144..272] URI prefix
    [272..280] when claims start, in seconds since 1970 (0: at once)
    [280..288] when they stop (0: never)
    [288..320] who may take the collection back once the drop is over (zeros: no one)
    [320..352] the root of the drop's allowlist (zeros: anyone may claim)
    [352..448] the second, third and fourth treasuries, if there are that many
    [448..452] each treasury's share of the price, in whole percent (they add up to 100)
    [452]      how many treasuries (1 to 4)
    [456..504] the second phase: when it starts (8), its price (8), its allowlist's root (32)
    [504..552] the third phase, the same
    [552]      how many phases (1 to 3); the first is the start, price and root above
    [553]      how many pictures (0: none; 1 to 100: a drop of random pictures, below)
    [554]      cards per pack (0: a drop claimed directly; 1 to 5: a drop of packs, below)

Pictures account of a drop of pictures (64 + 48 × its number of pictures bytes, owned by the program;
created by whoever opens the drop, at the address the system program derives from the drop's address,
the seed "pictures" and this program, `create_with_seed`, which only the drop's keypair can sign for):

    [0..8]     magic "LEANPICS"
    [8..40]    who may add the pictures: the opening's payer
    [40..48]   the sum of the supplies added so far
    [48]       how many pictures (as the drop's [553])
    [49]       how many have been added so far
    [56..64]   on a drop of packs, how many packs have been opened
    [64 + 48 i ..] picture i: its supply u32 [0..4], how many of it are minted u32 [4..8],
                   the length of its name [8] (1 to 32), its name [16..48]

    0 OpenDrop   [0, bump, nameLen u8, uriLen u8, cap u64, price u64, perWallet u32, start u64,
                  stop u64, collection bump u8, collection name length u8, collection URI length u8,
                  royalty creators u8, royalty u16 (hundredths of a percent), 2 unused,
                  treasury (32 bytes), creator (32 bytes), allowlist root (32 bytes),
                  the second to fourth treasuries (32 bytes each), the four shares (u8 each),
                  how many treasuries (u8), 3 unused, the second and third phases (start u64,
                  price u64, root 32 bytes, each), how many phases (u8), how many pictures (u8),
                  cards per pack (u8), 5 unused, name…, uri…, collection name…, collection URI…,
                  creators (address, percent u8)…]
                 drop (W,S), collection (W), authority, payer (W,S),
                 system program, Metaplex Core program,
                 then, on a drop of pictures, its pictures account (W)
    1 Claim      [1], and on a drop with an allowlist [1, path u32, proof (32 bytes each)…]
                 buyer (W,S), drop (W), authority, treasury (W), collection (W), asset (W,S),
                 system program, Metaplex Core program,
                 then, on a drop of pictures, its pictures account (W), SlotHashes, Instructions,
                 or, on a drop of packs, its pictures account alone,
                 then, on a drop with a limit per wallet, the buyer's receipt (W),
                 then the drop's other treasuries, if it has more than one (W),
                 then up to four more new assets (W,S), for up to five NFTs in one claim.
                 A treasury may be the buyer: it then pays itself its share, and nothing is moved.
    2 HandBack   [2]
                 creator (W,S), drop (W), authority, collection (W),
                 system program, Metaplex Core program
    3 AddPictures [3, first u8, how many u8, then for each: name length u8, name, supply u32]
                 who may add (S), drop, pictures account (W)
    4 OpenPack   [4]
                 holder (W,S), drop, authority, collection (W), pack (W),
                 system program, Metaplex Core program, pictures account (W), SlotHashes,
                 Instructions, then one new asset (W,S) for each card of a pack

## Random pictures

A drop can be opened as a drop of up to 100 pictures, each with a supply, the supplies adding up to
the cap. The opening names the drop's pictures account and records who may add the pictures; that
wallet then adds them in order, in batches (AddPictures), and the last batch checks that the supplies
add up to the cap. Until every picture is added, the drop refuses every claim (6009). After that,
nothing about the pictures changes but how many of each have been minted. A drop whose pictures are
never all added never takes a claim.

Each NFT of a claim on such a drop is drawn at random among the pictures that have any left, weighted
by how many each has left (`drawPicture`): the SHA-256 of the most recent slot hash (the SlotHashes
sysvar's first entry), the drop's address and the count minted before that NFT, taken modulo the
number left. Nothing the buyer chooses goes into it. The NFT is named after its picture, " #" and its
number, and its URI is the URI prefix, the picture's index and ".json".

Such a claim also refuses to share its transaction with any program but this one, the System program
and Compute Budget, and refuses unless the instruction running is the transaction's own, of this
program, which rules out a call from another program (`aloneRule`, 6010). Who sends a claim can still
choose when to.

## Pack drops

A drop can sell packs instead of NFTs claimed directly: it is opened with 1 to 5 cards per pack, and
must then have pictures, the card designs, whose supplies add up to the cap (the number of packs) times
the cards per pack. A claim on it mints packs, as any claim mints NFTs: each pack is named the name
prefix and its number, and its URI is the URI prefix and "pack.json", the same for every pack. A pack is
a Core asset in the drop's collection, which its holder can send to anyone. Whoever holds one can open
it at any time (OpenPack): Core burns it, and the program has Core create its cards in the collection,
owned by the holder, each drawn as an NFT of random pictures is (`drawCard`), on the count of cards
minted before it, which is the count of packs opened times the cards per pack. The pictures account
counts the packs opened. A drop of packs names no creator, so its collection is never handed back:
every pack can always be opened, and nobody can ever change a pack or a card.

An opening of a pack checks that the asset is Core's, in the drop's collection, with the pack's URI
(6011 otherwise: that URI is given to packs and nothing else while the collection is the program's),
owned by the holder who signs, and that the drop has a pack sealed (6011); and it must be alone in its
transaction, as a claim on a drop of pictures must (6010). Neither the drop's being sold out nor its
stop stops an opening. Whoever opens a pack can choose when to, and so, on mainnet, which cards.

A drop sells in one to three phases. The first is the drop's start, price and allowlist; each other
phase starts later, with a price and an allowlist of its own (zeros: anyone), and runs until the next
starts; the drop's stop closes the last. A claim pays the price of the phase it is made in, and only
that phase's allowlist is asked.

A claim's price is split among the drop's treasuries by their shares: each but the first gets its share
of the price, rounded down, and the first gets the rest, so that together they get exactly the price
(`shareOf`).

A claim mints one NFT for each new asset it is given, one to five (`maxPerClaim`), numbered one after
another, and pays the price for each. If the drop has fewer left, or the wallet may claim fewer, the
whole claim is refused: a buyer gets exactly what the claim asked for, or nothing.

The NFT a claim creates is number `minted + 1`: its name is the name prefix followed by that number,
its URI the URI prefix, the number and ".json". The asset is a new keypair the buyer signs with; the
buyer pays its rent and Core's fee.

Both prefixes must be text, which is to say well-formed UTF-8: an opening with any other bytes is
refused with error 6007 (`utf8Loop`). Core reads a name and a URI as text and takes nothing else, so a
drop with such a prefix could never mint.

## The collection

An opening makes the drop's collection itself. Metaplex Core creates it, called by this program, at
the address `["coll", drop, bump]` of this program, with the name and URI the opening gives, the drop's
authority `["auth", drop, bump]` as its update authority and, if the opening names royalty creators,
one plugin: Royalties, with no authority, so that no one can ever change them.

Why the program and not whoever opens the drop: Core lets more than a collection's update authority
act on it and on what is in it.

* The authority and delegates of an UpdateDelegate plugin can mint into a collection as its update
  authority can. This collection has no such plugin, and only its update authority could add one.
* Core takes the update authority of an asset in a collection to be the collection's own address, so
  whoever can sign as that address can rename the asset, change its URI or take it out of the
  collection. A collection made with a keypair leaves that key with its maker. This one is at an
  address only this program can sign for, and it signs for it once, to create it.
* A collection made beforehand can have assets in it already. This one is made empty.

Anyone can send lamports to an address, and Core will not make a collection at one that holds any. So
an opening first sends whatever is at the collection's address to the payer, signing for the address:
sending lamports there beforehand does not stop a drop from opening.

After the call the opening looks at what Core made, and refuses unless it is Core's, a collection, and
has the drop's authority as its update authority, which the opening has worked out by hashing as
Solana does; and, when no royalties were asked for, has no plugins at all.

## Handing the collection back

While a drop can still mint, nobody but the program acts on its collection. Once it is over, whoever
the opening named as its creator can take the collection: HandBack has Metaplex Core make the creator
its update authority, the program signing as the authority it was. A drop is over when it is sold out,
or when it has a stop and that time has come: from then on no claim can go through, so the creator
taking the collection takes nothing from the drop. An opening that names no creator (zeros) leaves the
collection with the program for good.

After that the collection is the creator's as any Core collection is its update authority's: they can
change its name and URI and those of the NFTs in it, and mint into it. The royalties, which have no
authority, stay as they are.

## An allowlist

A drop can be opened with the root of a Merkle tree of the wallets that may claim from it; the list
itself is kept off chain. A claim on such a drop carries a proof for its buyer: the hashes beside the
path from the buyer's leaf up to the root, lowest first, and a number whose bit `i` says on which side
the `i`th of them goes (0: the path so far is the left half and the proof's hash the right). A leaf is
the SHA-256 of a zero byte and the wallet's address, and what is above two hashes is the SHA-256 of a
one byte and the two of them: the two bytes keep a leaf from being taken for what is above two others.
`allowRule` works its way up from the buyer's leaf and refuses unless it arrives at the drop's root.

A root of zeros is no allowlist: anyone may claim.

## A time to start and a time to stop

A drop can say when claims start and when they stop, each in seconds since 1970 as Solana's clock
counts them, and either left out. A claim before the start is refused, and so is one at or after the
stop: the drop is open from its start up to, and not including, its stop.

## A limit per wallet

A drop can say how many NFTs one wallet may claim. The count is kept in a receipt: an account of this
program's, 8 bytes, at the address the system program derives from the buyer, a seed and this program
(`create_with_seed`), the seed being the first 16 bytes of the drop's address in hexadecimal. There is
one such address for a buyer and a drop, the buyer alone can create an account there (with the system
program's CreateAccountWithSeed, before their first claim), and only this program can write to it. A
claim checks that the receipt it is given is at that address by hashing, as the system program does;
refuses if the count has reached the limit; and adds one to it.
-/

open LeanSVM
open LeanSVM.CPI

namespace LeanDrop

/-- "LEANDROP", little-endian. -/
abbrev magic : UInt64 := 0x504f52444e41454c
/-- "auth": the first seed of a drop's authority. -/
abbrev tagAuth : UInt32 := 0x68747561

abbrev offMagic      : UInt64 := 0
abbrev offBump       : UInt64 := 8
abbrev offNameLen    : UInt64 := 9
abbrev offUriLen     : UInt64 := 10
abbrev offLimit      : UInt64 := 12
abbrev offCap        : UInt64 := 16
abbrev offPrice      : UInt64 := 24
abbrev offMinted     : UInt64 := 32
abbrev offCollected  : UInt64 := 40
abbrev offTreasury   : UInt64 := 48
abbrev offCollection : UInt64 := 80
abbrev offName       : UInt64 := 112
abbrev offUri        : UInt64 := 144
abbrev offStart      : UInt64 := 272
abbrev offStop       : UInt64 := 280
abbrev offCreator    : UInt64 := 288
abbrev offRoot       : UInt64 := 320
/-- The second treasury; the third and fourth follow it, 32 bytes each. -/
abbrev offTreasury2  : UInt64 := 352
abbrev offTreasury3  : UInt64 := 384
abbrev offTreasury4  : UInt64 := 416
/-- The four treasuries' shares, a byte each, in whole percent. -/
abbrev offShares     : UInt64 := 448
/-- How many treasuries the drop has, 1 to 4. -/
abbrev offTreasuries : UInt64 := 452
/-- The second and third phases: each its start (8 bytes), its price (8) and its allowlist's root (32). -/
abbrev offPhase2     : UInt64 := 456
abbrev offPhase3     : UInt64 := 504
/-- How many phases the drop has, 1 to 3. -/
abbrev offPhases     : UInt64 := 552
/-- How many pictures the drop has: 0 for none, 1 to 100 for a drop of random pictures. -/
abbrev offPictures   : UInt64 := 553
/-- How many cards a pack has: 0 for a drop claimed directly, 1 to 5 for a drop of packs. -/
abbrev offCards      : UInt64 := 554
abbrev dropSize      : UInt64 := 560
/-- A receipt: how many NFTs of a drop a wallet has claimed. -/
abbrev receiptSize   : UInt64 := 8

abbrev maxName : UInt64 := 32
abbrev maxUri  : UInt64 := 128

/-- "coll": the first seed of a drop's collection. -/
abbrev tagColl : UInt32 := 0x6c6c6f63

/-- The most NFTs a drop can be opened for: Metaplex Core counts a collection's in 32 bits. -/
abbrev maxCap : UInt64 := 0xFFFFFFFF

abbrev maxCollName : UInt64 := 32
abbrev maxCollUri  : UInt64 := 128
abbrev maxCreators : UInt64 := 5

/-! Where an opening's data has what it has, after the first 40 bytes (the instruction's number, the
authority's bump, the two prefixes' lengths, the cap, the price, the limit per wallet, the start and the
stop). -/
abbrev ixCollBump    : UInt64 := 40
abbrev ixCollNameLen : UInt64 := 41
abbrev ixCollUriLen  : UInt64 := 42
abbrev ixCreators    : UInt64 := 43
abbrev ixRoyalty     : UInt64 := 44
/-- The treasury's address, and then the creator's: 32 bytes each. -/
abbrev ixTreasury    : UInt64 := 48
abbrev ixCreator     : UInt64 := 80
/-- The root of the allowlist: 32 bytes, zeros for none. -/
abbrev ixRoot        : UInt64 := 112
/-- The second to fourth treasuries' addresses, 32 bytes each; then the four shares, a byte each; then
how many treasuries there are. These 101 bytes are copied as they are to the drop, at `offTreasury2`. -/
abbrev ixTreasury2   : UInt64 := 144
abbrev ixShares      : UInt64 := 240
abbrev ixTreasuries  : UInt64 := 244
/-- The second and third phases, 48 bytes each as in the drop, and how many phases there are. These 97
bytes are copied as they are to the drop, at `offPhase2`. -/
abbrev ixPhase2      : UInt64 := 248
abbrev ixPhase3      : UInt64 := 296
abbrev ixPhases      : UInt64 := 344
/-- How many pictures the drop has: 0 for none. -/
abbrev ixPictures    : UInt64 := 345
/-- How many cards a pack has: 0 for a drop claimed directly. -/
abbrev ixCards       : UInt64 := 346
/-- The length of an opening's data before its strings. -/
abbrev ixHeader      : UInt64 := 352
/-- The most treasuries a drop can split its price among. -/
abbrev maxTreasuries : UInt64 := 4
/-- The most NFTs one claim can mint. -/
abbrev maxPerClaim : UInt64 := 5
/-- The most phases a drop can sell in. -/
abbrev maxPhases : UInt64 := 3
/-- The most cards a pack can have. -/
abbrev maxCards : UInt64 := 5

/-- A claim on a drop that has minted its cap: custom error 6001, a number neither the system program
nor Metaplex Core uses, whose own errors a failed claim can also end with. -/
abbrev errSoldOut : UInt64 := 6001
/-- A claim before the drop's start: custom error 6003. -/
abbrev errNotStarted : UInt64 := 6003
/-- A claim at or after the drop's stop: custom error 6004. -/
abbrev errStopped : UInt64 := 6004
/-- A claim, on a drop with an allowlist, whose proof does not lead to the drop's root: custom error 6006. -/
abbrev errNotAllowed : UInt64 := 6006
/-- The longest proof a claim may carry: a tree of 2^32 wallets. -/
abbrev maxProof : UInt64 := 32
/-- Handing back the collection of a drop that is not over: custom error 6005. -/
abbrev errNotOver : UInt64 := 6005
/-- A claim by a wallet that has claimed as many as the drop allows one wallet: custom error 6002. -/
abbrev errWalletLimit : UInt64 := 6002
/-- An opening whose name prefix or URI prefix is not text (well-formed UTF-8): custom error 6007. -/
abbrev errNotText : UInt64 := 6007
/-- A claim after which the NFT's account is not the NFT that was asked of Core: custom error 6008. -/
abbrev errNotMinted : UInt64 := 6008
/-- A claim on a drop of pictures not all of which have been added: custom error 6009. -/
abbrev errNotLoaded : UInt64 := 6009
/-- A claim on a drop of pictures whose transaction has a program in it other than this one, the
System program and Compute Budget, or that is not the transaction's own instruction (a call from another
program): custom error 6010. -/
abbrev errNotAlone : UInt64 := 6010
/-- An opening of a pack whose asset is not a sealed pack of the drop (not Core's, not an asset, not in
the drop's collection, its URI not the drop's pack's), or on a drop that has no packs or none sealed:
custom error 6011. -/
abbrev errNotAPack : UInt64 := 6011

/-! A drop of pictures: its pictures account. -/

/-- The most pictures a drop can have. -/
abbrev maxPictures : UInt64 := 100
/-- The longest name a picture can have. -/
abbrev maxPicName : UInt64 := 32
/-- "LEANPICS", little-endian. -/
abbrev picsMagic : UInt64 := 0x534349504e41454c
/-- "pictures", little-endian: the seed of a drop's pictures account. -/
abbrev seedPictures : UInt64 := 0x7365727574636970
abbrev picLoader : UInt64 := 8
abbrev picSum    : UInt64 := 40
abbrev picCount  : UInt64 := 48
abbrev picLoaded : UInt64 := 49
/-- On a drop of packs: how many packs have been opened (u64). -/
abbrev picOpened : UInt64 := 56
/-- Where the pictures begin, and how long each is. -/
abbrev picHeader : UInt64 := 64
abbrev picEntry  : UInt64 := 48
/-- In a picture: its supply (u32), how many of it are minted (u32), its name's length, its name. -/
abbrev entSupply  : UInt64 := 0
abbrev entMinted  : UInt64 := 4
abbrev entNameLen : UInt64 := 8
abbrev entName    : UInt64 := 16

/-- The SlotHashes sysvar (`SysvarS1otHashes111111111111111111111111111`) as 4 little-endian words. -/
abbrev SLOT_HASHES_W0 : UInt64 := 0xaf0a2f1917d5a706
abbrev SLOT_HASHES_W1 : UInt64 := 0x7acc77fbe365f2c6
abbrev SLOT_HASHES_W2 : UInt64 := 0x133bbed029c582da
abbrev SLOT_HASHES_W3 : UInt64 := 0x0000002055002d6e
/-- The Instructions sysvar (`Sysvar1nstructions1111111111111111111111111`). -/
abbrev INSTRUCTIONS_W0 : UInt64 := 0x66d17b1817d5a706
abbrev INSTRUCTIONS_W1 : UInt64 := 0xc0c2fd5504d4da35
abbrev INSTRUCTIONS_W2 : UInt64 := 0xa57556218fc624c1
abbrev INSTRUCTIONS_W3 : UInt64 := 0x000000085fcbbadb
/-- The Compute Budget program (`ComputeBudget111111111111111111111111111111`). -/
abbrev COMPUTE_BUDGET_W0 : UInt64 := 0x321721e56f460603
abbrev COMPUTE_BUDGET_W1 : UInt64 := 0xe79bc372baadecff
abbrev COMPUTE_BUDGET_W2 : UInt64 := 0x6b12f7c5bbe58cbc
abbrev COMPUTE_BUDGET_W3 : UInt64 := 0x000000403a9b432c

/-- "pack.jso", little-endian: the URI of a pack is the URI prefix, these and "n". -/
abbrev packJso : UInt64 := 0x6f736a2e6b636170

/-- What Core keeps first in an asset's account: its kind, 1 for an asset. -/
abbrev coreKeyAsset : UInt8 := 1
/-- What Core keeps before an asset's update authority when that is its collection: 2. -/
abbrev coreAuthorityCollection : UInt8 := 2

/-- How many bytes the UTF-8 character beginning with the byte `b0` takes, `b1`, `b2` and `b3` being
the three bytes after it; `0` if those bytes begin no character.

This is the table of well-formed byte sequences of the Unicode Standard (table 3-7), which is also what
Rust's `str::from_utf8` accepts: one byte below 0x80; a lead byte 0xC2 to 0xF4 followed by one, two or
three bytes 0x80 to 0xBF, the first of them in a narrower range after four of the lead bytes, which is
what leaves out overlong forms (0xE0, 0xF0), surrogates (0xED) and everything above U+10FFFF (0xF4). -/
def utf8Width (b0 b1 b2 b3 : UInt64) : UInt64 :=
  if b0 < 0x80 then 1
  else if b0 < 0xC2 || b0 > 0xF4 then 0
  else
    let lo : UInt64 := if b0 == 0xE0 then 0xA0 else if b0 == 0xF0 then 0x90 else 0x80
    let hi : UInt64 := if b0 == 0xED then 0x9F else if b0 == 0xF4 then 0x8F else 0xBF
    if b1 < lo || b1 > hi then 0
    else if b0 < 0xE0 then 2
    else if b2 < 0x80 || b2 > 0xBF then 0
    else if b0 < 0xF0 then 3
    else if b3 < 0x80 || b3 > 0xBF then 0
    else 4

/-- Metaplex Core (`CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`) as 4 little-endian words. -/
abbrev CORE_W0 : UInt64 := 0x42a597bd10ab54af
abbrev CORE_W1 : UInt64 := 0x0cdd8998b3f79ea0
abbrev CORE_W2 : UInt64 := 0xcda6dfe9cca494d3
abbrev CORE_W3 : UInt64 := 0x48a75b232dbe7ec9

/-- Metaplex Core's account discriminator of a collection (`Key::CollectionV1`). -/
abbrev coreKeyCollection : UInt8 := 5

/-- "ProgramDerivedAddress", which Solana hashes last into a program's address: its first eight
bytes, the next eight, the next four and the last. -/
abbrev pdaMarker0 : UInt64 := 0x446d6172676f7250
abbrev pdaMarker1 : UInt64 := 0x6441646576697265
abbrev pdaMarker2 : UInt32 := 0x73657264
abbrev pdaMarker3 : UInt8 := 0x73

/-! ## Checks -/

/-- Is the address at `k` Metaplex Core's? -/
@[noinline] def isCoreKey (k : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  return w0 == CORE_W0 && w1 == CORE_W1 && w2 == CORE_W2 && w3 == CORE_W3

/-- That the `len` bytes at `p` are text: well-formed UTF-8, one character after another to the very
end (`utf8Width`). `fuel` is at least `len`: each character takes at least a byte.

It reads the three bytes after each character's first whether or not the text has that many left, and
then asks that the character fits in what is left, so a character cut short at the end is refused
whatever comes after it. Where it is used, on an opening's prefixes, those bytes are still inside the
instruction's data or the program's address that follows it. -/
def utf8Loop (p : Ptr) (len fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    SolanaM.require (len == 0) errNotText
  else
    if len != 0 then
      let b0 := (← loadU8 p 0).toUInt64
      let b1 := (← loadU8 p 1).toUInt64
      let b2 := (← loadU8 p 2).toUInt64
      let b3 := (← loadU8 p 3).toUInt64
      let w := utf8Width b0 b1 b2 b3
      SolanaM.require (w != 0 && w <= len) errNotText
      utf8Loop (p + w) (len - w) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The next account, which must be a full, distinct one. -/
@[noinline] def nextDistinct (acc : AccountView) : SolanaM AccountView := do
  let next ← AccountView.nextCursor acc
  AccountView.requireNonDup next
  return next

/-- An open drop of this program's. -/
@[noinline] def checkDrop (drop : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable drop) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr drop) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen drop) == dropSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr drop) offMagic) == magic) Err.uninitializedAccount

/-- That `acc` is the account the drop recorded at `off`. -/
@[noinline] def requireRecorded (drop acc : AccountView) (off : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.dataPtr drop + off) (AccountView.keyPtr acc)) Err.invalidAccountData

/-- A collection with no plugins. Core's collection is its discriminator, its update authority, its
name and its URI, each a 32-bit length and that many bytes, and two 32-bit counts: 49 bytes and the
two strings. Anything after that is plugins. -/
@[noinline] def checkPlain (collection : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen collection
  let d := AccountView.dataPtr collection
  SolanaM.require (len >= 49) Err.invalidAccountData
  let nameLen := (← loadU32 d 33).toUInt64
  SolanaM.require (nameLen <= len - 49) Err.invalidAccountData
  let uriLen := (← loadU32 d (37 + nameLen)).toUInt64
  SolanaM.require (len == 49 + nameLen + uriLen) Err.invalidAccountData

/-- Is the address at `key` the program at `progId`'s address for the seeds `tag` (four bytes: "auth"
or "coll"), the address at `dropKey` and `bump`? That address is the SHA-256 of the seeds, the
program's address and "ProgramDerivedAddress", one after the other. (Solana also requires the result
not to be a point of its curve. Nothing here depends on that: for one that is, the runtime lets no
program sign.) -/
@[noinline] def isDropAddress (tag : UInt32) (key dropKey progId : Ptr) (bump : UInt8) : SolanaM Bool := do
  -- the tag and the bump (8 bytes), the marker (24), the hash (32), and five slices (80)
  let buf ← stackAlloc 144
  let marker := buf + 8
  let hash := buf + 32
  let slices := buf + 64
  storeU32 buf 0 tag
  storeU8 buf 4 bump
  storeU64 marker 0 pdaMarker0
  storeU64 marker 8 pdaMarker1
  storeU32 marker 16 pdaMarker2
  storeU8 marker 20 pdaMarker3
  storeU64 slices 0  buf
  storeU64 slices 8  4
  storeU64 slices 16 dropKey
  storeU64 slices 24 32
  storeU64 slices 32 (buf + 4)
  storeU64 slices 40 1
  storeU64 slices 48 progId
  storeU64 slices 56 32
  storeU64 slices 64 marker
  storeU64 slices 72 21
  let rc ← sha256 slices 5 hash
  SolanaM.require (rc == 0) rc
  pubkeyEq hash key

/-- Is the address at `key` the drop's authority: the program's address for "auth", the drop's address
and `bump`? -/
@[inline] def isDropAuthority (key dropKey progId : Ptr) (bump : UInt8) : SolanaM Bool :=
  isDropAddress tagAuth key dropKey progId bump

/-- Is the address at `k` the one whose four little-endian words are `w0` to `w3`? -/
@[noinline] def keyIs (k : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let x0 ← loadU64 k 0
  let x1 ← loadU64 k 8
  let x2 ← loadU64 k 16
  let x3 ← loadU64 k 24
  return x0 == w0 && x1 == w1 && x2 == w2 && x3 == w3

/-- Is the address at `key` the drop's pictures account: the one the system program derives from the
drop's address at `dropKey`, the seed "pictures" and the program at `progId` (`create_with_seed`)? That
address is the SHA-256 of the three, one after the other. Only the drop's own keypair can make an
account there. -/
@[noinline] def isPicturesKey (key dropKey progId : Ptr) : SolanaM Bool := do
  -- the seed (8 bytes), the hash (32), and the three slices (48)
  let buf ← stackAlloc 88
  let hash := buf + 8
  let slices := buf + 40
  storeU64 buf 0 seedPictures
  storeU64 slices 0  dropKey
  storeU64 slices 8  32
  storeU64 slices 16 buf
  storeU64 slices 24 8
  storeU64 slices 32 progId
  storeU64 slices 40 32
  let rc ← sha256 slices 3 hash
  SolanaM.require (rc == 0) rc
  pubkeyEq hash key

/-! ## The arithmetic of each instruction

`LeanDrop.Verify` proves, of these very functions as lean-svm runs them, that whenever one succeeds
its results are those of the model in `LeanDrop.Math`. -/

/-- The conditions a drop opens under: it mints at least one NFT; it mints no more than Metaplex Core
can count in a collection, which is what 32 bits hold, so that no claim can ever be refused by Core
for its collection being full; and selling every one of them at `price` is an amount of lamports that
fits in 64 bits, so that none can be refused for the count of SOL collected overflowing. -/
def openStep (cap price : UInt64) : SolanaM Unit := do
  SolanaM.require (cap > 0) Err.invalidArgument
  SolanaM.require (cap <= maxCap) Err.invalidArgument
  SolanaM.require (price == 0 || cap <= 0xFFFFFFFFFFFFFFFF / price) Err.invalidArgument

/-- A claim on a drop that has minted `minted` of `cap` and collected `collected`: the number of the
NFT it mints (which is also the count minted after), and the lamports collected after. Refused when
the drop is sold out. -/
def claimStep (minted cap price collected : UInt64) : SolanaM (UInt64 × UInt64) := do
  SolanaM.require (minted < cap) errSoldOut
  let newCollected ← checkedAdd64 collected price
  return (minted + 1, newCollected)

/-- A share of `price`, in whole percent: `price * share / 100`, rounded down, worked out so that it
cannot overflow (`price / 100 * share` is at most `price`). -/
def shareOf (price share : UInt64) : UInt64 :=
  price / 100 * share + price % 100 * share / 100

/-- The treasuries an opening may split its price among: one to four, each but the unused ones with a
share of at least one percent, the shares adding up to exactly 100. Refused otherwise. -/
def splitStep (count s1 s2 s3 s4 : UInt64) : SolanaM Unit := do
  SolanaM.require (count >= 1 && count <= maxTreasuries) Err.invalidArgument
  SolanaM.require (s1 >= 1 && (s2 >= 1) == (count >= 2) && (s3 >= 1) == (count >= 3) && (s4 >= 1) == (count >= 4))
    Err.invalidArgument
  SolanaM.require (s1 + s2 + s3 + s4 == 100) Err.invalidArgument

/-- The phases a drop may open with: one to three, each after the one before (the first's start may
be 0, for at once), and all of them before the drop's stop if it has one, so that every phase has some
time to be claimed in. Refused otherwise. -/
def phaseStep (count start s2 s3 stop : UInt64) : SolanaM Unit := do
  SolanaM.require (count >= 1 && count <= maxPhases) Err.invalidArgument
  SolanaM.require (count < 2 || s2 > start) Err.invalidArgument
  SolanaM.require (count < 3 || s3 > s2) Err.invalidArgument
  let last := if count >= 3 then s3 else if count >= 2 then s2 else start
  SolanaM.require (stop == 0 || stop > last) Err.invalidArgument

/-- Which phase a claim at time `now` is in, on a drop of `count` phases starting at `start`, `s2` and
`s3`: 1, 2 or 3, the last that has started. -/
def phaseAt (count start s2 s3 now : UInt64) : UInt64 :=
  if count >= 3 && now >= s3 then 3
  else if count >= 2 && now >= s2 then 2
  else 1

/-- The times a drop may open with: if it stops at all, it starts before it stops, so that there is
some time at which it can be claimed from. -/
def openWindow (start stop : UInt64) : SolanaM Unit := do
  SolanaM.require (stop == 0 || start < stop) Err.invalidArgument

/-- A claim at time `now` on a drop that starts at `start` and stops at `stop` (0: no such time).
Refused before the start, and at or after the stop. -/
def windowStep (start stop now : UInt64) : SolanaM Unit := do
  SolanaM.require (start == 0 || now >= start) errNotStarted
  SolanaM.require (stop == 0 || now < stop) errStopped

/-- Handing back, at time `now`, the collection of a drop that has minted `minted` of `cap` and stops at
`stop` (0: never). Refused unless the drop is over: sold out, or at or past a stop it has. -/
def handBackStep (minted cap stop now : UInt64) : SolanaM Unit := do
  SolanaM.require (minted == cap || (stop != 0 && now >= stop)) errNotOver

/-- A claim by a wallet that has claimed `count` of a drop allowing `limit` to a wallet: the count
after. Refused when the wallet has reached the limit. -/
def receiptStep (count limit : UInt64) : SolanaM UInt64 := do
  SolanaM.require (count < limit) errWalletLimit
  return count + 1

/-! ## Names -/

/-- Writes the decimal digits of `n` into `buf`, the last of them at `buf + pos - 1` and the others
before it, and returns where the first one is. `buf` has 20 bytes, enough for any 64-bit number. -/
def writeDigits (buf : Ptr) (pos n : UInt64) (fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    return pos
  else
    let p := pos - 1
    storeU8 buf p ((n % 10).toUInt8 + 48)
    let rest := n / 10
    if rest == 0 then
      return p
    writeDigits buf p rest (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-! ## Receipts -/

/-- A number below 16 as its hexadecimal digit, in lower case. -/
@[inline] def hexDigit (x : UInt64) : UInt8 := (if x < 10 then x + 48 else x + 87).toUInt8

/-- Writes the `n` bytes at `src` in hexadecimal at `dst`, two digits each. -/
def writeHex (dst src : Ptr) (n : UInt64) : SolanaM Unit := do
  if h : n = 0 then
    return ()
  else
    let b := (← loadU8 src 0).toUInt64
    storeU8 dst 0 (hexDigit (b >>> 4))
    storeU8 dst 1 (hexDigit (b &&& 15))
    writeHex (dst + 2) (src + 1) (n - 1)
termination_by n.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < n.toNat := by
    have hne : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (n - 1).toNat < n.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Is the address at `key` the one the system program derives from the base at `base`, the seed that
is the first 16 bytes of the address at `drop` in hexadecimal, and the owner at `owner`? That address
is the SHA-256 of the three, one after the other. -/
@[noinline] def isReceiptKey (key base drop owner : Ptr) : SolanaM Bool := do
  -- 32 bytes of seed, 32 of hash, and the three slices (address, length) to hash
  let buf ← stackAlloc 112
  let seed := buf
  let hash := buf + 32
  let slices := buf + 64
  writeHex seed drop 16
  storeU64 slices 0  base
  storeU64 slices 8  32
  storeU64 slices 16 seed
  storeU64 slices 24 32
  storeU64 slices 32 owner
  storeU64 slices 40 32
  let rc ← sha256 slices 3 hash
  SolanaM.require (rc == 0) rc
  pubkeyEq hash key

/-- The buyer's receipt for the drop, checked, and what it counts: a full account, writable, this
program's, of a receipt's size, at the address derived from the buyer and the drop. -/
@[noinline] def receiptCount (receipt buyer drop : AccountView) (progId : Ptr) : SolanaM UInt64 := do
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == receiptSize) Err.invalidAccountData
  let count ← loadU64 (AccountView.dataPtr receipt) 0
  SolanaM.require
    (← isReceiptKey (AccountView.keyPtr receipt) (AccountView.keyPtr buyer) (AccountView.keyPtr drop) progId)
    Err.invalidSeeds
  return count

/-! ## Metaplex Core -/

/-- Metaplex Core's `CreateV1`, signed for the drop's authority `["auth", drop, bump]`: a new asset in
`collection`, owned and paid for by `buyer`.

`accs` points to six accounts: Core's program, the asset, the collection, the authority, the buyer and
the system program. `data` is the instruction's data: `[0, 0, name, uri, 0]` (CreateV1, kept in the
account, the two strings each as a 32-bit length and its bytes, no plugins).

Core's accounts are: asset (W,S), collection (W), authority (S), payer (W,S), owner, update authority,
system program, log wrapper. The last-but-two and the last are left out, which Core reads from its own
program's address standing in their place. -/
@[noinline] def coreCreateSigned (accs : Ptr) (data dataLen : UInt64) (dropKey : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  let coreProg   ← loadU64 accs 0
  let asset      ← loadU64 accs 8
  let collection ← loadU64 accs 16
  let auth       ← loadU64 accs 24
  let buyer      ← loadU64 accs 32
  let sysProg    ← loadU64 accs 40
  -- 40B instruction + 8 × 16B metas + 6 × 56B infos + 72B signer seeds = 576 bytes
  let buf ← stackAlloc 576
  let metas := buf + 40
  let infos := buf + 168
  let sbuf  := buf + 504
  writeMeta metas         asset      1 1
  writeMeta (metas + 16)  collection 1 0
  writeMeta (metas + 32)  auth       0 1
  writeMeta (metas + 48)  buyer      1 1
  writeMeta (metas + 64)  buyer      0 0
  writeMeta (metas + 80)  coreProg   0 0
  writeMeta (metas + 96)  sysProg    0 0
  writeMeta (metas + 112) coreProg   0 0
  writeAccountInfo infos         asset
  writeAccountInfo (infos + 56)  collection
  writeAccountInfo (infos + 112) auth
  writeAccountInfo (infos + 168) buyer
  writeAccountInfo (infos + 224) sysProg
  writeAccountInfo (infos + 280) coreProg
  writeInstruction buf (AccountView.keyPtr coreProg) metas 8 data dataLen
  -- the authority's seeds: "auth" (4 bytes), the drop's address (32), the bump (1)
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tagAuth
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 dropKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let rc ← sysInvokeSignedC buf infos 6 signersArr 1
  SolanaM.require (rc == 0) rc

/-- The system program's `Transfer` of `lamports` from the address `[tag, key, bump]` of this program,
which the program signs for, to `toAcc`. -/
@[noinline] def systemTransferSigned (sysProg fromAcc toAcc : AccountView) (lamports : UInt64)
    (tag : UInt32) (key : Ptr) (bump : UInt8) : SolanaM Unit := do
  -- 40B instruction + 2 × 16B metas + 2 × 56B infos + 16B data + 72B signer seeds = 272 bytes
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  let sbuf  := buf + 200
  storeU32 data 0 2
  storeU64 data 4 lamports
  writeMeta metas        fromAcc 1 1
  writeMeta (metas + 16) toAcc   1 0
  writeAccountInfo infos        fromAcc
  writeAccountInfo (infos + 56) toAcc
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 12
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tag
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 key
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Metaplex Core's `CreateCollectionV1`, signed for the collection's own address
`["coll", drop, bump]`: a new collection there, with `authority` as its update authority and paid
for by `payer`.

`accs` points to five accounts: Core's program, the collection, the authority, the payer and the system
program. Core's accounts are: collection (W,S), update authority, payer (W,S), system program. -/
@[noinline] def coreCreateCollectionSigned (accs : Ptr) (data dataLen : UInt64) (dropKey : Ptr)
    (bump : UInt8) : SolanaM Unit := do
  let coreProg   ← loadU64 accs 0
  let collection ← loadU64 accs 8
  let authority  ← loadU64 accs 16
  let payer      ← loadU64 accs 24
  let sysProg    ← loadU64 accs 32
  -- 40B instruction + 4 × 16B metas + 5 × 56B infos + 72B signer seeds = 456 bytes
  let buf ← stackAlloc 456
  let metas := buf + 40
  let infos := buf + 104
  let sbuf  := buf + 384
  writeMeta metas        collection 1 1
  writeMeta (metas + 16) authority  0 0
  writeMeta (metas + 32) payer      1 1
  writeMeta (metas + 48) sysProg    0 0
  writeAccountInfo infos         collection
  writeAccountInfo (infos + 56)  authority
  writeAccountInfo (infos + 112) payer
  writeAccountInfo (infos + 168) sysProg
  writeAccountInfo (infos + 224) coreProg
  writeInstruction buf (AccountView.keyPtr coreProg) metas 4 data dataLen
  -- the collection's seeds: "coll" (4 bytes), the drop's address (32), the bump (1)
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tagColl
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 dropKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let rc ← sysInvokeSignedC buf infos 5 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Core's `CreateCollectionV1` data, written at `data`, which has 352 bytes; returns its length.
`src` is where the opening's data has the collection's name, with its URI and then the royalty
creators (33 bytes each: an address and a percentage) after it.

It is `[1, name, uri, plugins]`: CreateCollectionV1, the two strings each as a 32-bit length and its
bytes, and then `0` for no plugins or, with royalty creators, `[1, 1 as 32 bits]` for one plugin and
that plugin: `0` (Royalties), the royalty in hundredths of a percent as 16 bits, the creators as a
32-bit count and their bytes, `0` for no rule set, and `[1, 0]` for an authority that is no one. At most
5 + 32 + 4 + 128 + 12 + 165 + 3 = 349 bytes. -/
@[inline] def collectionData (data src : Ptr) (nameLen uriLen creators : UInt64) (royalty : UInt16) :
    SolanaM UInt64 := do
  storeU8 data 0 1
  storeU32 data 1 nameLen.toUInt32
  memcpy (data + 5) src nameLen
  let u := data + 5 + nameLen
  storeU32 u 0 uriLen.toUInt32
  memcpy (u + 4) (src + nameLen) uriLen
  let p := u + 4 + uriLen
  if creators == 0 then
    storeU8 p 0 0
    return 5 + nameLen + 4 + uriLen + 1
  else
    storeU8 p 0 1
    storeU32 p 1 1
    storeU8 p 5 0
    storeU16 p 6 royalty
    storeU32 p 8 creators.toUInt32
    memcpy (p + 12) (src + nameLen + uriLen) (creators * 33)
    let t := p + 12 + creators * 33
    storeU8 t 0 0
    storeU8 t 1 1
    storeU8 t 2 0
    return 5 + nameLen + 4 + uriLen + 12 + creators * 33 + 3

/-! ## Instructions

Each instruction is in parts, so that of each part it can be said, and proven, what it does: the checks,
which only read; the arithmetic above; the name; and the writes. -/

/-- That an opening's treasuries are a split the drop can pay (`splitStep`), and that no two of them
are the same address, so that no wallet is given two shares. -/
@[noinline] def checkSplit (ixPtr : Ptr) : SolanaM Unit := do
  let count := (← loadU8 ixPtr ixTreasuries).toUInt64
  let s1 := (← loadU8 ixPtr ixShares).toUInt64
  let s2 := (← loadU8 ixPtr (ixShares + 1)).toUInt64
  let s3 := (← loadU8 ixPtr (ixShares + 2)).toUInt64
  let s4 := (← loadU8 ixPtr (ixShares + 3)).toUInt64
  splitStep count s1 s2 s3 s4
  let t1 := ixPtr + ixTreasury
  let t2 := ixPtr + ixTreasury2
  let t3 := ixPtr + ixTreasury2 + 32
  let t4 := ixPtr + ixTreasury2 + 64
  if count >= 2 then
    SolanaM.require (!(← pubkeyEq t1 t2)) Err.invalidArgument
  if count >= 3 then
    SolanaM.require (!(← pubkeyEq t1 t3) && !(← pubkeyEq t2 t3)) Err.invalidArgument
  if count >= 4 then
    SolanaM.require (!(← pubkeyEq t1 t4) && !(← pubkeyEq t2 t4) && !(← pubkeyEq t3 t4)) Err.invalidArgument

/-- That an opening's phases are in order and before its stop (`phaseStep`), and that selling every NFT
at any phase's price fits in 64 bits, as for the first (`openStep`), so that what the drop counts as
collected can never overflow, whatever phase each NFT is sold in. -/
@[noinline] def checkPhases (ixPtr : Ptr) (cap start stop : UInt64) : SolanaM Unit := do
  let count := (← loadU8 ixPtr ixPhases).toUInt64
  let s2 ← loadU64 ixPtr ixPhase2
  let s3 ← loadU64 ixPtr ixPhase3
  phaseStep count start s2 s3 stop
  if count >= 2 then
    openStep cap (← loadU64 ixPtr (ixPhase2 + 8))
  if count >= 3 then
    openStep cap (← loadU64 ixPtr (ixPhase3 + 8))

/-- What an opening was given, once checked. -/
structure OpenArgs where
  drop : AccountView
  collection : AccountView
  authority : AccountView
  payer : AccountView
  sysProg : AccountView
  coreProg : AccountView
  nameLen : UInt64
  uriLen : UInt64
  cap : UInt64
  price : UInt64
  limit : UInt64
  start : UInt64
  stop : UInt64
  collNameLen : UInt64
  collUriLen : UInt64
  creators : UInt64
  /-- the drop's pictures account, on a drop of pictures (Core's program on one with none) -/
  pics : AccountView
  /-- how many pictures: 0 for none -/
  count : UInt64

/-- The pictures account of an opening of `count` pictures, given `n` accounts, Core's program being
`coreProg`: on a drop with none, there is no seventh account, and Core's program stands for it. On a
drop of pictures there are 1 to 100 of them and no more than `cap`, since each has a supply of at
least one and the supplies add up to `cap` (the drop's cap, or on a drop of packs the cap times the
cards per pack); and the seventh account is the drop's pictures account,
writable, this program's, of the size for that many, not opened before, and at the address derived
from the drop's (`isPicturesKey`). -/
@[noinline] def openPictures (drop coreProg : AccountView) (n count cap : UInt64) (progId : Ptr) :
    SolanaM AccountView := do
  if count == 0 then
    SolanaM.require (n == 6) Err.notEnoughAccountKeys
    return coreProg
  else
    SolanaM.require (n == 7) Err.notEnoughAccountKeys
    SolanaM.require (count <= maxPictures && count <= cap) Err.invalidArgument
    let pics ← nextDistinct coreProg
    SolanaM.require (← AccountView.isWritable pics) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr pics) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen pics) == picHeader + picEntry * count) Err.invalidAccountData
    SolanaM.require ((← loadU64 (AccountView.dataPtr pics) 0) == 0) Err.accountAlreadyInitialized
    SolanaM.require (← isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr drop) progId)
      Err.invalidSeeds
    return pics

/-- The checks of an opening. They only read. -/
@[noinline] def openChecks (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM OpenArgs := do
  SolanaM.require (ixLen >= ixHeader) Err.invalidInstructionData
  let drop := a0
  AccountView.requireNonDup drop
  let collection ← nextDistinct drop
  let authority ← nextDistinct collection
  let payer ← nextDistinct authority
  let sysProg ← nextDistinct payer
  let coreProg ← nextDistinct sysProg
  SolanaM.require (← AccountView.isSigner drop) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable drop) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr drop) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen drop) == dropSize) Err.invalidAccountData
  SolanaM.require ((← loadU64 (AccountView.dataPtr drop) offMagic) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature
  checkSystemProg sysProg
  SolanaM.require (← isCoreKey (AccountView.keyPtr coreProg)) Err.incorrectProgramId
  let nameLen := (← loadU8 ixPtr 2).toUInt64
  let uriLen := (← loadU8 ixPtr 3).toUInt64
  let cap ← loadU64 ixPtr 4
  let price ← loadU64 ixPtr 12
  let limit := (← loadU32 ixPtr 20).toUInt64
  let start ← loadU64 ixPtr 24
  let stop ← loadU64 ixPtr 32
  let collNameLen := (← loadU8 ixPtr ixCollNameLen).toUInt64
  let collUriLen := (← loadU8 ixPtr ixCollUriLen).toUInt64
  let creators := (← loadU8 ixPtr ixCreators).toUInt64
  SolanaM.require (nameLen <= maxName && uriLen <= maxUri) Err.invalidArgument
  SolanaM.require (collNameLen <= maxCollName && collUriLen <= maxCollUri && creators <= maxCreators)
    Err.invalidArgument
  SolanaM.require (ixLen == ixHeader + nameLen + uriLen + collNameLen + collUriLen + creators * 33)
    Err.invalidInstructionData
  -- the two prefixes are text: an NFT's name and URI are a prefix, digits and ".json", and Core takes
  -- nothing else, so a drop with any other prefix could never mint
  utf8Loop (ixPtr + ixHeader) nameLen nameLen
  utf8Loop (ixPtr + ixHeader + nameLen) uriLen uriLen
  openStep cap price
  openWindow start stop
  checkSplit ixPtr
  checkPhases ixPtr cap start stop
  let count := (← loadU8 ixPtr ixPictures).toUInt64
  -- a drop of packs: 1 to 5 cards a pack, card designs to draw them from, room in Core's 32-bit
  -- count of what the collection mints for every pack and every card, and no creator (32 zeros): a
  -- drop of packs never hands its collection back, so that every pack can always be opened and nobody
  -- can ever change a pack or a card
  let cards := (← loadU8 ixPtr ixCards).toUInt64
  let c0 ← loadU64 ixPtr ixCreator
  let c1 ← loadU64 ixPtr (ixCreator + 8)
  let c2 ← loadU64 ixPtr (ixCreator + 16)
  let c3 ← loadU64 ixPtr (ixCreator + 24)
  SolanaM.require (cards <= maxCards && (cards == 0 ||
      (count != 0 && cap <= maxCap / (cards + 1) && (c0 ||| c1 ||| c2 ||| c3) == 0)))
    Err.invalidArgument
  -- the supplies add up to the cap, or on a drop of packs to the cap times the cards per pack: no more
  -- pictures than that
  let pics ← openPictures drop coreProg n count (if cards == 0 then cap else cap * cards) progId
  return ⟨drop, collection, authority, payer, sysProg, coreProg,
    nameLen, uriLen, cap, price, limit, start, stop, collNameLen, collUriLen, creators, pics, count⟩

@[noinline] def openDrop (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  let o ← openChecks a0 n progId ixPtr ixLen
  let d := AccountView.dataPtr o.drop
  let bump ← loadU8 ixPtr 1
  let collBump ← loadU8 ixPtr ixCollBump
  let royalty ← loadU16 ixPtr ixRoyalty
  -- the authority named is the drop's own
  SolanaM.require
    (← isDropAuthority (AccountView.keyPtr o.authority) (AccountView.keyPtr o.drop) progId bump)
    Err.invalidSeeds
  -- and the collection named is the drop's own too: the program's address for "coll" and the drop.
  -- Signing for that address is not enough to know it: the runtime lets a program pass on a
  -- signature the transaction already has, so a collection at a keypair's address, the keypair
  -- signing, would be made as well, and whoever kept that key could change every NFT in it.
  SolanaM.require
    (← isDropAddress tagColl (AccountView.keyPtr o.collection) (AccountView.keyPtr o.drop) progId collBump)
    Err.invalidSeeds
  -- Core will not make a collection at an address that holds lamports, and anyone can send some to
  -- an address. Whatever is at the collection's goes to the payer first: only this program can sign
  -- for that address, so nothing else can be there, neither data nor another owner.
  let stray ← AccountView.lamports o.collection
  if stray != 0 then
    systemTransferSigned o.sysProg o.collection o.payer stray tagColl (AccountView.keyPtr o.drop) collBump
  -- Metaplex Core makes the collection, at this program's address for the drop, with that authority
  let data ← stackAlloc 352
  let dataLen ← collectionData data (ixPtr + ixHeader + o.nameLen + o.uriLen)
    o.collNameLen o.collUriLen o.creators royalty
  let accs ← stackAlloc 40
  storeU64 accs 0  o.coreProg
  storeU64 accs 8  o.collection
  storeU64 accs 16 o.authority
  storeU64 accs 24 o.payer
  storeU64 accs 32 o.sysProg
  coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop) collBump
  -- and what it made is what was asked for: Core's, a collection, with that update authority
  SolanaM.require (← isCoreKey (AccountView.ownerPtr o.collection)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen o.collection) >= 33) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 o.collection 0) == coreKeyCollection) Err.invalidAccountData
  SolanaM.require
    (← pubkeyEq (AccountView.dataPtr o.collection + 1) (AccountView.keyPtr o.authority))
    Err.invalidAccountData
  -- and, where no royalties were asked for, with no plugins at all
  if o.creators == 0 then
    checkPlain o.collection
  pubkeyCopy (d + offTreasury) (ixPtr + ixTreasury)
  -- the other treasuries, their shares and how many there are, as they were given
  memcpy (d + offTreasury2) (ixPtr + ixTreasury2) 101
  -- and the other phases and how many there are
  memcpy (d + offPhase2) (ixPtr + ixPhase2) 97
  pubkeyCopy (d + offCreator) (ixPtr + ixCreator)
  pubkeyCopy (d + offRoot) (ixPtr + ixRoot)
  pubkeyCopy (d + offCollection) (AccountView.keyPtr o.collection)
  memcpy (d + offName) (ixPtr + ixHeader) o.nameLen
  memcpy (d + offUri) (ixPtr + ixHeader + o.nameLen) o.uriLen
  storeU8 d offBump bump
  storeU8 d offNameLen o.nameLen.toUInt8
  storeU8 d offUriLen o.uriLen.toUInt8
  storeU32 d offLimit o.limit.toUInt32
  storeU64 d offStart o.start
  storeU64 d offStop o.stop
  -- how many pictures, and on a drop of pictures its pictures account, with none added yet and the
  -- payer as who may add them
  storeU8 d offPictures o.count.toUInt8
  if o.count != 0 then
    let p := AccountView.dataPtr o.pics
    storeU64 p 0 picsMagic
    pubkeyCopy (p + picLoader) (AccountView.keyPtr o.payer)
    storeU64 p picSum 0
    storeU8 p picCount o.count.toUInt8
    storeU8 p picLoaded 0
    storeU64 p picOpened 0
  -- how many cards a pack has (0: none, a drop claimed directly)
  storeU8 d offCards (← loadU8 ixPtr ixCards)
  -- the counts last: a drop opens with its cap and price, nothing minted and nothing collected
  storeU64 d offMagic magic
  storeU64 d offCap o.cap
  storeU64 d offPrice o.price
  storeU64 d offMinted 0
  storeU64 d offCollected 0

/-- Metaplex Core's `UpdateCollectionV1`, signed for the drop's authority `["auth", drop, bump]`: the
collection's update authority becomes `creator`, who also pays Core for whatever it needs.

`accs` points to five accounts: Core's program, the collection, the creator, the authority and the
system program. Core's accounts are: collection (W), payer (W,S), authority (S), new update authority,
system program, log wrapper; the last is left out, which Core reads from its own program's address in
its place. The data is `[16, 0, 0]`: UpdateCollectionV1, no new name, no new URI. -/
@[noinline] def coreUpdateCollectionSigned (accs dropKey : Ptr) (bump : UInt8) : SolanaM Unit := do
  let coreProg   ← loadU64 accs 0
  let collection ← loadU64 accs 8
  let creator    ← loadU64 accs 16
  let auth       ← loadU64 accs 24
  let sysProg    ← loadU64 accs 32
  -- 40B instruction + 6 × 16B metas + 5 × 56B infos + 8B data + 72B signer seeds = 496 bytes
  let buf ← stackAlloc 496
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 416
  let sbuf  := buf + 424
  storeU8 data 0 16
  storeU8 data 1 0
  storeU8 data 2 0
  writeMeta metas        collection 1 0
  writeMeta (metas + 16) creator    1 1
  writeMeta (metas + 32) auth       0 1
  writeMeta (metas + 48) creator    0 0
  writeMeta (metas + 64) sysProg    0 0
  writeMeta (metas + 80) coreProg   0 0
  writeAccountInfo infos         collection
  writeAccountInfo (infos + 56)  creator
  writeAccountInfo (infos + 112) auth
  writeAccountInfo (infos + 168) sysProg
  writeAccountInfo (infos + 224) coreProg
  writeInstruction buf (AccountView.keyPtr coreProg) metas 6 data 3
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 tagAuth
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 dropKey
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  let rc ← sysInvokeSignedC buf infos 5 signersArr 1
  SolanaM.require (rc == 0) rc

/-- The accounts of a handing back, once checked. -/
structure HandBackAccounts where
  creator : AccountView
  drop : AccountView
  auth : AccountView
  collection : AccountView
  sysProg : AccountView
  coreProg : AccountView

/-- The checks of a handing back. They only read. -/
@[noinline] def handBackAccounts (a0 : AccountView) (progId : Ptr) : SolanaM HandBackAccounts := do
  let creator := a0
  AccountView.requireNonDup creator
  let drop ← nextDistinct creator
  let auth ← nextDistinct drop
  let collection ← nextDistinct auth
  let sysProg ← nextDistinct collection
  let coreProg ← nextDistinct sysProg
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  checkDrop drop progId
  checkSystemProg sysProg
  SolanaM.require (← isCoreKey (AccountView.keyPtr coreProg)) Err.incorrectProgramId
  requireRecorded drop creator offCreator
  requireRecorded drop collection offCollection
  return ⟨creator, drop, auth, collection, sysProg, coreProg⟩

/-- Is the drop over now, by Solana's clock (`handBackStep`)? -/
@[noinline] def handBackRule (d : Ptr) : SolanaM Unit := do
  let minted ← loadU64 d offMinted
  let cap ← loadU64 d offCap
  let stop ← loadU64 d offStop
  let clock ← stackAlloc 40
  let rc ← getClock clock
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let now ← loadU64 clock 32
  handBackStep minted cap stop now

@[noinline] def handBack (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let h ← handBackAccounts a0 progId
  let d := AccountView.dataPtr h.drop
  -- the drop is over (handBackRule)
  handBackRule d
  let bump ← loadU8 d offBump
  let accs ← stackAlloc 40
  storeU64 accs 0  h.coreProg
  storeU64 accs 8  h.collection
  storeU64 accs 16 h.creator
  storeU64 accs 24 h.auth
  storeU64 accs 32 h.sysProg
  coreUpdateCollectionSigned accs (AccountView.keyPtr h.drop) bump
  -- and the collection is the creator's
  SolanaM.require
    (← pubkeyEq (AccountView.dataPtr h.collection + 1) (AccountView.keyPtr h.creator))
    Err.invalidAccountData

/-- The accounts of a claim, once checked. -/
structure ClaimAccounts where
  buyer : AccountView
  drop : AccountView
  auth : AccountView
  treasury : AccountView
  collection : AccountView
  asset : AccountView
  sysProg : AccountView
  coreProg : AccountView

/-- The checks of a claim. They only read. -/
@[noinline] def claimAccounts (a0 : AccountView) (progId : Ptr) : SolanaM ClaimAccounts := do
  let buyer := a0
  AccountView.requireNonDup buyer
  let drop ← nextDistinct buyer
  let auth ← nextDistinct drop
  -- the treasury may be the buyer's own account, named a second time: whoever the drop pays can
  -- claim from it too. Any other account named twice is refused.
  let fourth ← AccountView.nextCursor auth
  let treasury ← AccountView.resolveDup fourth 0 buyer
  let collection ← nextDistinct fourth
  let asset ← nextDistinct collection
  let sysProg ← nextDistinct asset
  let coreProg ← nextDistinct sysProg
  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  checkDrop drop progId
  checkSystemProg sysProg
  SolanaM.require (← isCoreKey (AccountView.keyPtr coreProg)) Err.incorrectProgramId
  requireRecorded drop treasury offTreasury
  requireRecorded drop collection offCollection
  return ⟨buyer, drop, auth, treasury, collection, asset, sysProg, coreProg⟩

/-! ## A drop of pictures -/

/-- Is the address at `k` the System program's (all zeros)? -/
@[noinline] def isSystemKey (k : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  return (w0 ||| w1 ||| w2 ||| w3) == 0

/-- The transaction's instructions from the `i`th, `fuel` of them, as the Instructions sysvar's data at
`p` (`len` bytes) lists them: at `2 + 2 i` where instruction `i` is; there, how many accounts it has
(u16), each account (a byte of flags and its address, 33 bytes), and then its program's address. Each
program must be this program at `progId`, the System program or Compute Budget, and that of the
instruction running, number `cur`, this program. -/
def aloneLoop (p : Ptr) (len : UInt64) (progId : Ptr) (i cur fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    return ()
  else
    let off := (← loadU16 p (2 + 2 * i)).toUInt64
    SolanaM.require (off + 2 <= len) errNotAlone
    let accounts := (← loadU16 p off).toUInt64
    let prog := off + 2 + 33 * accounts
    SolanaM.require (prog + 32 <= len) errNotAlone
    let ours ← pubkeyEq (p + prog) progId
    if i == cur then
      SolanaM.require ours errNotAlone
    else
      let sys ← isSystemKey (p + prog)
      let budget ← keyIs (p + prog) COMPUTE_BUDGET_W0 COMPUTE_BUDGET_W1 COMPUTE_BUDGET_W2 COMPUTE_BUDGET_W3
      SolanaM.require (ours || sys || budget) errNotAlone
    aloneLoop p len progId (i + 1) cur (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- That the claim is alone in its transaction, but for this program's other instructions, the System
program's and Compute Budget's; and that it is the transaction's own instruction, not a call from
another program. The Instructions sysvar's data at `p`, `len` bytes, is how many instructions there are
(u16), where each is (u16 each), the instructions, and last the number of the one running, which for a
call from another program is the number of the instruction that called. -/
@[noinline] def aloneRule (p : Ptr) (len : UInt64) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (len >= 4) errNotAlone
  let count := (← loadU16 p 0).toUInt64
  let cur := (← loadU16 p (len - 2)).toUInt64
  SolanaM.require (cur < count && 2 + 2 * count + 2 <= len) errNotAlone
  aloneLoop p len progId 0 cur count

/-- A claim's accounts for its pictures: on a drop of pictures, its pictures account, the SlotHashes
sysvar and the Instructions sysvar; on a drop with none, Core's program in their place, and `count` 0;
on a drop of packs, whose claims draw nothing, its pictures account in all three places, and `count` 0. -/
structure Pictures where
  pics : AccountView
  slotHashes : AccountView
  ixs : AccountView
  count : UInt64

/-- The drop's rule on pictures, applied to a claim given `n` accounts on a drop of `count` pictures.
On a drop with none there is nothing to find. On a drop of pictures, the three accounts after Core's
program are: the drop's pictures account, writable, this program's, of the size for that many, at the
address derived from the drop's (`isPicturesKey`), with every picture added (6009 until then); the
SlotHashes sysvar, by its address, with at least one slot hash; and the Instructions sysvar, by its
address, by which the claim is alone in its transaction (`aloneRule`). -/
@[noinline] def pictureRule (c : ClaimAccounts) (n count : UInt64) (progId : Ptr) : SolanaM Pictures := do
  if count == 0 then
    return ⟨c.coreProg, c.coreProg, c.coreProg, 0⟩
  else
    SolanaM.require (n >= 11) Err.notEnoughAccountKeys
    let pics ← nextDistinct c.coreProg
    let slotHashes ← nextDistinct pics
    let ixs ← nextDistinct slotHashes
    SolanaM.require (← AccountView.isWritable pics) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr pics) progId) Err.illegalOwner
    SolanaM.require ((← AccountView.dataLen pics) == picHeader + picEntry * count) Err.invalidAccountData
    SolanaM.require (← isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr c.drop) progId)
      Err.invalidSeeds
    let p := AccountView.dataPtr pics
    SolanaM.require ((← loadU64 p 0) == picsMagic) Err.uninitializedAccount
    SolanaM.require ((← loadU8 p picLoaded).toUInt64 == count) errNotLoaded
    SolanaM.require
      (← keyIs (AccountView.keyPtr slotHashes) SLOT_HASHES_W0 SLOT_HASHES_W1 SLOT_HASHES_W2 SLOT_HASHES_W3)
      Err.invalidArgument
    SolanaM.require
      (← keyIs (AccountView.keyPtr ixs) INSTRUCTIONS_W0 INSTRUCTIONS_W1 INSTRUCTIONS_W2 INSTRUCTIONS_W3)
      Err.invalidArgument
    -- SlotHashes: how many (u64), then each slot (u64) and its hash (32 bytes), the most recent first
    SolanaM.require ((← AccountView.dataLen slotHashes) >= 48) Err.invalidArgument
    SolanaM.require ((← loadU64 (AccountView.dataPtr slotHashes) 0) != 0) Err.invalidArgument
    aloneRule (AccountView.dataPtr ixs) (← AccountView.dataLen ixs) progId
    return ⟨pics, slotHashes, ixs, count⟩

/-- The drop's rule on its card designs, applied to a claim of packs given `n` accounts on a drop of
`count` pictures: the account after Core's program is the drop's pictures account, this program's, of
the size for that many, at the address derived from the drop's (`isPicturesKey`), with every design
added (6009 until then). Nothing is drawn when a pack is claimed, so the claim takes neither sysvar and
need not be alone in its transaction; the pictures account is only read. It stands for the two sysvars
too, and the count is 0: no picture is drawn. -/
@[noinline] def packRule (c : ClaimAccounts) (n count : UInt64) (progId : Ptr) : SolanaM Pictures := do
  SolanaM.require (count != 0) Err.invalidAccountData
  SolanaM.require (n >= 9) Err.notEnoughAccountKeys
  let pics ← nextDistinct c.coreProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pics) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pics) == picHeader + picEntry * count) Err.invalidAccountData
  SolanaM.require (← isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr c.drop) progId)
    Err.invalidSeeds
  let p := AccountView.dataPtr pics
  SolanaM.require ((← loadU64 p 0) == picsMagic) Err.uninitializedAccount
  SolanaM.require ((← loadU8 p picLoaded).toUInt64 == count) errNotLoaded
  return ⟨pics, pics, pics, 0⟩

/-- A claim's accounts for its pictures, on a drop with `cards` cards per pack: `pictureRule` on a drop
claimed directly, `packRule` on a drop of packs. -/
@[noinline] def claimPictures (c : ClaimAccounts) (n cards : UInt64) (progId : Ptr) : SolanaM Pictures := do
  let count := (← loadU8 (AccountView.dataPtr c.drop) offPictures).toUInt64
  if cards == 0 then pictureRule c n count progId else packRule c n count progId

/-- Of the pictures from the one at `e` on, `fuel` of them, numbered from `i`: the first such that `r`
is below what it has left, `r` going down by what each has left on the way. So with `r` below what
they have left between them, the picture found has some left, and each picture is found for as many
values of `r` as it has left. (With `r` at or past that, which a drop whose counts add up never gives
it, there is none, and the claim is refused.) -/
def pickLoop (e : Ptr) (r i fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    SolanaM.fail Err.invalidAccountData
  else
    let supply := (← loadU32 e entSupply).toUInt64
    let made := (← loadU32 e entMinted).toUInt64
    let left := if made < supply then supply - made else 0
    if r < left then
      return i
    else
      pickLoop (e + picEntry) (r - left) (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The picture of the next NFT of a drop of pictures, whose account data is at `d` and whose pictures
account's is at `p`, that has minted `minted`: drawn at random, weighted by how many each picture has
left, and counted. The draw is the SHA-256 of the 32 bytes at `hash` (the most recent slot hash), the
drop's address at `dropKey` and `minted` (8 bytes, little-endian), its first 8 bytes taken as a number
modulo how many the drop has left, `cap - minted`, which is what its pictures have left between them;
then the picture it falls in (`pickLoop`). Returns the picture's number, from 0. -/
@[noinline] def drawPicture (p d dropKey hash : Ptr) (minted : UInt64) : SolanaM UInt64 := do
  let cap ← loadU64 d offCap
  SolanaM.require (minted < cap) errSoldOut
  -- the count (8 bytes), the hash (32), and the three slices (48)
  let buf ← stackAlloc 88
  let out := buf + 8
  let slices := buf + 40
  storeU64 buf 0 minted
  storeU64 slices 0  hash
  storeU64 slices 8  32
  storeU64 slices 16 dropKey
  storeU64 slices 24 32
  storeU64 slices 32 buf
  storeU64 slices 40 8
  let rc ← sha256 slices 3 out
  SolanaM.require (rc == 0) rc
  let r := (← loadU64 out 0) % (cap - minted)
  let count := (← loadU8 d offPictures).toUInt64
  let i ← pickLoop (p + picHeader) r 0 count
  let e := p + picHeader + picEntry * i
  let made ← loadU32 e entMinted
  storeU32 e entMinted (made + 1)
  return i

/-- Core's `CreateV1` data for NFT `number` of the drop whose account data is at `d`, written at `data`,
which has 224 bytes; returns its length. It is `[0, 0, name, uri, 0]`: CreateV1, kept in the account,
the name and the URI each as a 32-bit length and its bytes, and no plugins. The name is the drop's name
prefix and the number in decimal; the URI its URI prefix, the number and ".json". At most
6 + (32 + 20) + 4 + (128 + 20 + 5) + 1 = 216 bytes. -/
@[inline] def createData (data d : Ptr) (number : UInt64) : SolanaM UInt64 := do
  let nameLen := (← loadU8 d offNameLen).toUInt64
  let uriLen := (← loadU8 d offUriLen).toUInt64
  -- the number, in decimal: `digits` of them from `num`
  let scratch ← stackAlloc 24
  let first ← writeDigits scratch 20 number 20
  let num := scratch + first
  let digits := 20 - first
  storeU8 data 0 0
  storeU8 data 1 0
  let nameTotal := nameLen + digits
  storeU32 data 2 nameTotal.toUInt32
  memcpy (data + 6) (d + offName) nameLen
  memcpy (data + 6 + nameLen) num digits
  let u := data + 6 + nameTotal
  let uriTotal := uriLen + digits + 5
  storeU32 u 0 uriTotal.toUInt32
  memcpy (u + 4) (d + offUri) uriLen
  memcpy (u + 4 + uriLen) num digits
  let e := u + 4 + uriLen + digits
  storeU32 e 0 0x6f736a2e -- ".jso"
  storeU8 e 4 0x6e        -- "n"
  storeU8 e 5 0           -- no plugins
  return 6 + nameTotal + 4 + uriTotal + 1

/-- Core's `CreateV1` data for pack `number` of a drop of packs whose account data is at `d`, written at
`data`, which has 224 bytes; returns its length. As `createData`, but the URI is the URI prefix and
"pack.json", the same for every pack: one metadata file serves them all. At most
6 + (32 + 20) + 4 + (128 + 9) + 1 = 200 bytes. -/
@[noinline] def packData (data d : Ptr) (number : UInt64) : SolanaM UInt64 := do
  let nameLen := (← loadU8 d offNameLen).toUInt64
  let uriLen := (← loadU8 d offUriLen).toUInt64
  let scratch ← stackAlloc 24
  let first ← writeDigits scratch 20 number 20
  let num := scratch + first
  let digits := 20 - first
  storeU8 data 0 0
  storeU8 data 1 0
  let nameTotal := nameLen + digits
  storeU32 data 2 nameTotal.toUInt32
  memcpy (data + 6) (d + offName) nameLen
  memcpy (data + 6 + nameLen) num digits
  let u := data + 6 + nameTotal
  let uriTotal := uriLen + 9
  storeU32 u 0 uriTotal.toUInt32
  memcpy (u + 4) (d + offUri) uriLen
  let e := u + 4 + uriLen
  storeU64 e 0 packJso    -- "pack.jso"
  storeU8 e 8 0x6e        -- "n"
  storeU8 e 9 0           -- no plugins
  return 6 + nameTotal + 4 + uriTotal + 1

/-- Core's `CreateV1` data for NFT `number` of a drop of pictures whose account data is at `d`, of its
picture number `index`, whose entry in the pictures account is at `e`; written at `data`, which has 224
bytes; returns its length. As `createData`, but the name is the picture's name, " #" and the number in
decimal, and the URI the drop's URI prefix, the picture's number in decimal and ".json". At most
6 + (32 + 2 + 20) + 4 + (128 + 20 + 5) + 1 = 218 bytes. -/
@[inline] def pictureData (data d e : Ptr) (index number : UInt64) : SolanaM UInt64 := do
  let nameLen := (← loadU8 e entNameLen).toUInt64
  let uriLen := (← loadU8 d offUriLen).toUInt64
  -- the number and the picture's number, in decimal
  let scratch ← stackAlloc 48
  let first ← writeDigits scratch 20 number 20
  let num := scratch + first
  let digits := 20 - first
  let firstIndex ← writeDigits (scratch + 24) 20 index 20
  let idx := scratch + 24 + firstIndex
  let idxDigits := 20 - firstIndex
  storeU8 data 0 0
  storeU8 data 1 0
  let nameTotal := nameLen + 2 + digits
  storeU32 data 2 nameTotal.toUInt32
  memcpy (data + 6) (e + entName) nameLen
  storeU16 data (6 + nameLen) 0x2320 -- " #"
  memcpy (data + 8 + nameLen) num digits
  let u := data + 6 + nameTotal
  let uriTotal := uriLen + idxDigits + 5
  storeU32 u 0 uriTotal.toUInt32
  memcpy (u + 4) (d + offUri) uriLen
  memcpy (u + 4 + uriLen) idx idxDigits
  let t := u + 4 + uriLen + idxDigits
  storeU32 t 0 0x6f736a2e -- ".jso"
  storeU8 t 4 0x6e        -- "n"
  storeU8 t 5 0           -- no plugins
  return 6 + nameTotal + 4 + uriTotal + 1

/-- The `CreateV1` data for NFT `number` of a drop of pictures, at `data`: its picture drawn and
counted (`drawPicture`, on the count minted before it, `number - 1`), and the data for it
(`pictureData`). -/
@[noinline] def pictureCreateData (data d dropKey : Ptr) (pp : Pictures) (number : UInt64) :
    SolanaM UInt64 := do
  let p := AccountView.dataPtr pp.pics
  let i ← drawPicture p d dropKey (AccountView.dataPtr pp.slotHashes + 16) (number - 1)
  pictureData data d (p + picHeader + picEntry * i) i number

/-- That the account at `asset` is now the NFT that was asked of Core with the `dataLen` bytes of
`CreateV1` at `data`: Core's account, holding an asset (1), its owner the address of `buyer`, its update
authority its collection (2) at the address of `collection`, and then the very name and URI that were
sent and nothing after them but the byte that says no more follows.

An asset as Core keeps it is `[1, owner, 2, collection, name, uri, 0]`, and what was sent is
`[0, 0, name, uri, 0]`, the name and URI each a 32-bit length and its bytes in both. So from byte 66 of
the one and byte 2 of the other they are the same bytes, and the account is 64 bytes longer than the
instruction's data.

A claim does not take Core's word for the NFT: it reads the account back. Whatever program answers
at Core's address, a claim that goes through left this. -/
@[noinline] def checkMinted (asset buyer collection : AccountView) (data dataLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (← isCoreKey (AccountView.ownerPtr asset)) errNotMinted
  SolanaM.require ((← AccountView.dataLen asset) == dataLen + 64) errNotMinted
  let a := AccountView.dataPtr asset
  SolanaM.require ((← loadU8 a 0) == coreKeyAsset) errNotMinted
  SolanaM.require (← pubkeyEq (a + 1) (AccountView.keyPtr buyer)) errNotMinted
  SolanaM.require ((← loadU8 a 33) == coreAuthorityCollection) errNotMinted
  SolanaM.require (← pubkeyEq (a + 34) (AccountView.keyPtr collection)) errNotMinted
  -- the name and the URI, and the byte after them: sol_memcmp_ writes 0 where they are the same
  let out ← stackAlloc 8
  sysMemcmp (a + 66) (data + 2) (dataLen - 2) out
  SolanaM.require ((← loadU32 out 0) == 0) errNotMinted

/-- A drop's other treasuries, as a claim was given them: the second, third and fourth, or the buyer
where the drop has fewer (whose shares are then 0, so that they are paid nothing). -/
structure Splits where
  t2 : AccountView
  t3 : AccountView
  t4 : AccountView

/-- The account after `prev`, which is the treasury the drop recorded at `off`: a full entry of its
own, or the buyer named again. Returns the entry, to go on from, and the account it stands for. -/
@[noinline] def nextTreasury (c : ClaimAccounts) (prev : AccountView) (off : UInt64) :
    SolanaM (AccountView × AccountView) := do
  let entry ← AccountView.nextCursor prev
  let t ← AccountView.resolveDup entry 0 c.buyer
  requireRecorded c.drop t off
  return (entry, t)

/-- The drop's other treasuries, after the account `last` (Core's program, or the receipt). -/
@[noinline] def splitAccounts (c : ClaimAccounts) (last : AccountView) (count : UInt64) :
    SolanaM Splits := do
  if count >= 2 then
    let (e2, t2) ← nextTreasury c last offTreasury2
    if count >= 3 then
      let (e3, t3) ← nextTreasury c e2 offTreasury3
      if count >= 4 then
        let (_, t4) ← nextTreasury c e3 offTreasury4
        return ⟨t2, t3, t4⟩
      else
        return ⟨t2, t3, c.buyer⟩
    else
      return ⟨t2, c.buyer, c.buyer⟩
  else
    return ⟨c.buyer, c.buyer, c.buyer⟩

/-- `k` entries on from `acc`, whatever they are. -/
def skipEntries (acc : AccountView) (k : UInt64) : SolanaM AccountView := do
  if h : k = 0 then
    return acc
  else
    let next ← AccountView.nextCursor acc
    skipEntries next (k - 1)
termination_by k.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < k.toNat := by
    have hne : k.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (k - 1).toNat < k.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The price to the treasury, and NFT `number` from Metaplex Core to the buyer.

Core will not make an asset at an address that holds lamports, and anyone can send lamports to an
address. So whatever is at the new asset's address is first sent to the buyer, as an opening does for
its collection's: the asset's keypair signs the claim, which is all the system program asks. Sending
lamports there does not stop a claim; it gives them to the buyer.

On a drop of pictures (`pp`), the NFT's picture is drawn and counted before Core is called
(`pictureCreateData`); the pictures account is handed to no other program. On a drop of packs the NFT
is a pack (`packData`). -/
@[inline] def payAndMint (c : ClaimAccounts) (sp : Splits) (pp : Pictures) (number price : UInt64) :
    SolanaM Unit := do
  let d := AccountView.dataPtr c.drop
  -- the price, split: each other treasury its share, the first what is left
  let a2 := shareOf price (← loadU8 d (offShares + 1)).toUInt64
  let a3 := shareOf price (← loadU8 d (offShares + 2)).toUInt64
  let a4 := shareOf price (← loadU8 d (offShares + 3)).toUInt64
  let a1 := price - a2 - a3 - a4
  -- a buyer who is a treasury pays their share to themselves: nothing to move
  if a1 != 0 && c.treasury != c.buyer then
    systemTransfer c.sysProg c.buyer c.treasury a1
  if a2 != 0 && sp.t2 != c.buyer then
    systemTransfer c.sysProg c.buyer sp.t2 a2
  if a3 != 0 && sp.t3 != c.buyer then
    systemTransfer c.sysProg c.buyer sp.t3 a3
  if a4 != 0 && sp.t4 != c.buyer then
    systemTransfer c.sysProg c.buyer sp.t4 a4
  let stray ← AccountView.lamports c.asset
  if stray != 0 then
    systemTransfer c.sysProg c.asset c.buyer stray
  let bump ← loadU8 d offBump
  let data ← stackAlloc 224
  let cards := (← loadU8 d offCards).toUInt64
  let dataLen ← if pp.count == 0 then (if cards == 0 then createData data d number else packData data d number)
    else pictureCreateData data d (AccountView.keyPtr c.drop) pp number
  let accs ← stackAlloc 48
  storeU64 accs 0  c.coreProg
  storeU64 accs 8  c.asset
  storeU64 accs 16 c.collection
  storeU64 accs 24 c.auth
  storeU64 accs 32 c.buyer
  storeU64 accs 40 c.sysProg
  coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop) bump
  -- and the NFT is there, as asked: Core is not taken at its word
  checkMinted c.asset c.buyer c.collection data dataLen

/-- The drop's rule on when it can be claimed from, applied now: the time is Solana's clock's
(`windowStep`). A drop with no start and no stop does not ask the time. -/
@[noinline] def windowRule (d : Ptr) : SolanaM Unit := do
  let start ← loadU64 d offStart
  let stop ← loadU64 d offStop
  if start != 0 || stop != 0 then
    -- the clock: slot, epoch start, epoch, leader schedule epoch, and at 32 the time
    let clock ← stackAlloc 40
    let rc ← getClock clock
    SolanaM.require (rc == 0) Err.unsupportedSysvar
    let now ← loadU64 clock 32
    windowStep start stop now

/-- The phase a claim is made in, on a drop of more than one, by Solana's clock, and so its price and
where its allowlist's root is in the drop. The clock is always read: before the first phase's start a
claim is refused as not started, and at or after the stop as stopped (`windowStep`); otherwise it is in
the last phase that has started (`phaseAt`). -/
@[noinline] def phaseRule (d : Ptr) (count : UInt64) : SolanaM (UInt64 × UInt64) := do
  let start ← loadU64 d offStart
  let stop ← loadU64 d offStop
  let clock ← stackAlloc 40
  let rc ← getClock clock
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let now ← loadU64 clock 32
  windowStep start stop now
  let phase := phaseAt count start (← loadU64 d offPhase2) (← loadU64 d offPhase3) now
  if phase == 3 then
    return (← loadU64 d (offPhase3 + 8), offPhase3 + 16)
  else if phase == 2 then
    return (← loadU64 d (offPhase2 + 8), offPhase2 + 16)
  else
    return (← loadU64 d offPrice, offRoot)

/-- Up a Merkle tree from the hash at `buf + 8`, by the `fuel` hashes at `sib`, 32 bytes each: at each
level the hash becomes the SHA-256 of a one byte, itself and the next of those hashes, in the order the
lowest bit of `path` says (0: itself first), and `path` moves on by a bit.

`buf` is 120 bytes: at 0 the byte 1; at 8 the hash; at 40 where the next one is made; and at 72 three
slices for `sha256`, of which the first (that byte) and the lengths of the other two are already set. -/
def merkleUp (buf sib : Ptr) (path fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    return ()
  else
    let cur := buf + 8
    let out := buf + 40
    let slices := buf + 72
    if path &&& 1 == 0 then
      storeU64 slices 16 cur
      storeU64 slices 32 sib
    else
      storeU64 slices 16 sib
      storeU64 slices 32 cur
    let rc ← sha256 slices 3 out
    SolanaM.require (rc == 0) rc
    pubkeyCopy cur out
    merkleUp buf (sib + 32) (path >>> 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- The drop's rule on who may claim, applied to a claim by the wallet whose address is at `buyerKey`,
with the instruction data at `ixPtr`, `ixLen` bytes of it. A drop with no allowlist (a root of zeros)
asks nothing. On one with an allowlist the data is `[1, path u32, proof…]`, the proof being at most
`maxProof` hashes of 32 bytes, and going up from the buyer's leaf by that proof must give the drop's
root (`merkleUp`); a leaf is the SHA-256 of a zero byte and the wallet's address. -/
@[noinline] def allowRule (d buyerKey ixPtr : Ptr) (ixLen rootOff : UInt64) : SolanaM Unit := do
  let r0 ← loadU64 d rootOff
  let r1 ← loadU64 d (rootOff + 8)
  let r2 ← loadU64 d (rootOff + 16)
  let r3 ← loadU64 d (rootOff + 24)
  if r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 then
    SolanaM.require (ixLen >= 5) Err.invalidInstructionData
    let k := (ixLen - 5) / 32
    SolanaM.require (k <= maxProof && ixLen == 5 + 32 * k) Err.invalidInstructionData
    let path := (← loadU32 ixPtr 1).toUInt64
    let buf ← stackAlloc 120
    let slices := buf + 72
    -- the leaf: a zero byte and the buyer's address
    storeU8 buf 0 0
    storeU64 slices 0  buf
    storeU64 slices 8  1
    storeU64 slices 16 buyerKey
    storeU64 slices 24 32
    let rc ← sha256 slices 2 (buf + 8)
    SolanaM.require (rc == 0) rc
    -- and up from it
    storeU8 buf 0 1
    storeU64 slices 40 32
    merkleUp buf (ixPtr + 5) path k
    SolanaM.require (← pubkeyEq (buf + 8) (d + rootOff)) errNotAllowed

/-- The drop's rule on how many one wallet may claim, applied to a claim given `n` accounts: where to
write the wallet's new count, and that count. On a drop with no such rule the claim has its eight
accounts and there is nothing to write, which is `0` for the place. On a drop with one, the account
after `prev` (Core's program, or on a drop of pictures the Instructions sysvar) is the buyer's receipt
(`receiptCount`), and the count must be below the limit (`receiptStep`). `others` is how many more
accounts the claim has before its new assets past the first. -/
@[inline] def walletRule (c : ClaimAccounts) (prev : AccountView) (n : UInt64) (progId : Ptr)
    (limit others : UInt64) : SolanaM (Ptr × UInt64 × AccountView) := do
  if limit == 0 then
    SolanaM.require (n >= 8 + others && n <= 8 + others + (maxPerClaim - 1)) Err.notEnoughAccountKeys
    return (0, 0, prev)
  else
    SolanaM.require (n >= 9 + others && n <= 9 + others + (maxPerClaim - 1)) Err.notEnoughAccountKeys
    let receipt ← nextDistinct prev
    let count ← receiptCount receipt c.buyer c.drop progId
    let newCount ← receiptStep count limit
    return (AccountView.dataPtr receipt, newCount, receipt)


/-- One more NFT of a claim, after its first, at the new asset `asset`: it is the drop's next number
(`claimStep`, on the counts the drop holds now), it counts against the wallet's limit if the drop has
one (`receiptStep`, on the count the receipt at `receiptData` holds now), its price is paid and the
NFT minted as for the first (`payAndMint`), and the new counts are written, as for the first. -/
@[noinline] def mintOneMore (c : ClaimAccounts) (sp : Splits) (pp : Pictures) (asset : AccountView)
    (receiptData : Ptr) (price cap limit : UInt64) : SolanaM Unit := do
  let d := AccountView.dataPtr c.drop
  let minted ← loadU64 d offMinted
  let collected ← loadU64 d offCollected
  let (number, newCollected) ← claimStep minted cap price collected
  if limit != 0 then
    let count ← loadU64 receiptData 0
    let newCount ← receiptStep count limit
    storeU64 receiptData 0 newCount
  payAndMint { c with asset := asset } sp pp number price
  storeU64 d offMinted number
  storeU64 d offCollected newCollected

/-- A claim's new assets after its first, if it has more: the entry after `prev` and those after it,
`more` of them, each a full entry that signed. The unused ones are the first asset. They are all found
before any NFT is minted: an entry's place in the input is fixed when the input is laid out, but the
length an account's entry holds changes once Core has made the NFT in it, and stepping on from it by
that length would land in the wrong place. -/
structure Extras where
  a2 : AccountView
  a3 : AccountView
  a4 : AccountView
  a5 : AccountView

/-- The next account after `prev`, which must be a full entry that signed: a new asset. -/
@[noinline] def nextAsset (prev : AccountView) : SolanaM AccountView := do
  let asset ← nextDistinct prev
  SolanaM.require (← AccountView.isSigner asset) Err.missingRequiredSignature
  return asset

@[noinline] def extraAssets (c : ClaimAccounts) (prev : AccountView) (more : UInt64) : SolanaM Extras := do
  if more >= 1 then
    let a2 ← nextAsset prev
    if more >= 2 then
      let a3 ← nextAsset a2
      if more >= 3 then
        let a4 ← nextAsset a3
        if more >= 4 then
          let a5 ← nextAsset a4
          return ⟨a2, a3, a4, a5⟩
        else
          return ⟨a2, a3, a4, c.asset⟩
      else
        return ⟨a2, a3, c.asset, c.asset⟩
    else
      return ⟨a2, c.asset, c.asset, c.asset⟩
  else
    return ⟨c.asset, c.asset, c.asset, c.asset⟩

@[noinline] def claim (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let c ← claimAccounts a0 progId
  let d := AccountView.dataPtr c.drop
  -- on a drop of pictures, its pictures account and the two sysvars, after Core's program, and the
  -- claim alone in its transaction (pictureRule); on a drop of packs, its pictures account alone
  -- (packRule)
  let cards := (← loadU8 d offCards).toUInt64
  let pp ← claimPictures c n cards progId
  let prev := if cards != 0 then pp.pics else if pp.count == 0 then c.coreProg else pp.ixs
  let extra : UInt64 := if cards != 0 then 1 else if pp.count == 0 then 0 else 3
  let minted ← loadU64 d offMinted
  let cap ← loadU64 d offCap
  let collected ← loadU64 d offCollected
  -- the phase the claim is in, on a drop of more than one, and so its price and allowlist (phaseRule)
  let phases := (← loadU8 d offPhases).toUInt64
  let (price, rootOff) ← if phases <= 1 then pure (← loadU64 d offPrice, offRoot) else phaseRule d phases
  -- which NFT this is, and the counts after (claimStep)
  let (number, newCollected) ← claimStep minted cap price collected
  -- the time, if the drop has one phase and a start or a stop (windowRule)
  if phases <= 1 then
    windowRule d
  -- whether the buyer is on the phase's allowlist, if it has one (allowRule)
  allowRule d (AccountView.keyPtr c.buyer) ixPtr ixLen rootOff
  -- the wallet's own count, if the drop limits it (walletRule)
  let limit := (← loadU32 d offLimit).toUInt64
  let treasuries := (← loadU8 d offTreasuries).toUInt64
  let (receiptData, newCount, last) ← walletRule c prev n progId limit (extra + (treasuries - 1))
  -- the drop's other treasuries, if it has more than one
  let sp ← splitAccounts c last treasuries
  -- the claim's other new assets, one for each NFT past the first, after the treasuries; found
  -- before anything is minted (extraAssets)
  let fixed := (if limit == 0 then 8 else 9) + extra + (treasuries - 1)
  let more := n - fixed
  let lastTreasury ← skipEntries last (treasuries - 1)
  let ex ← extraAssets c lastTreasury more
  payAndMint c sp pp number price
  if receiptData != 0 then
    storeU64 receiptData 0 newCount
  storeU64 d offMinted number
  storeU64 d offCollected newCollected
  -- and the claim's other NFTs (mintOneMore)
  if more >= 1 then
    mintOneMore c sp pp ex.a2 receiptData price cap limit
    if more >= 2 then
      mintOneMore c sp pp ex.a3 receiptData price cap limit
      if more >= 3 then
        mintOneMore c sp pp ex.a4 receiptData price cap limit
        if more >= 4 then
          mintOneMore c sp pp ex.a5 receiptData price cap limit

/-- The pictures from number `i` on, `fuel` of them, as an AddPictures instruction's data at `ixPtr`
(`ixLen` bytes) has them from `pos`: each a name's length (1 to 32), the name, which must be text, and
a supply (u32, at least 1). Each is written to its place in the pictures account's data at `p`, none of
it minted, and its supply added to the sum there. Returns where the data goes on after them. -/
def addLoop (p ixPtr : Ptr) (pos ixLen i fuel : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    return pos
  else
    SolanaM.require (pos + 1 <= ixLen) Err.invalidInstructionData
    let len := (← loadU8 ixPtr pos).toUInt64
    SolanaM.require (len >= 1 && len <= maxPicName) Err.invalidArgument
    SolanaM.require (pos + 1 + len + 4 <= ixLen) Err.invalidInstructionData
    utf8Loop (ixPtr + pos + 1) len len
    let supply := (← loadU32 ixPtr (pos + 1 + len)).toUInt64
    SolanaM.require (supply != 0) Err.invalidArgument
    let e := p + picHeader + picEntry * i
    storeU32 e entSupply supply.toUInt32
    storeU32 e entMinted 0
    storeU8 e entNameLen len.toUInt8
    memcpy (e + entName) (ixPtr + pos + 1) len
    let sum ← loadU64 p picSum
    storeU64 p picSum (sum + supply)
    addLoop p ixPtr (pos + 1 + len + 4) ixLen (i + 1) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Adds a batch of a drop's pictures: the next ones, in order. Only the wallet the opening recorded
may, and it must sign. The batch begins at the first picture not yet added and goes no further than
the drop's last; the supplies so far add up to no more than the cap, and once the last picture is in,
to exactly the cap; on a drop of packs, the cap times the cards per pack. After that no batch goes through: nothing about the pictures can change. -/
@[noinline] def addPictures (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let loader := a0
  AccountView.requireNonDup loader
  let drop ← nextDistinct loader
  let pics ← nextDistinct drop
  SolanaM.require (← AccountView.isSigner loader) Err.missingRequiredSignature
  -- an open drop of this program's, of pictures
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr drop) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen drop) == dropSize) Err.invalidAccountData
  let d := AccountView.dataPtr drop
  SolanaM.require ((← loadU64 d offMagic) == magic) Err.uninitializedAccount
  let count := (← loadU8 d offPictures).toUInt64
  SolanaM.require (count != 0) Err.invalidArgument
  -- its pictures account, and the wallet it says may add them
  SolanaM.require (← AccountView.isWritable pics) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pics) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pics) == picHeader + picEntry * count) Err.invalidAccountData
  SolanaM.require (← isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr drop) progId)
    Err.invalidSeeds
  let p := AccountView.dataPtr pics
  SolanaM.require ((← loadU64 p 0) == picsMagic) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (p + picLoader) (AccountView.keyPtr loader)) Err.invalidAccountData
  -- the batch: from the first not yet added, and no further than the last
  SolanaM.require (ixLen >= 3) Err.invalidInstructionData
  let first := (← loadU8 ixPtr 1).toUInt64
  let k := (← loadU8 ixPtr 2).toUInt64
  let loaded := (← loadU8 p picLoaded).toUInt64
  SolanaM.require (k >= 1 && first == loaded && first + k <= count) Err.invalidArgument
  let after ← addLoop p ixPtr 3 ixLen first k
  SolanaM.require (after == ixLen) Err.invalidInstructionData
  -- the supplies: no more than the cap, and once every picture is in, the cap; on a drop of packs, the
  -- cap times the cards per pack
  let sum ← loadU64 p picSum
  let cap ← loadU64 d offCap
  let cards := (← loadU8 d offCards).toUInt64
  let total := if cards == 0 then cap else cap * cards
  SolanaM.require (sum <= total && (first + k < count || sum == total)) Err.invalidArgument
  storeU8 p picLoaded (first + k).toUInt8

/-! ## Opening a pack -/

/-- A pack's new card assets, `fuel` of them, after the entry `prev`: each a full entry of its own that
signed, listed at `out`, 8 bytes each. Found before Core is called, as a claim's are (`extraAssets`). -/
def findCards (out : Ptr) (prev : AccountView) (fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    return ()
  else
    let card ← nextAsset prev
    storeU64 out 0 card
    findCards (out + 8) card (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- What an opening of a pack was given, once found: its accounts as a claim's (the holder as buyer and
as treasury, the pack as the asset), and the pictures account and the two sysvars. -/
structure PackAccounts where
  c : ClaimAccounts
  pp : Pictures

/-- The accounts of an opening of a pack, given `n` of them, all found before Core is called. The
holder signed; the drop is an open drop of this program's, of packs (6011 otherwise), and need not be
writable, since an opening does not write it; the collection is the drop's; the system program and
Core are themselves; after Core's program come the drop's pictures account, SlotHashes and Instructions,
as for a claim on a drop of pictures, every design added (6009) and the opening alone in its
transaction (`pictureRule`, 6010); and then exactly one new asset for each card of a pack, each an
account of its own that signed, listed at `cards`. -/
@[noinline] def packAccounts (a0 : AccountView) (n : UInt64) (progId cards : Ptr) : SolanaM PackAccounts := do
  let holder := a0
  AccountView.requireNonDup holder
  let drop ← nextDistinct holder
  let auth ← nextDistinct drop
  let collection ← nextDistinct auth
  let pack ← nextDistinct collection
  let sysProg ← nextDistinct pack
  let coreProg ← nextDistinct sysProg
  SolanaM.require (← AccountView.isSigner holder) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr drop) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen drop) == dropSize) Err.invalidAccountData
  let d := AccountView.dataPtr drop
  SolanaM.require ((← loadU64 d offMagic) == magic) Err.uninitializedAccount
  checkSystemProg sysProg
  SolanaM.require (← isCoreKey (AccountView.keyPtr coreProg)) Err.incorrectProgramId
  requireRecorded drop collection offCollection
  let k := (← loadU8 d offCards).toUInt64
  SolanaM.require (k != 0) errNotAPack
  SolanaM.require (n == 10 + k) Err.notEnoughAccountKeys
  let c : ClaimAccounts := ⟨holder, drop, auth, holder, collection, pack, sysProg, coreProg⟩
  let pp ← pictureRule c n (← loadU8 d offPictures).toUInt64 progId
  findCards cards pp.ixs k
  return ⟨c, pp⟩

/-- That the account `pack` holds a pack of the drop whose account data is at `d`, held by `holder`:
it is Core's, an asset (`[1, owner, 2, collection, name, uri, …]`), in the drop's collection, with the
URI every pack of the drop has, the URI prefix and "pack.json" (6011 otherwise); and its owner is the
holder (`IllegalOwner` otherwise). While the collection is the drop's, nobody but this program mints into
it or changes what is in it, and it gives that URI to its packs and to nothing else, so the URI is what
makes an asset of the collection a pack. What follows the URI (plugins the owner may have added) is not
read. -/
@[noinline] def checkPack (pack holder collection : AccountView) (d : Ptr) : SolanaM Unit := do
  SolanaM.require (← isCoreKey (AccountView.ownerPtr pack)) errNotAPack
  let len ← AccountView.dataLen pack
  SolanaM.require (len >= 74) errNotAPack
  let a := AccountView.dataPtr pack
  SolanaM.require ((← loadU8 a 0) == coreKeyAsset) errNotAPack
  SolanaM.require ((← loadU8 a 33) == coreAuthorityCollection) errNotAPack
  SolanaM.require (← pubkeyEq (a + 34) (AccountView.keyPtr collection)) errNotAPack
  let nameLen := (← loadU32 a 66).toUInt64
  SolanaM.require (nameLen <= len - 74) errNotAPack
  let u := a + 70 + nameLen
  let prefixLen := (← loadU8 d offUriLen).toUInt64
  SolanaM.require ((← loadU32 u 0).toUInt64 == prefixLen + 9 && prefixLen + 9 <= len - 74 - nameLen)
    errNotAPack
  if prefixLen != 0 then
    let out ← stackAlloc 8
    sysMemcmp (u + 4) (d + offUri) prefixLen out
    SolanaM.require ((← loadU32 out 0) == 0) errNotAPack
  SolanaM.require ((← loadU64 (u + 4 + prefixLen) 0) == packJso && (← loadU8 (u + 4 + prefixLen) 8) == 0x6e)
    errNotAPack
  SolanaM.require (← pubkeyEq (a + 1) (AccountView.keyPtr holder)) Err.illegalOwner

/-- Metaplex Core's `BurnV1` of the asset `pack`, in `collection`, by its owner `holder`, who signed the
transaction and so signs this call too. Core's accounts are: asset (W), collection (W), payer (W,S),
authority (S; absent: the payer), system program, log wrapper; the authority and the log wrapper are
left out, which Core reads from its own program's address in their place. The data is `[12, 0]`:
BurnV1, no compression proof. Core leaves the asset's account one byte long, a 0, and sends the payer
the rent of the bytes it no longer holds; the collection counts one fewer held. -/
@[noinline] def coreBurn (coreProg pack collection holder sysProg : AccountView) : SolanaM Unit := do
  -- 40B instruction + 6 × 16B metas + 5 × 56B infos + 8B data = 424 bytes
  let buf ← stackAlloc 424
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 416
  storeU8 data 0 12
  storeU8 data 1 0
  writeMeta metas        pack       1 0
  writeMeta (metas + 16) collection 1 0
  writeMeta (metas + 32) holder     1 1
  writeMeta (metas + 48) coreProg   0 0
  writeMeta (metas + 64) sysProg    0 0
  writeMeta (metas + 80) coreProg   0 0
  writeAccountInfo infos         pack
  writeAccountInfo (infos + 56)  collection
  writeAccountInfo (infos + 112) holder
  writeAccountInfo (infos + 168) sysProg
  writeAccountInfo (infos + 224) coreProg
  writeInstruction buf (AccountView.keyPtr coreProg) metas 6 data 2
  let rc ← sysInvokeSignedC buf infos 5 0 0
  SolanaM.require (rc == 0) rc

/-- The design of the next card of a drop of packs, whose pictures account's data is at `p` and whose
account data is at `d`, of which `count` cards have been minted, of `total` in all (the supplies' sum):
drawn and counted as `drawPicture` draws a picture, but on the count of cards and modulo the cards left,
`total - count`. Returns the design's number, from 0. -/
@[noinline] def drawCard (p d dropKey hash : Ptr) (count total : UInt64) : SolanaM UInt64 := do
  SolanaM.require (count < total) errSoldOut
  -- the count (8 bytes), the hash (32), and the three slices (48)
  let buf ← stackAlloc 88
  let out := buf + 8
  let slices := buf + 40
  storeU64 buf 0 count
  storeU64 slices 0  hash
  storeU64 slices 8  32
  storeU64 slices 16 dropKey
  storeU64 slices 24 32
  storeU64 slices 32 buf
  storeU64 slices 40 8
  let rc ← sha256 slices 3 out
  SolanaM.require (rc == 0) rc
  let r := (← loadU64 out 0) % (total - count)
  let designs := (← loadU8 d offPictures).toUInt64
  let i ← pickLoop (p + picHeader) r 0 designs
  let e := p + picHeader + picEntry * i
  let made ← loadU32 e entMinted
  storeU32 e entMinted (made + 1)
  return i

/-- One card of an opened pack, the drop having minted `count` cards before it of `total`. `ctx` holds
nine accounts, 8 bytes each: Core's program, the card's new asset, the collection, the drop's authority,
the holder and the system program (the six `coreCreateSigned` takes), then the drop, the pictures
account and SlotHashes. Whatever is at the card's address goes to the holder; its design is drawn
(`drawCard`); Core creates it in the collection, owned by the holder, named after its design, " #" and
its number in the drop, `count + 1`, with the URI prefix, the design's number and ".json"
(`pictureData`); and it is read back (`checkMinted`). -/
@[noinline] def openCard (ctx : Ptr) (count total : UInt64) : SolanaM Unit := do
  let card       ← loadU64 ctx 8
  let collection ← loadU64 ctx 16
  let holder     ← loadU64 ctx 32
  let sysProg    ← loadU64 ctx 40
  let drop       ← loadU64 ctx 48
  let pics       ← loadU64 ctx 56
  let slotHashes ← loadU64 ctx 64
  let d := AccountView.dataPtr drop
  let stray ← AccountView.lamports card
  if stray != 0 then
    systemTransfer sysProg card holder stray
  let p := AccountView.dataPtr pics
  let i ← drawCard p d (AccountView.keyPtr drop) (AccountView.dataPtr slotHashes + 16) count total
  let data ← stackAlloc 224
  let dataLen ← pictureData data d (p + picHeader + picEntry * i) i (count + 1)
  let bump ← loadU8 d offBump
  coreCreateSigned ctx data dataLen (AccountView.keyPtr drop) bump
  checkMinted card holder collection data dataLen

/-- The cards of an opened pack, `fuel` of them, listed at `cards`, the first being the drop's card
number `count + 1` (`openCard`, each on the count the one before left). -/
def cardLoop (ctx cards : Ptr) (count total fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    return ()
  else
    storeU64 ctx 8 (← loadU64 cards 0)
    openCard ctx count total
    cardLoop ctx (cards + 8) (count + 1) total (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Opens a pack: checks it (`packAccounts`, `checkPack`), and that the drop has a pack sealed, fewer
opened than minted (6011 otherwise); has Core burn it (`coreBurn`); has Core create its cards, one after
another (`openCard`), the first being card number `opened × cards + 1` of the drop; and counts one more
pack opened. Neither the drop's being sold out nor its stop matters: a pack can be opened at any
time. -/
@[noinline] def openPack (a0 : AccountView) (n : UInt64) (progId : Ptr) : SolanaM Unit := do
  let cards ← stackAlloc 40
  let o ← packAccounts a0 n progId cards
  let c := o.c
  let d := AccountView.dataPtr c.drop
  checkPack c.asset c.buyer c.collection d
  let p := AccountView.dataPtr o.pp.pics
  let opened ← loadU64 p picOpened
  SolanaM.require (opened < (← loadU64 d offMinted)) errNotAPack
  let k := (← loadU8 d offCards).toUInt64
  let total ← loadU64 p picSum
  let first := opened * k
  coreBurn c.coreProg c.asset c.collection c.buyer c.sysProg
  let ctx ← stackAlloc 72
  storeU64 ctx 0  c.coreProg
  storeU64 ctx 16 c.collection
  storeU64 ctx 24 c.auth
  storeU64 ctx 32 c.buyer
  storeU64 ctx 40 c.sysProg
  storeU64 ctx 48 c.drop
  storeU64 ctx 56 o.pp.pics
  storeU64 ctx 64 o.pp.slotHashes
  cardLoop ctx cards first total k
  storeU64 p picOpened (opened + 1)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    -- six accounts, and a seventh on a drop of pictures (openPictures)
    let pictures ← if ix.len >= ixHeader then loadU8 ix.ptr ixPictures else pure 0
    SolanaM.require (n == (if pictures == 0 then 6 else 7)) Err.notEnoughAccountKeys
    openDrop a0 n progId ix.ptr ix.len
  else if op == 1 then
    -- eight accounts, three more on a drop of pictures or one on a drop of packs, one more with a
    -- receipt, one more for each treasury past the first, and one more for each NFT past the first:
    -- how many is the drop's to say (pictureRule, packRule, walletRule)
    SolanaM.require (n >= 8 && n <= 19) Err.notEnoughAccountKeys
    claim a0 n progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n == 6) Err.notEnoughAccountKeys
    handBack a0 progId
  else if op == 3 then
    SolanaM.require (n == 3) Err.notEnoughAccountKeys
    addPictures a0 progId ix.ptr ix.len
  else if op == 4 then
    -- ten accounts, and one for each card of a pack: how many is the drop's to say (packAccounts)
    SolanaM.require (n >= 11 && n <= 15) Err.notEnoughAccountKeys
    openPack a0 n progId
  else
    SolanaM.fail Err.invalidInstructionData

end LeanDrop
