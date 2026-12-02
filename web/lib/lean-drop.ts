/**
 * The Lean Drop contract, from the client's side: its five instructions, the addresses that go
 * with a drop, and how to read a drop, its pictures, an NFT, a pack and a collection back.
 *
 * Everything here is written from the layout in `contract/LeanDrop/Program.lean` (the header of
 * that file), and is checked against the program itself by `scripts/e2e.ts`. It depends on
 * `@solana/kit` only, and runs in the browser and in Node.
 */
import {
  type AccountMeta,
  AccountRole,
  type AccountSignerMeta,
  type Address,
  type Instruction,
  type ReadonlyUint8Array,
  type TransactionSigner,
  address,
  appendTransactionMessageInstructions,
  createAddressWithSeed,
  createTransactionMessage,
  fillTransactionMessageProvisoryResourceLimits,
  generateKeyPairSigner,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
  getTransactionMessageSize,
  pipe,
  setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash,
  type Blockhash,
} from '@solana/kit';
import { getCreateAccountInstruction, getCreateAccountWithSeedInstruction } from '@solana-program/system';

/** Metaplex Core, at the same address on every cluster. */
export const CORE = address('CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d');
export const SYSTEM = address('11111111111111111111111111111111');
/** The two sysvars a claim on a drop of random pictures names: the recent slot hashes, which its draw
 * is made from, and the transaction's instructions, by which it checks it is alone in its transaction. */
export const SLOT_HASHES = address('SysvarS1otHashes111111111111111111111111111');
export const INSTRUCTIONS = address('Sysvar1nstructions1111111111111111111111111');
/** The contract on devnet (see contract/README.md, "On devnet"). */
export const DEVNET_PROGRAM = address('WuQm7Zeh8VFtiW8YDbhhx4Tf4nbeZuAaDcQP4Ss6qVk');

/** A drop's account: 560 bytes, owned by the program. */
export const DROP_SIZE = 560n;
/** The most wallets a drop's price can be split among. */
export const MAX_TREASURIES = 4;
/** The most NFTs one claim mints. */
export const MAX_PER_CLAIM = 5;
/** The most phases a drop sells in. */
export const MAX_PHASES = 3;
/** A wallet's receipt on a drop with a limit per wallet: 8 bytes, owned by the program. */
export const RECEIPT_SIZE = 8n;
/** The longest prefixes a drop takes, in bytes of UTF-8. */
export const MAX_NAME_PREFIX = 32;
export const MAX_URI_PREFIX = 128;
export const MAX_COLLECTION_NAME = 32;
export const MAX_COLLECTION_URI = 128;
/** The most NFTs a drop can be opened for: Metaplex Core counts a collection's in 32 bits. */
export const MAX_CAP = 4294967295n;
/** The most pictures a drop of random pictures has, and the longest name of one, in bytes of UTF-8. */
export const MAX_PICTURES = 100;
export const MAX_PICTURE_NAME = 32;
/** The most any one picture's supply can be: it is kept in 32 bits. */
export const MAX_PICTURE_SUPPLY = 4294967295;
/** The most bytes a transaction takes, over the wire. */
export const TRANSACTION_LIMIT = 1232;
/** The most cards a pack of a drop of packs has. */
export const MAX_CARDS = 5;
/** What Metaplex Core takes when it creates an asset, kept in the asset's account beside its rent. */
export const CORE_FEE = 1_500_000n;
/** What the network takes for each signature a transaction carries. */
export const SIGNATURE_FEE = 5_000n;
/** The path of a pack's metadata under a drop of packs' URI prefix: every pack's URI. */
export const PACK_PATH = 'pack.json';

/** How many bytes Core's account for an NFT in a collection holds, with no plugins: its key, owner,
 * update authority (2 and the collection), name and URI (each a 32-bit length and its bytes), and an
 * empty sequence number. */
export const assetSize = (nameBytes: number, uriBytes: number): bigint => BigInt(75 + nameBytes + uriBytes);
/** The rent-exempt minimum for an account of any size, from what the cluster asks for accounts of 0 and
 * of 1 byte: it grows by the same amount for each byte. (Devnet asked 329,600 and 332,175 lamports on
 * 2026-12-02, less than mainnet's 890,880 and 897,840.) */
export const rentFrom = (zero: bigint, one: bigint) => (bytes: bigint): bigint => zero + (one - zero) * bytes;

/** The pictures account of a drop of `n` pictures: 64 bytes, then 48 for each picture. */
export const picturesSize = (n: number): bigint => 64n + 48n * BigInt(n);

/** The program's own errors, by their number. */
export const ERRORS: Record<number, string> = {
  6001: 'This drop is sold out.',
  6002: 'This wallet has claimed as many as the drop allows one wallet.',
  6003: 'Claims have not started yet.',
  6004: 'Claims have stopped.',
  6005: 'The drop is not over yet: it is neither sold out nor past its end.',
  6006: 'This wallet is not on the drop’s allowlist.',
  6007: 'The name or the URI prefix is not valid text (UTF-8).',
  6008: 'Metaplex Core did not make the NFT that was asked for.',
  6009: 'This drop’s pictures are still being loaded. It takes no claims until every one of them is in.',
  6010:
    'The transaction had an instruction of another program in it. A claim on a drop of random pictures, and the opening ' +
    'of a pack, go through only alone in their transaction, so that nobody can choose what they draw. Nothing was minted or paid.',
  6011: 'This is not a sealed pack of this drop: it may be a card, a pack of another drop, or a pack that was opened already. Nothing was opened.',
};

type Meta = AccountMeta | AccountSignerMeta;

const addressBytes = (a: Address): ReadonlyUint8Array => getAddressEncoder().encode(a);
const utf8 = (s: string): Uint8Array => new TextEncoder().encode(s);
const text = (b: Uint8Array): string => new TextDecoder('utf-8', { fatal: true }).decode(b);

// ---------------------------------------------------------------- addresses

export type DropAddresses = {
  /** The drop's authority: the program's address for "auth" and the drop. */
  authority: Address;
  authorityBump: number;
  /** The drop's collection: the program's address for "coll" and the drop. */
  collection: Address;
  collectionBump: number;
};

/** The two addresses of the program's that go with a drop. Nobody holds a key for either. */
export async function dropAddresses(program: Address, drop: Address): Promise<DropAddresses> {
  const [authority, authorityBump] = await getProgramDerivedAddress({
    programAddress: program,
    seeds: [utf8('auth'), addressBytes(drop)],
  });
  const [collection, collectionBump] = await getProgramDerivedAddress({
    programAddress: program,
    seeds: [utf8('coll'), addressBytes(drop)],
  });
  return { authority, authorityBump, collection, collectionBump };
}

/** The seed of a wallet's receipt on a drop: the first 16 bytes of the drop's address, in hex. */
export function receiptSeed(drop: Address): string {
  return Array.from(addressBytes(drop).slice(0, 16), (b) => b.toString(16).padStart(2, '0')).join('');
}

/** Where a wallet's receipt for a drop is: the address the System program derives from the wallet,
 * that seed and the program. Only the wallet can create it. */
export function receiptAddress(program: Address, drop: Address, buyer: Address): Promise<Address> {
  return createAddressWithSeed({ baseAddress: buyer, programAddress: program, seed: receiptSeed(drop) });
}

/** Where a drop of random pictures keeps its pictures: the address the System program derives from
 * the drop's address, the seed "pictures" and the program. Only the drop's own keypair can create it,
 * which it does in the opening. */
export function picturesAddress(program: Address, drop: Address): Promise<Address> {
  return createAddressWithSeed({ baseAddress: drop, programAddress: program, seed: 'pictures' });
}

// ---------------------------------------------------------------- opening a drop

/** One picture of a drop of random pictures: its name (1 to 32 bytes of UTF-8), which its NFTs are
 * named with, and how many of it the drop mints. */
export type PictureInput = { name: string; supply: number };

/** What is wrong with a drop's pictures, or undefined: 1 to 100 of them, each with a name of 1 to 32
 * bytes and a supply of at least 1, the supplies adding up to `cap` if it is given. */
export function picturesProblem(pictures: PictureInput[], cap?: bigint): string | undefined {
  if (pictures.length < 1 || pictures.length > MAX_PICTURES) return `a drop has 1 to ${MAX_PICTURES} pictures`;
  for (const [i, p] of pictures.entries()) {
    const len = utf8(p.name).length;
    if (len < 1 || len > MAX_PICTURE_NAME) return `picture ${i + 1}'s name is ${len} bytes, and it takes 1 to ${MAX_PICTURE_NAME}`;
    if (!Number.isInteger(p.supply) || p.supply < 1 || p.supply > MAX_PICTURE_SUPPLY) return `picture ${i + 1}'s supply is not a whole number from 1 to 4,294,967,295`;
  }
  const sum = pictures.reduce((n, p) => n + BigInt(p.supply), 0n);
  if (cap !== undefined && sum !== cap) return `the pictures' supplies add up to ${sum}, and the drop's cap is ${cap}`;
  return undefined;
}

export type OpenDropInput = {
  program: Address;
  /** A new keypair for the drop's account. It signs the opening and is never needed again. */
  drop: TransactionSigner;
  /** Who pays for the drop's account and its collection. */
  payer: TransactionSigner;
  /** Where the price of every claim goes: the first treasury, which also gets what rounding leaves. */
  treasury: Address;
  /** Up to three more wallets the price is split with, each with its share in whole percent; the
   * first treasury has the rest of 100. Left out: the first has it all. */
  others?: { address: Address; share: number }[];
  /** Who may take the collection once the drop is over; leave out for nobody, ever. */
  creator?: Address;
  /** How many NFTs the drop will ever mint: 1 to 4,294,967,295. */
  cap: bigint;
  /** The price of one, in lamports: in the first phase, if the drop sells in phases. */
  price: bigint;
  /** Up to two later phases, each from its start (after the one before) at its own price, until the
   * next starts or the drop stops. Left out: one phase, at one price, from the start to the stop. */
  phases?: { start: bigint; price: bigint }[];
  /** How many one wallet may claim; 0 or left out: as many as it likes. */
  perWallet?: number;
  /** When claims start and stop, in seconds since 1970; 0 or left out: at once, never. */
  start?: bigint;
  stop?: bigint;
  /** An NFT is named with this and its number, and found at the URI prefix, its number and ".json". */
  namePrefix: string;
  uriPrefix: string;
  collectionName: string;
  collectionUri: string;
  /** Lamports for the drop's account: the rent-exempt minimum for 560 bytes. */
  dropRent: bigint;
  /** On a drop of random pictures, how many pictures it has (1 to 100; their names and supplies are
   * added after, with `addPicturesInstructions`), and the rent-exempt minimum for its pictures
   * account (`picturesSize`). Left out: a drop of one picture, its NFTs numbered. */
  pictureCount?: number;
  picturesRent?: bigint;
  /** On a drop of packs, how many cards a pack has (1 to 5): its NFTs are then packs, `cap` is the
   * number of packs, and its pictures are the card designs, whose supplies add up to `cap` times this.
   * A drop of packs names no creator. Left out: a drop claimed directly. */
  cardsPerPack?: number;
};

const ZERO_ADDRESS = new Uint8Array(32);

/** The instructions that open a drop, to go in one transaction: the System program's creation of the
 * drop's account, on a drop of random pictures its creation of the pictures account (from the drop's
 * address, which the drop's keypair signs for), and the program's OpenDrop. No allowlist and no
 * royalties. The payer is who may then add the pictures. */
export async function openDropInstructions(input: OpenDropInput): Promise<Instruction[]> {
  const name = utf8(input.namePrefix);
  const uri = utf8(input.uriPrefix);
  const collName = utf8(input.collectionName);
  const collUri = utf8(input.collectionUri);
  if (name.length > MAX_NAME_PREFIX) throw new Error(`the name prefix is ${name.length} bytes, and at most ${MAX_NAME_PREFIX} fit`);
  if (uri.length > MAX_URI_PREFIX) throw new Error(`the URI prefix is ${uri.length} bytes, and at most ${MAX_URI_PREFIX} fit`);
  if (collName.length > MAX_COLLECTION_NAME) throw new Error(`the collection's name is ${collName.length} bytes, and at most ${MAX_COLLECTION_NAME} fit`);
  if (collUri.length > MAX_COLLECTION_URI) throw new Error(`the collection's URI is ${collUri.length} bytes, and at most ${MAX_COLLECTION_URI} fit`);
  if (input.cap < 1n || input.cap > MAX_CAP) throw new Error('a drop mints between 1 and 4,294,967,295 NFTs');
  const start = input.start ?? 0n;
  const stop = input.stop ?? 0n;
  if (stop !== 0n && start >= stop) throw new Error('a drop that stops must start before it stops');
  const phases = input.phases ?? [];
  if (phases.length > MAX_PHASES - 1) throw new Error(`a drop sells in at most ${MAX_PHASES} phases`);
  let last = start;
  for (const phase of phases) {
    if (phase.start <= last) throw new Error('each phase starts after the one before');
    if (phase.price < 0n || (phase.price !== 0n && input.cap > (2n ** 64n - 1n) / phase.price)) throw new Error('a phase’s price times the supply must fit in 64 bits');
    last = phase.start;
  }
  if (stop !== 0n && stop <= last) throw new Error('a drop stops after its last phase starts');
  const others = input.others ?? [];
  if (others.length > MAX_TREASURIES - 1) throw new Error(`a drop splits its price among at most ${MAX_TREASURIES} wallets`);
  const firstShare = 100 - others.reduce((n, o) => n + o.share, 0);
  if (others.some((o) => !Number.isInteger(o.share) || o.share < 1) || firstShare < 1) {
    throw new Error('each wallet’s share is a whole percent, at least 1, and they add up to 100');
  }
  const all = [input.treasury, ...others.map((o) => o.address)];
  if (new Set(all).size !== all.length) throw new Error('a wallet can be named once in a split');
  const count = input.pictureCount ?? 0;
  if (!Number.isInteger(count) || count < 0 || count > MAX_PICTURES) throw new Error(`a drop has at most ${MAX_PICTURES} pictures`);
  const cards = input.cardsPerPack ?? 0;
  if (!Number.isInteger(cards) || cards < 0 || cards > MAX_CARDS) throw new Error(`a pack has 1 to ${MAX_CARDS} cards`);
  if (cards > 0) {
    if (count === 0) throw new Error('a drop of packs needs its card designs');
    if (input.creator) throw new Error('a drop of packs names no creator: its collection is never handed back');
    if (input.cap * BigInt(cards + 1) > MAX_CAP) throw new Error('the packs and their cards together are more than Metaplex Core counts in a collection');
  }
  if (BigInt(count) > input.cap * BigInt(Math.max(1, cards))) throw new Error(cards ? 'a drop of packs has at most as many designs as cards' : 'a drop of pictures mints at least one of each');
  if (count > 0 && input.picturesRent === undefined) throw new Error('the rent for the pictures account is needed to make it');

  const a = await dropAddresses(input.program, input.drop.address);
  // the 352 bytes with a fixed place, then the four strings
  const data = new Uint8Array(352 + name.length + uri.length + collName.length + collUri.length);
  const view = new DataView(data.buffer);
  data[0] = 0; // OpenDrop
  data[1] = a.authorityBump;
  data[2] = name.length;
  data[3] = uri.length;
  view.setBigUint64(4, input.cap, true);
  view.setBigUint64(12, input.price, true);
  view.setUint32(20, input.perWallet ?? 0, true);
  view.setBigUint64(24, start, true);
  view.setBigUint64(32, stop, true);
  data[40] = a.collectionBump;
  data[41] = collName.length;
  data[42] = collUri.length;
  data[43] = 0; // no royalty creators
  view.setUint16(44, 0, true); // no royalty
  data.set(addressBytes(input.treasury), 48);
  data.set(input.creator ? addressBytes(input.creator) : ZERO_ADDRESS, 80);
  data.set(ZERO_ADDRESS, 112); // no allowlist
  // the other treasuries, the four shares, how many treasuries
  others.forEach((o, i) => data.set(addressBytes(o.address), 144 + 32 * i));
  data[240] = firstShare;
  others.forEach((o, i) => (data[241 + i] = o.share));
  data[244] = 1 + others.length;
  // the later phases (a start, a price, no allowlist), and how many phases
  phases.forEach((phase, i) => {
    view.setBigUint64(248 + 48 * i, phase.start, true);
    view.setBigUint64(256 + 48 * i, phase.price, true);
  });
  data[344] = 1 + phases.length;
  data[345] = count; // how many pictures: 0 for none
  data[346] = cards; // how many cards a pack has: 0 for a drop claimed directly
  let at = 352;
  for (const part of [name, uri, collName, collUri]) {
    data.set(part, at);
    at += part.length;
  }

  const create = getCreateAccountInstruction({
    payer: input.payer,
    newAccount: input.drop,
    lamports: input.dropRent,
    space: DROP_SIZE,
    programAddress: input.program,
  });
  const accounts: Meta[] = [
      { address: input.drop.address, role: AccountRole.WRITABLE_SIGNER, signer: input.drop },
      { address: a.collection, role: AccountRole.WRITABLE },
      { address: a.authority, role: AccountRole.READONLY },
      { address: input.payer.address, role: AccountRole.WRITABLE_SIGNER, signer: input.payer },
      { address: SYSTEM, role: AccountRole.READONLY },
      { address: CORE, role: AccountRole.READONLY },
  ];
  if (count === 0) return [create, { programAddress: input.program, accounts, data }];
  // a drop of pictures: its pictures account, made at the address only the drop's keypair can sign for
  const pictures = await picturesAddress(input.program, input.drop.address);
  const createPictures = getCreateAccountWithSeedInstruction({
    payer: input.payer,
    newAccount: pictures,
    baseAccount: input.drop,
    base: input.drop.address,
    seed: 'pictures',
    amount: input.picturesRent!,
    space: picturesSize(count),
    programAddress: input.program,
  });
  accounts.push({ address: pictures, role: AccountRole.WRITABLE });
  return [create, createPictures, { programAddress: input.program, accounts, data }];
}

// ---------------------------------------------------------------- adding the pictures

export type AddPicturesInput = {
  program: Address;
  drop: Address;
  /** Who opened the drop (its payer), who alone may add its pictures. It signs and pays for each batch. */
  loader: TransactionSigner;
  /** All the drop's pictures, in order. */
  pictures: PictureInput[];
  /** How many the pictures account holds already (its count added so far): the batches begin there. */
  from?: number;
};

/** AddPictures for the pictures from `first` on: `[3, first, how many, then each: name length, name,
 * supply u32]`. */
export function addPicturesInstruction(program: Address, drop: Address, pictures: Address, loader: TransactionSigner, first: number, batch: PictureInput[]): Instruction {
  const names = batch.map((p) => utf8(p.name));
  const data = new Uint8Array(3 + names.reduce((n, name) => n + 1 + name.length + 4, 0));
  const view = new DataView(data.buffer);
  data[0] = 3; // AddPictures
  data[1] = first;
  data[2] = batch.length;
  let at = 3;
  batch.forEach((p, i) => {
    const name = names[i]!;
    data[at] = name.length;
    data.set(name, at + 1);
    view.setUint32(at + 1 + name.length, p.supply, true);
    at += 1 + name.length + 4;
  });
  const accounts: Meta[] = [
    { address: loader.address, role: AccountRole.READONLY_SIGNER, signer: loader },
    { address: drop, role: AccountRole.READONLY },
    { address: pictures, role: AccountRole.WRITABLE },
  ];
  return { programAddress: program, accounts, data };
}

/** The size of a transaction of `instructions` paid for by `payer`, as it goes over the wire, with the
 * Compute Budget instructions the app's client adds to every transaction. */
export function transactionSize(payer: TransactionSigner, instructions: Instruction[]): number {
  const message = pipe(
    createTransactionMessage({ version: 0 }),
    (m) => setTransactionMessageFeePayerSigner(payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash({ blockhash: '11111111111111111111111111111111' as Blockhash, lastValidBlockHeight: 0n }, m),
    (m) => appendTransactionMessageInstructions(instructions, m),
    (m) => fillTransactionMessageProvisoryResourceLimits(m),
  );
  return getTransactionMessageSize(message);
}

/** The batches that add a drop's pictures, from the first not yet added: one AddPictures each, as many
 * pictures in each as fit in one transaction, each to go in a transaction of its own, in order. The last
 * batch is accepted only if the supplies of all the pictures add up to the drop's cap. */
export async function addPicturesInstructions(input: AddPicturesInput): Promise<Instruction[]> {
  const problem = picturesProblem(input.pictures);
  if (problem) throw new Error(problem);
  const pictures = await picturesAddress(input.program, input.drop);
  const batches: Instruction[] = [];
  let first = input.from ?? 0;
  while (first < input.pictures.length) {
    let k = 1;
    const make = (n: number) => addPicturesInstruction(input.program, input.drop, pictures, input.loader, first, input.pictures.slice(first, first + n));
    while (first + k < input.pictures.length && transactionSize(input.loader, [make(k + 1)]) <= TRANSACTION_LIMIT) k += 1;
    batches.push(make(k));
    first += k;
  }
  return batches;
}

// ---------------------------------------------------------------- claiming

export type ClaimInput = {
  program: Address;
  /** The drop's address and what its account holds now. */
  drop: Address;
  state: Drop;
  buyer: TransactionSigner;
  /** A new keypair for the NFT's account. It signs the claim and is never needed again. */
  asset: TransactionSigner;
  /** Up to four more new keypairs, one for each NFT more the claim mints. */
  moreAssets?: TransactionSigner[];
  /** On a drop with a limit per wallet: whether the buyer's receipt exists already, and the
   * rent-exempt minimum for 8 bytes if it has to be made. */
  receiptExists?: boolean;
  receiptRent?: bigint;
};

/** The instructions of a claim, to go in one transaction: on a drop with a limit per wallet the
 * creation of the buyer's receipt if it is not there yet, and then the program's Claim. On a drop of
 * random pictures the transaction must hold nothing but these and Compute Budget's (6010). */
export async function claimInstructions(input: ClaimInput): Promise<Instruction[]> {
  const { program, drop, state, buyer, asset } = input;
  const a = await dropAddresses(program, drop);
  const instructions: Instruction[] = [];
  const accounts: Meta[] = [
    { address: buyer.address, role: AccountRole.WRITABLE_SIGNER, signer: buyer },
    { address: drop, role: AccountRole.WRITABLE },
    { address: a.authority, role: AccountRole.READONLY },
    { address: state.treasury, role: AccountRole.WRITABLE },
    { address: state.collection, role: AccountRole.WRITABLE },
    { address: asset.address, role: AccountRole.WRITABLE_SIGNER, signer: asset },
    { address: SYSTEM, role: AccountRole.READONLY },
    { address: CORE, role: AccountRole.READONLY },
  ];
  // on a drop of packs: its pictures account alone, only read (no draw is made when a pack is claimed)
  if (state.cardsPerPack > 0) {
    accounts.push({ address: await picturesAddress(program, drop), role: AccountRole.READONLY });
  } else if (state.pictures > 0) {
    // on a drop of random pictures: its pictures account, and the two sysvars the draw needs
    accounts.push(
      { address: await picturesAddress(program, drop), role: AccountRole.WRITABLE },
      { address: SLOT_HASHES, role: AccountRole.READONLY },
      { address: INSTRUCTIONS, role: AccountRole.READONLY },
    );
  }
  if (state.perWallet > 0) {
    const receipt = await receiptAddress(program, drop, buyer.address);
    if (!input.receiptExists) {
      if (input.receiptRent === undefined) throw new Error('the rent for a receipt is needed to make one');
      instructions.push(
        getCreateAccountWithSeedInstruction({
          payer: buyer,
          newAccount: receipt,
          baseAccount: buyer,
          base: buyer.address,
          seed: receiptSeed(drop),
          amount: input.receiptRent,
          space: RECEIPT_SIZE,
          programAddress: program,
        }),
      );
    }
    accounts.push({ address: receipt, role: AccountRole.WRITABLE });
  }
  // then the drop's other treasuries, in the order it recorded them
  for (const other of state.others) {
    accounts.push(
      other.address === buyer.address
        ? { address: buyer.address, role: AccountRole.WRITABLE_SIGNER, signer: buyer }
        : { address: other.address, role: AccountRole.WRITABLE },
    );
  }
  // then one new asset for each NFT more
  const more = input.moreAssets ?? [];
  if (more.length > MAX_PER_CLAIM - 1) throw new Error(`a claim mints at most ${MAX_PER_CLAIM} NFTs`);
  for (const extra of more) accounts.push({ address: extra.address, role: AccountRole.WRITABLE_SIGNER, signer: extra });
  instructions.push({ programAddress: program, accounts, data: new Uint8Array([1]) });
  return instructions;
}

/** The most NFTs (on a drop of packs, packs), from 1 to `most`, that one claim on a drop can mint in a
 * transaction that fits: on a drop with a limit per wallet and the receipt still to make, or with many
 * treasuries, five may not.
 * Worked out with stand-in keypairs, which take the room real ones do. */
export async function mostThatFit(program: Address, drop: Address, state: Drop, buyer: TransactionSigner, most: number, receiptExists = false): Promise<number> {
  const assets = await Promise.all(Array.from({ length: Math.max(1, most) }, () => generateKeyPairSigner()));
  for (let k = Math.max(1, most); k > 1; k--) {
    const instructions = await claimInstructions({ program, drop, state, buyer, asset: assets[0]!, moreAssets: assets.slice(1, k), receiptExists, receiptRent: 1n });
    if (transactionSize(buyer, instructions) <= TRANSACTION_LIMIT) return k;
  }
  return 1;
}

// ---------------------------------------------------------------- handing the collection back

export type HandBackInput = {
  program: Address;
  drop: Address;
  state: Drop;
  /** The creator the drop recorded. */
  creator: TransactionSigner;
};

/** HandBack: the creator takes the collection of a drop that is over. */
export async function handBackInstruction(input: HandBackInput): Promise<Instruction> {
  const a = await dropAddresses(input.program, input.drop);
  const accounts: Meta[] = [
    { address: input.creator.address, role: AccountRole.WRITABLE_SIGNER, signer: input.creator },
    { address: input.drop, role: AccountRole.WRITABLE },
    { address: a.authority, role: AccountRole.READONLY },
    { address: input.state.collection, role: AccountRole.WRITABLE },
    { address: SYSTEM, role: AccountRole.READONLY },
    { address: CORE, role: AccountRole.READONLY },
  ];
  return { programAddress: input.program, accounts, data: new Uint8Array([2]) };
}

// ---------------------------------------------------------------- opening a pack

export type OpenPackInput = {
  program: Address;
  drop: Address;
  state: Drop;
  /** Who holds the pack now: whoever claimed it, or whoever it was sent to. It signs and pays. */
  holder: TransactionSigner;
  /** The pack's address. */
  pack: Address;
  /** A new keypair for each card, exactly as many as the drop's packs have. Each signs the opening and
   * is never needed again. */
  cards: TransactionSigner[];
};

/** OpenPack, `[4]`: Core burns the pack, and the program has Core create its cards, owned by the holder,
 * each drawn among the designs with any left. It must be alone in its transaction, but for Compute
 * Budget's instructions (6010). */
export async function openPackInstructions(input: OpenPackInput): Promise<Instruction[]> {
  const { program, drop, state, holder, pack, cards } = input;
  if (state.cardsPerPack === 0) throw new Error('this drop does not sell packs');
  if (cards.length !== state.cardsPerPack) throw new Error(`a pack of this drop opens into ${state.cardsPerPack} cards, and ${cards.length} keypairs were given`);
  const a = await dropAddresses(program, drop);
  const accounts: Meta[] = [
    { address: holder.address, role: AccountRole.WRITABLE_SIGNER, signer: holder },
    { address: drop, role: AccountRole.READONLY },
    { address: a.authority, role: AccountRole.READONLY },
    { address: state.collection, role: AccountRole.WRITABLE },
    { address: pack, role: AccountRole.WRITABLE },
    { address: SYSTEM, role: AccountRole.READONLY },
    { address: CORE, role: AccountRole.READONLY },
    { address: await picturesAddress(program, drop), role: AccountRole.WRITABLE },
    { address: SLOT_HASHES, role: AccountRole.READONLY },
    { address: INSTRUCTIONS, role: AccountRole.READONLY },
    ...cards.map((c): Meta => ({ address: c.address, role: AccountRole.WRITABLE_SIGNER, signer: c })),
  ];
  return [{ programAddress: program, accounts, data: new Uint8Array([4]) }];
}

/** About what opening one pack of a drop costs its holder, in lamports, at most: each card's rent and
 * Core's fee, and the fee for the holder's and the cards' signatures, less what comes back from the
 * pack, which Core burns to one byte and whose rent for the rest it sends the holder. The cards' names
 * are taken at their longest (the longest design name, and the highest card number). */
export function openingCost(drop: Drop, pictures: Pictures | undefined, rent: (bytes: bigint) => bigint): { cost: bigint; cards: bigint; back: bigint } {
  const k = drop.cardsPerPack;
  const longest = Math.max(1, ...(pictures?.added ?? []).map((p) => utf8(p.name).length));
  const digits = (n: bigint) => n.toString().length;
  const uri = utf8(drop.uriPrefix).length;
  const card = rent(assetSize(longest + 2 + digits(drop.cap * BigInt(k)), uri + digits(BigInt(Math.max(0, drop.pictures - 1))) + 5)) + CORE_FEE;
  const pack = assetSize(utf8(drop.namePrefix).length + digits(drop.cap), uri + PACK_PATH.length);
  const back = rent(pack) - rent(1n);
  const cards = card * BigInt(k);
  return { cost: cards + SIGNATURE_FEE * BigInt(1 + k) - back, cards, back };
}

/** A pack's URI on a drop of packs: the URI prefix and "pack.json", the same for every pack. */
export const packUri = (drop: Drop) => `${drop.uriPrefix}${PACK_PATH}`;

/** Whether an NFT is a sealed pack of a drop of packs: in its collection, with the pack's URI. While the
 * collection is the program's, only packs have that URI. */
export const isPackOf = (drop: Drop, asset: Asset): boolean => drop.cardsPerPack > 0 && asset.collection === drop.collection && asset.uri === packUri(drop);

/** Which design a card of a drop of packs is, from 0, or undefined if the NFT is not one of its cards. */
export const cardOf = (drop: Drop, asset: Asset): number | undefined =>
  drop.cardsPerPack > 0 && asset.collection === drop.collection ? pictureOf(drop, asset.uri) : undefined;

/** How many cards a drop of packs has in all: its packs times the cards a pack has. */
export const cardsOf = (drop: Drop): bigint => drop.cap * BigInt(drop.cardsPerPack);

// ---------------------------------------------------------------- reading a drop

export type Drop = {
  cap: bigint;
  price: bigint;
  minted: bigint;
  /** What the drop counts as collected: what every NFT it minted was sold for. */
  collected: bigint;
  /** The phases it sells in, the first from `start` at `price`: each until the next starts, the last
   * until `stop`. */
  phases: { start: bigint; price: bigint; hasAllowlist: boolean }[];
  /** How many one wallet may claim; 0: as many as it likes. */
  perWallet: number;
  /** Seconds since 1970; 0: at once, never. */
  start: bigint;
  stop: bigint;
  treasury: Address;
  /** The first treasury's share of the price, in whole percent (100 when there is no split). */
  treasuryShare: number;
  /** The wallets the price is split with besides the first treasury, with their shares. */
  others: { address: Address; share: number }[];
  collection: Address;
  /** Who may take the collection once the drop is over; undefined: nobody. */
  creator?: Address;
  hasAllowlist: boolean;
  namePrefix: string;
  uriPrefix: string;
  /** How many pictures its NFTs are drawn among: 0 for a drop of one picture, its NFTs numbered; 1 to
   * 100 for a drop of random pictures, whose NFTs are named after the picture each one drew. */
  pictures: number;
  /** How many cards a pack has: 0 for a drop claimed directly; 1 to 5 for a drop of packs, whose NFTs
   * are packs, each opened into that many cards drawn among its pictures, the card designs. */
  cardsPerPack: number;
};

const MAGIC = utf8('LEANDROP');

/** A drop's account, read. Returns undefined for anything that is not an opened drop's 560 bytes.
 * The account's owner is for the caller to check: it must be the program. */
export function decodeDrop(data: ReadonlyUint8Array): Drop | undefined {
  if (data.length !== Number(DROP_SIZE)) return undefined;
  const bytes = new Uint8Array(data);
  if (!MAGIC.every((b, i) => bytes[i] === b)) return undefined;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const key = (at: number) => getAddressDecoder().decode(bytes.subarray(at, at + 32));
  const nameLen = bytes[9] ?? 0;
  const uriLen = bytes[10] ?? 0;
  if (nameLen > MAX_NAME_PREFIX || uriLen > MAX_URI_PREFIX) return undefined;
  const creator = bytes.subarray(288, 320);
  const root = bytes.subarray(320, 352);
  const count = bytes[452] ?? 0;
  if (count < 1 || count > MAX_TREASURIES) return undefined;
  const others = Array.from({ length: count - 1 }, (_, i) => ({ address: key(352 + 32 * i), share: bytes[449 + i] ?? 0 }));
  const phaseCount = bytes[552] ?? 0;
  if (phaseCount < 1 || phaseCount > MAX_PHASES) return undefined;
  const later = Array.from({ length: phaseCount - 1 }, (_, i) => ({
    start: view.getBigUint64(456 + 48 * i, true),
    price: view.getBigUint64(464 + 48 * i, true),
    hasAllowlist: bytes.subarray(472 + 48 * i, 504 + 48 * i).some((b) => b !== 0),
  }));
  const start = view.getBigUint64(272, true);
  const price = view.getBigUint64(24, true);
  return {
    phases: [{ start, price, hasAllowlist: root.some((b) => b !== 0) }, ...later],
    treasuryShare: bytes[448] ?? 0,
    others,
    perWallet: view.getUint32(12, true),
    cap: view.getBigUint64(16, true),
    price,
    minted: view.getBigUint64(32, true),
    collected: view.getBigUint64(40, true),
    treasury: key(48),
    collection: key(80),
    namePrefix: text(bytes.subarray(112, 112 + nameLen)),
    uriPrefix: text(bytes.subarray(144, 144 + uriLen)),
    start,
    stop: view.getBigUint64(280, true),
    creator: creator.some((b) => b !== 0) ? key(288) : undefined,
    hasAllowlist: root.some((b) => b !== 0),
    pictures: bytes[553] ?? 0,
    cardsPerPack: bytes[554] ?? 0,
  };
}

export type Pictures = {
  /** Who may add the pictures: the wallet that opened the drop. */
  loader: Address;
  /** How many the drop has, and how many of them have been added; it takes claims once they are equal. */
  count: number;
  loaded: number;
  /** The sum of the supplies added so far. */
  sum: bigint;
  /** The pictures added so far, in order: each one's name, supply, and how many of it are minted. */
  added: { name: string; supply: number; minted: number }[];
  /** On a drop of packs, how many packs have been opened. */
  opened: bigint;
};

const PICS_MAGIC = utf8('LEANPICS');

/** A drop's pictures account, read. Returns undefined for anything that is not an opened one. The
 * account's owner and address are for the caller to check: the program's, at `picturesAddress`. */
export function decodePictures(data: ReadonlyUint8Array): Pictures | undefined {
  const bytes = new Uint8Array(data);
  if (bytes.length < 64 || !PICS_MAGIC.every((b, i) => bytes[i] === b)) return undefined;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const count = bytes[48] ?? 0;
  const loaded = bytes[49] ?? 0;
  if (count < 1 || count > MAX_PICTURES || loaded > count || bytes.length !== Number(picturesSize(count))) return undefined;
  const added = Array.from({ length: loaded }, (_, i) => {
    const at = 64 + 48 * i;
    const len = Math.min(bytes[at + 8] ?? 0, MAX_PICTURE_NAME);
    return { supply: view.getUint32(at, true), minted: view.getUint32(at + 4, true), name: text(bytes.subarray(at + 16, at + 16 + len)) };
  });
  return {
    loader: getAddressDecoder().decode(bytes.subarray(8, 40)),
    sum: view.getBigUint64(40, true),
    count,
    loaded,
    added,
    opened: view.getBigUint64(56, true),
  };
}

/** The chance that the next NFT of a drop of random pictures is each picture: what it has left over
 * what they all have left. All zeros once every one is minted. */
export function oddsOf(pictures: Pictures): number[] {
  const left = pictures.added.map((p) => Math.max(0, p.supply - p.minted));
  const total = left.reduce((n, l) => n + l, 0);
  return left.map((l) => (total === 0 ? 0 : l / total));
}

/** Which picture of a drop of random pictures an NFT drew, from its URI: the URI prefix, the picture's
 * number from 0, and ".json". Undefined if the URI is not of that form. */
export function pictureOf(drop: Drop, uri: string): number | undefined {
  if (!uri.startsWith(drop.uriPrefix) || !uri.endsWith('.json')) return undefined;
  const middle = uri.slice(drop.uriPrefix.length, -'.json'.length);
  return /^(0|[1-9]\d?)$/.test(middle) && Number(middle) < drop.pictures ? Number(middle) : undefined;
}

/** A share of a price in whole percent, rounded down, as the program works it out. */
export function shareOf(price: bigint, share: number): bigint {
  return (price / 100n) * BigInt(share) + ((price % 100n) * BigInt(share)) / 100n;
}

/** What each treasury of a drop gets from one NFT sold at `price` (by default the first phase's):
 * the others their shares, the first the rest. */
export function splitOf(drop: Drop, price: bigint = drop.price): { address: Address; amount: bigint }[] {
  const others = drop.others.map((o) => ({ address: o.address, amount: shareOf(price, o.share) }));
  const first = price - others.reduce((n, o) => n + o.amount, 0n);
  return [{ address: drop.treasury, amount: first }, ...others];
}

/** Which phase of a drop a claim at `now` is in, as the program works it out: the last that has
 * started, or the first if none has. Counted from 0. */
export function phaseAt(drop: Drop, now: bigint): number {
  let at = 0;
  drop.phases.forEach((phase, i) => {
    if (i > 0 && now >= phase.start) at = i;
  });
  return at;
}

/** The price of one NFT claimed at `now`: the price of the phase the drop is in. */
export function priceAt(drop: Drop, now: bigint): bigint {
  return drop.phases[phaseAt(drop, now)]!.price;
}

/** Whether a claim of `count` NFTs can go through at `now` (seconds since 1970), by the drop's own
 * rules; on a drop of random pictures, given what its pictures account holds. */
export function claimable(drop: Drop, now: bigint, count = 1, pictures?: Pictures): { ok: true } | { ok: false; why: string } {
  if (drop.minted >= drop.cap) return { ok: false, why: ERRORS[6001]! };
  if (pictures && pictures.loaded < pictures.count) return { ok: false, why: ERRORS[6009]! };
  if (drop.minted + BigInt(count) > drop.cap) return { ok: false, why: `Only ${drop.cap - drop.minted} left.` };
  if (drop.start !== 0n && now < drop.start) return { ok: false, why: ERRORS[6003]! };
  if (drop.stop !== 0n && now >= drop.stop) return { ok: false, why: ERRORS[6004]! };
  return { ok: true };
}

/** Whether the drop is over at `now`, which is when its creator may take the collection. */
export function isOver(drop: Drop, now: bigint): boolean {
  return drop.minted === drop.cap || (drop.stop !== 0n && now >= drop.stop);
}

// ---------------------------------------------------------------- reading what Core keeps

export type Asset = { owner: Address; collection: Address; name: string; uri: string };

function readString(bytes: Uint8Array, at: number): [string, number] | undefined {
  if (at + 4 > bytes.length) return undefined;
  const len = new DataView(bytes.buffer, bytes.byteOffset + at, 4).getUint32(0, true);
  if (at + 4 + len > bytes.length) return undefined;
  return [text(bytes.subarray(at + 4, at + 4 + len)), at + 4 + len];
}

/** An NFT as Core keeps it in a collection: 1, its owner, 2, its collection, its name, its URI. */
export function decodeAsset(data: ReadonlyUint8Array): Asset | undefined {
  const bytes = new Uint8Array(data);
  if (bytes.length < 66 || bytes[0] !== 1 || bytes[33] !== 2) return undefined;
  const name = readString(bytes, 66);
  if (!name) return undefined;
  const uri = readString(bytes, name[1]);
  if (!uri) return undefined;
  return {
    owner: getAddressDecoder().decode(bytes.subarray(1, 33)),
    collection: getAddressDecoder().decode(bytes.subarray(34, 66)),
    name: name[0],
    uri: uri[0],
  };
}

export type Collection = { updateAuthority: Address; name: string; uri: string; minted: number; held: number };

/** A collection as Core keeps it: 5, its update authority, its name, its URI, how many NFTs were
 * ever minted into it and how many it holds. */
export function decodeCollection(data: ReadonlyUint8Array): Collection | undefined {
  const bytes = new Uint8Array(data);
  if (bytes.length < 49 || bytes[0] !== 5) return undefined;
  const name = readString(bytes, 33);
  if (!name) return undefined;
  const uri = readString(bytes, name[1]);
  if (!uri || uri[1] + 8 > bytes.length) return undefined;
  const view = new DataView(bytes.buffer, bytes.byteOffset + uri[1], 8);
  return {
    updateAuthority: getAddressDecoder().decode(bytes.subarray(1, 33)),
    name: name[0],
    uri: uri[0],
    minted: view.getUint32(0, true),
    held: view.getUint32(4, true),
  };
}

/** The program's custom error in an error thrown by sending a transaction, if there is one. */
export function programError(e: unknown): { code: number; message: string } | undefined {
  const seen = new Set<unknown>();
  let cur: unknown = e;
  while (cur && typeof cur === 'object' && !seen.has(cur)) {
    seen.add(cur);
    const text = JSON.stringify(cur, (_, v) => (typeof v === 'bigint' ? v.toString() : v)) + String((cur as Error).message ?? '');
    const m = /"?[Cc]ustom"?\s*[:(]\s*"?(\d+)|custom program error: 0x([0-9a-f]+)|"code"\s*:\s*"?(60\d\d)\b/.exec(text);
    if (m) {
      const code = m[1] ? Number(m[1]) : m[2] ? parseInt(m[2], 16) : Number(m[3]);
      if (ERRORS[code]) return { code, message: ERRORS[code]! };
    }
    cur = (cur as { cause?: unknown }).cause ?? (cur as { context?: unknown }).context;
  }
  return undefined;
}
