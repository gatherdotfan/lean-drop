/**
 * The Lean Drop contract, from the client's side: its three instructions, the addresses that go
 * with a drop, and how to read a drop, an NFT and a collection back.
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
  createAddressWithSeed,
  getAddressDecoder,
  getAddressEncoder,
  getProgramDerivedAddress,
} from '@solana/kit';
import { getCreateAccountInstruction, getCreateAccountWithSeedInstruction } from '@solana-program/system';

/** Metaplex Core, at the same address on every cluster. */
export const CORE = address('CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d');
export const SYSTEM = address('11111111111111111111111111111111');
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

// ---------------------------------------------------------------- opening a drop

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
};

const ZERO_ADDRESS = new Uint8Array(32);

/** The two instructions that open a drop, to go in one transaction: the System program's creation of
 * the drop's account, and the program's OpenDrop. No allowlist and no royalties. */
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
  return [create, { programAddress: input.program, accounts, data }];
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
 * creation of the buyer's receipt if it is not there yet, and then the program's Claim. */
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
  };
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
 * rules. */
export function claimable(drop: Drop, now: bigint, count = 1): { ok: true } | { ok: false; why: string } {
  if (drop.minted >= drop.cap) return { ok: false, why: ERRORS[6001]! };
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
