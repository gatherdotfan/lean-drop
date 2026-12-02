/**
 * Storing a drop's pictures and metadata on Arweave, for good and for free.
 *
 * The files go through Turbo (ar.io / ArDrive), which stores any file of up to 105 KiB without
 * charge, up to 10 MiB in all for one key (and, it says, for one network address). Each upload is a signed data item, built and signed here with nothing but the browser's
 * own cryptography; the key that signs it is made for this one drop and thrown away after, so the
 * creator's wallet is never asked about uploads. The key owns nothing: it only says who uploaded
 * the file.
 *
 * A stored file can be read at `https://arweave.net/<id>` a few minutes after it is uploaded.
 */
import { generateKeyPair, signBytes } from '@solana/kit';
import { GATEWAY } from './config';
import { PACK_PATH } from './lean-drop';

/** Turbo's upload service. A data item signed with an Ed25519 key goes to `/v1/tx/solana`. */
const UPLOAD_URL = 'https://upload.ardrive.io/v1/tx/solana';
/** The most bytes of data Turbo stores for free in one item, less room for the item's own header. */
export const FREE_ITEM_BYTES = 105 * 1024 - 1024;
/** The most bytes Turbo stores for free for one key, in all its items (`freeTier.lifetimeBytes` at
 * upload.ardrive.io/v1/info, 2026-12-02). Each drop's files are signed by a key of their own; Turbo
 * also counts the same 10 MiB for one network address, which the app cannot check before. */
export const FREE_KEY_BYTES = 10 * 1024 * 1024;
/** What a data item adds to its data: its signature type, signature, owner, target, anchor, the two
 * tag counts and the two tags. A little more than it is, to be safe. */
export const ITEM_OVERHEAD = 256;
/** The content type Arweave's gateways read a path manifest by. */
export const MANIFEST_TYPE = 'application/x.arweave-manifest+json';

export type Stored = { id: string; url: string };

export type Uploader = {
  store: (data: Blob | string, contentType: string) => Promise<Stored>;
};

/** What storing `data` counts against the free tier: the data and its item's header. */
export const itemBytes = (data: Blob | string) => (typeof data === 'string' ? new TextEncoder().encode(data).length : data.size) + ITEM_OVERHEAD;

const utf8 = (s: string) => new TextEncoder().encode(s);

function concat(parts: Uint8Array[]): Uint8Array {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0;
  for (const p of parts) {
    out.set(p, at);
    at += p.length;
  }
  return out;
}

const sha384 = async (data: Uint8Array) => new Uint8Array(await crypto.subtle.digest('SHA-384', data as BufferSource));

/** Arweave's "deep hash" of a list of byte strings, which is what a data item's signature signs. */
async function deepHash(chunks: Uint8Array[]): Promise<Uint8Array> {
  let acc = await sha384(utf8(`list${chunks.length}`));
  for (const chunk of chunks) {
    const tagged = concat([await sha384(utf8(`blob${chunk.length}`)), await sha384(chunk)]);
    acc = await sha384(concat([acc, await sha384(tagged)]));
  }
  return acc;
}

/** A whole number as Avro writes a long: zig-zag, seven bits to a byte. */
function avroLong(n: number): number[] {
  let m = n << 1;
  const out: number[] = [];
  do {
    const b = m & 0x7f;
    m >>>= 7;
    out.push(m ? b | 0x80 : b);
  } while (m);
  return out;
}

/** A data item's tags as Avro writes an array of name and value strings. */
function avroTags(tags: { name: string; value: string }[]): Uint8Array {
  const out: number[] = [...avroLong(tags.length)];
  for (const tag of tags) {
    for (const s of [tag.name, tag.value]) {
      const bytes = utf8(s);
      out.push(...avroLong(bytes.length), ...bytes);
    }
  }
  out.push(0);
  return new Uint8Array(out);
}

const u64le = (n: number) => {
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, BigInt(n), true);
  return out;
};

/** A signed ANS-104 data item: the format Arweave bundles are made of. Signature type 2 is Ed25519. */
async function dataItem(keys: CryptoKeyPair, data: Uint8Array, tags: { name: string; value: string }[]): Promise<Uint8Array> {
  const owner = new Uint8Array(await crypto.subtle.exportKey('raw', keys.publicKey));
  const tagBytes = avroTags(tags);
  const empty = new Uint8Array(0);
  const message = await deepHash([utf8('dataitem'), utf8('1'), utf8('2'), owner, empty, empty, tagBytes, data]);
  const signature = await signBytes(keys.privateKey, message);
  return concat([
    new Uint8Array([2, 0]),
    new Uint8Array(signature),
    owner,
    new Uint8Array([0]), // no target
    new Uint8Array([0]), // no anchor
    u64le(tags.length),
    u64le(tagBytes.length),
    tagBytes,
    data,
  ]);
}

/** An uploader with a new throwaway key. */
export async function makeUploader(): Promise<Uploader> {
  const keys = await generateKeyPair();
  return {
    async store(data, contentType) {
      const bytes = typeof data === 'string' ? utf8(data) : new Uint8Array(await data.arrayBuffer());
      if (bytes.length > FREE_ITEM_BYTES) throw new Error('This file is too large to store for free.');
      const item = await dataItem(keys, bytes, [
        { name: 'Content-Type', value: contentType },
        { name: 'App-Name', value: 'Lean Drop' },
      ]);
      const response = await fetch(UPLOAD_URL, {
        method: 'POST',
        headers: { 'content-type': 'application/octet-stream' },
        body: item as BodyInit,
      });
      if (response.status === 402) {
        throw new Error(
          'Arweave’s free tier would not take this file: it stores about 10 MB in all for free from one network ' +
            'address, and this one may have used it up. Try again from another network, or with fewer or smaller pictures.',
        );
      }
      if (!response.ok) {
        throw new Error(`The file could not be stored (${response.status}): ${(await response.text()).slice(0, 160)}`);
      }
      const { id } = (await response.json()) as { id: string };
      return { id, url: `${GATEWAY}/${id}` };
    },
  };
}

export type DropMetadata = {
  name: string;
  description: string;
  image: string;
  properties: { files: { uri: string; type: string }[]; category: 'image' };
};

/** The metadata every NFT of a drop shares: its name without a number, its picture. */
export function dropMetadata(name: string, description: string, image: Stored, imageType: string): DropMetadata {
  return {
    name,
    description,
    image: image.url,
    properties: { files: [{ uri: image.url, type: imageType }], category: 'image' },
  };
}

/** The drop's URI prefix for a stored metadata file: NFT number 7 is then at `…?n=7.json`, which
 * a gateway answers with the same file whatever the number, since it does not look past the `?`. */
export const uriPrefixFor = (metadata: Stored) => `${metadata.url}?n=`;

// ---------------------------------------------------------------- a drop of random pictures

/** One picture of a drop of random pictures, as its collection's metadata lists it. */
export type ListedPicture = { name: string; supply: number; image: string; metadata: string };

export type CollectionMetadata = DropMetadata & { pictures: ListedPicture[] };

/** The collection of a drop of random pictures: its name and description, its first picture, and
 * every picture with its supply, where its picture and its metadata are stored. That list is what the
 * creator's wallet loads into the drop after it opens; a creator who left part way finishes from it. */
export function collectionMetadata(name: string, description: string, first: Stored, firstType: string, pictures: ListedPicture[]): CollectionMetadata {
  return { ...dropMetadata(name, description, first, firstType), pictures };
}

/** An Arweave path manifest that answers `0.json` … `<N-1>.json` with the metadata of picture 0 to
 * N - 1, and on a drop of packs `pack.json` with the pack's. Stored, its address and a slash are the
 * drop's URI prefix: an NFT of picture 3 is at `https://arweave.net/<manifest>/3.json`, and every pack
 * at `https://arweave.net/<manifest>/pack.json`. */
export function pathManifest(metadata: Stored[], pack?: Stored): string {
  const paths: Record<string, { id: string }> = {};
  metadata.forEach((m, i) => (paths[`${i}.json`] = { id: m.id }));
  if (pack) paths[PACK_PATH] = { id: pack.id };
  return JSON.stringify({ manifest: 'arweave/paths', version: '0.2.0', paths });
}

// ---------------------------------------------------------------- a drop of packs

/** The metadata every pack of a drop of packs shares, at `pack.json` in its manifest: the pack's name
 * without its number, the description, the pack's art (drawn by the app), and how many cards it opens
 * into. */
export function packMetadata(name: string, description: string, art: Stored, cards: number): DropMetadata & { attributes: { trait_type: string; value: string | number }[] } {
  return {
    ...dropMetadata(name, description, art, 'image/png'),
    attributes: [
      { trait_type: 'Kind', value: 'Sealed pack' },
      { trait_type: 'Cards', value: cards },
    ],
  };
}

/** The collection of a drop of packs: as a drop of random pictures' (its card designs, each with its
 * supply, picture and metadata, which loading is finished from), with the pack's art as its picture, and
 * a word that it is a drop of packs of `cards` cards, with where the pack's art and metadata are. */
export function packCollectionMetadata(name: string, description: string, art: Stored, cards: number, pack: Stored, designs: ListedPicture[]) {
  return {
    ...dropMetadata(name, description, art, 'image/png'),
    pictures: designs,
    pack: { cards, image: art.url, metadata: pack.url },
  };
}

/** The URI prefix of a drop of random pictures, for its stored path manifest. */
export const manifestPrefix = (manifest: Stored) => `${manifest.url}/`;

/** The pictures a collection's metadata lists, read from its URI. Undefined while Arweave has not got
 * it yet, or if it lists none. */
export async function fetchListedPictures(uri: string, signal?: AbortSignal): Promise<ListedPicture[] | undefined> {
  try {
    if (!uri.startsWith(`${GATEWAY}/`)) return undefined;
    const response = await fetch(uri, { signal });
    if (!response.ok) return undefined;
    const json = (await response.json()) as { pictures?: unknown };
    if (!Array.isArray(json.pictures)) return undefined;
    const list = json.pictures.filter(
      (p): p is ListedPicture => !!p && typeof p.name === 'string' && Number.isInteger(p.supply) && typeof p.image === 'string' && typeof p.metadata === 'string',
    );
    return list.length === json.pictures.length && list.length > 0 ? list : undefined;
  } catch {
    return undefined;
  }
}

/** Reads the metadata an NFT's URI points at. Undefined while Arweave has not got it yet. */
export async function fetchMetadata(uri: string, signal?: AbortSignal): Promise<Partial<DropMetadata> | undefined> {
  try {
    const response = await fetch(uri, { signal });
    if (!response.ok) return undefined;
    const json: unknown = await response.json();
    if (!json || typeof json !== 'object') return undefined;
    const { name, description, image } = json as Record<string, unknown>;
    return {
      name: typeof name === 'string' ? name : undefined,
      description: typeof description === 'string' ? description : undefined,
      // only pictures from the gateway are shown: the file is written by whoever made the drop
      image: typeof image === 'string' && image.startsWith(`${GATEWAY}/`) ? image : undefined,
    };
  } catch {
    return undefined;
  }
}
