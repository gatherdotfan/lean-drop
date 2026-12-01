/**
 * Storing a drop's picture and metadata on Arweave, for good and for free.
 *
 * The files go through Turbo (ar.io / ArDrive), which stores any file of up to 105 KiB without
 * charge. Each upload is a signed data item, built and signed here with nothing but the browser's
 * own cryptography; the key that signs it is made for this one drop and thrown away after, so the
 * creator's wallet is never asked about uploads. The key owns nothing: it only says who uploaded
 * the file.
 *
 * A stored file can be read at `https://arweave.net/<id>` a few minutes after it is uploaded.
 */
import { generateKeyPair, signBytes } from '@solana/kit';
import { GATEWAY } from './config';

/** Turbo's upload service. A data item signed with an Ed25519 key goes to `/v1/tx/solana`. */
const UPLOAD_URL = 'https://upload.ardrive.io/v1/tx/solana';
/** The most bytes of data Turbo stores for free in one item, less room for the item's own header. */
export const FREE_ITEM_BYTES = 105 * 1024 - 1024;

export type Stored = { id: string; url: string };

export type Uploader = {
  store: (data: Blob | string, contentType: string) => Promise<Stored>;
};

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
