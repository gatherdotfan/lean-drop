/** Reading drops from the chain, for the pages. */
import { type Address, type Base58EncodedBytes, fetchEncodedAccount, getBase64Encoder } from '@solana/kit';
import type { AppClient } from '@/app/providers';
import { CORE, DROP_SIZE, type Collection, type Drop, decodeCollection, decodeDrop } from './lean-drop';
import { PROGRAM } from './config';

export type LoadedDrop = { address: Address; drop: Drop; collection?: Collection };

/** A drop and its collection. Undefined if the address is not a drop of the program. */
export async function loadDrop(client: AppClient, address: Address): Promise<LoadedDrop | undefined> {
  const account = await fetchEncodedAccount(client.rpc, address);
  if (!account.exists || account.programAddress !== PROGRAM) return undefined;
  const drop = decodeDrop(account.data);
  if (!drop) return undefined;
  const collectionAccount = await fetchEncodedAccount(client.rpc, drop.collection);
  const collection =
    collectionAccount.exists && collectionAccount.programAddress === CORE ? decodeCollection(collectionAccount.data) : undefined;
  return { address, drop, collection };
}

/** Every drop that recorded `creator` as its creator. */
export async function loadDropsBy(client: AppClient, creator: Address): Promise<{ address: Address; drop: Drop }[]> {
  const accounts = await client.rpc
    .getProgramAccounts(PROGRAM, {
      encoding: 'base64',
      filters: [{ dataSize: DROP_SIZE }, { memcmp: { offset: 288n, bytes: creator as unknown as Base58EncodedBytes, encoding: 'base58' } }],
    })
    .send();
  const found: { address: Address; drop: Drop }[] = [];
  for (const { pubkey, account } of accounts) {
    const drop = decodeDrop(getBase64Encoder().encode(account.data[0]));
    if (drop) found.push({ address: pubkey, drop });
  }
  return found.sort((a, b) => (a.address < b.address ? -1 : 1));
}

export async function exists(client: AppClient, address: Address): Promise<boolean> {
  return (await fetchEncodedAccount(client.rpc, address)).exists;
}

export async function rentFor(client: AppClient, bytes: bigint): Promise<bigint> {
  return await client.rpc.getMinimumBalanceForRentExemption(bytes).send();
}

/** What went wrong, in words a person can act on. */
export function explain(e: unknown, programError: (e: unknown) => { message: string } | undefined): string {
  const known = programError(e);
  if (known) return known.message;
  const text = e instanceof Error ? e.message : String(e);
  if (/reject|denied|cancel/i.test(text)) return 'The wallet did not approve it.';
  if (/insufficient|not enough|0x1\b/i.test(text)) return 'The wallet does not hold enough devnet SOL for this.';
  return text.length > 220 ? `${text.slice(0, 220)}…` : text;
}
