/** Reading drops from the chain, for the pages. */
import { type Address, type Base58EncodedBytes, type Signature, fetchEncodedAccount, getBase64Encoder } from '@solana/kit';
import type { AppClient } from '@/app/providers';
import { CORE, DROP_SIZE, type Collection, type Drop, type Pictures, decodeCollection, decodeDrop, decodePictures, picturesAddress } from './lean-drop';
import { PROGRAM } from './config';
import { sol } from './format';

export type LoadedDrop = { address: Address; drop: Drop; collection?: Collection; pictures?: Pictures };

/** A drop and its collection, and on a drop of random pictures its pictures account. Undefined if the
 * address is not a drop of the program. */
export async function loadDrop(client: AppClient, address: Address): Promise<LoadedDrop | undefined> {
  const account = await fetchEncodedAccount(client.rpc, address);
  if (!account.exists || account.programAddress !== PROGRAM) return undefined;
  const drop = decodeDrop(account.data);
  if (!drop) return undefined;
  const [collectionAccount, picturesAccount] = await Promise.all([
    fetchEncodedAccount(client.rpc, drop.collection),
    drop.pictures > 0 ? fetchEncodedAccount(client.rpc, await picturesAddress(PROGRAM, address)) : undefined,
  ]);
  const collection =
    collectionAccount.exists && collectionAccount.programAddress === CORE ? decodeCollection(collectionAccount.data) : undefined;
  const pictures = picturesAccount?.exists && picturesAccount.programAddress === PROGRAM ? decodePictures(picturesAccount.data) : undefined;
  return { address, drop, collection, pictures };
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

/** What a wallet holds, in lamports. */
export async function balanceOf(client: AppClient, address: Address): Promise<bigint> {
  return (await client.rpc.getBalance(address).send()).value;
}

/** Refuses, before anything is stored or signed, when the wallet holds less than `needed` lamports:
 * a transaction it cannot pay for fails in simulation with a message that does not say why. */
export async function requireBalance(client: AppClient, address: Address, needed: bigint, what: string): Promise<void> {
  const held = await balanceOf(client, address);
  if (held < needed) {
    throw new Error(
      `Your wallet holds ${sol(held)} devnet SOL, and ${what} needs about ${sol(needed)} SOL. ` +
        'The faucet at faucet.solana.com gives devnet SOL away.',
    );
  }
}

export async function rentFor(client: AppClient, bytes: bigint): Promise<bigint> {
  return await client.rpc.getMinimumBalanceForRentExemption(bytes).send();
}

/** What went wrong, in words a person can act on. */
/** Everything an error and its causes say, as text. */
function allOf(e: unknown): string {
  const seen = new Set<unknown>();
  let all = String((e as Error)?.message ?? e);
  for (let cur: unknown = e; cur && typeof cur === 'object' && !seen.has(cur); ) {
    seen.add(cur);
    all += ' ' + String((cur as Error).message ?? '') + ' ' + JSON.stringify(cur, (_, v) => (typeof v === 'bigint' ? v.toString() : v));
    cur = (cur as { cause?: unknown }).cause ?? (cur as { context?: unknown }).context;
  }
  return all;
}

/**
 * A transaction is sent over HTTP and its confirmation awaited over a websocket. Devnet's public
 * server sometimes drops the websocket after the transaction is sent, and the send then fails
 * although the transaction may well have landed. In that case only, this asks the server over HTTP
 * what became of the transaction, for up to a minute: resolves if it went through, throws its own
 * error (a program error the pages can explain) if it failed, and throws `e` if it is not found.
 */
export async function settle(client: AppClient, e: unknown, signature?: string): Promise<void> {
  const all = allOf(e);
  if (!/WebSocket/i.test(all)) throw e;
  const sig = signature ?? /Failed to send transaction \(([1-9A-HJ-NP-Za-km-z]{64,90})\)/.exec(all)?.[1];
  if (!sig) throw e;
  for (let i = 0; i < 30; i++) {
    try {
      const { value: [status] } = await client.rpc.getSignatureStatuses([sig as Signature], { searchTransactionHistory: true }).send();
      if (status?.err) throw new Error(`The transaction ${sig} failed: ${JSON.stringify(status.err, (_, v) => (typeof v === 'bigint' ? v.toString() : v))}`);
      if (status && (status.confirmationStatus === 'confirmed' || status.confirmationStatus === 'finalized')) return;
    } catch (inner) {
      if (inner instanceof Error && inner.message.startsWith('The transaction ')) throw inner;
    }
    await new Promise((r) => setTimeout(r, 2000));
  }
  throw e;
}

/** `client.sendTransaction`, with a dropped websocket settled over HTTP (`settle`). */
export async function send(client: AppClient, instructions: Parameters<AppClient['sendTransaction']>[0]): Promise<void> {
  try {
    await client.sendTransaction(instructions);
  } catch (e) {
    await settle(client, e);
  }
}

export function explain(e: unknown, programError: (e: unknown) => { message: string } | undefined): string {
  const known = programError(e);
  if (known) return known.message;
  const text = e instanceof Error ? e.message : String(e);
  // what the error and everything under it say: a failed simulation's reason is a few causes down
  const seen = new Set<unknown>();
  let all = '';
  for (let cur: unknown = e; cur && typeof cur === 'object' && !seen.has(cur); ) {
    seen.add(cur);
    all += ' ' + String((cur as Error).message ?? '') + ' ' + JSON.stringify(cur, (_, v) => (typeof v === 'bigint' ? v.toString() : v));
    cur = (cur as { cause?: unknown }).cause ?? (cur as { context?: unknown }).context;
  }
  if (/reject|denied|cancel/i.test(text)) return 'The wallet did not approve it.';
  if (/\b429\b|Too Many Requests/i.test(all)) {
    return 'Solana’s devnet server is turning requests away for the moment. Wait a little and try again; this page shows what was minted.';
  }
  if (/insufficient|not enough|InsufficientFunds|no record of a prior credit|AccountNotFound|0x1\b/i.test(all)) {
    return 'The wallet does not hold enough devnet SOL for this. The faucet at faucet.solana.com gives devnet SOL away.';
  }
  return text.length > 220 ? `${text.slice(0, 220)}…` : text;
}
