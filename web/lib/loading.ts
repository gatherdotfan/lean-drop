/**
 * A drop of random pictures after it opens: loading its pictures in batches, one transaction each, as
 * the wallet that opened it; and what the browser keeps so that loading can be finished later, from the
 * create page or from the drop's page.
 */
import {
  type Address,
  type Instruction,
  appendTransactionMessageInstruction,
  assertIsFullySignedTransaction,
  assertIsTransactionWithBlockhashLifetime,
  compileTransaction,
  createTransactionMessage,
  fetchEncodedAccount,
  getSignatureFromTransaction,
  isTransactionModifyingSigner,
  pipe,
  sendAndConfirmTransactionFactory,
  setTransactionMessageComputeUnitLimit,
  setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash,
} from '@solana/kit';
import type { AppClient } from '@/app/providers';
import { send as sendOne, settle } from './chain';
import { PROGRAM } from './config';
import { idbGet } from './idb';
import { type PictureInput, type Pictures, addPicturesInstructions, decodePictures, picturesAddress } from './lean-drop';

/** A drop's pictures account, read; undefined if it is not there or not the program's. */
export async function readPictures(client: AppClient, drop: Address): Promise<Pictures | undefined> {
  const account = await fetchEncodedAccount(client.rpc, await picturesAddress(PROGRAM, drop));
  return account.exists && account.programAddress === PROGRAM ? decodePictures(account.data) : undefined;
}

// ---------------------------------------------------------------- what this browser keeps

const LIST_KEY = (drop: string) => `lean-drop:pictures:${drop}`;

/** Keeps a new drop's list of pictures in this browser, until they are all loaded. */
export function rememberList(drop: string, list: PictureInput[]) {
  try { localStorage.setItem(LIST_KEY(drop), JSON.stringify(list)); } catch {}
}

export function rememberedList(drop: string): PictureInput[] | undefined {
  try {
    const v = JSON.parse(localStorage.getItem(LIST_KEY(drop)) ?? 'null') as unknown;
    if (!Array.isArray(v)) return undefined;
    const list = v.filter((p): p is PictureInput => !!p && typeof p.name === 'string' && Number.isInteger(p.supply));
    return list.length === v.length && list.length > 0 ? list : undefined;
  } catch {
    return undefined;
  }
}

export function forgetList(drop: string) {
  try { localStorage.removeItem(LIST_KEY(drop)); } catch {}
}

/** The key of picture `i` of a new drop, kept in this browser (IndexedDB) until Arweave serves it. */
export const previewKey = (drop: string, i: number) => `drop:${drop}:${i}`;

/** Picture `i` of a drop as this browser kept it when it created the drop, as an object URL. */
export async function keptPreview(drop: string, i: number): Promise<string | undefined> {
  const blob = await idbGet<Blob>(previewKey(drop, i));
  return blob instanceof Blob ? URL.createObjectURL(blob) : undefined;
}

// ---------------------------------------------------------------- loading

export type LoadStep =
  /** The wallet is asked to approve batch `batch` (from 1) of `batches`, or all of them at once. */
  | { kind: 'approve'; batch: number; batches: number; all: boolean }
  /** Batch `batch` is on its way to the cluster. */
  | { kind: 'send'; batch: number; batches: number };

/** Why a list of pictures cannot be loaded into a drop: the pictures it has already are not the
 * list's first ones, or the wallet is not the one that may add them. */
export function listProblem(pictures: Pictures, list: PictureInput[], wallet: Address): string | undefined {
  if (wallet !== pictures.loader) return 'Only the wallet that created this drop can load its pictures. Connect that wallet.';
  if (list.length !== pictures.count) return 'The list of pictures kept for this drop does not match it.';
  for (const [i, p] of pictures.added.entries()) {
    if (list[i]?.name !== p.name || list[i]?.supply !== p.supply) return 'The list of pictures kept for this drop does not match the pictures already in it.';
  }
  return undefined;
}

/** Each AddPictures takes some 600 compute units a picture; this is plenty, and set beforehand so that
 * batches can be signed together before the first of them has landed. */
const unitsFor = (ix: Instruction) => 20_000 + 2_000 * (ix.data?.[2] ?? 0);

/**
 * Loads the rest of a drop's pictures, from the first not yet in: one transaction a batch, in order,
 * each confirmed before the next is sent. If the wallet can sign several transactions at once (the
 * Wallet Standard's `solana:signTransaction` takes several), it is asked once for all of them;
 * otherwise once a batch. Throws, with nothing lost, if a batch fails or is refused: the batches that
 * landed stay, and loading can begin again from where it stopped.
 */
export async function finishLoading(client: AppClient, drop: Address, list: PictureInput[], onStep: (step: LoadStep) => void, oneByOne = false): Promise<void> {
  const pictures = await readPictures(client, drop);
  if (!pictures) throw new Error('This drop’s pictures account could not be read. Try again in a moment.');
  const problem = listProblem(pictures, list, client.payer.address);
  if (problem) throw new Error(problem);
  const batches = await addPicturesInstructions({ program: PROGRAM, drop, loader: client.payer, pictures: list, from: pictures.loaded });
  if (batches.length === 0) return;
  const payer = client.payer;

  if (!oneByOne && batches.length > 1 && isTransactionModifyingSigner(payer)) {
    onStep({ kind: 'approve', batch: 1, batches: batches.length, all: true });
    const { value: latest } = await client.rpc.getLatestBlockhash().send();
    const transactions = batches.map((ix) =>
      compileTransaction(
        pipe(
          createTransactionMessage({ version: 0 }),
          (m) => setTransactionMessageFeePayerSigner(payer, m),
          (m) => setTransactionMessageLifetimeUsingBlockhash(latest, m),
          (m) => setTransactionMessageComputeUnitLimit(unitsFor(ix), m),
          (m) => appendTransactionMessageInstruction(ix, m),
        ),
      ),
    );
    let signed;
    try {
      signed = await payer.modifyAndSignTransactions(transactions);
    } catch (e) {
      // a wallet that signs one at a time: ask for each, below
      if (/reject|denied|cancel/i.test(String((e as Error)?.message ?? e))) throw e;
      signed = undefined;
    }
    if (signed && signed.length === batches.length) {
      const send = sendAndConfirmTransactionFactory({ rpc: client.rpc, rpcSubscriptions: client.rpcSubscriptions } as Parameters<typeof sendAndConfirmTransactionFactory>[0]);
      try {
        for (const [i, tx] of signed.entries()) {
          onStep({ kind: 'send', batch: i + 1, batches: batches.length });
          assertIsFullySignedTransaction(tx);
          assertIsTransactionWithBlockhashLifetime(tx);
          try {
            await send(tx, { commitment: 'confirmed' });
          } catch (e) {
            await settle(client, e, getSignatureFromTransaction(tx));
          }
        }
      } catch (e) {
        // signed too long ago: what is left goes one batch at a time, from where it stopped
        if (!/blockhash|block height|expired/i.test(String((e as Error)?.message ?? e) + JSON.stringify((e as { context?: unknown })?.context ?? {}))) throw e;
        return finishLoading(client, drop, list, onStep, true);
      }
      return;
    }
  }

  for (const [i, ix] of batches.entries()) {
    onStep({ kind: 'approve', batch: i + 1, batches: batches.length, all: false });
    await sendOne(client, [ix]);
  }
}
