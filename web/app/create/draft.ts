/**
 * A drop being made: what the create page's steps fill in, how it is kept in this browser until the
 * drop is created or discarded, and what is wrong with it. Nothing here leaves the machine.
 */
import { isAddress } from '@solana/kit';
import type { Stored } from '@/lib/storage';
import type { Picture } from '@/lib/image';
import { lamportsFromSol, secondsFromLocal, utf8Length } from '@/lib/format';
import { MAX_CAP, MAX_COLLECTION_NAME, MAX_NAME_PREFIX } from '@/lib/lean-drop';

export type SplitRow = { address: string; share: string };
export type PhaseRow = { start: string; price: string };

/** A file already stored on Arweave, and a fingerprint of what it was stored for: a retry with the
 * same picture (or the same picture, name and description) uses it again instead of storing it twice. */
export type StoredFor = Stored & { for: string };

export type Draft = {
  name: string;
  description: string;
  supply: string;
  price: string;
  perWallet: string;
  start: string;
  stop: string;
  split: SplitRow[];
  phases: PhaseRow[];
  /** The step on show, 1 to 5, and the furthest one reached. */
  step: number;
  reached: number;
  stored: { image?: StoredFor; metadata?: StoredFor };
};

/** The chosen picture, with the data URL it is kept as. */
export type KeptPicture = Picture & { dataUrl: string };

export const EMPTY: Draft = {
  name: '',
  description: '',
  supply: '100',
  price: '0.01',
  perWallet: '',
  start: '',
  stop: '',
  split: [],
  phases: [],
  step: 1,
  reached: 1,
  stored: {},
};

export const STEPS = ['Picture', 'Name and description', 'How many and the price', 'Extras', 'Review and create'] as const;

const DRAFT_KEY = 'lean-drop:create:draft';
const PICTURE_KEY = 'lean-drop:create:picture';

const str = (v: unknown, fallback = '') => (typeof v === 'string' ? v : fallback);
const rows = <T>(v: unknown, keys: (keyof T)[]): T[] =>
  Array.isArray(v) ? v.filter((r) => r && typeof r === 'object' && keys.every((k) => typeof (r as T)[k] === 'string')) : [];
const stored = (v: unknown): StoredFor | undefined =>
  v && typeof v === 'object' && ['id', 'url', 'for'].every((k) => typeof (v as Record<string, unknown>)[k] === 'string') ? (v as StoredFor) : undefined;

/** The draft kept in this browser, or undefined if there is none (or it cannot be read). */
export function loadDraft(): Draft | undefined {
  try {
    const text = localStorage.getItem(DRAFT_KEY);
    if (!text) return undefined;
    const v = JSON.parse(text) as Record<string, unknown>;
    const step = Math.min(5, Math.max(1, Math.floor(Number(v.step) || 1)));
    const s = (v.stored ?? {}) as Record<string, unknown>;
    return {
      name: str(v.name),
      description: str(v.description),
      supply: str(v.supply, EMPTY.supply),
      price: str(v.price, EMPTY.price),
      perWallet: str(v.perWallet),
      start: str(v.start),
      stop: str(v.stop),
      split: rows<SplitRow>(v.split, ['address', 'share']).slice(0, 3),
      phases: rows<PhaseRow>(v.phases, ['start', 'price']).slice(0, 2),
      step,
      reached: Math.min(5, Math.max(step, Math.floor(Number(v.reached) || 1))),
      stored: { image: stored(s.image), metadata: stored(s.metadata) },
    };
  } catch {
    return undefined;
  }
}

export function saveDraft(draft: Draft): boolean {
  try {
    localStorage.setItem(DRAFT_KEY, JSON.stringify(draft));
    return true;
  } catch {
    return false;
  }
}

/** The picture kept in this browser, made a blob again. */
export async function loadPicture(): Promise<KeptPicture | undefined> {
  try {
    const text = localStorage.getItem(PICTURE_KEY);
    if (!text) return undefined;
    const v = JSON.parse(text) as Record<string, unknown>;
    const dataUrl = str(v.dataUrl);
    if (!dataUrl.startsWith('data:image/')) return undefined;
    const blob = await (await fetch(dataUrl)).blob();
    return { blob, dataUrl, width: Number(v.width) || 0, height: Number(v.height) || 0, type: str(v.type, blob.type) };
  } catch {
    return undefined;
  }
}

/** Keeps the picture; false if this browser would not (it is full, or storage is off). */
export function savePicture(picture: KeptPicture | undefined): boolean {
  try {
    if (!picture) localStorage.removeItem(PICTURE_KEY);
    else localStorage.setItem(PICTURE_KEY, JSON.stringify({ dataUrl: picture.dataUrl, width: picture.width, height: picture.height, type: picture.type }));
    return true;
  } catch {
    return false;
  }
}

export function clearDraft() {
  try { localStorage.removeItem(DRAFT_KEY); } catch {}
  try { localStorage.removeItem(PICTURE_KEY); } catch {}
}

export function dataUrlOf(blob: Blob): Promise<string> {
  return new Promise((resolve, reject) => {
    const reader = new FileReader();
    reader.onload = () => resolve(String(reader.result));
    reader.onerror = () => reject(reader.error ?? new Error('The picture could not be read.'));
    reader.readAsDataURL(blob);
  });
}

/** A short fingerprint of some text, the same every time. Not for security: only to tell whether what
 * was stored is still what the draft holds. */
export function fingerprint(text: string): string {
  let a = 2166136261, b = 5381;
  for (let i = 0; i < text.length; i++) {
    const c = text.charCodeAt(i);
    a = Math.imul(a ^ c, 16777619);
    b = (Math.imul(b, 33) + c) | 0;
  }
  return `${(a >>> 0).toString(36)}${(b >>> 0).toString(36)}${text.length.toString(36)}`;
}

/** Whether a draft holds anything worth keeping, or offering to discard. */
export const isBlank = (draft: Draft, picture: unknown) =>
  !picture && draft.step === 1 && draft.reached === 1 &&
  (['name', 'description', 'supply', 'price', 'perWallet', 'start', 'stop'] as const).every((k) => draft[k] === EMPTY[k]) &&
  draft.split.length === 0 && draft.phases.length === 0;

/** Whether any of the optional extras is set. */
export const hasExtras = (d: Draft) => d.split.length > 0 || d.phases.length > 0 || !!d.perWallet || !!d.start || !!d.stop;

export type Problems = ReturnType<typeof problemsOf>;

/** What is wrong with a draft, field by field: the empty string where nothing is. `me` is the wallet
 * that will create the drop, once one is connected: the split may not name it. */
export function problemsOf(d: Draft, picture: unknown, me?: string) {
  const name = d.name.trim();
  // an NFT is named with the name, " #" and its number
  const namePrefix = `${name} #`;
  return {
    picture: picture ? '' : 'Choose a picture.',
    name: !name
      ? 'Give the drop a name.'
      : utf8Length(namePrefix) > MAX_NAME_PREFIX || utf8Length(name) > MAX_COLLECTION_NAME
        ? 'That name is too long: about 30 letters fit.'
        : '',
    supply: /^\d+$/.test(d.supply) && BigInt(d.supply) >= 1n && BigInt(d.supply) <= MAX_CAP ? '' : 'How many: a whole number, 1 or more.',
    price: lamportsFromSol(d.price) === undefined ? 'The price: an amount of SOL, such as 0.05, or 0 for a free drop.' : '',
    split: splitProblem(d, me),
    phases: phasesProblem(d),
    perWallet: d.perWallet === '' || (/^\d+$/.test(d.perWallet) && Number(d.perWallet) >= 1 && Number(d.perWallet) <= 4294967295) ? '' : 'The most one wallet may mint: a whole number, or leave it empty.',
    dates: d.start && d.stop && secondsFromLocal(d.start) >= secondsFromLocal(d.stop) ? 'The drop has to start before it ends.' : '',
  };
}

// the wallets the price is split with: each a real address, named once and not your own, with a
// whole percent of at least 1, and at least 1 percent left for you
function splitProblem(d: Draft, me?: string): string {
  const seen = new Set<string>(me ? [me] : []);
  for (const row of d.split) {
    const a = row.address.trim();
    if (!isAddress(a)) return 'Each wallet you split with needs a Solana address.';
    if (me && a === me) return 'The split names your own wallet: you get what is left anyway, so remove it.';
    if (seen.has(a)) return 'Each wallet can be named once.';
    seen.add(a);
    if (!/^\d+$/.test(row.share) || Number(row.share) < 1) return 'Each share is a whole percent, at least 1.';
  }
  if (d.split.reduce((n, r) => n + (Number(r.share) || 0), 0) > 99) return 'Leave yourself at least 1 percent.';
  return '';
}

// the later phases: each with a start after the one before (and before the drop ends), and a price
function phasesProblem(d: Draft): string {
  let last = secondsFromLocal(d.start);
  for (const phase of d.phases) {
    if (!phase.start) return 'Each phase needs the time it starts.';
    const at = secondsFromLocal(phase.start);
    if (at <= last) return d.phases.length > 1 || d.start ? 'Each phase has to start after the one before.' : 'Each phase has to start after the drop does.';
    if (lamportsFromSol(phase.price) === undefined) return 'Each phase’s price is an amount of SOL, such as 0.05, or 0.';
    last = at;
  }
  if (d.phases.length > 0 && d.stop && secondsFromLocal(d.stop) <= last) return 'The drop has to end after its last phase starts.';
  return '';
}

/** The first thing that keeps a step from being done, or the empty string. */
export function stepProblem(step: number, p: Problems): string {
  const first = (...xs: string[]) => xs.find(Boolean) ?? '';
  switch (step) {
    case 1: return p.picture;
    case 2: return p.name;
    case 3: return first(p.supply, p.price);
    case 4: return first(p.split, p.phases, p.perWallet, p.dates);
    default: return first(p.picture, p.name, p.supply, p.price, p.split, p.phases, p.perWallet, p.dates);
  }
}

/** The first step, from 1, that is not done; 5 if all four before the review are. */
export function firstUndone(p: Problems): number {
  for (let s = 1; s <= 4; s++) if (stepProblem(s, p)) return s;
  return 5;
}
