/**
 * A drop being made: what the create page's steps fill in, how it is kept in this browser until the
 * drop is created or discarded, and what is wrong with it. Nothing here leaves the machine.
 *
 * The draft's words and numbers are kept in `localStorage`; its one picture there too, as a data URL.
 * A drop of several pictures keeps each picture's file in IndexedDB instead, which holds a hundred
 * pictures where `localStorage` holds a few.
 */
import { isAddress } from '@solana/kit';
import { type Stored, FREE_KEY_BYTES, ITEM_OVERHEAD } from '@/lib/storage';
import type { Picture } from '@/lib/image';
import { idbDelete, idbDeleteAll, idbGet, idbSet } from '@/lib/idb';
import { lamportsFromSol, secondsFromLocal, utf8Length } from '@/lib/format';
export { oddsText } from '@/lib/format';
import { MAX_CAP, MAX_CARDS, MAX_COLLECTION_NAME, MAX_NAME_PREFIX, MAX_PICTURES, MAX_PICTURE_NAME } from '@/lib/lean-drop';

export type SplitRow = { address: string; share: string };
export type PhaseRow = { start: string; price: string };

/** A file already stored on Arweave, and a fingerprint of what it was stored for: a retry with the
 * same picture (or the same picture, name and description) uses it again instead of storing it twice. */
export type StoredFor = Stored & { for: string };

/** One picture of a drop of several: an id for its file in IndexedDB, its name and its supply. */
export type DraftPicture = { id: string; name: string; supply: string };

/** A picture of a drop of several, as it is kept: its file, its size, and a fingerprint of its bytes. */
export type PictureFile = Picture & { hash: string };
/** And as it is shown. */
export type ShownPicture = PictureFile & { url: string };

export type Draft = {
  /** One picture on every NFT, numbered; or several, each NFT drawn at random among them; or packs,
   * each opened into `cards` cards drawn among the pictures, which are then the card designs. */
  kind: 'one' | 'several' | 'packs';
  pictures: DraftPicture[];
  /** A drop of packs: how many cards a pack has, 1 to 5, as typed. */
  cards: string;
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
  stored: {
    image?: StoredFor;
    metadata?: StoredFor;
    /** A drop of several: each picture's file and metadata, by the picture's id; the collection's
     * metadata, and the path manifest. */
    images?: Record<string, StoredFor>;
    metadatas?: Record<string, StoredFor>;
    collection?: StoredFor;
    manifest?: StoredFor;
    /** A drop of packs: the pack's art, as the app drew it, and the pack's metadata. */
    packArt?: StoredFor;
    packMetadata?: StoredFor;
  };
  /** A drop of several that is created but whose pictures are not all loaded yet. */
  opened?: { drop: string };
};

/** The chosen picture, with the data URL it is kept as. */
export type KeptPicture = Picture & { dataUrl: string };

export const EMPTY: Draft = {
  kind: 'one',
  pictures: [],
  cards: '3',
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

/** The steps' names for a draft: the first is "Pictures" for a drop of several, and "Cards" for a drop
 * of packs, whose third is how many packs. */
export const stepsOf = (d: Pick<Draft, 'kind'>): readonly string[] =>
  d.kind === 'several' ? ['Pictures', ...STEPS.slice(1)]
  : d.kind === 'packs' ? ['Cards', STEPS[1], 'How many packs and the price', STEPS[3], STEPS[4]]
  : STEPS;

/** Whether a draft has a list of pictures: a drop of several, or of packs (its card designs). */
export const hasList = (d: Pick<Draft, 'kind'>) => d.kind !== 'one';

/** How many cards a pack of a draft of packs has, or undefined while it is not 1 to 5. */
export const cardsOf = (d: Pick<Draft, 'cards'>): number | undefined => (/^[1-5]$/.test(d.cards.trim()) ? Number(d.cards.trim()) : undefined);

/** The name every pack has, before its number: "Name Pack #". */
export const packPrefix = (name: string) => `${name} Pack #`;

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
    const opened = v.opened && typeof v.opened === 'object' && typeof (v.opened as Record<string, unknown>).drop === 'string' ? { drop: (v.opened as { drop: string }).drop } : undefined;
    const record = (x: unknown) =>
      Object.fromEntries(Object.entries(x && typeof x === 'object' ? x : {}).filter(([, f]) => stored(f)).map(([k, f]) => [k, f as StoredFor]));
    return {
      kind: v.kind === 'several' || v.kind === 'packs' ? v.kind : 'one',
      cards: str(v.cards, EMPTY.cards),
      pictures: rows<DraftPicture>(v.pictures, ['id', 'name', 'supply']).slice(0, MAX_PICTURES),
      opened,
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
      stored: {
        image: stored(s.image),
        metadata: stored(s.metadata),
        images: record(s.images),
        metadatas: record(s.metadatas),
        collection: stored(s.collection),
        manifest: stored(s.manifest),
        packArt: stored(s.packArt),
        packMetadata: stored(s.packMetadata),
      },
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
  void idbDeleteAll(PICTURE_FILE);
}

// ---------------------------------------------------------------- the pictures of a drop of several

const PICTURE_FILE = 'create:picture:';

/** A new id for a picture of the draft. */
export const newPictureId = () => `${Date.now().toString(36)}${Math.random().toString(36).slice(2, 8)}`;

/** A fingerprint of a file's bytes: what a retry checks a stored file against. */
export async function hashOf(blob: Blob): Promise<string> {
  const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', await blob.arrayBuffer()));
  return Array.from(digest.subarray(0, 12), (b) => b.toString(16).padStart(2, '0')).join('');
}

/** Keeps a picture's file; false if this browser would not. */
export const savePictureFile = (id: string, file: PictureFile) => idbSet(PICTURE_FILE + id, file);
export const forgetPictureFile = (id: string) => idbDelete(PICTURE_FILE + id);

/** The files of the draft's pictures that this browser kept, by id. */
export async function loadPictureFiles(pictures: DraftPicture[]): Promise<Map<string, PictureFile>> {
  const out = new Map<string, PictureFile>();
  await Promise.all(
    pictures.map(async (p) => {
      const f = await idbGet<PictureFile>(PICTURE_FILE + p.id);
      if (f && f.blob instanceof Blob) out.set(p.id, f);
    }),
  );
  return out;
}

/** A picture's name from its file's: without the extension, its dashes and underscores made spaces,
 * and cut to what fits. */
export function nameFromFile(fileName: string): string {
  let name = fileName.replace(/\.[a-z0-9]+$/i, '').replace(/[_-]+/g, ' ').replace(/\s+/g, ' ').trim();
  while (utf8Length(name) > MAX_PICTURE_NAME) name = Array.from(name).slice(0, -1).join('').trimEnd();
  return name;
}

/** A supply as a person typed it: a whole number from 1, or undefined. */
export const supplyOf = (text: string): number | undefined => (/^\d+$/.test(text) && Number(text) >= 1 && Number(text) <= 4294967295 ? Number(text) : undefined);

/** A drop of several's pictures as the program takes them: each one's name and supply. */
export const listOf = (pictures: DraftPicture[]): { name: string; supply: number }[] =>
  pictures.map((p) => ({ name: p.name.trim(), supply: supplyOf(p.supply) ?? 0 }));

/** How many NFTs a drop of several mints: the sum of its pictures' supplies, or undefined while one is
 * not a number. */
export function totalOf(pictures: DraftPicture[]): bigint | undefined {
  let sum = 0n;
  for (const p of pictures) {
    const s = supplyOf(p.supply);
    if (s === undefined) return undefined;
    sum += BigInt(s);
  }
  return sum;
}

/** What storing a drop of several takes from the free tier, roughly but never less: each picture and
 * its metadata, the collection's metadata and the manifest; on a drop of packs also the pack's art (at
 * its largest, 100 KB) and its metadata. */
export function storageOf(pictures: DraftPicture[], files: Map<string, PictureFile>, description: string, packs = false): number {
  const text = utf8Length(description);
  const perPicture = 2 * ITEM_OVERHEAD + 400 + text;
  const images = pictures.reduce((n, p) => n + (files.get(p.id)?.blob.size ?? 0), 0);
  const pack = packs ? ITEM_OVERHEAD + PACK_ART_BYTES + ITEM_OVERHEAD + 600 + text : 0;
  return images + pictures.length * perPicture + (ITEM_OVERHEAD + 800 + text + pictures.length * 220) + (ITEM_OVERHEAD + 160 + pictures.length * 60) + pack;
}

/** The most the pack's art takes: it is drawn to fit in 100 KB. */
const PACK_ART_BYTES = 100 * 1024;

export const megabytes = (bytes: number) => `${(bytes / (1024 * 1024)).toFixed(bytes < 1024 * 1024 ? 2 : 1)} MB`;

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
  !picture && draft.step === 1 && draft.reached === 1 && draft.pictures.length === 0 && !draft.opened &&
  (['name', 'description', 'supply', 'price', 'perWallet', 'start', 'stop', 'cards'] as const).every((k) => draft[k] === EMPTY[k]) &&
  draft.split.length === 0 && draft.phases.length === 0;

/** Whether any of the optional extras is set. */
export const hasExtras = (d: Draft) => d.split.length > 0 || d.phases.length > 0 || !!d.perWallet || !!d.start || !!d.stop;

export type Problems = ReturnType<typeof problemsOf>;

/** What is wrong with a draft, field by field: the empty string where nothing is. `me` is the wallet
 * that will create the drop, once one is connected: the split may not name it. `files` are the files
 * of a drop of several pictures, as far as this browser kept them. */
export function problemsOf(d: Draft, picture: unknown, me?: string, files?: Map<string, unknown>) {
  const name = d.name.trim();
  // an NFT is named with the name, " #" and its number
  // a pack is named "Name Pack #7"
  const packs = d.kind === 'packs';
  const namePrefix = packs ? packPrefix(name) : `${name} #`;
  const several = d.kind === 'several';
  const total = hasList(d) ? totalOf(d.pictures) : undefined;
  return {
    picture: packs ? designsProblem(d, files) : several ? picturesProblem(d, files) : picture ? '' : 'Choose a picture.',
    name: !name
      ? 'Give the drop a name.'
      : utf8Length(namePrefix) > MAX_NAME_PREFIX || utf8Length(name) > MAX_COLLECTION_NAME
        ? `That name is too long: about ${packs ? 25 : 30} letters fit.`
        : '',
    supply: packs
      ? packsProblem(d, total)
      : several
      ? total !== undefined && total > MAX_CAP ? 'The pictures’ supplies add up to more than one drop can mint, 4,294,967,295.' : ''
      : /^\d+$/.test(d.supply) && BigInt(d.supply) >= 1n && BigInt(d.supply) <= MAX_CAP ? '' : 'How many: a whole number, 1 or more.',
    price: lamportsFromSol(d.price) === undefined ? 'The price: an amount of SOL, such as 0.05, or 0 for a free drop.' : '',
    split: splitProblem(d, me),
    phases: phasesProblem(d),
    perWallet: d.perWallet === '' || (/^\d+$/.test(d.perWallet) && Number(d.perWallet) >= 1 && Number(d.perWallet) <= 4294967295) ? '' : 'The most one wallet may mint: a whole number, or leave it empty.',
    dates: d.start && d.stop && secondsFromLocal(d.start) >= secondsFromLocal(d.stop) ? 'The drop has to start before it ends.' : '',
  };
}

/** The first thing wrong with each picture of a drop of several, by id: its name or its supply. */
export function pictureProblems(d: Draft, files?: Map<string, unknown>): Map<string, { name?: string; supply?: string; file?: string }> {
  const out = new Map<string, { name?: string; supply?: string; file?: string }>();
  const seen = new Map<string, number>();
  for (const p of d.pictures) {
    const key = p.name.trim().toLowerCase();
    seen.set(key, (seen.get(key) ?? 0) + 1);
  }
  for (const p of d.pictures) {
    const name = p.name.trim();
    const found: { name?: string; supply?: string; file?: string } = {};
    if (!name) found.name = 'Give it a name.';
    else if (utf8Length(name) > MAX_PICTURE_NAME) found.name = 'Too long: about 30 letters fit.';
    else if ((seen.get(name.toLowerCase()) ?? 0) > 1) found.name = 'Another picture has this name.';
    if (supplyOf(p.supply) === undefined) found.supply = 'A whole number, 1 or more.';
    if (files && !files.has(p.id)) found.file = 'This picture was not kept in this browser. Choose it again, or remove it.';
    if (found.name || found.supply || found.file) out.set(p.id, found);
  }
  return out;
}

// a drop of packs: how many cards a pack has, and its designs, one to a hundred, each as a picture of a
// drop of several is
function designsProblem(d: Draft, files?: Map<string, unknown>): string {
  if (cardsOf(d) === undefined) return `A pack has 1 to ${MAX_CARDS} cards.`;
  if (d.pictures.length === 0) return 'Add the card designs, one or more.';
  return picturesProblem(d, files).replace(/^Picture (\d+)/, 'Design $1');
}

// a drop of packs: how many packs, and the designs' supplies adding up to that many packs' cards
function packsProblem(d: Draft, total: bigint | undefined): string {
  const k = cardsOf(d);
  if (!/^\d+$/.test(d.supply) || BigInt(d.supply) < 1n) return 'How many packs: a whole number, 1 or more.';
  const packs = BigInt(d.supply);
  if (k !== undefined && packs * BigInt(k + 1) > MAX_CAP) return 'That is more packs and cards than one collection can count.';
  if (k === undefined || total === undefined) return '';
  const cards = packs * BigInt(k);
  if (total !== cards) {
    return `The designs’ supplies add up to ${total.toLocaleString('en')} ${total === 1n ? 'card' : 'cards'}, and ${packs.toLocaleString('en')} ${packs === 1n ? 'pack' : 'packs'} of ${k} need ${cards.toLocaleString('en')}.`;
  }
  return '';
}

// the pictures of a drop of several: two to a hundred, each with its file, a name and a supply, and
// all of them small enough to store for free (a drop of packs may have one design)
function picturesProblem(d: Draft, files?: Map<string, unknown>): string {
  const least = d.kind === 'packs' ? 1 : 2;
  if (d.pictures.length < least) return d.pictures.length === 0 ? 'Add the pictures, two or more.' : 'Add at least one more picture, or choose one picture for every NFT.';
  if (d.pictures.length > MAX_PICTURES) return `A drop has at most ${MAX_PICTURES} ${d.kind === 'packs' ? 'designs' : 'pictures'}.`;
  const problems = pictureProblems(d, files);
  const at = d.pictures.findIndex((p) => problems.has(p.id));
  if (at >= 0) {
    const p = problems.get(d.pictures[at]!.id)!;
    const what = p.file ? 'was not kept in this browser: choose it again, or remove it' : p.name ? (p.name === 'Give it a name.' ? 'needs a name' : p.name === 'Another picture has this name.' ? 'has the same name as another' : 'has a name that is too long') : 'needs a supply: a whole number, 1 or more';
    return `Picture ${at + 1} ${what}.`;
  }
  if (files) {
    const bytes = storageOf(d.pictures, files as Map<string, PictureFile>, d.description, d.kind === 'packs');
    if (bytes > FREE_KEY_BYTES) {
      return `The ${d.kind === 'packs' ? 'designs and the pack' : 'pictures'} come to ${megabytes(bytes)} with their metadata, and Arweave stores at most ${megabytes(FREE_KEY_BYTES)} for one drop for free. Remove some, or choose smaller ones.`;
    }
  }
  return '';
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
