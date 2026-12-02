'use client';

import { type CSSProperties, useEffect, useRef, useState } from 'react';
import { useRouter } from 'next/navigation';
import { type Address, generateKeyPairSigner, isAddress } from '@solana/kit';
import { useConnect, useConnectedWallet, useIsWalletReady, useWallets } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { avatarStyle, WaitingArt } from '@/components/Art';
import { Alert, Check, Chevron, Image, Info, Shuffle } from '@/components/Icons';
import { usePackArt } from '@/components/PackArt';
import { Print } from '@/components/Print';
import { balanceOf, explain, rentFor, requireBalance, send } from '@/lib/chain';
import { PROGRAM } from '@/lib/config';
import { idbSet } from '@/lib/idb';
import { lamportsFromSol, secondsFromLocal, sol } from '@/lib/format';
import { fitPicture } from '@/lib/image';
import { drawPackArt } from '@/lib/pack-art';
import { type LoadStep, finishLoading, forgetList, previewKey, readPictures, rememberList } from '@/lib/loading';
import {
  DROP_SIZE, MAX_CARDS, MAX_PHASES, MAX_PICTURES, MAX_TREASURIES, type PictureInput, type Pictures as PicturesAccount,
  addPicturesInstructions, openDropInstructions, picturesSize, programError,
} from '@/lib/lean-drop';
import {
  MANIFEST_TYPE, type ListedPicture, type Stored, type Uploader, collectionMetadata, dropMetadata, makeUploader, manifestPrefix, packCollectionMetadata,
  packMetadata, pathManifest, uriPrefixFor,
} from '@/lib/storage';
import {
  type Draft, type DraftPicture, type KeptPicture, type ShownPicture, EMPTY, cardsOf, clearDraft, dataUrlOf, fingerprint, firstUndone,
  hasExtras, hashOf, isBlank, listOf, packPrefix, loadDraft, loadPicture, loadPictureFiles, nameFromFile, newPictureId, oddsText, problemsOf,
  saveDraft, savePicture, savePictureFile, stepProblem, stepsOf, supplyOf, totalOf,
} from './draft';
import { PicturesEditor } from './Pictures';
import { Review } from './Review';
import { StepIndicator } from './StepIndicator';

const PROGRESS = [
  ['Store the picture', 'on Arweave'],
  ['Store the description', 'on Arweave'],
  ['Approve in your wallet', 'one transaction'],
  ['Open the drop', 'on devnet'],
] as const;

/** Creating a drop of several pictures: what is stored, the opening, and then the pictures loaded into
 * it, one approval a batch (or one for them all). */
const PROGRESS_SEVERAL = [
  ['Store the pictures', 'on Arweave'],
  ['Store their metadata', 'on Arweave'],
  ['Store the manifest', 'on Arweave'],
  ['Approve the opening', 'in your wallet'],
  ['Open the drop', 'on devnet'],
  ['Load the pictures', 'into the drop'],
] as const;
/** Creating a drop of packs: the same, with the pack's art and metadata stored beside the designs'. */
const PROGRESS_PACKS = [
  ['Store the designs', 'on Arweave'],
  ['Store the pack and the metadata', 'on Arweave'],
  ['Store the manifest', 'on Arweave'],
  ['Approve the opening', 'in your wallet'],
  ['Open the drop', 'on devnet'],
  ['Load the designs', 'into the drop'],
] as const;
const LOAD = 5;
const CARD_PICKS = Array.from({ length: MAX_CARDS }, (_, i) => String(i + 1));

const SUPPLY_PICKS = ['10', '100', '1000'];
const PRICE_PICKS = [['0', 'Free'], ['0.01', '0.01'], ['0.1', '0.1']] as const;

/** The rent-exempt minimum for an account of `bytes`, as every cluster works it out today: what is
 * shown before the wallet is connected. The check before creating asks the cluster itself. */
const localRent = (bytes: bigint) => (128n + bytes) * 6960n;
/** The drop's account, its collection's (about 0.0016 SOL) and the fee; on a drop of several pictures
 * also its pictures account and a fee for each batch that loads them. */
const costWith = (dropRent: bigint, picturesRent = 0n, batches = 0) => dropRent + 2_000_000n + picturesRent + 5_000n * BigInt(batches);
/** How many transactions loading these pictures takes: the batches are the same size whoever sends them. */
async function batchesFor(list: PictureInput[], payer: AppClient['payer']): Promise<number> {
  if (list.length === 0 || list.some((p) => !p.name || !p.supply)) return 0;
  try {
    return (await addPicturesInstructions({ program: PROGRAM, drop: payer.address, loader: payer, pictures: list })).length;
  } catch {
    return 0;
  }
}
/** Rounded up to a ten-thousandth of a SOL, to be said as "about". */
const about = (lamports: bigint) => ((lamports + 99_999n) / 100_000n) * 100_000n;

const gap = (g: string) => ({ '--gap': g }) as CSSProperties;

export function CreateForm() {
  const client = useClient<AppClient>();
  const connected = useConnectedWallet(client);
  const me = connected?.account.address;
  const router = useRouter();

  const [draft, setDraft] = useState<Draft>(EMPTY);
  const [picture, setPicture] = useState<KeptPicture>();
  // a drop of several: each picture's file, by id, as kept in IndexedDB and shown
  const [files, setFiles] = useState<Map<string, ShownPicture>>(new Map());
  const [adding, setAdding] = useState(0);
  const [addProblem, setAddProblem] = useState('');
  const [previewAt, setPreviewAt] = useState(0);
  const [stored, setStoredCount] = useState({ done: 0, of: 0 });
  const [loadStep, setLoadStep] = useState<LoadStep>();
  const [openedPics, setOpenedPics] = useState<PicturesAccount | null>();
  const [restored, setRestored] = useState(false);
  const [keepProblem, setKeepProblem] = useState('');
  const [pictureProblem, setPictureProblem] = useState('');
  const [reading, setReading] = useState(false);
  const [dragging, setDragging] = useState(false);
  const [tried, setTried] = useState(0);
  const [working, setWorking] = useState(-1);
  const [failure, setFailure] = useState('');
  const [confirmDiscard, setConfirmDiscard] = useState(false);
  const [said, setSaid] = useState('');
  const [previewOpen, setPreviewOpen] = useState(false);
  const [open, setOpen] = useState({ split: false, phases: false, limits: false });
  const [balance, setBalance] = useState<{ of: string; held: bigint; needed: bigint } | 'checking'>();
  const [balanceTick, setBalanceTick] = useState(0);
  const [focusTick, setFocusTick] = useState(0);
  const heading = useRef<HTMLHeadingElement>(null);
  const flow = useRef<HTMLFormElement>(null);
  const stepBox = useRef<HTMLDivElement>(null);
  const finished = useRef(false);

  const step = draft.step;
  const busy = working >= 0;
  // a drop of several pictures, or of packs: both have a list of pictures (a drop of packs', its designs)
  const several = draft.kind !== 'one';
  const packs = draft.kind === 'packs';
  const cards = cardsOf(draft);
  const STEPS = stepsOf(draft);
  const problems = problemsOf(draft, picture, me, several ? files : undefined);
  const problem = stepProblem(step, problems);
  const update = (patch: Partial<Draft>) => setDraft((d) => ({ ...d, ...patch }));
  // a drop of packs: the pack's art, drawn by the app from the name, the cards and the first designs
  const firstThree = draft.pictures.slice(0, 3);
  const packArt = usePackArt(
    packs ? { name: draft.name.trim(), cards: cards ?? 3, designs: draft.pictures.length, glimpses: firstThree.map((p) => files.get(p.id)?.blob) } : undefined,
    packs ? [draft.name.trim(), cards ?? 3, draft.pictures.length, ...firstThree.map((p) => files.get(p.id)?.hash ?? p.id)].join('|') : '',
  );

  // the draft kept in this browser comes back, on the step it was left on (or the first one not done)
  useEffect(() => {
    let live = true;
    void (async () => {
      const kept = loadDraft();
      const pic = await loadPicture();
      const keptFiles = kept ? await loadPictureFiles(kept.pictures) : new Map();
      if (!live) return;
      const shown = new Map<string, ShownPicture>();
      keptFiles.forEach((f, id) => shown.set(id, { ...f, url: URL.createObjectURL(f.blob) }));
      if (kept) {
        const several = kept.kind !== 'one';
        // a drop that is open already goes straight to the review, where its loading is finished
        const back = kept.opened ? 5 : Math.min(kept.step, firstUndone(problemsOf(kept, pic, undefined, several ? shown : undefined)));
        setDraft({ ...kept, step: back, reached: kept.opened ? 5 : kept.reached });
        const lost = kept.pictures.filter((p) => !shown.has(p.id)).length;
        if (!several && !pic && kept.reached > 1) setKeepProblem('The picture was not kept in this browser. Choose it again.');
        if (several && lost && !kept.opened) setKeepProblem(`${lost === 1 ? 'One picture was' : `${lost} pictures were`} not kept in this browser. Choose ${lost === 1 ? 'it' : 'them'} again, or remove ${lost === 1 ? 'it' : 'them'}.`);
        setOpen({ split: kept.split.length > 0, phases: kept.phases.length > 0, limits: !!(kept.perWallet || kept.start || kept.stop) });
      }
      setFiles(shown);
      setPicture(pic);
      setRestored(true);
    })();
    return () => { live = false; };
  }, []);

  // and is kept as it changes, until the drop is created
  useEffect(() => {
    if (restored && !finished.current) saveDraft(draft);
  }, [draft, restored]);

  // on each step change: the step's heading takes the focus, and the steps come back into view
  useEffect(() => {
    if (!focusTick) return;
    const top = flow.current?.getBoundingClientRect().top ?? 0;
    if (top < 80 || top > window.innerHeight) {
      const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
      flow.current?.scrollIntoView({ block: 'start', behavior: reduce ? 'auto' : 'smooth' });
    }
    heading.current?.focus({ preventScroll: true });
  }, [focusTick]);

  // at the review, with a wallet: what it holds, against what creating the drop takes
  const listKey = several ? draft.pictures.map((p) => `${p.name.trim()}:${supplyOf(p.supply) ?? 0}`).join('|') : '';
  useEffect(() => {
    if (step !== 5 || !me) return;
    let live = true;
    setBalance('checking');
    const list = listOf(draft.pictures);
    void Promise.all([
      balanceOf(client, me as Address),
      rentFor(client, DROP_SIZE),
      several ? rentFor(client, picturesSize(list.length)) : 0n,
      several ? batchesFor(list, client.payer) : 0,
    ])
      .then(([held, rent, picsRent, batches]) => { if (live) setBalance({ of: me, held, needed: costWith(rent, picsRent, batches) }); })
      .catch(() => { if (live) setBalance(undefined); });
    return () => { live = false; };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [step, me, client, balanceTick, several, listKey]);

  // a drop that is open but not all loaded: how far its loading has got
  const openedDrop = draft.opened?.drop;
  useEffect(() => {
    if (!openedDrop) return setOpenedPics(undefined);
    let live = true;
    void readPictures(client, openedDrop as Address).then((p) => { if (live) setOpenedPics(p ?? null); }).catch(() => {});
    return () => { live = false; };
  }, [openedDrop, client, working]);

  const lowBalance = !draft.opened && balance && balance !== 'checking' && balance.of === me && balance.held < balance.needed ? balance : undefined;

  // what keeps the step's main button from going on, said beside it
  const why = step === 5 && draft.opened
    ? !connected ? 'Connect the wallet that created the drop to finish loading it.' : ''
    : step === 5 && !problem
    ? !connected ? 'Connect a wallet above to create the drop.'
      : lowBalance ? 'Your wallet needs more devnet SOL first.'
      : ''
    : problem;
  const blocked = !!why || busy;

  function go(s: number) {
    setDraft((d) => ({ ...d, step: s, reached: Math.max(d.reached, s) }));
    setTried(0);
    setConfirmDiscard(false);
    setSaid('');
    setFocusTick((t) => t + 1);
  }

  const locked = busy || !!draft.opened;
  const stepDone = (s: number) => s < 5 && s < draft.reached && (!!draft.opened || !stepProblem(s, problems));
  const canGo = (s: number) => !locked && s <= draft.reached && [1, 2, 3, 4].filter((t) => t < s).every((t) => !stepProblem(t, problems));

  function next() {
    if (busy) return;
    if (why) {
      setTried(step);
      // the first field that is wrong, or the picture's chooser
      requestAnimationFrame(() => {
        const box = stepBox.current;
        const field = box?.querySelector<HTMLElement>('[aria-invalid="true"]') ?? box?.querySelector<HTMLElement>('input[type=file]');
        field?.focus();
      });
      return;
    }
    if (step === 5) return void (draft.opened ? resume() : several ? createSeveral() : create());

    go(draft.reached === 5 ? firstUndone(problems) : step + 1);
  }

  async function choose(file: File | undefined) {
    setPictureProblem('');
    if (!file) return;
    setReading(true);
    try {
      const fitted = await fitPicture(file);
      const kept = { ...fitted, dataUrl: await dataUrlOf(fitted.blob) };
      setPicture(kept);
      setKeepProblem(savePicture(kept) ? '' : 'This browser would not keep the picture, so it will be asked for again after a reload. Everything else is kept.');
    } catch (e) {
      setPictureProblem(e instanceof Error ? e.message : 'That file could not be read as a picture.');
    } finally {
      setReading(false);
    }
  }

  /** Adds pictures to a drop of several: each made small enough to store for free, kept in IndexedDB,
   * and named after its file. */
  async function addFiles(list: File[]) {
    setAddProblem('');
    const room = MAX_PICTURES - draft.pictures.length;
    const take = list.slice(0, Math.max(0, room));
    if (take.length === 0) return;
    setAdding(take.length);
    const added: DraftPicture[] = [];
    const shown = new Map<string, ShownPicture>();
    const unread: string[] = [];
    let unkept = false;
    for (const f of take) {
      try {
        const fitted = await fitPicture(f);
        const file = { ...fitted, hash: await hashOf(fitted.blob) };
        const id = newPictureId();
        if (!(await savePictureFile(id, file))) unkept = true;
        shown.set(id, { ...file, url: URL.createObjectURL(file.blob) });
        added.push({ id, name: nameFromFile(f.name), supply: '10' });
      } catch {
        unread.push(f.name);
      }
      setAdding((n) => n - 1);
    }
    setFiles((m) => new Map([...m, ...shown]));
    setDraft((d) => ({ ...d, pictures: [...d.pictures, ...added].slice(0, MAX_PICTURES) }));
    const said = [
      list.length > take.length && `A drop has at most ${MAX_PICTURES} pictures: ${take.length} of the ${list.length} chosen ${take.length === 1 ? 'was' : 'were'} added.`,
      unread.length && `${unread.length === 1 ? `“${unread[0]}” could not be read as a picture` : `${unread.length} files could not be read as pictures`}${unread.length === 1 ? '' : ` (${unread.slice(0, 3).join(', ')}${unread.length > 3 ? '…' : ''})`}.`,
      unkept && 'This browser would not keep some of the pictures, so they will be asked for again after a reload.',
    ].filter(Boolean);
    setAddProblem(said.join(' '));
    setAdding(0);
  }

  /** One picture, several, or packs. Going to several or to packs with one picture chosen makes it the
   * first of them; several and packs keep the same list. */
  async function setKind(kind: Draft['kind']) {
    if (kind === draft.kind) return;
    setTried(0);
    if (kind !== 'one' && draft.pictures.length === 0 && picture) {
      const file = { blob: picture.blob, width: picture.width, height: picture.height, type: picture.type, hash: await hashOf(picture.blob) };
      const id = newPictureId();
      await savePictureFile(id, file);
      setFiles((m) => new Map(m).set(id, { ...file, url: URL.createObjectURL(file.blob) }));
      setDraft((d) => ({ ...d, kind, pictures: [{ id, name: '', supply: d.supply && /^\d+$/.test(d.supply) && Number(d.supply) <= 1_000_000 ? d.supply : '10' }] }));
      return;
    }
    update({ kind });
  }

  function discard() {
    clearDraft();
    setDraft(EMPTY);
    setPicture(undefined);
    setFiles(new Map());
    setAddProblem('');
    setKeepProblem('');
    setPictureProblem('');
    setFailure('');
    setOpen({ split: false, phases: false, limits: false });
    setTried(0);
    setConfirmDiscard(false);
    setFocusTick((t) => t + 1);
    setSaid('The draft is discarded. You are back at the first step.');
  }

  async function create() {
    if (!connected || !picture || stepProblem(5, problems) || busy) return;
    setFailure('');
    const name = draft.name.trim();
    const description = draft.description.trim();
    const others = draft.split.map((row) => ({ address: row.address.trim() as Address, share: Number(row.share) }));
    let stage = -1;
    try {
      // the drop's account, its collection's (about 0.0016 SOL) and the fee: checked before anything is
      // stored, since what is stored on Arweave stays there
      const dropRent = await rentFor(client, DROP_SIZE);
      await requireBalance(client, client.payer.address, costWith(dropRent), 'creating a drop');
      // what was stored on an earlier try, for this same picture and text, is used again
      let uploader: Uploader | undefined;
      const store = async (data: Blob | string, type: string) => (uploader ??= await makeUploader()).store(data, type);
      stage = 0;
      setWorking(0);
      const imageFor = fingerprint(picture.dataUrl);
      let image = draft.stored.image?.for === imageFor ? draft.stored.image : undefined;
      if (!image) {
        image = { ...(await store(picture.blob, picture.type)), for: imageFor };
        const kept = image;
        setDraft((d) => ({ ...d, stored: { ...d.stored, image: kept } }));
      }
      stage = 1;
      setWorking(1);
      const json = JSON.stringify(dropMetadata(name, description, { id: image.id, url: image.url }, picture.type));
      const metadataFor = fingerprint(json);
      let metadata = draft.stored.metadata?.for === metadataFor ? draft.stored.metadata : undefined;
      if (!metadata) {
        metadata = { ...(await store(json, 'application/json')), for: metadataFor };
        const kept = metadata;
        setDraft((d) => ({ ...d, stored: { ...d.stored, metadata: kept } }));
      }
      stage = 2;
      setWorking(2);
      const drop = await generateKeyPairSigner();
      const payer = client.payer.address;
      const instructions = await openDropInstructions({
        program: PROGRAM,
        drop,
        payer: client.payer,
        treasury: payer,
        others,
        creator: payer,
        cap: BigInt(draft.supply),
        price: lamportsFromSol(draft.price)!,
        perWallet: draft.perWallet ? Number(draft.perWallet) : 0,
        start: secondsFromLocal(draft.start),
        stop: secondsFromLocal(draft.stop),
        phases: draft.phases.map((phase) => ({ start: secondsFromLocal(phase.start), price: lamportsFromSol(phase.price)! })),
        namePrefix: `${name} #`,
        uriPrefix: uriPrefixFor(metadata),
        collectionName: name,
        collectionUri: metadata.url,
        dropRent,
      });
      await send(client, instructions);
      stage = 3;
      setWorking(3);
      // the drop is made: the draft is done with
      finished.current = true;
      clearDraft();
      // Arweave takes a few minutes to serve a new file: keep the picture at hand for the drop's page
      try {
        sessionStorage.setItem(`picture:${drop.address}`, image.url);
        sessionStorage.setItem(`preview:${drop.address}`, picture.dataUrl);
      } catch {}
      router.push(`/d/${drop.address}?created=1`);
    } catch (e) {
      const offline = e instanceof TypeError && /fetch|network|load failed/i.test(e.message);
      const why = offline ? 'The network did not answer. Check the connection, then try again.' : explain(e, programError);
      setFailure(stage === 0 || stage === 1 ? `Storing the ${stage === 0 ? 'picture' : 'description'} on Arweave failed. ${why}` : why);
      setWorking(-1);
      setBalanceTick((t) => t + 1);
    }
  }

  /** Creates a drop of several pictures: stores each picture and its metadata, the collection's
   * metadata and the manifest (each file once: what an earlier try stored is used again), opens the
   * drop, and loads its pictures. If loading stops part way, the drop is kept in the draft, and loading
   * is finished from here or from the drop's page. */
  async function createSeveral() {
    if (!connected || stepProblem(5, problems) || busy) return;
    setFailure('');
    const name = draft.name.trim();
    const description = draft.description.trim();
    const others = draft.split.map((row) => ({ address: row.address.trim() as Address, share: Number(row.share) }));
    const list = listOf(draft.pictures);
    const pictureFiles = draft.pictures.map((p) => files.get(p.id)!);
    const k = packs ? cardsOf(draft)! : 0;
    let stage = -1;
    try {
      const [dropRent, picturesRent, batches] = await Promise.all([rentFor(client, DROP_SIZE), rentFor(client, picturesSize(list.length)), batchesFor(list, client.payer)]);
      await requireBalance(client, client.payer.address, costWith(dropRent, picturesRent, batches), 'creating this drop');
      let uploader: Uploader | undefined;
      const store = async (data: Blob | string, type: string) => (uploader ??= await makeUploader()).store(data, type);
      const keep = (patch: Partial<Draft['stored']>) => setDraft((d) => ({ ...d, stored: { ...d.stored, ...patch, images: { ...d.stored.images, ...patch.images }, metadatas: { ...d.stored.metadatas, ...patch.metadatas } } }));
      const onceFor = async (was: Stored & { for: string } | undefined, forWhat: string, make: () => Promise<Stored>) =>
        was?.for === forWhat ? was : { ...(await make()), for: forWhat };

      // each picture, then its metadata
      stage = 0;
      setWorking(0);
      const images: Stored[] = [];
      setStoredCount({ done: 0, of: list.length });
      for (const [i, p] of draft.pictures.entries()) {
        const file = pictureFiles[i]!;
        const image = await onceFor(draft.stored.images?.[p.id], file.hash, () => store(file.blob, file.type));
        images.push(image);
        keep({ images: { [p.id]: image } });
        setStoredCount({ done: i + 1, of: list.length });
      }
      stage = 1;
      setWorking(1);
      const metadatas: Stored[] = [];
      setStoredCount({ done: 0, of: list.length + 1 });
      for (const [i, p] of draft.pictures.entries()) {
        const json = JSON.stringify(dropMetadata(list[i]!.name, description, images[i]!, pictureFiles[i]!.type));
        const metadata = await onceFor(draft.stored.metadatas?.[p.id], fingerprint(json), () => store(json, 'application/json'));
        metadatas.push(metadata);
        keep({ metadatas: { [p.id]: metadata } });
        setStoredCount({ done: i + 1, of: list.length + 1 });
      }
      const listed: ListedPicture[] = list.map((p, i) => ({ ...p, image: images[i]!.url, metadata: metadatas[i]!.url }));
      // a drop of packs: the pack's art, drawn here as the preview was, and its metadata
      let pack: { art: Stored; artUrl: string; metadata: Stored } | undefined;
      if (packs) {
        setStoredCount({ done: list.length, of: list.length + 3 });
        const { blob } = await drawPackArt({ name, cards: k, designs: list.length, glimpses: pictureFiles.slice(0, 3).map((f) => f.blob) });
        const art = await onceFor(draft.stored.packArt, await hashOf(blob), () => store(blob, 'image/png'));
        keep({ packArt: art });
        const packJson = JSON.stringify(packMetadata(`${name} Pack`, description, art, k));
        const metadata = await onceFor(draft.stored.packMetadata, fingerprint(packJson), () => store(packJson, 'application/json'));
        keep({ packMetadata: metadata });
        pack = { art, artUrl: await dataUrlOf(blob), metadata };
        setStoredCount({ done: list.length + 2, of: list.length + 3 });
      }
      const collectionJson = JSON.stringify(
        pack ? packCollectionMetadata(name, description, pack.art, k, pack.metadata, listed) : collectionMetadata(name, description, images[0]!, pictureFiles[0]!.type, listed),
      );
      const collection = await onceFor(draft.stored.collection, fingerprint(collectionJson), () => store(collectionJson, 'application/json'));
      keep({ collection });
      setStoredCount({ done: list.length + (pack ? 3 : 1), of: list.length + (pack ? 3 : 1) });
      stage = 2;
      setWorking(2);
      const manifestJson = pathManifest(metadatas, pack?.metadata);
      const manifest = await onceFor(draft.stored.manifest, fingerprint(manifestJson), () => store(manifestJson, MANIFEST_TYPE));
      keep({ manifest });

      // the opening: the drop's account, its pictures account, and OpenDrop
      stage = 3;
      setWorking(3);
      const drop = await generateKeyPairSigner();
      const payer = client.payer.address;
      const instructions = await openDropInstructions({
        program: PROGRAM,
        drop,
        payer: client.payer,
        treasury: payer,
        others,
        // a drop of packs names no creator: its collection is never handed back
        creator: packs ? undefined : payer,
        cap: packs ? BigInt(draft.supply) : totalOf(draft.pictures)!,
        price: lamportsFromSol(draft.price)!,
        perWallet: draft.perWallet ? Number(draft.perWallet) : 0,
        start: secondsFromLocal(draft.start),
        stop: secondsFromLocal(draft.stop),
        phases: draft.phases.map((phase) => ({ start: secondsFromLocal(phase.start), price: lamportsFromSol(phase.price)! })),
        namePrefix: packs ? packPrefix(name) : `${name} #`,
        uriPrefix: manifestPrefix(manifest),
        collectionName: name,
        collectionUri: collection.url,
        dropRent,
        pictureCount: list.length,
        picturesRent,
        cardsPerPack: packs ? k : undefined,
      });
      await send(client, instructions);
      stage = 4;
      setWorking(4);
      // the drop is open: from here the draft holds it, and its pictures are what this browser keeps
      // for it, until they are all loaded and Arweave serves them
      setDraft((d) => ({ ...d, opened: { drop: drop.address } }));
      rememberList(drop.address, list);
      await Promise.all(pictureFiles.map((f, i) => idbSet(previewKey(drop.address, i), f.blob)));
      try {
        sessionStorage.setItem(`picture:${drop.address}`, pack ? pack.art.url : images[0]!.url);
        sessionStorage.setItem(`preview:${drop.address}`, pack ? pack.artUrl : await dataUrlOf(pictureFiles[0]!.blob));
      } catch {}
      stage = LOAD;
      await load(drop.address, list);
    } catch (e) {
      const offline = e instanceof TypeError && /fetch|network|load failed/i.test(e.message);
      const why = offline ? 'The network did not answer. Check the connection, then try again.' : explain(e, programError);
      const what = (packs ? ['the designs', 'the pack and the metadata', 'the manifest'] : ['the pictures', 'their metadata', 'the manifest'])[stage];
      setFailure(what ? `Storing ${what} on Arweave failed. ${why}` : why);
      setWorking(-1);
      setLoadStep(undefined);
      setBalanceTick((t) => t + 1);
    }
  }

  /** Loads the pictures of the drop just opened, or opened before; then the drop's page. */
  async function load(drop: string, list: PictureInput[]) {
    setWorking(LOAD);
    await finishLoading(client, drop as Address, list, setLoadStep);
    finished.current = true;
    clearDraft();
    forgetList(drop);
    router.push(`/d/${drop}?created=1`);
  }

  /** Finishes loading a drop that opened on an earlier try. */
  async function resume() {
    if (!connected || !draft.opened || busy) return;
    setFailure('');
    try {
      await load(draft.opened.drop, listOf(draft.pictures));
    } catch (e) {
      setFailure(explain(e, programError));
      setWorking(-1);
      setLoadStep(undefined);
    }
  }

  // ---------------------------------------------------------------- what the steps show

  const name = draft.name.trim();
  const shownName = name && !problems.name ? name : '';
  const lamports = lamportsFromSol(draft.price);
  const priceText = lamports === undefined ? '' : lamports === 0n ? 'Free' : `${sol(lamports)} SOL`;
  const total = several ? totalOf(draft.pictures) : undefined;
  const ofText = packs
    ? /^\d+$/.test(draft.supply) && Number(draft.supply) >= 1 ? Number(draft.supply).toLocaleString('en') : '?'
    : several ? (!total || problems.supply ? '?' : total.toLocaleString('en')) : problems.supply ? '?' : BigInt(draft.supply).toLocaleString('en');
  // the sum of the supplies: all the NFTs of a drop of several, all the cards of a drop of packs
  const sumText = total ? total.toLocaleString('en') : '?';
  const packCount = packs && /^\d+$/.test(draft.supply) ? BigInt(draft.supply) : undefined;
  const cardsNeeded = packCount !== undefined && cards ? packCount * BigInt(cards) : undefined;
  const at = Math.min(previewAt, Math.max(0, draft.pictures.length - 1));
  const previewPicture = several ? draft.pictures[at] : undefined;
  const previewFile = previewPicture ? files.get(previewPicture.id) : undefined;
  const previewName = previewPicture ? previewPicture.name.trim() || `Picture ${at + 1}` : '';
  const previewOdds = previewPicture && total ? oddsText(supplyOf(previewPicture.supply) ?? 0, total) : '';
  const progress = packs ? PROGRESS_PACKS : several ? PROGRESS_SEVERAL : PROGRESS;
  const cardsWord = (n: number | undefined) => (n === 1 ? 'card' : 'cards');
  const doingText = (i: number, where: string) => {
    if (i !== working) return where;
    if (several && (i === 0 || i === 1) && stored.of) return `${stored.done} of ${stored.of}`;
    if (several && i === LOAD && loadStep) {
      if (loadStep.kind === 'approve') return loadStep.all ? `${loadStep.batches} batches: check your wallet` : `batch ${loadStep.batch} of ${loadStep.batches}: check your wallet`;
      return `batch ${loadStep.batch} of ${loadStep.batches}`;
    }
    if (i === (several ? 3 : 2)) return 'check your wallet';
    return where;
  };
  const yourShare = 100 - draft.split.reduce((n, r) => n + (Number(r.share) || 0), 0);
  const limitsSet = [draft.perWallet, draft.start, draft.stop].filter(Boolean).length;
  const cost = about(balance && balance !== 'checking' ? balance.needed : costWith(localRent(DROP_SIZE), several ? localRent(picturesSize(draft.pictures.length)) : 0n, several ? Math.ceil(draft.pictures.length / 25) : 0));
  const shown = (s: number, p: string, filled: boolean) => !!p && (filled || tried === s);
  const setRow = <K extends 'split' | 'phases'>(key: K, i: number, patch: Partial<Draft[K][number]>) =>
    setDraft((d) => ({ ...d, [key]: (d[key] as Draft[K][number][]).map((r, j) => (j === i ? { ...r, ...patch } : r)) }));

  const oddsList = (
draft.pictures.length > 0 ? (
            <div className="odds">
              <p className="odds-title"><Shuffle /> {packs ? 'Each card is one of these, drawn when its pack is opened' : 'Each NFT is one of these, drawn when it is minted'}</p>
              <ul>
                {draft.pictures.map((p, i) => {
                  const supply = supplyOf(p.supply);
                  const f = files.get(p.id);
                  const share = supply !== undefined && total ? Number(supply) / Number(total) : 0;
                  return (
                    <li key={p.id}>
                      <button type="button" aria-pressed={i === at} onClick={() => setPreviewAt(i)}>
                        <span className="odds-thumb">
                          {/* eslint-disable-next-line @next/next/no-img-element */}
                          {f ? <img src={f.url} alt="" /> : null}
                        </span>
                        <span className="odds-name">{p.name.trim() || `${packs ? 'Design' : 'Picture'} ${i + 1}`}<small>{supply !== undefined ? `${supply.toLocaleString('en')} of ${sumText}` : '?'}</small></span>
                        <span className="odds-pct">{supply !== undefined && total ? oddsText(supply, total) : '?'}</span>
                        <span className="odds-bar" aria-hidden="true"><span style={{ width: `${Math.max(share * 100, share > 0 ? 2 : 0)}%` }} /></span>
                      </button>
                    </li>
                  );
                })}
              </ul>
            </div>
          ) : (
            <p className="preview-note">{packs ? 'The designs you add show here, each with its chance of being drawn for a card.' : 'The pictures you add show here, each with its chance of being drawn.'}</p>
          )
  );

  const nextLabel =
    step === 5 ? (draft.opened ? `Finish loading the ${packs ? 'designs' : 'pictures'}` : 'Create the drop')
    : draft.reached === 5 ? 'Return to the review'
    : step === 4 ? (hasExtras(draft) ? 'Next: review' : 'Skip the extras')
    : `Next: ${STEPS[step]!.toLowerCase()}`;

  if (!restored) return <div className="flow-loading" aria-busy="true"><span className="spinner" aria-hidden="true" /> Opening your draft…</div>;

  return (
    <form className="flow" ref={flow} noValidate onSubmit={(e) => { e.preventDefault(); next(); }}>
      <StepIndicator steps={STEPS} step={step} done={stepDone} canGo={canGo} wrong={(s) => !draft.opened && s < 5 && s < draft.reached && !!stepProblem(s, problems)} go={go} />

      {packs ? (
      <aside className="flow-preview" aria-label="Preview of the packs">
        <div className="mini">
          <span className="mini-thumb">
            {/* eslint-disable-next-line @next/next/no-img-element */}
            {packArt.url ? <img src={packArt.url} alt="" /> : <WaitingArt seed="new" />}
          </span>
          <span className="mini-text">
            <b>{shownName ? `${shownName} Pack #1` : 'Your pack #1'}</b>
            <small>{cards ?? '?'} {cardsWord(cards)} a pack · {priceText || 'set a price'}</small>
          </span>
          <span className="mini-edition"><b>1</b>/{ofText}</span>
          <button type="button" className="mini-toggle" aria-expanded={previewOpen} aria-controls="print-preview" onClick={() => setPreviewOpen((o) => !o)}>
            {previewOpen ? 'Hide' : 'Show'}<span className="visually-hidden"> the full preview</span>
            <Chevron />
          </button>
        </div>
        <div id="print-preview" className={previewOpen ? 'full open' : 'full'}>
          <Print
            seed="new"
            className="pack-print"
            picture={packArt.url}
            alt={`The pack’s picture: a sealed wrapper with ${shownName ? `“${shownName}”` : 'the drop’s name'} on it and ${cards ?? 'its'} ${cardsWord(cards)}`}
            title={shownName ? `${shownName} Pack #1` : <span className="muted">Your pack #1</span>}
            subtitle={[`Sealed, ${cards ?? '?'} ${cardsWord(cards)}`, priceText || 'Set a price'].join(' · ')}
            number={1}
            of={ofText}
            over={busy ? (
              <span className="working-veil">
                <span>
                  <span className="spinner" aria-hidden="true" style={{ width: '1.6rem', height: '1.6rem' }} />
                  {progress[working]?.[0]}
                </span>
              </span>
            ) : undefined}
          />
          <p className="preview-note">The app draws the pack from its name and first designs. Every pack of the drop has this picture.</p>
          {oddsList}
        </div>
      </aside>
      ) : several ? (
      <aside className="flow-preview" aria-label="Preview of the NFTs">
        <div className="mini">
          <span className="mini-thumb">
            {/* eslint-disable-next-line @next/next/no-img-element */}
            {previewFile ? <img src={previewFile.url} alt="" /> : <WaitingArt seed="new" />}
          </span>
          <span className="mini-text">
            <b>{draft.pictures.length > 0 ? `${draft.pictures.length} ${draft.pictures.length === 1 ? 'picture' : 'pictures'}` : 'No pictures yet'}</b>
            <small>Drawn at random · {priceText || 'set a price'}</small>
          </span>
          <span className="mini-edition"><b>1</b>/{ofText}</span>
          <button type="button" className="mini-toggle" aria-expanded={previewOpen} aria-controls="print-preview" onClick={() => setPreviewOpen((o) => !o)}>
            {previewOpen ? 'Hide' : 'Show'}<span className="visually-hidden"> the full preview</span>
            <Chevron />
          </button>
        </div>
        <div id="print-preview" className={previewOpen ? 'full open' : 'full'}>
          <Print
            seed="new"
            picture={previewFile?.url}
            alt={previewPicture ? `The picture ${previewName}` : 'No picture yet'}
            title={previewPicture ? `${previewName} #1` : <span className="muted">Your pictures</span>}
            subtitle={[previewOdds && `${previewOdds} chance`, priceText || 'Set a price'].filter(Boolean).join(' · ')}
            number={1}
            of={ofText}
            over={busy ? (
              <span className="working-veil">
                <span>
                  <span className="spinner" aria-hidden="true" style={{ width: '1.6rem', height: '1.6rem' }} />
                  {progress[working]?.[0]}
                </span>
              </span>
            ) : undefined}
          />
          {oddsList}
        </div>
      </aside>
      ) : (
      <aside className="flow-preview" aria-label="Preview of the first NFT">
        <div className="mini">
          <span className="mini-thumb">
            {/* eslint-disable-next-line @next/next/no-img-element */}
            {picture ? <img src={picture.dataUrl} alt="" /> : <WaitingArt seed="new" />}
          </span>
          <span className="mini-text">
            <b>{shownName ? `${shownName} #1` : 'Your drop #1'}</b>
            <small>{priceText || 'Set a price'}</small>
          </span>
          <span className="mini-edition"><b>1</b>/{ofText}</span>
          <button type="button" className="mini-toggle" aria-expanded={previewOpen} aria-controls="print-preview" onClick={() => setPreviewOpen((o) => !o)}>
            {previewOpen ? 'Hide' : 'Show'}<span className="visually-hidden"> the full preview</span>
            <Chevron />
          </button>
        </div>
        <div id="print-preview" className={previewOpen ? 'full open' : 'full'}>
          <Print
            seed="new"
            picture={picture?.dataUrl}
            alt="The picture you chose"
            title={shownName ? `${shownName} #1` : <span className="muted">Your drop #1</span>}
            subtitle={priceText || 'Set a price'}
            number={1}
            of={ofText}
            over={busy ? (
              <span className="working-veil">
                <span>
                  <span className="spinner" aria-hidden="true" style={{ width: '1.6rem', height: '1.6rem' }} />
                  {PROGRESS[working]?.[0]}
                </span>
              </span>
            ) : undefined}
          />
          <p className="preview-note">This is how the first NFT of the drop will look.</p>
        </div>
      </aside>
      )}

      <div className="flow-step" ref={stepBox} key={step}>
        <div className="flow-head">
          <h2 ref={heading} tabIndex={-1}>
            <span className="flow-count" aria-hidden="true"><b>{step}</b>/5</span>
            <span className="visually-hidden">Step {step} of 5: </span>
            {STEPS[step - 1]}
          </h2>
          <p>
            {step === 1 && packs && 'Buyers get sealed packs. Opening one turns it into its cards, each drawn at random among these designs, weighted by what each has left.'}
            {step === 1 && !packs && (several ? 'Each NFT is one of these pictures, drawn at random when it is minted, among those with any left.' : 'Every NFT of the drop shows this picture, with its own number.')}
            {step === 2 && packs && 'The drop, its collection and its packs take this name. It and the description are shown in wallets and on the drop’s page.'}
            {step === 2 && !packs && (several ? 'The drop and its collection take this name. Both it and the description are shown in wallets and on the drop’s page.' : 'The name goes on every NFT, with its number. Both are shown in wallets and on the drop’s page.')}
            {step === 3 && packs && 'The drop sells this many packs, each at this price. Its designs’ supplies cover every card of every pack, exactly.'}
            {step === 3 && !packs && (several ? 'The drop mints as many as its pictures’ supplies add up to, and each one sells at this price.' : 'The drop never mints more than this, and each one sells at this price.')}
            {step === 4 && 'All optional. Without them, the drop sells at one price, pays your wallet alone, and is open from the moment it is created until the last one is minted.'}
            {step === 5 && (draft.opened ? (packs ? 'The drop is created. Its designs go in next, and it sells no packs until they are all in.' : 'The drop is created. Its pictures go in next, and it takes no mints until they are all in.') : 'Check it over. Once the drop is created, nobody can change any of this, you included.')}
          </p>
        </div>

        {step === 1 && (
          <div className="panel stack" style={gap('1.1rem')}>
            <fieldset className="kind">
              <legend className="visually-hidden">What the NFTs show</legend>
              <label className={draft.kind === 'one' ? 'kind-option on' : 'kind-option'}>
                <input type="radio" name="kind" value="one" checked={draft.kind === 'one'} onChange={() => void setKind('one')} />
                <span><b>One picture</b><small>Every NFT shows it, numbered 1, 2, 3…</small></span>
              </label>
              <label className={draft.kind === 'several' ? 'kind-option on' : 'kind-option'}>
                <input type="radio" name="kind" value="several" checked={draft.kind === 'several'} onChange={() => void setKind('several')} />
                <span><b>Several, drawn at random</b><small>Up to {MAX_PICTURES}, each with its own name and supply.</small></span>
              </label>
              <label className={draft.kind === 'packs' ? 'kind-option on' : 'kind-option'}>
                <input type="radio" name="kind" value="packs" checked={draft.kind === 'packs'} onChange={() => void setKind('packs')} />
                <span><b>Packs</b><small>Sealed packs of 1 to {MAX_CARDS} cards, drawn from up to {MAX_PICTURES} designs when opened.</small></span>
              </label>
            </fieldset>
            {packs && (
              <div className="field">
                <span className="label" id="cards-label">Cards in a pack</span>
                <div className="picks cards-picks" role="group" aria-labelledby="cards-label">
                  {CARD_PICKS.map((n) => (
                    <button key={n} type="button" aria-pressed={draft.cards === n} onClick={() => update({ cards: n })}>{n}</button>
                  ))}
                </div>
                <small>Every pack of the drop opens into this many cards. Whoever opens one pays for its cards, about 0.002 SOL each on devnet.</small>
              </div>
            )}
            {several ? (
              <PicturesEditor
                packs={packs}
                pictures={draft.pictures}
                files={files}
                description={draft.description}
                tried={tried === 1}
                adding={adding}
                addProblem={addProblem}
                add={(list) => void addFiles(list)}
                change={(pictures) => update({ pictures })}
              />
            ) : (<>
            <label
              className={`picker${dragging ? ' dragging' : ''}${picture ? ' has' : ''}`}
              onDragOver={(e) => { e.preventDefault(); setDragging(true); }}
              onDragLeave={() => setDragging(false)}
              onDrop={(e) => { e.preventDefault(); setDragging(false); void choose(e.dataTransfer.files?.[0]); }}
            >
              <span className="picker-art" aria-hidden="true">
                {/* eslint-disable-next-line @next/next/no-img-element */}
                {picture ? <img src={picture.dataUrl} alt="" /> : <Image />}
              </span>
              <span className="picker-text">
                <b>{reading ? 'Getting the picture ready…' : picture ? 'Choose another picture' : 'Choose a picture'}</b>
                <small>PNG, JPEG, WebP or GIF.<span className="hover-only"> Or drop one here.</span></small>
              </span>
              <input
                className="visually-hidden"
                type="file"
                accept="image/png,image/jpeg,image/webp,image/gif"
                aria-invalid={tried === 1 && !picture}
                aria-describedby="picture-about"
                onChange={(e) => { void choose(e.target.files?.[0]); e.target.value = ''; }}
              />
            </label>
            <p className="muted small" id="picture-about">
              {picture ? `Stored as ${picture.width} × ${picture.height}, ${Math.ceil(picture.blob.size / 1024)} KB. ` : ''}
              Pictures are kept under 100 KB so that storing them is free; a larger one is made smaller for you.
            </p>
            {pictureProblem && <p className="note bad" role="alert"><Alert /> <span>{pictureProblem}</span></p>}
            </>)}
          </div>
        )}

        {step === 2 && (
          <div className="panel stack" style={gap('1.4rem')}>
            <label className="field">
              <span>Name</span>
              <input
                type="text" value={draft.name} onChange={(e) => update({ name: e.target.value })} placeholder="Lean Ape" maxLength={40}
                aria-invalid={shown(2, problems.name, !!draft.name)} autoComplete="off"
              />
              <small>
                {shown(2, problems.name, !!draft.name) ? <span className="problem">{problems.name}</span>
                  : packs ? `The packs will be “${shownName || 'Name'} Pack #1”, “${shownName || 'Name'} Pack #2”, and so on. Each card is named after its design and its number among all the cards: “${draft.pictures[0]?.name.trim() || 'Ace'} #1”.`
                  : several ? `Its NFTs are named after their pictures, with their number: “${draft.pictures[0]?.name.trim() || 'Gold'} #1”, “${draft.pictures[1]?.name.trim() || draft.pictures[0]?.name.trim() || 'Gold'} #2”, and so on.`
                  : shownName ? `The NFTs will be “${shownName} #1”, “${shownName} #2”, and so on.`
                  : 'The NFTs are named with this and their number.'}
              </small>
            </label>
            <label className="field">
              <span>Description</span>
              <textarea value={draft.description} onChange={(e) => update({ description: e.target.value })} maxLength={600} />
              <small>Optional. Shown on the drop’s page and in wallets.</small>
            </label>
          </div>
        )}

        {step === 3 && (
          <div className="panel">
            <div className="pair">
              {packs ? (
                <div className="field">
                  <label>
                    <span className="label">How many packs</span>
                    <input type="text" inputMode="numeric" value={draft.supply} onChange={(e) => update({ supply: e.target.value.trim() })} aria-invalid={!!problems.supply} aria-describedby="packs-sum" />
                  </label>
                  <p className={`packs-sum${problems.supply ? ' off' : ''}`} id="packs-sum">
                    <span><b>{ofText}</b> {packCount === 1n ? 'pack' : 'packs'} × <b>{cards ?? '?'}</b> {cardsWord(cards)} = <b>{cardsNeeded !== undefined ? cardsNeeded.toLocaleString('en') : '?'}</b> cards</span>
                    <span>The designs’ supplies add up to <b>{sumText}</b>{!problems.supply && total !== undefined && <> <Check /><span className="visually-hidden">, which matches</span></>}</span>
                  </p>
                  <small>
                    {problems.supply ? <span className="problem">{problems.supply} </span> : 'Every card of every pack has a design: the supplies add up to the packs times their cards. '}
                    {problems.supply && total !== undefined && cards && total % BigInt(cards) === 0n && total > 0n && (
                      <><button type="button" className="linkish" onClick={() => update({ supply: (total / BigInt(cards)).toString() })}>Make it {(total / BigInt(cards)).toLocaleString('en')} {total / BigInt(cards) === 1n ? 'pack' : 'packs'}</button> or </>
                    )}
                    <button type="button" className="linkish" onClick={() => go(1)}>change the supplies</button>
                  </small>
                </div>
              ) : several ? (
                <div className="field">
                  <span className="label" id="total-label">How many</span>
                  <p className="total" aria-labelledby="total-label"><b>{ofText}</b> <span>in all</span></p>
                  <small>
                    {problems.supply ? <span className="problem">{problems.supply}</span> : <>The sum of the {draft.pictures.length} pictures’ supplies. </>}
                    <button type="button" className="linkish" onClick={() => go(1)}>Change the supplies</button>
                  </small>
                </div>
              ) : (
              <div className="field">
                <label>
                  <span className="label">How many</span>
                  <input type="text" inputMode="numeric" value={draft.supply} onChange={(e) => update({ supply: e.target.value.trim() })} aria-invalid={!!problems.supply} />
                </label>
                <div className="picks" role="group" aria-label="Common sizes">
                  {SUPPLY_PICKS.map((n) => (
                    <button key={n} type="button" aria-pressed={draft.supply === n} onClick={() => update({ supply: n })}>{Number(n).toLocaleString('en')}</button>
                  ))}
                </div>
                <small>{problems.supply ? <span className="problem">{problems.supply}</span> : 'The drop never mints more than this.'}</small>
              </div>
              )}
              <div className="field">
                <label>
                  <span className="label">Price of one, in SOL</span>
                  <span className="with-unit">
                    <input type="text" inputMode="decimal" value={draft.price} onChange={(e) => update({ price: e.target.value })} aria-invalid={!!problems.price} />
                    <em>SOL</em>
                  </span>
                </label>
                <div className="picks" role="group" aria-label="Common prices">
                  {PRICE_PICKS.map(([v, label]) => (
                    <button key={v} type="button" aria-pressed={lamports !== undefined && lamports === lamportsFromSol(v)} onClick={() => update({ price: v })}>{label}</button>
                  ))}
                </div>
                <small>{problems.price ? <span className="problem">{problems.price}</span> : 'Paid straight to your wallet at each mint.'}</small>
              </div>
            </div>
          </div>
        )}

        {step === 4 && (
          <div className="extras">
            <details className="panel more" open={open.split || !!problems.split} onToggle={(e) => { const o = (e.currentTarget as HTMLDetailsElement).open; setOpen((s) => ({ ...s, split: o })); }}>
              <summary>
                <span>
                  <h3>Split the price</h3>
                  <span className="hint">{draft.split.length ? `${draft.split.length + 1} wallets, you ${yourShare}%` : 'Up to three more wallets, each with a share'}</span>
                </span>
                <Chevron />
              </summary>
              <div className="more-body stack" style={gap('1.2rem')}>
                <p className="muted small">Each mint pays every wallet its share at once, and you what is left. A split cannot be changed after the drop is created.</p>
                {draft.split.map((row, i) => (
                  <div className="pair" key={i}>
                    <label className="field">
                      <span>Wallet {i + 2}</span>
                      <input type="text" value={row.address} placeholder="A Solana address" spellCheck={false} autoComplete="off"
                        aria-invalid={(tried === 4 || !!row.address.trim()) && (!isAddress(row.address.trim()) || row.address.trim() === me)}
                        onChange={(e) => setRow('split', i, { address: e.target.value })} />
                    </label>
                    <div className="field">
                      <label>
                        <span className="label">Its share</span>
                        <span className="with-unit">
                          <input type="text" inputMode="numeric" value={row.share} aria-invalid={!/^\d+$/.test(row.share) || Number(row.share) < 1}
                            onChange={(e) => setRow('split', i, { share: e.target.value.trim() })} />
                          <em>%</em>
                        </span>
                      </label>
                      <small><button type="button" className="linkish" onClick={() => update({ split: draft.split.filter((_, j) => j !== i) })}>Remove this wallet</button></small>
                    </div>
                  </div>
                ))}
                {draft.split.length < MAX_TREASURIES - 1 && (
                  <p><button type="button" className="button small quiet" onClick={() => { update({ split: [...draft.split, { address: '', share: '10' }] }); setOpen((s) => ({ ...s, split: true })); }}>Add a wallet</button></p>
                )}
                {draft.split.length > 0 && (problems.split ? <p className="problem">{problems.split}</p> : <p>You get <b>{yourShare}%</b>, and what rounding leaves.</p>)}
              </div>
            </details>

            <details className="panel more" open={open.phases || !!problems.phases} onToggle={(e) => { const o = (e.currentTarget as HTMLDetailsElement).open; setOpen((s) => ({ ...s, phases: o })); }}>
              <summary>
                <span>
                  <h3>Sell in phases</h3>
                  <span className="hint">{draft.phases.length ? `${draft.phases.length + 1} phases` : 'Up to two later phases, each at its own price'}</span>
                </span>
                <Chevron />
              </summary>
              <div className="more-body stack" style={gap('1.2rem')}>
                <p className="muted small">
                  The first phase sells at the price you set, from the drop’s start. Each later phase begins at its time, at
                  its own price, and lasts until the next begins or the drop ends. Phases cannot be changed after the drop is created.
                </p>
                {draft.phases.map((phase, i) => (
                  <div className="pair" key={i}>
                    <label className="field">
                      <span>Phase {i + 2} starts</span>
                      <input type="datetime-local" value={phase.start} aria-invalid={tried === 4 && !phase.start} onChange={(e) => setRow('phases', i, { start: e.target.value })} />
                    </label>
                    <div className="field">
                      <label>
                        <span className="label">Its price of one</span>
                        <span className="with-unit">
                          <input type="text" inputMode="decimal" value={phase.price} aria-invalid={lamportsFromSol(phase.price) === undefined}
                            onChange={(e) => setRow('phases', i, { price: e.target.value })} />
                          <em>SOL</em>
                        </span>
                      </label>
                      <small><button type="button" className="linkish" onClick={() => update({ phases: draft.phases.filter((_, j) => j !== i) })}>Remove this phase</button></small>
                    </div>
                  </div>
                ))}
                {draft.phases.length < MAX_PHASES - 1 && (
                  <p><button type="button" className="button small quiet" onClick={() => { update({ phases: [...draft.phases, { start: '', price: draft.price }] }); setOpen((s) => ({ ...s, phases: true })); }}>Add a phase</button></p>
                )}
                {problems.phases && <p className="problem">{problems.phases}</p>}
              </div>
            </details>

            <details className="panel more" open={open.limits || !!problems.perWallet || !!problems.dates} onToggle={(e) => { const o = (e.currentTarget as HTMLDetailsElement).open; setOpen((s) => ({ ...s, limits: o })); }}>
              <summary>
                <span>
                  <h3>Limits</h3>
                  <span className="hint">{limitsSet ? `${limitsSet} set` : 'A most per wallet, a start, an end'}</span>
                </span>
                <Chevron />
              </summary>
              <div className="more-body stack" style={gap('1.4rem')}>
                <label className="field">
                  <span>Most one wallet may mint</span>
                  <input type="text" inputMode="numeric" value={draft.perWallet} onChange={(e) => update({ perWallet: e.target.value.trim() })} placeholder="No limit" aria-invalid={!!problems.perWallet} />
                  {problems.perWallet && <small className="problem">{problems.perWallet}</small>}
                </label>
                <div className="pair">
                  <label className="field">
                    <span>Minting starts</span>
                    <input type="datetime-local" value={draft.start} onChange={(e) => update({ start: e.target.value })} />
                    <small>Empty: right away. In your own time zone.</small>
                  </label>
                  <label className="field">
                    <span>Minting ends</span>
                    <input type="datetime-local" value={draft.stop} onChange={(e) => update({ stop: e.target.value })} aria-invalid={!!problems.dates} />
                    <small>Empty: when the last one is minted.</small>
                  </label>
                </div>
                {problems.dates && <p className="problem">{problems.dates}</p>}
              </div>
            </details>
          </div>
        )}

        {step === 5 && (
          <div className="stack" style={gap('1rem')}>
            <div className="panel">
              <Review draft={draft} picture={picture} files={files} packArt={packArt.url} problems={problems} me={me} cost={cost} edit={draft.opened ? undefined : go} locked={locked} />
            </div>
            {draft.opened && !busy && (
              <section className="panel opened" aria-labelledby="opened-title">
                <h3 id="opened-title">The drop is created; its {packs ? 'designs' : 'pictures'} are not all in yet</h3>
                <p>
                  {openedPics ? <><b>{openedPics.loaded} of {openedPics.count}</b> {packs ? 'designs' : 'pictures'} are loaded. </> : openedPics === null ? '' : 'Reading how far loading got… '}
                  The drop takes no {packs ? 'sales' : 'mints'} until every {packs ? 'design' : 'picture'} is in. Nothing is stored again: the wallet that created the
                  drop only approves the rest of the pictures{openedPics && openedPics.count - openedPics.loaded > 25 ? ', a batch at a time' : ''}.
                </p>
                <p><a href={`/d/${draft.opened.drop}`}>Open the drop’s page</a>, where loading can be finished too.</p>
              </section>
            )}
            <section className="panel wallet-step" aria-labelledby="wallet-title">
              <h3 id="wallet-title">{draft.opened ? 'The wallet that created it' : 'The wallet that creates it'}</h3>
              {connected ? (
                <div className="stack" style={gap('0.6rem')}>
                  <p className="wallet-line">
                    <span className="avatar" style={avatarStyle(connected.account.address)} />
                    <span className="address">{connected.account.address}</span>
                  </p>
                  {!draft.opened && <p className="muted small">
                    It pays about {sol(cost)} SOL to create the drop
                    {lamports ? `, and receives ${draft.split.length && !problems.split ? `${yourShare}% of ` : ''}the price of every ${packs ? 'pack sold' : 'mint'}` : ''}.{' '}
                    {balance === 'checking' ? 'Checking what it holds…' : balance && balance.of === me ? `It holds ${sol((balance.held / 100_000n) * 100_000n)} devnet SOL.` : ''}
                    {several && ` Then it approves the ${packs ? 'designs' : 'pictures'} going into the drop: ${Math.ceil(Math.max(1, draft.pictures.length) / 25) === 1 && draft.pictures.length <= 25 ? 'one more transaction' : 'a few more transactions, or one approval for them all if the wallet can'}.`}
                  </p>}
                  {lowBalance && (
                    <div className="note bad">
                      <Alert />
                      <span>
                        That is not enough: creating this drop needs about {sol(about(lowBalance.needed))} SOL. The faucet
                        at <a href="https://faucet.solana.com" target="_blank" rel="noreferrer">faucet.solana.com</a> gives devnet SOL away.{' '}
                        <button type="button" className="linkish" onClick={() => setBalanceTick((t) => t + 1)}>Check again</button>
                      </span>
                    </div>
                  )}
                </div>
              ) : (
                <ConnectWallet />
              )}
            </section>
            {!draft.opened && <p className="note mark">
              <Info />
              <span>
                Creating the drop stores its {packs ? 'designs, their names, the pack’s picture' : several ? 'pictures, their names' : 'picture, name'} and description on Arweave, where they are public and cannot be
                removed.{' '}
                {packs
                  ? <strong>You will never control this drop’s collection. Nobody can ever change a pack or a card, not you and not anyone else, so every pack can always be opened.</strong>
                  : 'When the drop is over (sold out, or past its end) you can take control of its collection.'}
              </span>
            </p>}
            {failure && (
              <p className="note bad" role="alert">
                <Alert />
                <span>
                  {draft.opened ? 'Loading stopped. ' : 'The drop was not created. '}{failure}
                  {draft.opened
                    ? ` The ${packs ? 'designs' : 'pictures'} loaded so far stay in. Finish loading below, or from the drop’s page.`
                    : several
                      ? Object.keys(draft.stored.images ?? {}).length > 0 && ' What is stored already stays stored, so trying again does not store it a second time.'
                      : draft.stored.image?.for === (picture && fingerprint(picture.dataUrl)) && ' The picture is stored already, so trying again does not store it a second time.'}
                </span>
              </p>
            )}
          </div>
        )}
      </div>

      <div className="flow-actions">
        {busy || working === progress.length - 1 ? (
          <ol className="progress" aria-live="polite">
            {progress.map(([label, where], i) => (
              <li key={label} className={i < working ? 'done' : i === working ? 'doing' : ''}>
                <span className="dot">{i < working ? <Check /> : i === working ? <span className="spinner" aria-hidden="true" /> : null}</span>
                {label}
                <em>{doingText(i, where)}</em>
              </li>
            ))}
          </ol>
        ) : (
          <>
            <p className={`flow-why${tried === step && why ? ' problem' : ''}`} id="next-why" aria-live="polite">{why}</p>
            <div className="flow-buttons">
              {step > 1 && !draft.opened && <button type="button" className="button quiet" onClick={() => go(step - 1)}>Back</button>}
              <button
                type="submit"
                className={`button${step === 5 ? ' big' : ''}`}
                aria-disabled={blocked}
                aria-describedby={why ? 'next-why' : undefined}
              >
                {nextLabel}
              </button>
            </div>
          </>
        )}
      </div>

      <div className="draft-line">
        {keepProblem && <p className="note"><Info /> <span>{keepProblem}</span></p>}
        <p role="status" className="visually-hidden">{said}</p>
        {!isBlank(draft, picture) && !busy && (
          confirmDiscard ? (
            <p>
              <span>
                {draft.opened
                  ? 'Discard this draft? The drop stays created, and its loading can be finished from its page in this browser.'
                  : `Discard this draft${several ? (draft.pictures.length ? ', pictures included' : '') : picture ? ', picture included' : ''}? It cannot be brought back.`}
              </span>{' '}
              <button type="button" className="linkish danger" onClick={discard}>Discard the draft</button>{' '}
              <button type="button" className="linkish" onClick={() => setConfirmDiscard(false)}>Keep it</button>
            </p>
          ) : (
            <p>
              <span>
                {draft.opened
                  ? 'This browser keeps the drop’s pictures until they are all loaded.'
                  : 'Your draft is kept in this browser until you create the drop. Nothing is sent before then.'}
              </span>{' '}
              <button type="button" className="linkish" onClick={() => setConfirmDiscard(true)}>Start over</button>
            </p>
          )
        )}
      </div>
    </form>
  );
}

/** The wallets this browser has, to connect one at the review. */
function ConnectWallet() {
  const client = useClient<AppClient>();
  const ready = useIsWalletReady(client);
  const wallets = useWallets(client);
  const { dispatch: connect, isRunning, error } = useConnect(client);
  const [mounted, setMounted] = useState(false);
  useEffect(() => setMounted(true), []);

  if (!mounted || !ready) return <p className="muted small"><span className="spinner" aria-hidden="true" /> Looking for wallets in this browser…</p>;
  if (wallets.length === 0) {
    return (
      <p className="muted small">
        No Solana wallet was found in this browser. Install one (Phantom, Solflare and Backpack all work), set it to
        devnet, and reload this page: your draft stays.
      </p>
    );
  }
  return (
    <div className="stack" style={gap('0.75rem')}>
      <p className="muted small">It pays the small cost of creating the drop and receives the price of every mint. Nothing is signed until you create the drop.</p>
      <div className="wallet-choices">
        {wallets.map((wallet, i) => (
          <button key={wallet.name} type="button" className={i === 0 ? 'button' : 'button quiet'} disabled={isRunning} onClick={() => connect(wallet)}>
            {/* eslint-disable-next-line @next/next/no-img-element */}
            {wallet.icon && <img src={wallet.icon} alt="" />}
            {isRunning ? 'Connecting…' : `Connect ${wallet.name}`}
          </button>
        ))}
      </div>
      {!!error && <p className="note bad" role="alert"><Alert /> <span>The wallet did not connect. Try again, or choose another wallet.</span></p>}
    </div>
  );
}
