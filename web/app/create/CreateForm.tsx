'use client';

import { type CSSProperties, useEffect, useRef, useState } from 'react';
import { useRouter } from 'next/navigation';
import { type Address, generateKeyPairSigner, isAddress } from '@solana/kit';
import { useConnect, useConnectedWallet, useIsWalletReady, useWallets } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { avatarStyle, WaitingArt } from '@/components/Art';
import { Alert, Check, Chevron, Image, Info } from '@/components/Icons';
import { Print } from '@/components/Print';
import { balanceOf, explain, rentFor, requireBalance } from '@/lib/chain';
import { PROGRAM } from '@/lib/config';
import { lamportsFromSol, secondsFromLocal, sol } from '@/lib/format';
import { fitPicture } from '@/lib/image';
import { DROP_SIZE, MAX_PHASES, MAX_TREASURIES, openDropInstructions, programError } from '@/lib/lean-drop';
import { type Uploader, dropMetadata, makeUploader, uriPrefixFor } from '@/lib/storage';
import {
  type Draft, type KeptPicture, EMPTY, STEPS, clearDraft, dataUrlOf, fingerprint, firstUndone, hasExtras, isBlank,
  loadDraft, loadPicture, problemsOf, saveDraft, savePicture, stepProblem,
} from './draft';
import { Review } from './Review';
import { StepIndicator } from './StepIndicator';

const PROGRESS = [
  ['Store the picture', 'on Arweave'],
  ['Store the description', 'on Arweave'],
  ['Approve in your wallet', 'one transaction'],
  ['Open the drop', 'on devnet'],
] as const;

const SUPPLY_PICKS = ['10', '100', '1000'];
const PRICE_PICKS = [['0', 'Free'], ['0.01', '0.01'], ['0.1', '0.1']] as const;

/** The rent-exempt minimum for an account of `bytes`, as every cluster works it out today: what is
 * shown before the wallet is connected. The check before creating asks the cluster itself. */
const localRent = (bytes: bigint) => (128n + bytes) * 6960n;
/** The drop's account, its collection's (about 0.0016 SOL) and the fee. */
const costWith = (dropRent: bigint) => dropRent + 2_000_000n;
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
  const problems = problemsOf(draft, picture, me);
  const problem = stepProblem(step, problems);
  const update = (patch: Partial<Draft>) => setDraft((d) => ({ ...d, ...patch }));

  // the draft kept in this browser comes back, on the step it was left on (or the first one not done)
  useEffect(() => {
    let live = true;
    void (async () => {
      const kept = loadDraft();
      const pic = await loadPicture();
      if (!live) return;
      if (kept) {
        const back = Math.min(kept.step, firstUndone(problemsOf(kept, pic)));
        setDraft({ ...kept, step: back });
        if (!pic && kept.reached > 1) setKeepProblem('The picture was not kept in this browser. Choose it again.');
        setOpen({ split: kept.split.length > 0, phases: kept.phases.length > 0, limits: !!(kept.perWallet || kept.start || kept.stop) });
      }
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
  useEffect(() => {
    if (step !== 5 || !me) return;
    let live = true;
    setBalance('checking');
    void Promise.all([balanceOf(client, me as Address), rentFor(client, DROP_SIZE)])
      .then(([held, rent]) => { if (live) setBalance({ of: me, held, needed: costWith(rent) }); })
      .catch(() => { if (live) setBalance(undefined); });
    return () => { live = false; };
  }, [step, me, client, balanceTick]);

  const lowBalance = balance && balance !== 'checking' && balance.of === me && balance.held < balance.needed ? balance : undefined;

  // what keeps the step's main button from going on, said beside it
  const why = step === 5 && !problem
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

  const stepDone = (s: number) => s < 5 && s < draft.reached && !stepProblem(s, problems);
  const canGo = (s: number) => !busy && s <= draft.reached && [1, 2, 3, 4].filter((t) => t < s).every((t) => !stepProblem(t, problems));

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
    if (step === 5) return void create();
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

  function discard() {
    clearDraft();
    setDraft(EMPTY);
    setPicture(undefined);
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
      await client.sendTransaction(instructions);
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

  // ---------------------------------------------------------------- what the steps show

  const name = draft.name.trim();
  const shownName = name && !problems.name ? name : '';
  const lamports = lamportsFromSol(draft.price);
  const priceText = lamports === undefined ? '' : lamports === 0n ? 'Free' : `${sol(lamports)} SOL`;
  const ofText = problems.supply ? '?' : BigInt(draft.supply).toLocaleString('en');
  const yourShare = 100 - draft.split.reduce((n, r) => n + (Number(r.share) || 0), 0);
  const limitsSet = [draft.perWallet, draft.start, draft.stop].filter(Boolean).length;
  const cost = about(balance && balance !== 'checking' ? balance.needed : costWith(localRent(DROP_SIZE)));
  const shown = (s: number, p: string, filled: boolean) => !!p && (filled || tried === s);
  const setRow = <K extends 'split' | 'phases'>(key: K, i: number, patch: Partial<Draft[K][number]>) =>
    setDraft((d) => ({ ...d, [key]: (d[key] as Draft[K][number][]).map((r, j) => (j === i ? { ...r, ...patch } : r)) }));

  const nextLabel =
    step === 5 ? 'Create the drop'
    : draft.reached === 5 ? 'Return to the review'
    : step === 4 ? (hasExtras(draft) ? 'Next: review' : 'Skip the extras')
    : `Next: ${STEPS[step]!.toLowerCase()}`;

  if (!restored) return <div className="flow-loading" aria-busy="true"><span className="spinner" aria-hidden="true" /> Opening your draft…</div>;

  return (
    <form className="flow" ref={flow} noValidate onSubmit={(e) => { e.preventDefault(); next(); }}>
      <StepIndicator step={step} done={stepDone} canGo={canGo} wrong={(s) => s < 5 && s < draft.reached && !!stepProblem(s, problems)} go={go} />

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

      <div className="flow-step" ref={stepBox} key={step}>
        <div className="flow-head">
          <h2 ref={heading} tabIndex={-1}>
            <span className="flow-count" aria-hidden="true"><b>{step}</b>/5</span>
            <span className="visually-hidden">Step {step} of 5: </span>
            {STEPS[step - 1]}
          </h2>
          <p>
            {step === 1 && 'Every NFT of the drop shows this picture, with its own number.'}
            {step === 2 && 'The name goes on every NFT, with its number. Both are shown in wallets and on the drop’s page.'}
            {step === 3 && 'The drop never mints more than this, and each one sells at this price.'}
            {step === 4 && 'All optional. Without them, the drop sells at one price, pays your wallet alone, and is open from the moment it is created until the last one is minted.'}
            {step === 5 && 'Check it over. Once the drop is created, nobody can change any of this, you included.'}
          </p>
        </div>

        {step === 1 && (
          <div className="panel stack" style={gap('1rem')}>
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
              <Review draft={draft} picture={picture} problems={problems} me={me} cost={cost} edit={go} locked={busy} />
            </div>
            <section className="panel wallet-step" aria-labelledby="wallet-title">
              <h3 id="wallet-title">The wallet that creates it</h3>
              {connected ? (
                <div className="stack" style={gap('0.6rem')}>
                  <p className="wallet-line">
                    <span className="avatar" style={avatarStyle(connected.account.address)} />
                    <span className="address">{connected.account.address}</span>
                  </p>
                  <p className="muted small">
                    It pays about {sol(cost)} SOL to create the drop
                    {lamports ? `, and receives ${draft.split.length && !problems.split ? `${yourShare}% of ` : ''}the price of every mint` : ''}.{' '}
                    {balance === 'checking' ? 'Checking what it holds…' : balance && balance.of === me ? `It holds ${sol((balance.held / 100_000n) * 100_000n)} devnet SOL.` : ''}
                  </p>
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
            <p className="note mark">
              <Info />
              <span>
                Creating the drop stores its picture, name and description on Arweave, where they are public and cannot be
                removed. When the drop is over (sold out, or past its end) you can take control of its collection.
              </span>
            </p>
            {failure && (
              <p className="note bad" role="alert">
                <Alert />
                <span>
                  The drop was not created. {failure}
                  {draft.stored.image?.for === (picture && fingerprint(picture.dataUrl)) && ' The picture is stored already, so trying again does not store it a second time.'}
                </span>
              </p>
            )}
          </div>
        )}
      </div>

      <div className="flow-actions">
        {busy || working === 3 ? (
          <ol className="progress" aria-live="polite">
            {PROGRESS.map(([label, where], i) => (
              <li key={label} className={i < working ? 'done' : i === working ? 'doing' : ''}>
                <span className="dot">{i < working ? <Check /> : i === working ? <span className="spinner" aria-hidden="true" /> : null}</span>
                {label}
                <em>{i === working && i === 2 ? 'check your wallet' : where}</em>
              </li>
            ))}
          </ol>
        ) : (
          <>
            <p className={`flow-why${tried === step && why ? ' problem' : ''}`} id="next-why" aria-live="polite">{why}</p>
            <div className="flow-buttons">
              {step > 1 && <button type="button" className="button quiet" onClick={() => go(step - 1)}>Back</button>}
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
              <span>Discard this draft{picture ? ', picture included' : ''}? It cannot be brought back.</span>{' '}
              <button type="button" className="linkish danger" onClick={discard}>Discard the draft</button>{' '}
              <button type="button" className="linkish" onClick={() => setConfirmDiscard(false)}>Keep it</button>
            </p>
          ) : (
            <p>
              <span>Your draft is kept in this browser until you create the drop. Nothing is sent before then.</span>{' '}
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
