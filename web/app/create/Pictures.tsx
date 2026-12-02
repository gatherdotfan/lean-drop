'use client';

import { useState } from 'react';
import { Alert, ArrowDown, ArrowUp, Cross, Image } from '@/components/Icons';
import { MAX_PICTURES } from '@/lib/lean-drop';
import { FREE_KEY_BYTES } from '@/lib/storage';
import { type DraftPicture, type ShownPicture, megabytes, oddsText, pictureProblems, storageOf, supplyOf, totalOf } from './draft';

type Props = {
  pictures: DraftPicture[];
  files: Map<string, ShownPicture>;
  description: string;
  /** Whether Next was pressed with something wrong: every problem is shown then. */
  tried: boolean;
  /** How many files are being made ready, if any. */
  adding: number;
  change: (pictures: DraftPicture[]) => void;
  add: (files: File[]) => void;
  /** A problem with the files last added, to say. */
  addProblem: string;
  /** A drop of packs: the pictures are its card designs. */
  packs?: boolean;
};

/** The pictures of a drop of several: added several at a time, each with its name and supply, its
 * odds beside it, moved up or down, and removed (with an undo). */
export function PicturesEditor({ pictures, files, description, tried, adding, change, add, addProblem, packs = false }: Props) {
  const noun = packs ? 'design' : 'picture';
  const Noun = packs ? 'Design' : 'Picture';
  const [dragging, setDragging] = useState(false);
  const [removed, setRemoved] = useState<{ picture: DraftPicture; at: number }>();
  const [same, setSame] = useState('');
  const [said, setSaid] = useState('');
  const problems = pictureProblems({ pictures } as never, files);
  const total = totalOf(pictures);
  const room = MAX_PICTURES - pictures.length;
  const bytes = storageOf(pictures, files, description, packs);

  const set = (id: string, patch: Partial<DraftPicture>) => change(pictures.map((p) => (p.id === id ? { ...p, ...patch } : p)));
  const move = (at: number, by: number) => {
    const to = at + by;
    if (to < 0 || to >= pictures.length) return;
    const next = pictures.slice();
    [next[at], next[to]] = [next[to]!, next[at]!];
    change(next);
    setSaid(`${pictures[at]!.name || `${Noun} ${at + 1}`} moved to place ${to + 1} of ${pictures.length}.`);
    // the same button keeps the focus, on the row that moved
    requestAnimationFrame(() => document.getElementById(`pic-${pictures[at]!.id}-${by < 0 ? 'up' : 'down'}`)?.focus());
  };
  const remove = (at: number) => {
    const picture = pictures[at]!;
    change(pictures.filter((_, i) => i !== at));
    setRemoved({ picture, at });
    setSaid(`${picture.name || `${Noun} ${at + 1}`} removed.`);
  };
  const undo = () => {
    if (!removed) return;
    const next = pictures.slice();
    next.splice(Math.min(removed.at, next.length), 0, removed.picture);
    change(next);
    setSaid(`${removed.picture.name || `The ${noun}`} is back.`);
    setRemoved(undefined);
  };
  const setAll = () => {
    if (supplyOf(same) === undefined) return;
    change(pictures.map((p) => ({ ...p, supply: same })));
    setSaid(`Every ${noun} now has a supply of ${same}.`);
  };
  const choose = (list: FileList | null | undefined) => {
    const all = Array.from(list ?? []).filter((f) => f.type.startsWith('image/') || /\.(png|jpe?g|webp|gif)$/i.test(f.name));
    if (all.length) add(all);
  };

  return (
    <div className="stack" style={{ '--gap': '1rem' } as React.CSSProperties}>
      {pictures.length > 0 && (
        <div className="pics-head">
          <p>
            <b>{pictures.length} {pictures.length === 1 ? noun : `${noun}s`}</b>
            {total !== undefined && <>, <b>{total.toLocaleString('en')}</b> {packs ? 'cards' : 'NFTs'} in all</>}
          </p>
          <p className={bytes > FREE_KEY_BYTES ? 'problem' : 'muted'}>{megabytes(bytes)} of {megabytes(FREE_KEY_BYTES)} free storage</p>
        </div>
      )}

      {pictures.length > 0 && (
        <div className="pics-cols" aria-hidden="true"><span>Name</span><span>How many</span><span>Chance</span></div>
      )}
      {pictures.length > 0 && (
        <ol className="pics" aria-label={packs ? 'The card designs' : 'The pictures'}>
          {pictures.map((p, i) => {
            const file = files.get(p.id);
            const problem = problems.get(p.id);
            const supply = supplyOf(p.supply);
            const label = p.name.trim() || `${noun} ${i + 1}`;
            const showName = !!problem?.name && (tried || !!p.name.trim() || problem.name !== 'Give it a name.');
            const showSupply = !!problem?.supply && (tried || p.supply !== '');
            return (
              <li key={p.id} className={problem && (tried || showName || showSupply || problem.file) ? 'pic has-problem' : 'pic'}>
                <span className="pic-number" aria-hidden="true">{i + 1}</span>
                <span className="pic-thumb">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  {file ? <img src={file.url} alt="" /> : <Alert />}
                </span>
                <div className="pic-fields">
                  <label className="field pic-name">
                    <span className="visually-hidden">Name of {noun} {i + 1}</span>
                    <input
                      type="text" value={p.name} placeholder="Its name" autoComplete="off" spellCheck={false}
                      aria-invalid={showName} aria-describedby={showName ? `pic-${p.id}-why` : undefined}
                      onChange={(e) => set(p.id, { name: e.target.value })}
                    />
                  </label>
                  <label className="field pic-supply">
                    <span className="pic-supply-label">How many<span className="visually-hidden"> of {label}</span></span>
                    <input
                      type="text" inputMode="numeric" value={p.supply} autoComplete="off"
                      aria-invalid={showSupply} aria-describedby={`pic-${p.id}-odds${showSupply ? ` pic-${p.id}-why` : ''}`}
                      onChange={(e) => set(p.id, { supply: e.target.value.trim() })}
                    />
                  </label>
                  <span className="pic-odds" id={`pic-${p.id}-odds`}>
                    {supply !== undefined && total ? <><b>{oddsText(supply, total)}</b><span className="visually-hidden"> chance for each {packs ? 'card' : 'NFT'}</span></> : <span className="muted">?</span>}
                  </span>
                  {(showName || showSupply || problem?.file) && (
                    <small className="problem pic-why" id={`pic-${p.id}-why`}>
                      {problem?.file ?? [showName && problem?.name, showSupply && problem?.supply && `How many: ${problem.supply.toLowerCase()}`].filter(Boolean).join(' ')}
                    </small>
                  )}
                </div>
                <div className="pic-tools">
                  <button type="button" id={`pic-${p.id}-up`} className="icon-button" disabled={i === 0} aria-label={`Move ${label} up`} onClick={() => move(i, -1)}><ArrowUp /></button>
                  <button type="button" id={`pic-${p.id}-down`} className="icon-button" disabled={i === pictures.length - 1} aria-label={`Move ${label} down`} onClick={() => move(i, 1)}><ArrowDown /></button>
                  <button type="button" className="icon-button danger" aria-label={`Remove ${label}`} onClick={() => remove(i)}><Cross /></button>
                </div>
              </li>
            );
          })}
        </ol>
      )}

      {removed && (
        <p className="note pics-undo">
          <span><b>{removed.picture.name || `A ${noun}`}</b> was removed.</span>{' '}
          <button type="button" className="linkish" onClick={undo}>Undo</button>
        </p>
      )}

      {room > 0 ? (
        <label
          className={`picker${dragging ? ' dragging' : ''}`}
          onDragOver={(e) => { e.preventDefault(); setDragging(true); }}
          onDragLeave={() => setDragging(false)}
          onDrop={(e) => { e.preventDefault(); setDragging(false); choose(e.dataTransfer.files); }}
        >
          <span className="picker-art" aria-hidden="true">{adding ? <span className="spinner" /> : <Image />}</span>
          <span className="picker-text">
            <b>{adding ? `Getting ${adding === 1 ? 'the picture' : `${adding} pictures`} ready…` : pictures.length ? `Add more ${noun}s` : packs ? 'Add the card designs' : 'Add the pictures'}</b>
            <small>
              PNG, JPEG, WebP or GIF, several at once.<span className="hover-only"> Or drop them here.</span>{' '}
              {pictures.length ? `Room for ${room} more.` : `Up to ${MAX_PICTURES}.`}
            </small>
          </span>
          <input
            className="visually-hidden" type="file" multiple accept="image/png,image/jpeg,image/webp,image/gif"
            aria-invalid={tried && pictures.length < (packs ? 1 : 2)} aria-describedby="pictures-about"
            onChange={(e) => { choose(e.target.files); e.target.value = ''; }}
          />
        </label>
      ) : (
        <p className="note"><Alert /> <span>That is {MAX_PICTURES} {noun}s, the most a drop can have. Remove one to add another.</span></p>
      )}
      {addProblem && <p className="note bad" role="alert"><Alert /> <span>{addProblem}</span></p>}

      {pictures.length > 1 && (
        <div className="pics-same">
          <label htmlFor="same-supply">The same supply for every {noun}</label>
          <input
            id="same-supply" type="text" inputMode="numeric" value={same} placeholder="10"
            onChange={(e) => setSame(e.target.value.trim())}
            onKeyDown={(e) => { if (e.key === 'Enter') { e.preventDefault(); setAll(); } }}
          />
          <button type="button" className="button small quiet" disabled={supplyOf(same) === undefined} onClick={setAll}>Set for all</button>
        </div>
      )}

      {packs ? (
      <p className="muted small" id="pictures-about">
        Each card is drawn when its pack is opened, among the designs with any left: a design with a supply of 3 is three
        times as likely as one with 1. A card is named with its design’s name and its number among all the drop’s cards,
        such as “{pictures[0]?.name.trim() || 'Ace'} #14”. Pictures are kept under 100 KB so that storing them is free; a larger one is made smaller for you.
      </p>
      ) : (
      <p className="muted small" id="pictures-about">
        Each NFT is drawn when it is minted, among the pictures with any left: a picture with a supply of 3 is three
        times as likely as one with 1. Its NFTs are named with its name and their number in the drop, such as
        “{pictures[0]?.name.trim() || 'Gold'} #14”. Pictures are kept under 100 KB so that storing them is free; a larger one is made smaller for you.
      </p>
      )}
      <p role="status" className="visually-hidden">{said}</p>
    </div>
  );
}
