'use client';

import { useEffect, useState } from 'react';
import type { Address } from '@solana/kit';
import { WaitingArt } from '@/components/Art';
import { Print } from '@/components/Print';
import { oddsText } from '@/lib/format';
import { idbDeleteAll } from '@/lib/idb';
import { type PictureInput, type Pictures } from '@/lib/lean-drop';
import { keptPreview, rememberedList } from '@/lib/loading';
import { fetchListedPictures, fetchMetadata } from '@/lib/storage';

/** What the page knows of each picture of a drop of random pictures: its name, supply and how many are
 * minted from the pictures account (or, while it is loading, from the list its creator stored), and
 * its picture. */
export type ShownPicture = { name: string; supply: number; minted: number; loaded: boolean; image?: string };

/** The pictures of a drop of random pictures, as the page shows them: from its pictures account, with
 * each one's picture from its metadata on Arweave (or this browser's own copy, for its creator, until
 * Arweave serves it); and the list of all of them its creator stored, for a drop still loading. */
export function useRandomPictures(address: Address, uriPrefix: string, count: number, pictures: Pictures | undefined, collectionUri: string | undefined) {
  const [images, setImages] = useState<(string | undefined)[]>([]);
  const [listed, setListed] = useState<PictureInput[]>();
  const [looked, setLooked] = useState(false);

  // each picture: the copy this browser kept, then the one Arweave serves, looked for again until all are there
  useEffect(() => {
    if (!count) return;
    const abort = new AbortController();
    let timer: ReturnType<typeof setTimeout>;
    const fromArweave: (string | undefined)[] = Array(count).fill(undefined);
    const urls: string[] = [];
    void (async () => {
      const kept = await Promise.all(Array.from({ length: count }, (_, i) => keptPreview(address, i)));
      kept.forEach((u) => u && urls.push(u));
      if (!abort.signal.aborted && kept.some(Boolean)) setImages((was) => kept.map((k, i) => was[i] ?? k));
    })();
    const look = async () => {
      const missing = fromArweave.map((u, i) => (u ? -1 : i)).filter((i) => i >= 0);
      // a few at a time
      for (let at = 0; at < missing.length && !abort.signal.aborted; at += 6) {
        await Promise.all(
          missing.slice(at, at + 6).map(async (i) => {
            const m = await fetchMetadata(`${uriPrefix}${i}.json`, abort.signal);
            if (m?.image) fromArweave[i] = m.image;
          }),
        );
      }
      if (abort.signal.aborted) return;
      setLooked(true);
      setImages((was) => fromArweave.map((u, i) => u ?? was[i]));
      if (fromArweave.every(Boolean)) void idbDeleteAll(`drop:${address}:`);
      else timer = setTimeout(look, 30_000);
    };
    void look();
    return () => {
      abort.abort();
      clearTimeout(timer);
      urls.forEach((u) => URL.revokeObjectURL(u));
    };
  }, [address, uriPrefix, count]);

  // while it loads: the whole list, from this browser if it created the drop, else from Arweave
  const loading = !!pictures && pictures.loaded < pictures.count;
  useEffect(() => {
    if (!loading) return;
    const kept = rememberedList(address);
    if (kept) return setListed(kept);
    if (!collectionUri) return;
    const abort = new AbortController();
    void fetchListedPictures(collectionUri, abort.signal).then((l) => { if (l && !abort.signal.aborted) setListed(l.map(({ name, supply }) => ({ name, supply }))); });
    return () => abort.abort();
  }, [address, loading, collectionUri]);

  const shown: ShownPicture[] = Array.from({ length: count }, (_, i) => {
    const on = pictures?.added[i];
    const l = listed?.[i];
    return { name: on?.name ?? l?.name ?? `Picture ${i + 1}`, supply: on?.supply ?? l?.supply ?? 0, minted: on?.minted ?? 0, loaded: !!on, image: images[i] };
  });
  return { shown, listed, looked };
}

/** The pictures fanned out, the top one changing every few seconds among those with any left, for the
 * drop's art: the next NFT is one of them. */
export function PictureFan({ seed, shown, title, subtitle, number, of, stamp, waiting }: {
  seed: string; shown: ShownPicture[]; title: React.ReactNode; subtitle: React.ReactNode; number: string; of: string; stamp?: string; waiting: React.ReactNode;
}) {
  const live = shown.map((p, i) => ({ p, i })).filter(({ p }) => !p.loaded || p.minted < p.supply);
  const pool = live.length ? live : shown.map((p, i) => ({ p, i }));
  const [turn, setTurn] = useState(0);
  useEffect(() => {
    if (pool.length < 2 || window.matchMedia('(prefers-reduced-motion: reduce)').matches) return;
    const id = setInterval(() => setTurn((t) => t + 1), 2600);
    return () => clearInterval(id);
  }, [pool.length]);
  const top = pool[turn % Math.max(1, pool.length)];
  const behind = [pool[(turn + 1) % pool.length], pool[(turn + 2) % pool.length]].filter((x) => x && pool.length > 1 && x !== top);
  return (
    <div className="fan">
      <div className="fan-pile" aria-hidden="true">
        {behind.slice(0, 2).map((x, k) => (
          <figure className="print" key={k}>
            <div className="print-picture">
              {/* eslint-disable-next-line @next/next/no-img-element */}
              {x!.p.image ? <img src={x!.p.image} alt="" /> : <WaitingArt seed={`${seed}:${x!.i}`} />}
            </div>
          </figure>
        ))}
      </div>
      <Print
        className="fan-top"
        seed={`${seed}:${top?.i ?? 0}`}
        picture={top?.p.image}
        alt={top ? `${top.p.name}, one of the drop’s pictures` : ''}
        waiting={waiting}
        title={title}
        subtitle={subtitle}
        number={number}
        of={of}
        stamp={stamp}
        over={top ? <span className="fan-name" key={turn}>{top.p.name}</span> : undefined}
      />
    </div>
  );
}

/** Every picture of the drop: what each has left and its chance of being the next NFT; a sold-out one
 * stamped so. */
export function PictureGrid({ seed, shown, loading, packs = false }: { seed: string; shown: ShownPicture[]; loading: boolean; packs?: boolean }) {
  const left = shown.reduce((n, p) => n + Math.max(0, p.supply - p.minted), 0);
  return (
    <section className="pictures" aria-labelledby="pictures-title">
      <div className="pictures-head">
        <h2 id="pictures-title">{packs ? 'The designs' : 'The pictures'}</h2>
        <p className="muted">
          {packs
            ? loading
              ? 'Each card will be drawn at random, when its pack is opened, among the designs with any left.'
              : left > 0
                ? `Each card is drawn at random when its pack is opened, among the designs with any left: the more one has left, the likelier it is. ${left.toLocaleString('en')} ${left === 1 ? 'card is' : 'cards are'} still to be drawn, in packs sold and not.`
                : 'Every pack has been opened, and every card drawn.'
            : loading
            ? 'Each NFT will be drawn at random among the pictures with any left.'
            : left > 0
              ? 'Each NFT is drawn at random among the pictures with any left: the more one has left, the likelier it is.'
              : 'Every picture has been minted.'}
        </p>
      </div>
      <ul className="picture-grid">
        {shown.map((p, i) => {
          const gone = p.loaded && p.minted >= p.supply;
          const has = Math.max(0, p.supply - p.minted);
          return (
            <li key={i} className={gone ? 'gone' : ''}>
              <figure className="print">
                {gone && <span className="stamp">{packs ? 'All drawn' : 'Sold out'}</span>}
                <div className="print-picture">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  {p.image ? <img src={p.image} alt="" /> : <WaitingArt seed={`${seed}:${i}`} />}
                </div>
                <figcaption>
                  <b>{p.name}</b>
                  {!p.loaded ? (
                    <span className="muted">{loading ? 'Not loaded yet' : ''}{p.supply ? ` · ${p.supply.toLocaleString('en')} of it` : ''}</span>
                  ) : (
                    <>
                      <span className="picture-left">{gone ? `All ${p.supply.toLocaleString('en')} ${packs ? 'drawn' : 'minted'}` : `${has.toLocaleString('en')} of ${p.supply.toLocaleString('en')} left`}</span>
                      {!gone && !loading && (
                        <span className="picture-odds">
                          <span className="odds-bar" aria-hidden="true"><span style={{ width: `${Math.max(2, (has / left) * 100)}%` }} /></span>
                          <b>{oddsText(has, left)}</b><span className="visually-hidden"> chance to be the next {packs ? 'card drawn' : 'one'}</span>
                        </span>
                      )}
                    </>
                  )}
                </figcaption>
              </figure>
            </li>
          );
        })}
      </ul>
    </section>
  );
}
