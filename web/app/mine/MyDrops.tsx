'use client';

import { useEffect, useState } from 'react';
import Link from 'next/link';
import type { Address } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { SampleArt } from '@/components/Art';
import { Alert } from '@/components/Icons';
import { Meter } from '@/components/Meter';
import { Print } from '@/components/Print';
import { WalletControl } from '@/components/WalletControl';
import { loadDropsBy } from '@/lib/chain';
import { sol } from '@/lib/format';
import { type Drop, PACK_PATH, isOver } from '@/lib/lean-drop';
import { readPictures } from '@/lib/loading';
import { fetchMetadata } from '@/lib/storage';
import { useNow } from '@/lib/use-now';

/** A drop's picture for its card: the creator's own copy if this browser kept one, else Arweave's; on
 * a drop of packs, the pack's art. */
function usePicture(address: Address, uriPrefix: string, random: boolean, packs: boolean) {
  const [picture, setPicture] = useState<string>();
  useEffect(() => {
    try {
      const kept = sessionStorage.getItem(`preview:${address}`);
      if (kept) setPicture((p) => p ?? kept);
    } catch {}
    const abort = new AbortController();
    // NFT 1's metadata; on a drop of random pictures, the first picture's
    void fetchMetadata(packs ? `${uriPrefix}${PACK_PATH}` : `${uriPrefix}${random ? 0 : 1}.json`, abort.signal).then((m) => { if (!abort.signal.aborted && m?.image) setPicture(m.image); });
    return () => abort.abort();
  }, [address, uriPrefix, random, packs]);
  return picture;
}

/** How many packs of a drop of packs are opened, from its pictures account. */
function useOpened(address: Address, packs: boolean) {
  const client = useClient<AppClient>();
  const [opened, setOpened] = useState<bigint>();
  useEffect(() => {
    if (!packs) return;
    let live = true;
    void readPictures(client, address).then((p) => { if (live && p) setOpened(p.opened); }).catch(() => {});
    return () => { live = false; };
  }, [client, address, packs]);
  return opened;
}

function Card({ address, drop, now }: { address: Address; drop: Drop; now: bigint }) {
  const packs = drop.cardsPerPack > 0;
  const picture = usePicture(address, drop.uriPrefix, drop.pictures > 0, packs);
  const opened = useOpened(address, packs);
  const name = (packs ? drop.namePrefix.replace(/\s*Pack\s*#$/, '') : drop.namePrefix.replace(/\s*#$/, '')) || 'A drop';
  const over = isOver(drop, now);
  return (
    <li>
      <Link href={`/d/${address}`} className="card">
        <Print
          seed={address}
          picture={picture}
          alt=""
          title={null}
          footer={
            <div className="card-body">
              <div className="card-top">
                <strong>{name}</strong>
                <span className={over ? 'chip' : 'chip live'}>{over ? (packs && drop.minted === drop.cap ? 'Sold out' : 'Over') : 'Running'}</span>
              </div>
              <Meter minted={drop.minted} cap={drop.cap} />
              {packs ? (
                <div className="card-nums">
                  <span><b>{drop.minted.toString()}</b> of {drop.cap.toString()} packs sold, <b>{opened === undefined ? '…' : opened.toString()}</b> opened</span>
                  <span><b>{sol(drop.collected)}</b> SOL</span>
                </div>
              ) : (
              <div className="card-nums">
                <span><b>{drop.minted.toString()}</b> of {drop.cap.toString()} minted</span>
                <span><b>{sol(drop.collected)}</b> SOL collected</span>
              </div>
              )}
              {packs && <p className="card-kind">Packs of {drop.cardsPerPack}, {drop.pictures} {drop.pictures === 1 ? 'design' : 'designs'}. Its collection is never handed back.</p>}
            </div>
          }
          className="card-print"
        />
      </Link>
    </li>
  );
}

export function MyDrops() {
  const client = useClient<AppClient>();
  const connected = useConnectedWallet(client);
  const now = useNow(60_000);
  const me = connected?.account.address as Address | undefined;
  const [drops, setDrops] = useState<{ address: Address; drop: Drop }[]>();
  const [failure, setFailure] = useState('');

  useEffect(() => {
    setDrops(undefined);
    setFailure('');
    if (!me) return;
    let current = true;
    loadDropsBy(client, me)
      .then((found) => current && setDrops(found))
      .catch(() => current && setFailure('The drops could not be read from devnet just now. Reload to try again.'));
    return () => {
      current = false;
    };
  }, [client, me]);

  if (!me) {
    return (
      <div className="empty">
        <div className="empty-art" aria-hidden="true" style={{ borderRadius: 'var(--r)', overflow: 'hidden' }}><SampleArt id="mine-empty" /></div>
        <p>Connect the wallet you created drops with to see them here.</p>
        <WalletControl />
      </div>
    );
  }
  if (failure) return <p className="note bad" role="alert"><Alert /> <span>{failure}</span></p>;
  if (!drops) {
    return (
      <div aria-busy="true">
        <p className="muted" style={{ marginBottom: '1rem' }}>Reading your drops…</p>
        <ul className="gallery" aria-hidden="true">
          {[0, 1, 2].map((i) => (
            <li key={i}><div className="print"><div className="print-picture skeleton" /><div className="skeleton" style={{ height: '1.2rem', marginTop: '0.9rem', width: '55%' }} /><div className="skeleton" style={{ height: '0.7rem', marginTop: '0.7rem' }} /></div></li>
          ))}
        </ul>
      </div>
    );
  }
  if (drops.length === 0) {
    return (
      <div className="empty">
        <div className="empty-art" aria-hidden="true" style={{ borderRadius: 'var(--r)', overflow: 'hidden' }}><SampleArt id="mine-none" /></div>
        <h2>No drops yet</h2>
        <p>This wallet has not created a drop yet.</p>
        <Link href="/create" className="button">Create a drop</Link>
      </div>
    );
  }
  return (
    <ul className="gallery">
      {drops.map(({ address, drop }) => (
        <Card key={address} address={address} drop={drop} now={now} />
      ))}
    </ul>
  );
}
