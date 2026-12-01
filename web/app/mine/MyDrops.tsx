'use client';

import { useEffect, useState } from 'react';
import Link from 'next/link';
import type { Address } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { loadDropsBy } from '@/lib/chain';
import { sol } from '@/lib/format';
import { type Drop, isOver } from '@/lib/lean-drop';
import { useNow } from '@/lib/use-now';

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

  if (!me) return <p>Connect the wallet you created drops with to see them here.</p>;
  if (failure) return <p className="said bad" role="alert">{failure}</p>;
  if (!drops) return <p className="muted">Reading your drops…</p>;
  if (drops.length === 0) {
    return (
      <div className="stack">
        <p>This wallet has not created a drop yet.</p>
        <p><Link href="/create" className="button">Create a drop</Link></p>
      </div>
    );
  }
  return (
    <ul className="rows">
      {drops.map(({ address, drop }) => (
        <li key={address}>
          <Link href={`/d/${address}`}><strong>{drop.namePrefix.replace(/\s*#$/, '') || 'A drop'}</strong></Link>
          <span>{drop.minted.toString()} of {drop.cap.toString()} minted</span>
          <span>{sol(drop.collected)} SOL collected</span>
          <span className="muted">{isOver(drop, now) ? 'Over' : 'Running'}</span>
        </li>
      ))}
    </ul>
  );
}
