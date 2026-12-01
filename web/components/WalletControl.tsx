'use client';

import { useEffect, useState } from 'react';
import { useConnect, useConnectedWallet, useDisconnect, useWallets, WalletReadyGate } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { shortAddress } from '@/lib/format';

function Control() {
  const client = useClient<AppClient>();
  const wallets = useWallets(client);
  const connected = useConnectedWallet(client);
  const { dispatch: connect, isRunning } = useConnect(client);
  const { dispatch: disconnect } = useDisconnect(client);
  const [choosing, setChoosing] = useState(false);

  if (connected) {
    return (
      <span>
        <span className="address" title={connected.account.address}>
          {shortAddress(connected.account.address)}
        </span>{' '}
        <button className="linkish" onClick={() => disconnect()}>
          Disconnect
        </button>
      </span>
    );
  }
  if (wallets.length === 0) {
    return <span className="muted">No Solana wallet found in this browser</span>;
  }
  if (wallets.length === 1 || !choosing) {
    return (
      <button
        className="button small"
        disabled={isRunning}
        onClick={() => (wallets.length === 1 ? connect(wallets[0]!) : setChoosing(true))}
      >
        {isRunning ? 'Connecting…' : 'Connect wallet'}
      </button>
    );
  }
  return (
    <span>
      {wallets.map((wallet) => (
        <button key={wallet.name} className="button small quiet" style={{ marginLeft: '0.4rem' }} onClick={() => connect(wallet)}>
          {wallet.name}
        </button>
      ))}
    </span>
  );
}

/** Connect, or the connected wallet and a way out. */
export function WalletControl() {
  const client = useClient<AppClient>();
  // wallets are found in the browser only: render nothing of them until then, so that the page the
  // server sent and the first one the browser draws are the same
  const [mounted, setMounted] = useState(false);
  useEffect(() => setMounted(true), []);
  if (!mounted) return <span className="muted">Looking for wallets…</span>;
  return (
    <WalletReadyGate client={client} fallback={<span className="muted">Looking for wallets…</span>}>
      <Control />
    </WalletReadyGate>
  );
}
