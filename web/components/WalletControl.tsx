'use client';

import { useEffect, useRef, useState } from 'react';
import { useConnect, useConnectedWallet, useDisconnect, useWallets, WalletReadyGate } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { shortAddress } from '@/lib/format';
import { avatarStyle } from './Art';

function Control() {
  const client = useClient<AppClient>();
  const wallets = useWallets(client);
  const connected = useConnectedWallet(client);
  const { dispatch: connect, isRunning } = useConnect(client);
  const { dispatch: disconnect } = useDisconnect(client);
  const [choosing, setChoosing] = useState(false);
  const box = useRef<HTMLDivElement>(null);

  // the list of wallets closes on Escape or a click outside it
  useEffect(() => {
    if (!choosing) return;
    const away = (e: MouseEvent) => { if (!box.current?.contains(e.target as Node)) setChoosing(false); };
    const esc = (e: KeyboardEvent) => { if (e.key === 'Escape') setChoosing(false); };
    document.addEventListener('mousedown', away);
    document.addEventListener('keydown', esc);
    return () => { document.removeEventListener('mousedown', away); document.removeEventListener('keydown', esc); };
  }, [choosing]);

  if (connected) {
    const a = connected.account.address;
    return (
      <span className="wallet-pill">
        <span className="avatar" style={avatarStyle(a)} />
        <span className="address" title={a}>{shortAddress(a)}</span>
        <button className="linkish" onClick={() => disconnect()}>Disconnect</button>
      </span>
    );
  }
  if (wallets.length === 0) {
    return <span className="wallet-quiet"><span className="wide-only">No Solana wallet found in this browser</span><span className="narrow-only">No Solana wallet found</span></span>;
  }
  return (
    <div className="wallet" ref={box}>
      <button
        className="button small"
        disabled={isRunning}
        aria-expanded={wallets.length > 1 ? choosing : undefined}
        aria-haspopup={wallets.length > 1 ? 'menu' : undefined}
        onClick={() => (wallets.length === 1 ? connect(wallets[0]!) : setChoosing((c) => !c))}
      >
        {isRunning ? <><span className="spinner" aria-hidden="true" />Connecting…</> : 'Connect wallet'}
      </button>
      {choosing && wallets.length > 1 && (
        <ul className="menu" role="menu" aria-label="Choose a wallet">
          {wallets.map((wallet) => (
            <li key={wallet.name} role="none">
              <button role="menuitem" onClick={() => { setChoosing(false); connect(wallet); }}>
                {/* eslint-disable-next-line @next/next/no-img-element */}
                {wallet.icon && <img src={wallet.icon} alt="" />}
                {wallet.name}
              </button>
            </li>
          ))}
        </ul>
      )}
    </div>
  );
}

/** Connect, or the connected wallet and a way out. */
export function WalletControl() {
  const client = useClient<AppClient>();
  // wallets are found in the browser only: render nothing of them until then, so that the page the
  // server sent and the first one the browser draws are the same
  const [mounted, setMounted] = useState(false);
  useEffect(() => setMounted(true), []);
  const looking = <span className="wallet-quiet">Looking for wallets…</span>;
  if (!mounted) return looking;
  return (
    <WalletReadyGate client={client} fallback={looking}>
      <Control />
    </WalletReadyGate>
  );
}
