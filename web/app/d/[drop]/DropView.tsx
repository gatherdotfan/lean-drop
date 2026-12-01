'use client';

import { useCallback, useEffect, useState } from 'react';
import { useParams, useSearchParams } from 'next/navigation';
import { type Address, generateKeyPairSigner, isAddress } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { type LoadedDrop, exists, explain, loadDrop, rentFor } from '@/lib/chain';
import { PROGRAM, explorer } from '@/lib/config';
import { shortAddress, sol, when } from '@/lib/format';
import { RECEIPT_SIZE, claimInstructions, claimable, handBackInstruction, isOver, programError, receiptAddress } from '@/lib/lean-drop';
import { fetchMetadata } from '@/lib/storage';
import { useNow } from '@/lib/use-now';

type Minted = { number: bigint; asset: Address };

export function DropView() {
  const params = useParams<{ drop: string }>();
  const created = useSearchParams().get('created') === '1';
  const client = useClient<AppClient>();
  const connected = useConnectedWallet(client);
  const now = useNow();

  const address = isAddress(params.drop) ? (params.drop as Address) : undefined;
  const [loaded, setLoaded] = useState<LoadedDrop | null | undefined>(undefined);
  const [picture, setPicture] = useState<string>();
  const [description, setDescription] = useState<string>();
  const [busy, setBusy] = useState<'mint' | 'take' | ''>('');
  const [failure, setFailure] = useState('');
  const [minted, setMinted] = useState<Minted>();
  const [taken, setTaken] = useState(false);
  const [copied, setCopied] = useState(false);

  const refresh = useCallback(async () => {
    if (!address) return setLoaded(null);
    try {
      setLoaded((await loadDrop(client, address)) ?? null);
    } catch {
      setLoaded((was) => was ?? null);
    }
  }, [client, address]);

  useEffect(() => {
    void refresh();
    const id = setInterval(() => void refresh(), 20_000);
    return () => clearInterval(id);
  }, [refresh]);

  // the picture: what the creator's browser kept, until Arweave serves the stored one
  const uriPrefix = loaded?.drop.uriPrefix;
  useEffect(() => {
    if (!address) return;
    try {
      const kept = sessionStorage.getItem(`preview:${address}`);
      if (kept) setPicture((p) => p ?? kept);
    } catch {}
    if (!uriPrefix) return;
    const abort = new AbortController();
    let timer: ReturnType<typeof setTimeout>;
    const look = async () => {
      const metadata = await fetchMetadata(`${uriPrefix}1.json`, abort.signal);
      if (abort.signal.aborted) return;
      if (metadata?.image) {
        setPicture(metadata.image);
        setDescription(metadata.description);
      } else {
        timer = setTimeout(look, 30_000);
      }
    };
    void look();
    return () => {
      abort.abort();
      clearTimeout(timer);
    };
  }, [address, uriPrefix]);

  if (loaded === undefined) return <p className="muted">Reading the drop…</p>;
  if (!address || loaded === null) {
    return (
      <div className="stack">
        <h1>No drop here</h1>
        <p>There is no drop at this address on devnet. Check the link, or <a href="/create">create one</a>.</p>
      </div>
    );
  }

  const { drop, collection } = loaded;
  const name = drop.namePrefix.replace(/\s*#$/, '') || collection?.name || 'A drop';
  const state = claimable(drop, now);
  const over = isOver(drop, now);
  const me = connected?.account.address;
  const mine = me !== undefined && me === drop.creator;
  const handedBack = collection !== undefined && drop.creator !== undefined && collection.updateAuthority === drop.creator;
  const left = drop.cap - drop.minted;

  async function mint() {
    if (!address || !connected) return;
    setFailure('');
    setMinted(undefined);
    setBusy('mint');
    try {
      const fresh = (await loadDrop(client, address))?.drop ?? drop;
      const asset = await generateKeyPairSigner();
      const buyer = client.payer;
      let receiptExists: boolean | undefined;
      let receiptRent: bigint | undefined;
      if (fresh.perWallet > 0) {
        receiptExists = await exists(client, await receiptAddress(PROGRAM, address, buyer.address));
        if (!receiptExists) receiptRent = await rentFor(client, RECEIPT_SIZE);
      }
      await client.sendTransaction(await claimInstructions({ program: PROGRAM, drop: address, state: fresh, buyer, asset, receiptExists, receiptRent }));
      setMinted({ number: fresh.minted + 1n, asset: asset.address });
      await refresh();
    } catch (e) {
      setFailure(explain(e, programError));
      await refresh();
    } finally {
      setBusy('');
    }
  }

  async function take() {
    if (!address || !connected) return;
    setFailure('');
    setBusy('take');
    try {
      await client.sendTransaction([await handBackInstruction({ program: PROGRAM, drop: address, state: drop, creator: client.payer })]);
      setTaken(true);
      await refresh();
    } catch (e) {
      setFailure(explain(e, programError));
    } finally {
      setBusy('');
    }
  }

  async function copyLink() {
    try {
      await navigator.clipboard.writeText(`${location.origin}/d/${address}`);
      setCopied(true);
      setTimeout(() => setCopied(false), 2000);
    } catch {}
  }

  return (
    <div className="drop">
      <figure className="plate" style={{ margin: 0 }}>
        <div className="picture">
          {picture ? <img src={picture} alt={`The picture of ${name}`} /> : <p>The picture is not available yet. A new drop’s picture appears here within a few minutes of its creation.</p>}
        </div>
        <figcaption className="edition">
          <span><strong>{drop.minted.toString()}</strong> of {drop.cap.toString()} minted</span>
          <span className="muted">{left > 0n ? `${left} left` : 'Sold out'}</span>
        </figcaption>
        <div className="meter" aria-hidden="true"><span style={{ width: `${Number((drop.minted * 1000n) / drop.cap) / 10}%` }} /></div>
      </figure>

      <div className="stack" style={{ '--gap': '1.5rem' } as React.CSSProperties}>
        {created && <p className="said good">Your drop is open. Share this page’s link: <button className="linkish" onClick={() => void copyLink()}>{copied ? 'Copied' : 'Copy the link'}</button></p>}
        <div className="stack" style={{ '--gap': '0.6rem' } as React.CSSProperties}>
          <h1>{name}</h1>
          {description && <p>{description}</p>}
        </div>

        <dl className="facts">
          <dt>Price</dt>
          <dd>{drop.price === 0n ? 'Free' : `${sol(drop.price)} SOL`}, plus about 0.003 SOL that Solana and Metaplex take for the NFT itself</dd>
          {drop.perWallet > 0 && (<><dt>Per wallet</dt><dd>At most {drop.perWallet}</dd></>)}
          {drop.start !== 0n && (<><dt>Starts</dt><dd>{when(drop.start)}</dd></>)}
          {drop.stop !== 0n && (<><dt>Ends</dt><dd>{when(drop.stop)}</dd></>)}
          <dt>Next one</dt>
          <dd>{left > 0n ? `${drop.namePrefix}${drop.minted + 1n}` : 'None: every one has been minted'}</dd>
        </dl>

        <div className="stack">
          {state.ok ? (
            <button className="button" disabled={!connected || busy !== ''} onClick={() => void mint()}>
              {busy === 'mint' ? 'Minting…' : drop.price === 0n ? 'Mint one' : `Mint one for ${sol(drop.price)} SOL`}
            </button>
          ) : (
            <p className="said">{state.why}</p>
          )}
          {state.ok && !connected && <p className="muted">Connect a wallet to mint. It needs a little devnet SOL, which <a href="https://faucet.solana.com">the faucet</a> gives away.</p>}
          {minted && (
            <p className="said good" role="status">
              You minted {drop.namePrefix}{minted.number.toString()}. <a href={explorer('address', minted.asset)}>See it on the explorer</a>
            </p>
          )}
          {failure && <p className="said bad" role="alert">{failure}</p>}
        </div>

        {mine && (
          <div className="stack">
            <h2>Your drop</h2>
            <p>It has collected {sol(drop.collected)} SOL, paid to your wallet as each one was minted.</p>
            {handedBack || taken ? (
              <p className="said good">You control this drop’s collection.</p>
            ) : over ? (
              <p><button className="button quiet" disabled={busy !== ''} onClick={() => void take()}>{busy === 'take' ? 'Taking…' : 'Take control of the collection'}</button></p>
            ) : (
              <p className="muted">You can take control of the collection once every NFT is minted{drop.stop !== 0n ? ' or the drop has ended' : ''}. Until then nobody can change it.</p>
            )}
          </div>
        )}

        <div className="stack muted" style={{ '--gap': '0.5rem', fontSize: '0.95rem' } as React.CSSProperties}>
          <p>
            {drop.creator
              ? handedBack
                ? 'This drop is over and its creator now controls the collection: they can rename or change its NFTs.'
                : 'While this drop runs, nobody can change its NFTs or mint outside it. Once it is over, its creator can take control of the collection and could then change them.'
              : 'Nobody can ever change this drop’s NFTs or its collection.'}
          </p>
          <p>
            Drop <a className="address" href={explorer('address', address)}>{shortAddress(address)}</a>
            {drop.creator && (<>, created by <a className="address" href={explorer('address', drop.creator)}>{shortAddress(drop.creator)}</a></>)}
          </p>
        </div>
      </div>
    </div>
  );
}
