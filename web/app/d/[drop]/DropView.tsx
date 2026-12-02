'use client';

import { useCallback, useEffect, useState } from 'react';
import Link from 'next/link';
import { useParams, useSearchParams } from 'next/navigation';
import { type Address, fetchEncodedAccount, generateKeyPairSigner, isAddress } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { WaitingArt } from '@/components/Art';
import { Alert, Check, Copy, Info, Lock } from '@/components/Icons';
import { Meter } from '@/components/Meter';
import { Print } from '@/components/Print';
import { type LoadedDrop, exists, explain, loadDrop, rememberPacks, rentFor, rentOnCluster, requireBalance, send } from '@/lib/chain';
import { PROGRAM, REPOSITORY, explorer } from '@/lib/config';
import { shortAddress, sol, when } from '@/lib/format';
import { type LoadStep, finishLoading, forgetList, listProblem } from '@/lib/loading';
import {
  MAX_PER_CLAIM, PACK_PATH, RECEIPT_SIZE, assetSize, claimInstructions, claimable, decodeAsset, handBackInstruction, isOver, mostThatFit, openingCost,
  phaseAt, pictureOf, priceAt, programError, receiptAddress,
} from '@/lib/lean-drop';
import { fetchMetadata } from '@/lib/storage';
import { useNow } from '@/lib/use-now';
import { YourPacks } from './PackParts';
import { PictureFan, PictureGrid, useRandomPictures } from './RandomParts';

/** What a claim minted: its first number, how many, and on a drop of random pictures each NFT as Core
 * keeps it, with the picture it drew. */
type Minted = { number: bigint; count: number; asset: Address; nfts?: { asset: Address; name: string; picture?: number }[] };

/** What to say when a claim on a drop of random pictures is refused because its transaction had
 * another program in it: almost always the wallet's own guard instructions. */
const NOT_ALONE =
  'Your wallet added instructions of its own to this transaction, as some wallets do to guard every transaction. ' +
  'A drop of random pictures takes a mint only in a transaction with nothing else in it, so that nobody can pick ' +
  'their picture, and so this one was refused. Nothing was minted and the price was not paid. To mint, turn that ' +
  'protection off in your wallet’s settings if it has such a setting, or use another wallet.';

const HELD = ['History.counts', 'History.numbered', 'History.terms', 'claim_leaves_the_nft'];
/** What is proven of a drop of random pictures so far: see the contract's README. */
const HELD_RANDOM = ['addPictures_ok', 'addPictures_after_all', 'drawPicture_one_fewer', 'claim_checks_its_pictures'];
/** What is proven of a drop of packs so far: see the contract's README. */
const HELD_PACKS = ['handBack_needs_the_creator', 'openPack_was_given', 'openPack_counts_one_more', 'cardLoop_cards'];

function Loading() {
  return (
    <div className="wrap page" aria-busy="true">
      <div className="drop">
        <div className="drop-art">
          <div className="print"><div className="print-picture skeleton" /><div className="skeleton" style={{ height: '1.6rem', marginTop: '0.9rem', width: '60%' }} /></div>
        </div>
        <div className="drop-info">
          <p className="muted">Reading the drop…</p>
          <div className="skeleton" style={{ height: '4rem', width: '80%' }} />
          <div className="skeleton" style={{ height: '12rem', borderRadius: 'var(--r-lg)' }} />
        </div>
      </div>
    </div>
  );
}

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
  // whether Arweave has answered once: until then the picture is being fetched, not missing
  const [looked, setLooked] = useState(false);
  const [busy, setBusy] = useState<'mint' | 'take' | 'load' | ''>('');
  const [failure, setFailure] = useState('');
  const [minted, setMinted] = useState<Minted>();
  const [taken, setTaken] = useState(false);
  const [copied, setCopied] = useState(false);
  const [count, setCount] = useState(1);
  const [fit, setFit] = useState(MAX_PER_CLAIM);
  const [loadStep, setLoadStep] = useState<LoadStep>();
  const [packTick, setPackTick] = useState(0);
  const [rent, setRent] = useState<(bytes: bigint) => bigint>();
  const random = !!loaded && loaded.drop.pictures > 0;
  // a drop of packs: its NFTs are packs, opened into cards drawn among its pictures, the card designs
  const packDrop = !!loaded && loaded.drop.cardsPerPack > 0;
  const pics = useRandomPictures(
    (address ?? '') as Address,
    loaded?.drop.uriPrefix ?? '',
    loaded?.drop.pictures ?? 0,
    loaded?.pictures,
    loaded?.collection?.uri,
  );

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

  // the most one claim can mint and still fit in a transaction
  const fitKey = loaded ? `${loaded.drop.perWallet}:${loaded.drop.others.length}:${loaded.drop.pictures}` : '';
  useEffect(() => {
    if (!loaded || !address) return;
    let live = true;
    // a stand-in buyer, which takes the room the real one does, and the receipt still to make
    void generateKeyPairSigner()
      .then((buyer) => mostThatFit(PROGRAM, address, loaded.drop, buyer, MAX_PER_CLAIM, loaded.drop.perWallet === 0))
      .then((k) => { if (live) setFit(k); })
      .catch(() => {});
    return () => { live = false; };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [fitKey, address]);

  // what an account of any size costs on the cluster: for what a pack and its opening cost
  useEffect(() => {
    if (!packDrop) return;
    let live = true;
    void rentOnCluster(client).then((r) => { if (live) setRent(() => r); }).catch(() => {});
    return () => { live = false; };
  }, [packDrop, client]);

  // the picture (on a drop of packs, the pack's art): what the creator's browser kept, until Arweave
  // serves the stored one
  const uriPrefix = loaded?.drop.uriPrefix;
  useEffect(() => {
    if (!address || (random && !packDrop)) return;
    try {
      const kept = sessionStorage.getItem(`preview:${address}`);
      if (kept) setPicture((p) => p ?? kept);
    } catch {}
    if (!uriPrefix) return;
    const abort = new AbortController();
    let timer: ReturnType<typeof setTimeout>;
    const look = async () => {
      const metadata = await fetchMetadata(`${uriPrefix}${packDrop ? PACK_PATH : '1.json'}`, abort.signal);
      if (abort.signal.aborted) return;
      setLooked(true);
      if (metadata?.image) {
        setPicture(metadata.image);
        if (!packDrop) setDescription(metadata.description);
      } else {
        timer = setTimeout(look, 30_000);
      }
    };
    void look();
    return () => {
      abort.abort();
      clearTimeout(timer);
    };
  }, [address, uriPrefix, random, packDrop]);

  // a drop of random pictures: its description, from its collection's metadata
  const collectionUri = loaded?.collection?.uri;
  useEffect(() => {
    if (!random || !collectionUri) return;
    const abort = new AbortController();
    let timer: ReturnType<typeof setTimeout>;
    const look = async () => {
      const m = await fetchMetadata(collectionUri, abort.signal);
      if (abort.signal.aborted) return;
      if (m) setDescription(m.description);
      // a drop of packs: its collection's picture is the pack's art, a plain file Arweave serves some
      // minutes before the manifest's paths
      if (m?.image && packDrop) setPicture((p) => p ?? m.image);
      else timer = setTimeout(look, 30_000);
    };
    void look();
    return () => { abort.abort(); clearTimeout(timer); };
  }, [random, collectionUri, packDrop]);

  if (loaded === undefined) return <Loading />;
  if (!address || loaded === null) {
    return (
      <div className="wrap page">
        <div className="empty">
          <div className="empty-art" aria-hidden="true" style={{ borderRadius: 'var(--r)', overflow: 'hidden', aspectRatio: '1' }}><WaitingArt seed={params.drop ?? ''} /></div>
          <h1>No drop here</h1>
          <p>There is no drop at this address on devnet. Check the link, or <Link href="/create">create one</Link>.</p>
        </div>
      </div>
    );
  }

  const { drop, collection, pictures } = loaded;
  const name = (drop.cardsPerPack > 0 ? collection?.name || drop.namePrefix.replace(/\s*Pack\s*#$/, '') : drop.namePrefix.replace(/\s*#$/, '') || collection?.name) || 'A drop';
  const left = drop.cap - drop.minted;
  // how many one claim can ask for: up to five, no more than are left, than one wallet may have, or
  // than fit in one transaction
  const most = Math.max(1, Math.min(MAX_PER_CLAIM, fit, Number(left < 5n ? left : 5n), drop.perWallet > 0 ? drop.perWallet : MAX_PER_CLAIM));
  const n = Math.min(count, most);
  const phase = phaseAt(drop, now);
  const price = priceAt(drop, now);
  const next = drop.phases[phase + 1];
  // a drop of random pictures whose pictures are not all in yet takes no claims
  const loadingPictures = random && (!pictures || pictures.loaded < pictures.count);
  const state = random && !pictures ? { ok: false as const, why: 'Reading the drop’s pictures…' } : claimable(drop, now, n, pictures);
  const over = isOver(drop, now);
  const me = connected?.account.address;
  const mine = me !== undefined && me === drop.creator;
  const handedBack = collection !== undefined && drop.creator !== undefined && collection.updateAuthority === drop.creator;
  const soldOut = left <= 0n;
  const shareUrl = `${location.origin}/d/${address}`;
  const status = state.ok
    ? <span className="chip live">{packDrop ? 'Packs on sale' : 'Minting now'}</span>
    : loadingPictures && !soldOut
      ? <span className="chip loading">{packDrop ? 'Loading designs' : 'Loading pictures'}</span>
    : soldOut
      ? <span className="chip">Sold out</span>
      : drop.start !== 0n && now < drop.start
        ? <span className="chip">Opens {when(drop.start)}</span>
        : <span className="chip">Ended</span>;
  // a drop of packs: what a pack and an opening cost, and how many packs are opened
  const opening = packDrop && rent ? openingCost(drop, pictures, rent) : undefined;
  const packRent = packDrop && rent ? rent(assetSize(new TextEncoder().encode(drop.namePrefix).length + drop.cap.toString().length, new TextEncoder().encode(drop.uriPrefix).length + PACK_PATH.length)) + 1_500_000n : undefined;
  const openedPacks = pictures?.opened ?? 0n;
  const k = drop.cardsPerPack;

  async function mint() {
    if (!address || !connected) return;
    setFailure('');
    setMinted(undefined);
    setBusy('mint');
    try {
      const fresh = (await loadDrop(client, address))?.drop ?? drop;
      const [asset, ...moreAssets] = await Promise.all(Array.from({ length: n }, () => generateKeyPairSigner()));
      const buyer = client.payer;
      let receiptExists: boolean | undefined;
      let receiptRent: bigint | undefined;
      if (fresh.perWallet > 0) {
        receiptExists = await exists(client, await receiptAddress(PROGRAM, address, buyer.address));
        if (!receiptExists) receiptRent = await rentFor(client, RECEIPT_SIZE);
      }
      // the price of each, each NFT's rent and Core's fee (about 0.003 SOL), a receipt if one is made
      await requireBalance(client, buyer.address, (priceAt(fresh, now) + 3_200_000n) * BigInt(n) + (receiptRent ?? 0n), fresh.cardsPerPack > 0 ? (n === 1 ? 'this pack' : `${n} packs`) : n === 1 ? 'this mint' : `minting ${n}`);
      await send(client, await claimInstructions({ program: PROGRAM, drop: address, state: fresh, buyer, asset: asset!, moreAssets, receiptExists, receiptRent }));
      let nfts: Minted['nfts'];
      if (fresh.pictures > 0 && fresh.cardsPerPack === 0) {
        // which picture each one drew, as Core keeps it: its name, and its URI's number
        nfts = await Promise.all(
          [asset!, ...moreAssets].map(async (a, i) => {
            const account = await fetchEncodedAccount(client.rpc, a.address);
            const nft = account.exists ? decodeAsset(account.data) : undefined;
            return { asset: a.address, name: nft?.name ?? `#${fresh.minted + 1n + BigInt(i)}`, picture: nft ? pictureOf(fresh, nft.uri) : undefined };
          }),
        );
      }
      if (fresh.cardsPerPack > 0) {
        rememberPacks(address, [asset!, ...moreAssets].map((a) => a.address));
        setPackTick((t) => t + 1);
      }
      setMinted({ number: fresh.minted + 1n, count: n, asset: asset!.address, nfts });
      await refresh();
    } catch (e) {
      setFailure(programError(e)?.code === 6010 ? NOT_ALONE : explain(e, programError));
      await refresh();
    } finally {
      setBusy('');
    }
  }

  /** The rest of the drop's pictures, as the wallet that created it, from the list kept for it. */
  async function load() {
    if (!address || !connected || !pics.listed) return;
    setFailure('');
    setBusy('load');
    try {
      await finishLoading(client, address, pics.listed, setLoadStep);
      forgetList(address);
      await refresh();
    } catch (e) {
      setFailure(`Loading stopped. ${explain(e, programError)} The ${packDrop ? 'designs' : 'pictures'} loaded so far stay in; finish loading to add the rest.`);
      await refresh();
    } finally {
      setLoadStep(undefined);
      setBusy('');
    }
  }

  async function take() {
    if (!address || !connected) return;
    setFailure('');
    setBusy('take');
    try {
      await send(client, [await handBackInstruction({ program: PROGRAM, drop: address, state: drop, creator: client.payer })]);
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
      await navigator.clipboard.writeText(shareUrl);
      setCopied(true);
      setTimeout(() => setCopied(false), 2000);
    } catch {}
  }

  return (
    <div className="wrap page">
      <div className={created ? 'drop has-created' : 'drop'}>
        {created && (
          <section className="created" aria-labelledby="created-title">
            <h2 id="created-title">Your drop is open.</h2>
            <p>{packDrop ? 'Share this page’s link. Anyone who opens it can buy a pack, and open it here.' : 'Share this page’s link. Anyone who opens it can mint the next one.'}</p>
            <div className="share">
              <label className="visually-hidden" htmlFor="share-link">The drop’s link</label>
              <input id="share-link" type="text" readOnly value={shareUrl} onFocus={(e) => e.currentTarget.select()} />
              <button className="button small" type="button" onClick={() => void copyLink()}>
                {copied ? <><Check width={16} height={16} /> Copied</> : <><Copy width={16} height={16} /> Copy the link</>}
              </button>
            </div>
          </section>
        )}
        <div className="drop-art">
          {packDrop ? (
          <Print
            seed={address}
            className="pack-print"
            picture={picture}
            alt={`The pack of ${name}: a sealed wrapper with ${k} ${k === 1 ? 'card' : 'cards'} in it`}
            waiting={looked ? 'The pack’s picture is not available yet. It appears here within a few minutes of the drop’s creation.' : <><span className="spinner" aria-hidden="true" style={{ display: 'inline-block', verticalAlign: '-0.15em', marginRight: '0.5rem' }} />Fetching the pack’s picture from Arweave…</>}
            title={soldOut ? `${name} packs` : `${drop.namePrefix}${drop.minted + 1n}`}
            subtitle={soldOut ? 'Every pack has been sold' : `The next pack, sealed, ${k} ${k === 1 ? 'card' : 'cards'} inside`}
            number={soldOut ? drop.cap.toString() : (drop.minted + 1n).toString()}
            of={drop.cap.toString()}
            stamp={soldOut ? 'Sold out' : undefined}
          />
          ) : random ? (
            <PictureFan
              seed={address}
              shown={pics.shown}
              waiting={pics.looked ? 'The pictures are not available yet. A new drop’s pictures appear here within a few minutes of its creation.' : <><span className="spinner" aria-hidden="true" style={{ display: 'inline-block', verticalAlign: '-0.15em', marginRight: '0.5rem' }} />Fetching the pictures from Arweave…</>}
              title={soldOut ? name : `One of ${drop.pictures} pictures`}
              subtitle={soldOut ? 'Every one has been minted' : 'The next one to mint, drawn at random'}
              number={soldOut ? drop.cap.toString() : (drop.minted + 1n).toString()}
              of={drop.cap.toString()}
              stamp={soldOut ? 'Sold out' : undefined}
            />
          ) : (
          <Print
            seed={address}
            picture={picture}
            alt={`The picture of ${name}`}
            waiting={looked ? 'The picture is not available yet. A new drop’s picture appears here within a few minutes of its creation.' : <><span className="spinner" aria-hidden="true" style={{ display: 'inline-block', verticalAlign: '-0.15em', marginRight: '0.5rem' }} />Fetching the picture from Arweave…</>}
            title={soldOut ? name : `${drop.namePrefix}${drop.minted + 1n}`}
            subtitle={soldOut ? 'Every one has been minted' : 'The next one to mint'}
            number={soldOut ? drop.cap.toString() : (drop.minted + 1n).toString()}
            of={drop.cap.toString()}
            stamp={soldOut ? 'Sold out' : undefined}
          />
          )}
        </div>

        <div className="drop-info">

          <div className="stack" style={{ '--gap': '0.9rem' } as React.CSSProperties}>
            <p>{status}</p>
            <h1>{name}</h1>
            {description && <p className="drop-desc">{description}</p>}
          </div>

          <section className="buy" aria-label={packDrop ? 'Buy packs' : 'Mint'}>
            <div className="price-row">
              <div>
                <p className="price-label">{drop.phases.length > 1 ? `Price of ${packDrop ? 'a pack' : 'one'}, phase ${phase + 1} of ${drop.phases.length}` : packDrop ? 'Price of a pack' : 'Price of one'}</p>
                <p className="price">{price === 0n ? 'Free' : <>{sol(price)}<small>SOL</small></>}</p>
                {next && <p className="muted" style={{ fontSize: '0.9rem' }}>{next.price === 0n ? 'Free' : `${sol(next.price)} SOL`} from {when(next.start)}</p>}
              </div>
              {packDrop ? (
                <p className="count">
                  <b>{drop.minted.toString()}</b> of {drop.cap.toString()} packs sold
                  <br /><span className="muted"><b className="count-small">{openedPacks.toString()}</b> opened{left > 0n ? `, ${left} left` : ''}</span>
                </p>
              ) : (
              <p className="count">
                <b>{drop.minted.toString()}</b> of {drop.cap.toString()} minted
                {left > 0n && <><br /><span className="muted">{left.toString()} left</span></>}
              </p>
              )}
            </div>
            <Meter minted={drop.minted} cap={drop.cap} />
            {loadingPictures && pictures && !soldOut && (
              <div className="loading-pictures" role="status">
                {packDrop
                  ? <p><b>Loading designs: {pictures.loaded} of {pictures.count}.</b> This drop sells no packs until every design is in.</p>
                  : <p><b>Loading pictures: {pictures.loaded} of {pictures.count}.</b> This drop takes no mints until every picture is in.</p>}
                {me === pictures.loader ? (
                  pics.listed ? (
                    listProblem(pictures, pics.listed, me as Address) ? <p className="problem">{listProblem(pictures, pics.listed, me as Address)}</p> : (
                      <button className="button wide" disabled={busy !== ''} onClick={() => void load()}>
                        {busy === 'load'
                          ? <><span className="spinner" aria-hidden="true" />{loadStep ? loadStep.kind === 'approve' ? loadStep.all ? `Approve ${loadStep.batches} batches in your wallet` : `Batch ${loadStep.batch} of ${loadStep.batches}: approve in your wallet` : `Loading batch ${loadStep.batch} of ${loadStep.batches}…` : 'Getting ready…'}</>
                          : `Finish loading: ${pictures.count - pictures.loaded} more ${packDrop ? (pictures.count - pictures.loaded === 1 ? 'design' : 'designs') : pictures.count - pictures.loaded === 1 ? 'picture' : 'pictures'}`}
                      </button>
                    )
                  ) : (
                    <p className="muted">The list of the {packDrop ? 'designs' : 'pictures'} is on its way from Arweave, where it was stored when the drop was created. Finishing becomes possible here as soon as it arrives, within a few minutes.</p>
                  )
                ) : (
                  <p className="muted">{connected ? 'Only the wallet that created the drop can load them.' : 'Its creator loads them with the wallet that created it.'}</p>
                )}
              </div>
            )}
            {most > 1 && !soldOut && !loadingPictures && (
              <div className="picks" role="group" aria-label={packDrop ? 'How many packs to buy' : 'How many to mint'}>
                {Array.from({ length: most }, (_, i) => i + 1).map((k) => (
                  <button key={k} type="button" aria-pressed={n === k} disabled={busy !== ''} onClick={() => setCount(k)}>{k}</button>
                ))}
              </div>
            )}
            {state.ok ? (
              <button className="button big wide" disabled={!connected || busy !== ''} onClick={() => void mint()}>
                {busy === 'mint'
                  ? <><span className="spinner" aria-hidden="true" />{packDrop ? 'Buying…' : 'Minting…'}</>
                  : packDrop
                    ? `${price === 0n ? 'Claim' : 'Buy'} ${n === 1 ? 'one pack' : `${n} packs`}${price === 0n ? '' : ` for ${sol(price * BigInt(n))} SOL`}`
                    : `Mint ${n === 1 ? 'one' : n}${price === 0n ? '' : ` for ${sol(price * BigInt(n))} SOL`}`}
              </button>
            ) : loadingPictures && !soldOut ? null : (
              <p className="note"><Lock /> <span>{state.why}</span></p>
            )}
            {!loadingPictures && packDrop && <p className="fee">
              {price === 0n ? 'Free' : `${sol(price * BigInt(n))} SOL`}, plus about {packRent ? sol(((packRent * BigInt(n)) / 100_000n + 1n) * 100_000n) : '0.002'} SOL that Solana and Metaplex take for {n === 1 ? 'the pack itself' : 'the packs themselves'}.
              {n > 1 && ' One claim sells them all, numbered one after another, or none if fewer are left.'}
              {opening && <> Opening a pack later costs its holder about {sol(((opening.cost) / 100_000n + 1n) * 100_000n)} SOL more, for its {k === 1 ? 'card' : `${k} cards`}.</>}
              {state.ok && !connected && <> Connect a wallet to buy. It needs a little devnet SOL, which <a href="https://faucet.solana.com">the faucet</a> gives away.</>}
            </p>}
            {!loadingPictures && !packDrop && <p className="fee">
              {price === 0n ? 'Free' : `${sol(price * BigInt(n))} SOL`}, plus about {n === 1 ? '0.003 SOL' : `${(0.003 * n).toFixed(3)} SOL`} that Solana and Metaplex take for {n === 1 ? 'the NFT itself' : 'the NFTs themselves'}.
              {random ? (n > 1 ? ' One claim mints them all, each drawn at random on its own, or none if fewer are left.' : ' Its picture is drawn at random when it is minted.') : n > 1 && ' One claim mints them all, numbered one after another, or none if fewer are left.'}
              {state.ok && !connected && <> Connect a wallet to mint. It needs a little devnet SOL, which <a href="https://faucet.solana.com">the faucet</a> gives away.</>}
            </p>}
            {minted?.nfts && (
              <div className="got" role="status">
                <span className="got-thumbs" aria-hidden="true">
                  {minted.nfts.map((nft, i) => {
                    const img = nft.picture !== undefined ? pics.shown[nft.picture]?.image : undefined;
                    return (
                      <span className="got-thumb" key={nft.asset} style={{ '--i': i } as React.CSSProperties}>
                        {/* eslint-disable-next-line @next/next/no-img-element */}
                        {img ? <img src={img} alt="" /> : <WaitingArt seed={`${address}:${nft.picture ?? i}`} />}
                      </span>
                    );
                  })}
                </span>
                <p>
                  {minted.nfts.length === 1 ? (
                    <>You minted <strong>{minted.nfts[0]!.name}</strong>. <a href={explorer('address', minted.nfts[0]!.asset)}>See it on the explorer</a></>
                  ) : (
                    <>
                      You minted {minted.nfts.length}:{' '}
                      {minted.nfts.map((nft, i) => (
                        <span key={nft.asset}>
                          {i > 0 && (i === minted.nfts!.length - 1 ? ' and ' : ', ')}
                          <a href={explorer('address', nft.asset)}><strong>{nft.name}</strong></a>
                        </span>
                      ))}
                      .
                    </>
                  )}
                </p>
              </div>
            )}
            {minted && !minted.nfts && packDrop && (
              <div className="got" role="status">
                <span className="got-thumb" aria-hidden="true">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  {picture ? <img src={picture} alt="" /> : <WaitingArt seed={address} />}
                  <b>#{minted.number.toString()}</b>
                </span>
                <p>
                  You bought <strong>{drop.namePrefix}{minted.number.toString()}</strong>
                  {minted.count > 1 && <> to <strong>{drop.namePrefix}{(minted.number + BigInt(minted.count) - 1n).toString()}</strong></>}, sealed. <a href="#your-packs-title">Open {minted.count > 1 ? 'them' : 'it'} below</a>, now or whenever you like.
                </p>
              </div>
            )}
            {minted && !minted.nfts && !packDrop && (
              <div className="got" role="status">
                <span className="got-thumb" aria-hidden="true">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  {picture ? <img src={picture} alt="" /> : <WaitingArt seed={address} />}
                  <b>#{minted.number.toString()}</b>
                </span>
                <p>
                  You minted <strong>{drop.namePrefix}{minted.number.toString()}</strong>
                  {minted.count > 1 && <> to <strong>{drop.namePrefix}{(minted.number + BigInt(minted.count) - 1n).toString()}</strong></>}. <a href={explorer('address', minted.asset)}>See it on the explorer</a>
                </p>
              </div>
            )}
            {failure && <p className="note bad" role="alert"><Alert /> <span>{failure}</span></p>}
          </section>

          {packDrop && <YourPacks address={address} loaded={loaded} art={picture} designs={pics.shown} tick={packTick} onOpened={() => void refresh()} />}

          {random && <PictureGrid seed={address} shown={pics.shown} loading={loadingPictures} packs={packDrop} />}

          <dl className="facts">
            {drop.others.length > 0 && (
              <>
                <dt>Paid to</dt>
                <dd>
                  {[{ address: drop.treasury, share: drop.treasuryShare }, ...drop.others].map((o, i) => (
                    <span key={o.address}>
                      {i > 0 && ', '}
                      <a className="address" href={explorer('address', o.address)}>{shortAddress(o.address)}</a> {o.share}%
                    </span>
                  ))}
                </dd>
              </>
            )}
            {drop.phases.length > 1 && (
              <>
                <dt>Phases</dt>
                <dd>
                  {drop.phases.map((p, i) => (
                    <span key={i} style={{ display: 'block', fontWeight: i === phase && state.ok ? 600 : 400 }}>
                      {p.price === 0n ? 'Free' : `${sol(p.price)} SOL`}{i === 0 ? (p.start !== 0n ? ` from ${when(p.start)}` : ' at first') : ` from ${when(p.start)}`}{p.hasAllowlist ? ', allowlist only' : ''}
                    </span>
                  ))}
                </dd>
              </>
            )}
            {packDrop && (<><dt>In a pack</dt><dd>{k} {k === 1 ? 'card' : 'cards'}, drawn when it is opened</dd></>)}
            {packDrop && (<><dt>Packs</dt><dd>{drop.minted.toString()} of {drop.cap.toString()} sold, {openedPacks.toString()} opened</dd></>)}
            {random && (<><dt>{packDrop ? 'Designs' : 'Pictures'}</dt><dd>{packDrop ? `${drop.pictures}, ${(drop.cap * BigInt(k)).toLocaleString('en')} cards in all` : `${drop.pictures}, each NFT drawn at random`}</dd></>)}
            <dt>Per wallet</dt>
            <dd>{drop.perWallet > 0 ? `At most ${drop.perWallet}${packDrop ? (drop.perWallet === 1 ? ' pack' : ' packs') : ''}` : 'No limit'}</dd>
            {drop.start !== 0n && (<><dt>Starts</dt><dd>{when(drop.start)}</dd></>)}
            {drop.stop !== 0n && (<><dt>Ends</dt><dd>{when(drop.stop)}</dd></>)}
            {drop.creator && (<><dt>Created by</dt><dd><a className="address" href={explorer('address', drop.creator)}>{shortAddress(drop.creator)}</a>{mine && <span className="muted" style={{ fontWeight: 400 }}> (you)</span>}</dd></>)}
          </dl>

          {packDrop && me !== undefined && me === drop.treasury && (
            <section className="yours" aria-labelledby="yours-title">
              <h2 id="yours-title">Your drop</h2>
              <p>It has collected {sol(drop.collected)} SOL, paid to your wallet as each pack was sold.</p>
              <p className="muted">A drop of packs never hands its collection back, so there is nothing to take back: nobody, you included, can change a pack or a card, and every pack can always be opened.</p>
            </section>
          )}

          {mine && (
            <section className="yours" aria-labelledby="yours-title">
              <h2 id="yours-title">Your drop</h2>
              <p>It has collected {sol(drop.collected)} SOL, paid to your wallet as each one was minted.</p>
              {handedBack || taken ? (
                <p className="note good"><Check /> <span>You control this drop’s collection.</span></p>
              ) : over ? (
                <p><button className="button" disabled={busy !== ''} onClick={() => void take()}>{busy === 'take' ? <><span className="spinner" aria-hidden="true" />Taking…</> : 'Take control of the collection'}</button></p>
              ) : (
                <p className="muted">You can take control of the collection once every NFT is minted{drop.stop !== 0n ? ' or the drop has ended' : ''}. Until then nobody can change it.</p>
              )}
            </section>
          )}

          <section className="held" aria-label="What holds for this drop">
            <p className="note">
              <Info />
              <span>
                {packDrop
                  ? 'Nobody can ever change this drop’s packs, its cards or its collection, not even its creator: it is never handed back. Every pack can always be opened, by whoever holds it.'
                  : drop.creator
                  ? handedBack
                    ? 'This drop is over and its creator now controls the collection: they can rename or change its NFTs.'
                    : 'While this drop runs, nobody can change its NFTs or mint outside it. Once it is over, its creator can take control of the collection and could then change them.'
                  : 'Nobody can ever change this drop’s NFTs or its collection.'}
              </span>
            </p>
            {packDrop ? (
              <>
                <p>
                  Pack drops are proven only in part. What is proven: a drop of packs is never handed back; a pack opens only for
                  the wallet that holds it, alone in its transaction, and each opening counts one pack; each card is drawn from a
                  design that has some left. That no design ever passes its supply over a whole drop is tested, not yet proven. The{' '}
                  <a href={REPOSITORY}>repository</a> says exactly what is proven and what is tested instead.
                </p>
                <ul className="held-proofs">
                  {HELD_PACKS.map((n) => (
                    <li key={n}><a href={`${REPOSITORY}/blob/main/contract/README.md#pack-drops-proven`}><Check /><code>{n}</code></a></li>
                  ))}
                </ul>
              </>
            ) : random ? (
              <>
                <p>
                  Random pictures are proven only in part. What is proven: the pictures are loaded once, in order, and add up to
                  the supply; each draw picks one of the drop’s pictures that has some left; no mint goes through until every
                  picture is loaded, or beside another program. Most of the theorems about a whole mint are still only about drops
                  of one picture. The <a href={REPOSITORY}>repository</a> says exactly what is proven and what is tested instead.
                </p>
                <ul className="held-proofs">
                  {HELD_RANDOM.map((n) => (
                    <li key={n}><a href={`${REPOSITORY}/blob/main/contract/README.md#random-pictures-proven`}><Check /><code>{n}</code></a></li>
                  ))}
                </ul>
              </>
            ) : (
              <>
                <p>The theorems behind this drop:</p>
                <ul className="held-proofs">
                  {HELD.map((n) => (
                    <li key={n}><Link href="/#proofs"><Check /><code>{n}</code></Link></li>
                  ))}
                </ul>
              </>
            )}
            <p className="muted" style={{ fontSize: '0.9rem' }}>
              Drop <a className="address" href={explorer('address', address)}>{shortAddress(address)}</a> on Solana devnet
            </p>
          </section>
        </div>
      </div>
    </div>
  );
}
