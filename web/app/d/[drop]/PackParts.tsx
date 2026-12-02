'use client';

import { useCallback, useEffect, useRef, useState } from 'react';
import { type Address, fetchEncodedAccount, generateKeyPairSigner } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { WaitingArt } from '@/components/Art';
import { Alert } from '@/components/Icons';
import { type HeldPack, type LoadedDrop, explain, loadPacksOf, rememberedPacks, rentOnCluster, requireBalance, send } from '@/lib/chain';
import { PROGRAM, explorer } from '@/lib/config';
import { sol } from '@/lib/format';
import { cardOf, decodeAsset, openPackInstructions, openingCost, programError } from '@/lib/lean-drop';
import type { ShownPicture } from './RandomParts';

/** What to say when an opening is refused because its transaction had another program in it. */
const NOT_ALONE =
  'Your wallet added instructions of its own to this transaction, as some wallets do to guard every transaction. ' +
  'A pack opens only in a transaction with nothing else in it, so that nobody can pick their cards, and so this one ' +
  'was refused. The pack is still sealed and nothing was paid. To open it, turn that protection off in your wallet’s ' +
  'settings if it has such a setting, or use another wallet.';
const NOT_THE_HOLDER = 'The connected wallet does not hold this pack any more: it may have been sent or sold. Nothing was opened.';

/** Everything an error and its causes say, as text. */
function allOf(e: unknown): string {
  const seen = new Set<unknown>();
  let all = String((e as Error)?.message ?? e);
  for (let cur: unknown = e; cur && typeof cur === 'object' && !seen.has(cur); ) {
    seen.add(cur);
    all += ' ' + String((cur as Error).message ?? '') + ' ' + JSON.stringify(cur, (_, v) => (typeof v === 'bigint' ? v.toString() : v));
    cur = (cur as { cause?: unknown }).cause ?? (cur as { context?: unknown }).context;
  }
  return all;
}

/** Why an opening was refused, in plain words. */
export function whyNotOpened(e: unknown): string {
  const code = programError(e)?.code;
  if (code === 6010) return NOT_ALONE;
  if (code !== undefined) return explain(e, programError);
  if (/IllegalOwner|ILLEGAL_OWNER|owner is not allowed/i.test(allOf(e))) return NOT_THE_HOLDER;
  return explain(e, programError);
}

export type OpenedCard = { asset: Address; name: string; design?: number };
export type Opened = { pack: string; cards: OpenedCard[] };

/** The connected wallet's sealed packs of a drop, each with a button that opens it; and, once one is
 * opened, its cards revealed. `tick` changes when the page has just sold packs, to look again. */
export function YourPacks({ address, loaded, art, designs, tick, onOpened }: {
  address: Address; loaded: LoadedDrop; art?: string; designs: ShownPicture[]; tick: number; onOpened: () => void;
}) {
  const client = useClient<AppClient>();
  const connected = useConnectedWallet(client);
  const me = connected?.account.address as Address | undefined;
  const { drop, pictures } = loaded;
  const [held, setHeld] = useState<{ of: string; packs: HeldPack[]; listed: boolean }>();
  const [opening, setOpening] = useState('');
  const [failure, setFailure] = useState<{ pack: string; why: string }>();
  const [opened, setOpened] = useState<Opened>();
  const [rent, setRent] = useState<(bytes: bigint) => bigint>();
  const revealRef = useRef<HTMLElement>(null);

  useEffect(() => {
    let live = true;
    void rentOnCluster(client).then((r) => { if (live) setRent(() => r); }).catch(() => {});
    return () => { live = false; };
  }, [client]);

  const look = useCallback(async () => {
    if (!me) return setHeld(undefined);
    try {
      const found = await loadPacksOf(client, address, drop, me);
      setHeld({ of: me, ...found });
    } catch {
      setHeld((was) => was ?? { of: me, packs: [], listed: false });
    }
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [client, address, me, drop.collection, drop.uriPrefix]);
  useEffect(() => { void look(); }, [look, tick]);

  const cost = rent ? openingCost(drop, pictures, rent) : undefined;
  const k = drop.cardsPerPack;
  const loading = !pictures || pictures.loaded < pictures.count;

  async function open(pack: HeldPack) {
    if (!me || opening) return;
    setFailure(undefined);
    setOpened(undefined);
    setOpening(pack.address);
    try {
      const cards = await Promise.all(Array.from({ length: k }, () => generateKeyPairSigner()));
      if (cost) await requireBalance(client, client.payer.address, cost.cards + 5_000n * BigInt(k + 1), 'opening this pack');
      // alone in its transaction: the client adds only Compute Budget's instructions beside it
      await send(client, await openPackInstructions({ program: PROGRAM, drop: address, state: drop, holder: client.payer, pack: pack.address, cards }));
      // the cards, as Core keeps them: which design each one drew
      const read = await Promise.all(
        cards.map(async (c, i) => {
          const account = await fetchEncodedAccount(client.rpc, c.address);
          const nft = account.exists ? decodeAsset(account.data) : undefined;
          return { asset: c.address, name: nft?.name ?? `Card ${i + 1}`, design: nft ? cardOf(drop, nft) : undefined };
        }),
      );
      setOpened({ pack: pack.asset.name, cards: read });
      requestAnimationFrame(() => revealRef.current?.focus({ preventScroll: false }));
      onOpened();
      await look();
    } catch (e) {
      setFailure({ pack: pack.address, why: whyNotOpened(e) });
      await look();
    } finally {
      setOpening('');
    }
  }

  const packs = held && held.of === me ? held.packs : undefined;
  const kept = me ? rememberedPacks(address).length : 0;

  return (
    <section className="your-packs" aria-labelledby="your-packs-title">
      <div className="pictures-head">
        <h2 id="your-packs-title">Your packs</h2>
        <p className="muted">
          A pack is opened by whoever holds it, whenever they like: it is burned, and its {k} {k === 1 ? 'card is' : 'cards are'} drawn then.
          {cost && <> Opening one costs about <b>{sol(round(cost.cost))} SOL</b>: {k === 1 ? 'its card’s' : `its ${k} cards’`} rent and Metaplex Core’s fee, {sol(round(cost.cards))} SOL, less {sol(round(cost.back))} SOL that comes back from the pack.</>}
        </p>
      </div>

      {opened && (
        <Reveal ref={revealRef} opened={opened} art={art} designs={designs} seed={address} close={() => setOpened(undefined)} />
      )}

      {!me ? (
        <p className="note"><span>Connect a wallet to see the packs it holds and open them.</span></p>
      ) : !packs ? (
        <p className="muted small"><span className="spinner" aria-hidden="true" style={{ verticalAlign: '-0.15em', marginRight: '0.45rem' }} />Looking for this wallet’s packs…</p>
      ) : packs.length === 0 ? (
        <p className="note"><span>{opened ? 'That was this wallet’s last sealed pack of this drop.' : 'This wallet holds no sealed pack of this drop.'}{loading ? '' : drop.minted < drop.cap ? ' Buy one above.' : ''}</span></p>
      ) : (
        <ul className="pack-list">
          {packs.map((p) => (
            <li key={p.address}>
              <span className="pack-thumb" aria-hidden="true">
                {/* eslint-disable-next-line @next/next/no-img-element */}
                {art ? <img src={art} alt="" /> : <WaitingArt seed={address} />}
              </span>
              <span className="pack-name">
                <b>{p.asset.name}</b>
                <small>Sealed · <a href={explorer('address', p.address)}>on the explorer</a></small>
              </span>
              <button className="button small" disabled={!!opening} onClick={() => void open(p)} aria-describedby={failure?.pack === p.address ? `fail-${p.address}` : undefined}>
                {opening === p.address ? <><span className="spinner" aria-hidden="true" />Opening…</> : 'Open'}
                {opening !== p.address && <span className="visually-hidden"> {p.asset.name}</span>}
              </button>
              {failure?.pack === p.address && <p className="note bad pack-fail" role="alert" id={`fail-${p.address}`}><Alert /> <span>{failure.why}</span></p>}
            </li>
          ))}
        </ul>
      )}
      {failure && !packs?.some((p) => p.address === failure.pack) && <p className="note bad" role="alert"><Alert /> <span>{failure.why}</span></p>}
      {held && !held.listed && kept > 0 && (
        <p className="muted small">Devnet did not answer the request for every pack this wallet holds, so these are the packs this browser bought. A pack sent to this wallet shows once it answers.</p>
      )}
    </section>
  );
}

/** Up to a ten-thousandth of a SOL, for "about". */
const round = (l: bigint) => ((l + 99_999n) / 100_000n) * 100_000n;

/** The moment a pack is opened: its wrapper torn along the perforation, and its cards dealt out of it and
 * turned over one by one, as read back from the NFTs themselves. With reduced motion, the cards are
 * simply there, face up. */
function Reveal({ ref, opened, art, designs, seed, close }: {
  ref: React.Ref<HTMLElement>; opened: Opened; art?: string; designs: ShownPicture[]; seed: string; close: () => void;
}) {
  const names = opened.cards.map((c) => c.name);
  const list = names.length === 1 ? names[0] : `${names.slice(0, -1).join(', ')} and ${names[names.length - 1]}`;
  return (
    <section className="reveal" ref={ref} tabIndex={-1} aria-labelledby="reveal-title" style={{ '--k': opened.cards.length } as React.CSSProperties}>
      <h3 id="reveal-title">{opened.pack}, opened</h3>
      <p role="status">You got {list}.</p>
      <div className="reveal-stage">
        <div className="reveal-pack" aria-hidden="true">
          {art ? (
            <>
              {/* eslint-disable-next-line @next/next/no-img-element */}
              <img className="reveal-pack-top" src={art} alt="" />
              {/* eslint-disable-next-line @next/next/no-img-element */}
              <img className="reveal-pack-body" src={art} alt="" />
            </>
          ) : (
            <><span className="reveal-pack-top" /><span className="reveal-pack-body" /></>
          )}
        </div>
        <ul className="reveal-cards">
          {opened.cards.map((c, i) => {
            const image = c.design !== undefined ? designs[c.design]?.image : undefined;
            return (
              <li key={c.asset} style={{ '--i': i } as React.CSSProperties}>
                <div className="reveal-flip">
                  <figure className="print reveal-face">
                    <div className="print-picture">
                      {/* eslint-disable-next-line @next/next/no-img-element */}
                      {image ? <img src={image} alt={c.design !== undefined ? `The design ${designs[c.design]?.name}` : ''} /> : <WaitingArt seed={`${seed}:${c.design ?? i}`} />}
                    </div>
                    <figcaption><a href={explorer('address', c.asset)}>{c.name}</a></figcaption>
                  </figure>
                  <span className="reveal-back" aria-hidden="true" />
                </div>
              </li>
            );
          })}
        </ul>
      </div>
      <p><button type="button" className="button small" onClick={close}>Done</button></p>
    </section>
  );
}
