'use client';

import { useEffect, useMemo, useState } from 'react';
import { useRouter } from 'next/navigation';
import { generateKeyPairSigner } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { Alert, Check, Chevron, Image, Info } from '@/components/Icons';
import { Print } from '@/components/Print';
import { explain, rentFor, requireBalance } from '@/lib/chain';
import { PROGRAM } from '@/lib/config';
import { lamportsFromSol, secondsFromLocal, sol, utf8Length } from '@/lib/format';
import { type Picture, fitPicture } from '@/lib/image';
import { DROP_SIZE, MAX_CAP, MAX_COLLECTION_NAME, MAX_NAME_PREFIX, openDropInstructions, programError } from '@/lib/lean-drop';
import { dropMetadata, makeUploader, uriPrefixFor } from '@/lib/storage';

const STEPS = [
  ['Store the picture', 'on Arweave'],
  ['Store the description', 'on Arweave'],
  ['Approve in your wallet', 'one transaction'],
  ['Open the drop', 'on devnet'],
] as const;

const SUPPLY_PICKS = ['10', '100', '1000'];
const PRICE_PICKS = [['0', 'Free'], ['0.01', '0.01'], ['0.1', '0.1']] as const;

export function CreateForm() {
  const client = useClient<AppClient>();
  const connected = useConnectedWallet(client);
  const router = useRouter();

  const [picture, setPicture] = useState<Picture>();
  const [pictureProblem, setPictureProblem] = useState('');
  const [name, setName] = useState('');
  const [description, setDescription] = useState('');
  const [supply, setSupply] = useState('100');
  const [price, setPrice] = useState('0.01');
  const [perWallet, setPerWallet] = useState('');
  const [start, setStart] = useState('');
  const [stop, setStop] = useState('');
  const [step, setStep] = useState(-1);
  const [failure, setFailure] = useState('');
  const [limitsOpen, setLimitsOpen] = useState(false);
  const [dragging, setDragging] = useState(false);

  const preview = useMemo(() => (picture ? URL.createObjectURL(picture.blob) : undefined), [picture]);
  useEffect(() => () => { if (preview) URL.revokeObjectURL(preview); }, [preview]);

  // an NFT is named with the name, " #" and its number
  const namePrefix = `${name.trim()} #`;
  const problems = {
    name: !name.trim()
      ? 'Give the drop a name.'
      : utf8Length(namePrefix) > MAX_NAME_PREFIX || utf8Length(name.trim()) > MAX_COLLECTION_NAME
        ? 'That name is too long: about 30 letters fit.'
        : '',
    supply: /^\d+$/.test(supply) && BigInt(supply) >= 1n && BigInt(supply) <= MAX_CAP ? '' : 'A whole number, 1 or more.',
    price: lamportsFromSol(price) === undefined ? 'An amount of SOL, such as 0.05, or 0 for a free drop.' : '',
    perWallet: perWallet === '' || (/^\d+$/.test(perWallet) && Number(perWallet) >= 1 && Number(perWallet) <= 4294967295) ? '' : 'A whole number, or leave it empty.',
    dates: start && stop && secondsFromLocal(start) >= secondsFromLocal(stop) ? 'The drop has to start before it ends.' : '',
    picture: picture ? '' : 'Choose a picture.',
  };
  const ready = Object.values(problems).every((p) => !p);
  const working = step >= 0;
  const lamports = lamportsFromSol(price);
  const limitsSet = [perWallet, start, stop].filter(Boolean).length;

  async function choose(file: File | undefined) {
    setPictureProblem('');
    if (!file) return;
    try {
      setPicture(await fitPicture(file));
    } catch (e) {
      setPicture(undefined);
      setPictureProblem(e instanceof Error ? e.message : 'That file could not be read as a picture.');
    }
  }

  async function create() {
    if (!connected || !picture || !ready) return;
    setFailure('');
    try {
      // the drop's account, its collection's (about 0.0016 SOL) and the fee: checked before anything is
      // stored, since what is stored on Arweave stays there
      const dropRent = await rentFor(client, DROP_SIZE);
      await requireBalance(client, client.payer.address, dropRent + 2_000_000n, 'creating a drop');
      setStep(0);
      const uploader = await makeUploader();
      const image = await uploader.store(picture.blob, picture.type);
      setStep(1);
      const metadata = await uploader.store(JSON.stringify(dropMetadata(name.trim(), description.trim(), image, picture.type)), 'application/json');
      setStep(2);
      const drop = await generateKeyPairSigner();
      const me = client.payer.address;
      const instructions = await openDropInstructions({
        program: PROGRAM,
        drop,
        payer: client.payer,
        treasury: me,
        creator: me,
        cap: BigInt(supply),
        price: lamportsFromSol(price)!,
        perWallet: perWallet ? Number(perWallet) : 0,
        start: secondsFromLocal(start),
        stop: secondsFromLocal(stop),
        namePrefix,
        uriPrefix: uriPrefixFor(metadata),
        collectionName: name.trim(),
        collectionUri: metadata.url,
        dropRent,
      });
      await client.sendTransaction(instructions);
      setStep(3);
      // Arweave takes a few minutes to serve a new file: keep the picture at hand for the drop's page
      try {
        sessionStorage.setItem(`picture:${drop.address}`, image.url);
        const reader = new FileReader();
        reader.onload = () => {
          try { sessionStorage.setItem(`preview:${drop.address}`, String(reader.result)); } catch {}
          router.push(`/d/${drop.address}?created=1`);
        };
        reader.onerror = () => router.push(`/d/${drop.address}?created=1`);
        reader.readAsDataURL(picture.blob);
      } catch {
        router.push(`/d/${drop.address}?created=1`);
      }
    } catch (e) {
      setFailure(explain(e, programError));
      setStep(-1);
    }
  }

  const shownName = name.trim() && !problems.name ? name.trim() : '';
  const priceText = lamports === undefined ? '' : lamports === 0n ? 'Free' : `${sol(lamports)} SOL`;

  return (
    <form className="create" onSubmit={(e) => { e.preventDefault(); void create(); }}>
      <div className="create-preview">
        <label
          className={`choose${dragging ? ' dragging' : ''}`}
          onDragOver={(e) => { if (working) return; e.preventDefault(); setDragging(true); }}
          onDragLeave={() => setDragging(false)}
          onDrop={(e) => { e.preventDefault(); setDragging(false); if (!working) void choose(e.dataTransfer.files?.[0]); }}
        >
          <span className="visually-hidden">Picture</span>
          <Print
            seed="new"
            picture={preview}
            alt="The picture you chose"
            title={shownName ? `${shownName} #1` : <span className="muted">Your drop #1</span>}
            subtitle={priceText || 'Set a price'}
            number={1}
            of={problems.supply ? '?' : supply}
            over={
              <>
                {!preview && (
                  <span className="empty-pick">
                    <Image />
                    Choose a picture
                    <small>PNG, JPEG, WebP or GIF.<span className="hover-only"> Or drop one here.</span></small>
                  </span>
                )}
                {preview && !working && <span className="swap">Change the picture</span>}
                {working && (
                  <span className="working-veil">
                    <span>
                      <span className="spinner" aria-hidden="true" style={{ width: '1.6rem', height: '1.6rem' }} />
                      {STEPS[step]?.[0]}
                    </span>
                  </span>
                )}
              </>
            }
          />
          <input
            className="visually-hidden"
            type="file"
            accept="image/png,image/jpeg,image/webp,image/gif"
            disabled={working}
            onChange={(e) => void choose(e.target.files?.[0])}
          />
        </label>
        <p className="preview-note">
          {picture
            ? `Stored as ${picture.width} × ${picture.height}, ${Math.ceil(picture.blob.size / 1024)} KB. Pictures are kept under 100 KB so that storing them is free; a larger one is made smaller for you.`
            : 'This is how the first NFT of the drop will look.'}
        </p>
        {pictureProblem && <p className="note bad" role="alert" style={{ marginTop: '0.75rem' }}><Alert /> <span>{pictureProblem}</span></p>}
      </div>

      <div className="create-fields">
        <section className="panel" aria-labelledby="nfts-title">
          <div className="panel-title"><h2 id="nfts-title">The NFTs</h2></div>
          <div className="stack" style={{ '--gap': '1.4rem' } as React.CSSProperties}>
            <label className="field">
              <span>Name</span>
              <input type="text" value={name} onChange={(e) => setName(e.target.value)} placeholder="Lean Ape" maxLength={40} disabled={working} aria-invalid={!!(name && problems.name)} />
              <small>{shownName ? `The NFTs will be “${namePrefix}1”, “${namePrefix}2”, and so on.` : problems.name && name ? <span className="problem">{problems.name}</span> : 'The NFTs are named with this and their number.'}</small>
            </label>
            <label className="field">
              <span>Description</span>
              <textarea value={description} onChange={(e) => setDescription(e.target.value)} maxLength={600} disabled={working} />
              <small>Optional. Shown on the drop’s page and in wallets.</small>
            </label>
          </div>
        </section>

        <section className="panel" aria-labelledby="sale-title">
          <div className="panel-title"><h2 id="sale-title">How many, and for how much</h2></div>
          <div className="pair">
            <div className="field">
              <label>
                <span className="label">How many</span>
                <input type="text" inputMode="numeric" value={supply} onChange={(e) => setSupply(e.target.value.trim())} disabled={working} aria-invalid={!!problems.supply} />
              </label>
              <div className="picks" role="group" aria-label="Common sizes">
                {SUPPLY_PICKS.map((n) => (
                  <button key={n} type="button" aria-pressed={supply === n} disabled={working} onClick={() => setSupply(n)}>{Number(n).toLocaleString('en')}</button>
                ))}
              </div>
              <small>{problems.supply ? <span className="problem">{problems.supply}</span> : 'The drop never mints more than this.'}</small>
            </div>
            <div className="field">
              <label>
                <span className="label">Price of one, in SOL</span>
                <span className="with-unit">
                  <input type="text" inputMode="decimal" value={price} onChange={(e) => setPrice(e.target.value)} disabled={working} aria-invalid={!!problems.price} />
                  <em>SOL</em>
                </span>
              </label>
              <div className="picks" role="group" aria-label="Common prices">
                {PRICE_PICKS.map(([v, label]) => (
                  <button key={v} type="button" aria-pressed={lamports !== undefined && lamports === lamportsFromSol(v)} disabled={working} onClick={() => setPrice(v)}>{label}</button>
                ))}
              </div>
              <small>{problems.price ? <span className="problem">{problems.price}</span> : 'Paid straight to your wallet at each mint.'}</small>
            </div>
          </div>
        </section>

        <details
          className="panel more"
          open={limitsOpen || !!problems.perWallet || !!problems.dates}
          onToggle={(e) => setLimitsOpen((e.currentTarget as HTMLDetailsElement).open)}
        >
          <summary>
            <span>
              <h2>Limits, if you want them</h2>
              <span className="hint">{limitsSet ? `${limitsSet} set` : 'A most per wallet, a start, an end'}</span>
            </span>
            <Chevron />
          </summary>
          <div className="more-body stack" style={{ '--gap': '1.4rem' } as React.CSSProperties}>
            <label className="field">
              <span>Most one wallet may mint</span>
              <input type="text" inputMode="numeric" value={perWallet} onChange={(e) => setPerWallet(e.target.value.trim())} placeholder="No limit" disabled={working} aria-invalid={!!problems.perWallet} />
              {problems.perWallet && <small className="problem">{problems.perWallet}</small>}
            </label>
            <div className="pair">
              <label className="field">
                <span>Minting starts</span>
                <input type="datetime-local" value={start} onChange={(e) => setStart(e.target.value)} disabled={working} />
                <small>Empty: right away.</small>
              </label>
              <label className="field">
                <span>Minting ends</span>
                <input type="datetime-local" value={stop} onChange={(e) => setStop(e.target.value)} disabled={working} aria-invalid={!!problems.dates} />
                <small>Empty: when the last one is minted.</small>
              </label>
            </div>
            {problems.dates && <p className="problem">{problems.dates}</p>}
          </div>
        </details>
      </div>

      <div className="create-submit stack" style={{ '--gap': '1rem' } as React.CSSProperties}>
        {!problems.supply && lamports !== undefined && (
          <p className="summary">
            {lamports === 0n ? (
              <><b>{BigInt(supply).toLocaleString('en')}</b> free NFTs, numbered from 1.</>
            ) : (
              <><b>{BigInt(supply).toLocaleString('en')}</b> NFTs at <b>{sol(lamports)} SOL</b>: <b>{sol(lamports * BigInt(supply))} SOL</b> to your wallet if every one is minted.</>
            )}
          </p>
        )}

        <p className="note mark">
          <Info />
          <span>
            Creating a drop stores its picture, name and description on Arweave, where they are public and cannot be
            removed. When the drop is over (sold out, or past its end) you can take control of its collection.
          </span>
        </p>

        {working ? (
          <ol className="progress" aria-live="polite">
            {STEPS.map(([label, where], i) => (
              <li key={label} className={i < step ? 'done' : i === step ? 'doing' : ''}>
                <span className="dot">{i < step ? <Check /> : i === step ? <span className="spinner" aria-hidden="true" /> : null}</span>
                {label}
                <em>{i === step && i === 2 ? 'check your wallet' : where}</em>
              </li>
            ))}
          </ol>
        ) : (
          <div className="stack" style={{ '--gap': '0.85rem' } as React.CSSProperties}>
            <button className="button big wide" type="submit" disabled={!connected || !ready}>Create the drop</button>
            {!connected && <p className="muted" style={{ fontSize: '0.95rem' }}>Connect a wallet to create a drop. It pays a small devnet fee and receives the price of every mint.</p>}
            {connected && !ready && <p className="muted" style={{ fontSize: '0.95rem' }}>Still needed: {[problems.picture && 'a picture', problems.name && 'a name', (problems.supply || problems.price) && 'a valid number and price', (problems.perWallet || problems.dates) && 'valid limits'].filter(Boolean).join(', ')}.</p>}
            {failure && <p className="note bad" role="alert"><Alert /> <span>The drop was not created. {failure}</span></p>}
          </div>
        )}
      </div>
    </form>
  );
}
