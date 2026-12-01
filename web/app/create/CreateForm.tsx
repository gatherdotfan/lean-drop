'use client';

import { useEffect, useMemo, useState } from 'react';
import { useRouter } from 'next/navigation';
import { generateKeyPairSigner } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { explain, rentFor } from '@/lib/chain';
import { PROGRAM } from '@/lib/config';
import { lamportsFromSol, secondsFromLocal, utf8Length } from '@/lib/format';
import { type Picture, fitPicture } from '@/lib/image';
import { DROP_SIZE, MAX_CAP, MAX_COLLECTION_NAME, MAX_NAME_PREFIX, openDropInstructions, programError } from '@/lib/lean-drop';
import { dropMetadata, makeUploader, uriPrefixFor } from '@/lib/storage';

const STEPS = ['Store the picture', 'Store the description', 'Approve in your wallet', 'Open the drop'] as const;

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
        dropRent: await rentFor(client, DROP_SIZE),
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

  return (
    <form className="form" onSubmit={(e) => { e.preventDefault(); void create(); }}>
      <div className="stack" style={{ '--gap': '1.75rem' } as React.CSSProperties}>
        <label className="field">
          <span>Name</span>
          <input type="text" value={name} onChange={(e) => setName(e.target.value)} placeholder="Lean Ape" maxLength={40} disabled={working} />
          <small>{name.trim() && !problems.name ? `The NFTs will be “${namePrefix}1”, “${namePrefix}2”, and so on.` : problems.name && name ? <span className="problem">{problems.name}</span> : 'The NFTs are named with this and their number.'}</small>
        </label>
        <label className="field">
          <span>Description</span>
          <textarea value={description} onChange={(e) => setDescription(e.target.value)} maxLength={600} disabled={working} />
          <small>Optional. Shown on the drop’s page and in wallets.</small>
        </label>
        <div className="pair">
          <label className="field">
            <span>How many</span>
            <input type="text" inputMode="numeric" value={supply} onChange={(e) => setSupply(e.target.value.trim())} disabled={working} />
            <small>{problems.supply ? <span className="problem">{problems.supply}</span> : 'The drop never mints more than this.'}</small>
          </label>
          <label className="field">
            <span>Price of one, in SOL</span>
            <input type="text" inputMode="decimal" value={price} onChange={(e) => setPrice(e.target.value)} disabled={working} />
            <small>{problems.price ? <span className="problem">{problems.price}</span> : 'Paid straight to your wallet at each mint.'}</small>
          </label>
        </div>
        <fieldset className="stack">
          <legend>Limits, if you want them</legend>
          <label className="field">
            <span>Most one wallet may mint</span>
            <input type="text" inputMode="numeric" value={perWallet} onChange={(e) => setPerWallet(e.target.value.trim())} placeholder="No limit" disabled={working} />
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
              <input type="datetime-local" value={stop} onChange={(e) => setStop(e.target.value)} disabled={working} />
              <small>Empty: when the last one is minted.</small>
            </label>
          </div>
          {problems.dates && <p className="problem">{problems.dates}</p>}
        </fieldset>

        <p className="said">
          Creating a drop stores its picture, name and description on Arweave, where they are public and cannot be
          removed. When the drop is over (sold out, or past its end) you can take control of its collection.
        </p>

        {working ? (
          <ol className="progress" aria-live="polite">
            {STEPS.map((label, i) => (
              <li key={label} className={i < step ? 'done' : i === step ? 'doing' : ''}>{label}</li>
            ))}
          </ol>
        ) : (
          <div className="stack">
            <button className="button" type="submit" disabled={!connected || !ready}>Create the drop</button>
            {!connected && <p className="muted">Connect a wallet to create a drop. It pays a small devnet fee and receives the price of every mint.</p>}
            {failure && <p className="said bad" role="alert">The drop was not created. {failure}</p>}
          </div>
        )}
      </div>

      <div className="stack">
        <label className="drop-zone">
          {preview ? <img src={preview} alt="The picture you chose" /> : <span>Choose a picture<br /><span className="muted">PNG, JPEG, WebP or GIF</span></span>}
          <input type="file" accept="image/png,image/jpeg,image/webp,image/gif" hidden disabled={working} onChange={(e) => void choose(e.target.files?.[0])} />
        </label>
        {picture && <p className="muted">Stored as {picture.width} × {picture.height}, {Math.ceil(picture.blob.size / 1024)} KB. Pictures are kept under 100 KB so that storing them is free; a larger one is made smaller for you.</p>}
        {pictureProblem && <p className="problem" role="alert">{pictureProblem}</p>}
      </div>
    </form>
  );
}
