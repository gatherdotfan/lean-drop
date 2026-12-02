'use client';

import { useEffect, useMemo, useState } from 'react';
import { useRouter } from 'next/navigation';
import { type Address, generateKeyPairSigner, isAddress } from '@solana/kit';
import { useConnectedWallet } from '@solana/kit-plugin-wallet/react';
import { useClient } from '@solana/react';
import type { AppClient } from '@/app/providers';
import { Alert, Check, Chevron, Image, Info } from '@/components/Icons';
import { Print } from '@/components/Print';
import { explain, rentFor, requireBalance } from '@/lib/chain';
import { PROGRAM } from '@/lib/config';
import { lamportsFromSol, secondsFromLocal, sol, utf8Length } from '@/lib/format';
import { type Picture, fitPicture } from '@/lib/image';
import { DROP_SIZE, MAX_CAP, MAX_COLLECTION_NAME, MAX_NAME_PREFIX, MAX_PHASES, MAX_TREASURIES, openDropInstructions, programError, shareOf } from '@/lib/lean-drop';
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
  const [split, setSplit] = useState<{ address: string; share: string }[]>([]);
  const [splitOpen, setSplitOpen] = useState(false);
  const [phases, setPhases] = useState<{ start: string; price: string }[]>([]);
  const [phasesOpen, setPhasesOpen] = useState(false);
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
    split: splitProblem(),
    phases: phasesProblem(),
  };
  const ready = Object.values(problems).every((p) => !p);
  const working = step >= 0;
  const lamports = lamportsFromSol(price);
  const limitsSet = [perWallet, start, stop].filter(Boolean).length;
  const others = split.map((row) => ({ address: row.address.trim() as Address, share: Number(row.share) }));
  const yourShare = 100 - others.reduce((n, o) => n + (Number.isFinite(o.share) ? o.share : 0), 0);

  // the wallets the price is split with: each a real address, named once and not your own, with a
  // whole percent of at least 1, and at least 1 percent left for you
  function splitProblem(): string {
    const me = connected?.account.address;
    const seen = new Set<string>(me ? [me] : []);
    for (const row of split) {
      const a = row.address.trim();
      if (!isAddress(a)) return 'Each wallet you split with needs a Solana address.';
      if (seen.has(a)) return 'Each wallet can be named once, and not your own.';
      seen.add(a);
      if (!/^\d+$/.test(row.share) || Number(row.share) < 1) return 'Each share is a whole percent, at least 1.';
    }
    if (split.reduce((n, r) => n + (Number(r.share) || 0), 0) > 99) return 'Leave yourself at least 1 percent.';
    return '';
  }

  // the later phases: each with a start after the one before (and before the drop ends), and a price
  function phasesProblem(): string {
    let last = secondsFromLocal(start);
    for (const phase of phases) {
      if (!phase.start) return 'Each phase needs the time it starts.';
      const at = secondsFromLocal(phase.start);
      if (at <= last) return phases.length > 1 || start ? 'Each phase has to start after the one before.' : 'Each phase has to start after the drop does.';
      if (lamportsFromSol(phase.price) === undefined) return 'Each phase’s price is an amount of SOL, such as 0.05, or 0.';
      last = at;
    }
    if (phases.length > 0 && stop && secondsFromLocal(stop) <= last) return 'The drop has to end after its last phase starts.';
    return '';
  }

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
        others,
        creator: me,
        cap: BigInt(supply),
        price: lamportsFromSol(price)!,
        perWallet: perWallet ? Number(perWallet) : 0,
        start: secondsFromLocal(start),
        stop: secondsFromLocal(stop),
        phases: phases.map((phase) => ({ start: secondsFromLocal(phase.start), price: lamportsFromSol(phase.price)! })),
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
          open={splitOpen || split.length > 0 || !!problems.split}
          onToggle={(e) => setSplitOpen((e.currentTarget as HTMLDetailsElement).open)}
        >
          <summary>
            <span>
              <h2>Split the price, if you want</h2>
              <span className="hint">{split.length ? `${split.length + 1} wallets, you ${yourShare}%` : 'Up to three more wallets, each with a share'}</span>
            </span>
            <Chevron />
          </summary>
          <div className="more-body stack" style={{ '--gap': '1.2rem' } as React.CSSProperties}>
            <p className="muted" style={{ fontSize: '0.95rem' }}>Each mint pays every wallet its share at once, and you what is left. A split cannot be changed after the drop is created.</p>
            {split.map((row, i) => (
              <div className="pair" key={i}>
                <label className="field">
                  <span>Wallet {i + 2}</span>
                  <input type="text" value={row.address} placeholder="A Solana address" disabled={working} spellCheck={false}
                    onChange={(e) => setSplit(split.map((r, j) => (j === i ? { ...r, address: e.target.value } : r)))} />
                </label>
                <div className="field">
                  <label>
                    <span className="label">Its share</span>
                    <span className="with-unit">
                      <input type="text" inputMode="numeric" value={row.share} disabled={working}
                        onChange={(e) => setSplit(split.map((r, j) => (j === i ? { ...r, share: e.target.value.trim() } : r)))} />
                      <em>%</em>
                    </span>
                  </label>
                  <small><button type="button" className="linkish" disabled={working} onClick={() => setSplit(split.filter((_, j) => j !== i))}>Remove this wallet</button></small>
                </div>
              </div>
            ))}
            {split.length < MAX_TREASURIES - 1 && (
              <p><button type="button" className="button small quiet" disabled={working} onClick={() => setSplit([...split, { address: '', share: '10' }])}>Add a wallet</button></p>
            )}
            {split.length > 0 && (problems.split ? <p className="problem">{problems.split}</p> : <p>You get <b>{yourShare}%</b>, and what rounding leaves.</p>)}
          </div>
        </details>

        <details
          className="panel more"
          open={phasesOpen || phases.length > 0 || !!problems.phases}
          onToggle={(e) => setPhasesOpen((e.currentTarget as HTMLDetailsElement).open)}
        >
          <summary>
            <span>
              <h2>Sell in phases, if you want</h2>
              <span className="hint">{phases.length ? `${phases.length + 1} phases` : 'Up to two later phases, each at its own price'}</span>
            </span>
            <Chevron />
          </summary>
          <div className="more-body stack" style={{ '--gap': '1.2rem' } as React.CSSProperties}>
            <p className="muted" style={{ fontSize: '0.95rem' }}>
              The first phase sells at the price above, from the drop’s start. Each later phase begins at its time, at
              its own price, and lasts until the next begins or the drop ends. Phases cannot be changed after the drop is created.
            </p>
            {phases.map((phase, i) => (
              <div className="pair" key={i}>
                <label className="field">
                  <span>Phase {i + 2} starts</span>
                  <input type="datetime-local" value={phase.start} disabled={working}
                    onChange={(e) => setPhases(phases.map((p, j) => (j === i ? { ...p, start: e.target.value } : p)))} />
                </label>
                <div className="field">
                  <label>
                    <span className="label">Its price of one</span>
                    <span className="with-unit">
                      <input type="text" inputMode="decimal" value={phase.price} disabled={working}
                        onChange={(e) => setPhases(phases.map((p, j) => (j === i ? { ...p, price: e.target.value } : p)))} />
                      <em>SOL</em>
                    </span>
                  </label>
                  <small><button type="button" className="linkish" disabled={working} onClick={() => setPhases(phases.filter((_, j) => j !== i))}>Remove this phase</button></small>
                </div>
              </div>
            ))}
            {phases.length < MAX_PHASES - 1 && (
              <p><button type="button" className="button small quiet" disabled={working} onClick={() => setPhases([...phases, { start: '', price: price }])}>Add a phase</button></p>
            )}
            {problems.phases && <p className="problem">{problems.phases}</p>}
          </div>
        </details>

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
            {phases.length > 0 && !problems.phases ? (
              <><b>{BigInt(supply).toLocaleString('en')}</b> NFTs in {phases.length + 1} phases: {[lamports, ...phases.map((p) => lamportsFromSol(p.price)!)].map((l, i) => (
                <span key={i}>{i > 0 && (i === phases.length ? ', then ' : ', ')}<b>{l === 0n ? 'free' : `${sol(l)} SOL`}</b></span>
              ))}{split.length > 0 && !problems.split ? `, split ${yourShare}% to you` : ''}.</>
            ) : lamports === 0n ? (
              <><b>{BigInt(supply).toLocaleString('en')}</b> free NFTs, numbered from 1.</>
            ) : (
              split.length > 0 && !problems.split ? (
                <><b>{BigInt(supply).toLocaleString('en')}</b> NFTs at <b>{sol(lamports)} SOL</b>: <b>{sol((lamports - others.reduce((n, o) => n + shareOf(lamports, o.share), 0n)) * BigInt(supply))} SOL</b> to your wallet and <b>{sol(others.reduce((n, o) => n + shareOf(lamports, o.share), 0n) * BigInt(supply))} SOL</b> to the others if every one is minted.</>
              ) : (
                <><b>{BigInt(supply).toLocaleString('en')}</b> NFTs at <b>{sol(lamports)} SOL</b>: <b>{sol(lamports * BigInt(supply))} SOL</b> to your wallet if every one is minted.</>
              )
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
            {connected && !ready && <p className="muted" style={{ fontSize: '0.95rem' }}>Still needed: {[problems.picture && 'a picture', problems.name && 'a name', (problems.supply || problems.price) && 'a valid number and price', problems.split && 'a valid split', problems.phases && 'valid phases', (problems.perWallet || problems.dates) && 'valid limits'].filter(Boolean).join(', ')}.</p>}
            {failure && <p className="note bad" role="alert"><Alert /> <span>The drop was not created. {failure}</span></p>}
          </div>
        )}
      </div>
    </form>
  );
}
