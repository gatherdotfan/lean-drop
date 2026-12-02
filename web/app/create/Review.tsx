import type { ReactNode } from 'react';
import { lamportsFromSol, oddsText, shortAddress, sol } from '@/lib/format';
import { shareOf } from '@/lib/lean-drop';
import { type Draft, type KeptPicture, type Problems, type ShownPicture, cardsOf, supplyOf, totalOf } from './draft';

type Props = {
  draft: Draft;
  picture?: KeptPicture;
  /** A drop of several: each picture's file, by id. */
  files: Map<string, ShownPicture>;
  /** A drop of packs: the pack's art, as the app drew it. */
  packArt?: string;
  problems: Problems;
  /** The connected wallet, if there is one yet. */
  me?: string;
  /** About what creating the drop takes from the wallet, in lamports. */
  cost: bigint;
  /** Goes back to a step; left out once the drop is created, when nothing can be changed. */
  edit?: (step: number) => void;
  locked: boolean;
};

/** A `datetime-local` value as a date and time in the reader's own zone, with the zone named. */
export function localTime(value: string): string {
  const d = new Date(value);
  if (!Number.isFinite(d.getTime())) return value;
  return d.toLocaleString(undefined, { year: 'numeric', month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit', timeZoneName: 'short' });
}

const priceWords = (l: bigint) => (l === 0n ? 'Free' : `${sol(l)} SOL`);

/** "Name #1, Name #2 and so on, up to Name #100", or every name for a drop of three or fewer. */
function nftNames(name: string, supply: bigint): string {
  const n = (i: bigint | number) => `${name} #${i}`;
  if (supply === 1n) return n(1);
  if (supply === 2n) return `${n(1)} and ${n(2)}`;
  if (supply === 3n) return `${n(1)}, ${n(2)} and ${n(3)}`;
  return `${n(1)}, ${n(2)} and so on, up to ${n(supply)}`;
}

/** Everything the drop will be, in plain words, each with a way back to the step that sets it. */
export function Review({ draft, picture, files, packArt, problems, me, cost, edit, locked }: Props) {
  const name = draft.name.trim();
  const packs = draft.kind === 'packs';
  const several = draft.kind !== 'one';
  const cards = cardsOf(draft);
  // how many the drop sells: NFTs, or on a drop of packs, packs
  const supply = packs
    ? (problems.supply || problems.picture ? undefined : BigInt(draft.supply))
    : several ? (problems.supply || problems.picture ? undefined : totalOf(draft.pictures)) : problems.supply ? undefined : BigInt(draft.supply);
  // the supplies' sum: every NFT of a drop of several, every card of a drop of packs
  const cardsTotal = several ? totalOf(draft.pictures) : undefined;
  const firstNames = draft.pictures.slice(0, 2).map((p, i) => p.name.trim() || `${packs ? 'Design' : 'Picture'} ${i + 1}`);
  const first = lamportsFromSol(draft.price);
  const prices = [first, ...draft.phases.map((p) => lamportsFromSol(p.price))];
  const others = draft.split.map((r) => ({ address: r.address.trim(), share: Number(r.share) || 0 }));
  const yourShare = 100 - others.reduce((n, o) => n + o.share, 0);

  const row = (term: string, value: ReactNode, step?: number, what?: string) => (
    <div>
      <dt>{term}</dt>
      <dd>
        <div className="review-value">{value}</div>
        {step !== undefined && edit && (
          <button type="button" className="linkish edit" disabled={locked} onClick={() => edit(step)} aria-label={`Edit ${what ?? term.toLowerCase()}`}>
            Edit
          </button>
        )}
      </dd>
    </div>
  );

  // what the drop makes if every one sells: one amount at one price, or a range over the phases
  let total: ReactNode = '';
  if (supply !== undefined && prices.every((p) => p !== undefined)) {
    const ps = prices as bigint[];
    const lo = ps.reduce((a, b) => (b < a ? b : a)) * supply;
    const hi = ps.reduce((a, b) => (b > a ? b : a)) * supply;
    if (hi === 0n) total = packs ? 'Nothing: every pack is free.' : 'Nothing: every NFT is free.';
    else if (lo === hi) {
      const each = ps[0]!;
      const toOthers = others.reduce((n, o) => n + shareOf(each, o.share), 0n);
      total = others.length && !problems.split
        ? <>{sol(hi)} SOL<small>{sol((each - toOthers) * supply)} SOL to you and {sol(toOthers * supply)} SOL to the others.</small></>
        : <>{sol(hi)} SOL<small>All of it to your wallet.</small></>;
    } else {
      total = <>Between {sol(lo)} and {sol(hi)} SOL<small>Depending on the phase each one sells in{others.length && !problems.split ? `, ${yourShare}% of it to you` : ''}.</small></>;
    }
  }

  return (
    <dl className="review">
      {packs && row(
        'Pack',
        <span className="review-pack">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          {packArt ? <img src={packArt} alt="The pack’s picture, as the app drew it" /> : <span className="review-missing" />}
          <span>
            {cards ? `${cards} ${cards === 1 ? 'card' : 'cards'} in each pack` : <span className="problem">{problems.picture}</span>}
            <small>A pack is an NFT its holder can keep, send or sell. Opening it, at any time, burns it and gives its holder its cards, drawn then. The app drew its picture.</small>
          </span>
        </span>,
        1,
        'the cards in a pack',
      )}
      {several ? row(
        packs ? 'Card designs' : 'Pictures',
        <>
          {problems.picture && <p className="problem" style={{ marginTop: 0, marginBottom: '0.5rem' }}>{problems.picture}</p>}
          <ol className="review-pictures">
            {draft.pictures.map((p, i) => {
              const s = supplyOf(p.supply);
              const f = files.get(p.id);
              return (
                <li key={p.id}>
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  {f ? <img src={f.url} alt="" /> : <span className="review-missing" />}
                  <span className="review-pic-name">{p.name.trim() || <span className="problem">No name</span>}</span>
                  <span className="review-pic-supply">{s !== undefined ? `${s.toLocaleString('en')}${cardsTotal ? ` of ${cardsTotal.toLocaleString('en')}` : ''}` : '?'}</span>
                  <span className="review-pic-odds">{s !== undefined && cardsTotal ? oddsText(s, cardsTotal) : ''}</span>
                </li>
              );
            })}
          </ol>
          <small>{packs
            ? 'Each card is drawn at random, when its pack is opened, among the designs with any left: its chance is its design’s share of what is left.'
            : 'Each NFT is drawn at random among the pictures with any left, so each one’s chance is its share of what is left.'}</small>
        </>,
        1,
        packs ? 'the designs' : 'the pictures',
      ) : row(
        'Picture',
        picture ? (
          <span className="review-picture">
            {/* eslint-disable-next-line @next/next/no-img-element */}
            <img src={picture.dataUrl} alt="" />
            <span>{picture.width} × {picture.height}, {Math.ceil(picture.blob.size / 1024)} KB</span>
          </span>
        ) : <span className="problem">{problems.picture}</span>,
        1,
        'the picture',
      )}
      {row(
        'Name',
        problems.name ? <span className="problem">{problems.name}</span> : (
          packs
            ? <>{name}<small>The packs: “{name} Pack #1”{supply !== undefined && supply > 1n ? ` to “${name} Pack #${supply.toLocaleString('en')}”` : ''}. Each card is named after its design and numbered among all the cards: “{firstNames[0]} #1”{cardsTotal ? `, and so on up to #${cardsTotal.toLocaleString('en')}` : ''}.</small></>
          : several
            ? <>{name}<small>The drop and its collection. Each NFT is named after the picture it draws, with its number in the drop: “{firstNames[0]} #1” or “{firstNames[1] ?? firstNames[0]} #1”, and so on{supply !== undefined ? ` up to #${supply.toLocaleString('en')}` : ''}.</small></>
            : <>{name}<small>The NFTs: {supply !== undefined ? nftNames(name, supply) : `${name} #1, and so on`}.</small></>
        ),
        2,
        'the name',
      )}
      {row('Description', draft.description.trim() ? <span className="review-text">{draft.description.trim()}</span> : <span className="muted">None</span>, 2, 'the description')}
      {row(
        'How many',
        supply !== undefined
          ? packs
            ? <>{supply.toLocaleString('en')} {supply === 1n ? 'pack' : 'packs'} of {cards}<small>{(supply * BigInt(cards ?? 0)).toLocaleString('en')} cards in all, which the designs’ supplies add up to. The drop never sells more packs than this.</small></>
            : <>{supply.toLocaleString('en')}<small>{several ? 'The sum of the pictures’ supplies. The drop never mints more than this.' : 'The drop never mints more than this.'}</small></>
          : <span className="problem">{problems.supply || problems.picture}</span>,
        several && !packs ? 1 : 3,
        several && !packs ? 'the supplies' : 'how many',
      )}
      {row(
        'Price',
        problems.price ? <span className="problem">{problems.price}</span> : (
          <>
            {priceWords(first!)}{first ? (packs ? ' a pack' : ' each') : ''}
            {draft.phases.length > 0 && <small>Phase 1, {draft.start ? `from ${localTime(draft.start)}` : 'from the moment the drop is created'}.</small>}
          </>
        ),
        3,
        'the price',
      )}
      {draft.phases.length > 0 && row(
        'Later phases',
        <ol className="review-list">
          {draft.phases.map((phase, i) => (
            <li key={i}>
              {lamportsFromSol(phase.price) === undefined ? '?' : priceWords(lamportsFromSol(phase.price)!)}{lamportsFromSol(phase.price) ? ' each' : ''}
              <small>Phase {i + 2}, from {phase.start ? localTime(phase.start) : '?'}.</small>
            </li>
          ))}
        </ol>,
        4,
        'the phases',
      )}
      {row(
        'Paid to',
        others.length === 0 ? (
          <>Your wallet, 100%</>
        ) : (
          <>
            <ul className="review-list">
              <li>Your wallet{me ? <> (<span className="address">{shortAddress(me)}</span>)</> : ''}{problems.split ? '' : `, ${yourShare}%`}<small>And what rounding leaves.</small></li>
              {others.map((o, i) => (
                <li key={i}><span className="address">{o.address ? shortAddress(o.address) : 'No address yet'}</span>, {o.share}%</li>
              ))}
            </ul>
            {problems.split && <p className="problem">{problems.split}</p>}
          </>
        ),
        4,
        'the split',
      )}
      {row('Most per wallet', draft.perWallet ? `${Number(draft.perWallet).toLocaleString('en')}${packs ? (Number(draft.perWallet) === 1 ? ' pack' : ' packs') : ''}` : 'No limit', 4, 'the limit per wallet')}
      {row(packs ? 'Sales open' : 'Minting opens', draft.start ? localTime(draft.start) : 'As soon as the drop is created', 4, packs ? 'when sales open' : 'when minting opens')}
      {row(packs ? 'Sales end' : 'Minting ends', draft.stop ? localTime(draft.stop) : packs ? 'When the last pack is sold' : 'When the last one is minted', 4, packs ? 'when sales end' : 'when minting ends')}
      {packs && draft.stop && row('Opening packs', 'Any time, forever: the end of sales does not stop a pack from being opened')}
      {total && row('If every one sells', total)}
      {packs && row(
        'The collection',
        <>Never handed back<small>You will never control this drop’s collection. Nobody can ever change a pack or a card, not you and not anyone else, so every pack can always be opened.</small></>,
      )}
      {row('Cost to create', <>About {sol(cost)} SOL<small>Rent for the drop’s account{several ? ', its pictures account' : ''} and its collection, which stays in them, and the network {several ? 'fees' : 'fee'}. Paid by the wallet that creates it.</small></>)}
    </dl>
  );
}
