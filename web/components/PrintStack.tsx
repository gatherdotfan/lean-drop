'use client';

import { useEffect, useState } from 'react';
import { SampleArt } from './Art';
import { Cross } from './Icons';
import { Meter } from './Meter';

const CAP = 12;

/** The home page's one moving thing: an example drop of twelve being minted, print by print, until a
 * thirteenth claim is refused. The picture stays the same; only the number on each print changes,
 * which is what a drop is. With reduced motion it shows the end at once. */
export function PrintStack() {
  const [minted, setMinted] = useState(0);
  const [motion, setMotion] = useState<'' | 'leaving' | 'arriving' | 'refused'>('');
  const [refused, setRefused] = useState(false);

  useEffect(() => {
    if (window.matchMedia('(prefers-reduced-motion: reduce)').matches) {
      setMinted(CAP);
      setRefused(true);
      return;
    }
    const timers: ReturnType<typeof setTimeout>[] = [];
    const later = (ms: number, f: () => void) => timers.push(setTimeout(f, ms));
    let t = 1200;
    for (let i = 1; i <= CAP; i++) {
      const gap = i <= 3 ? 1150 : i <= 9 ? 750 : 950;
      later(t, () => setMotion('leaving'));
      later(t + 500, () => { setMinted(i); setMotion('arriving'); });
      t += gap;
    }
    later(t + 900, () => { setMotion('refused'); setRefused(true); });
    later(t + 1500, () => setMotion(''));
    return () => timers.forEach(clearTimeout);
  }, []);

  const soldOut = minted >= CAP;
  const number = soldOut ? CAP : minted + 1;

  return (
    <div className="stage-wrap" aria-label="An example drop of twelve prints" role="group">
      <div className="stage">
        <div className="stage-pile" aria-hidden="true">
          {!soldOut && <figure className="print"><div className="print-picture"><SampleArt id="pile-a" /></div></figure>}
          {minted < CAP - 1 && <figure className="print"><div className="print-picture"><SampleArt id="pile-b" /></div></figure>}
        </div>
        <figure key={minted} className={`print stage-top ${motion}`} onAnimationEnd={() => setMotion((m) => (m === 'arriving' ? '' : m))}>
          {soldOut && <span className="stamp">Sold out</span>}
          <div className="print-picture"><SampleArt id="top" /></div>
          <figcaption className="print-caption">
            <span className="print-title">Sun over sea #{number}<small>An example drop</small></span>
            <span className="edition"><b>{number}</b><span>/{CAP}</span></span>
          </figcaption>
        </figure>
      </div>
      <div className="stage-readout">
        <Meter minted={BigInt(minted)} cap={BigInt(CAP)} />
        <div className="stage-readout-line">
          {refused ? (
            <span className="no"><Cross width={12} height={12} /> Claim #{CAP + 1} refused: sold out</span>
          ) : (
            <span className="ok">minted {minted} ≤ cap {CAP}</span>
          )}
          <span className="name">History.counts</span>
        </div>
      </div>
    </div>
  );
}
