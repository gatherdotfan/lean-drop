'use client';

import { useRef, useState } from 'react';
import { Check, Cross } from './Icons';
import { PROOFS, sourceOf, tokens } from './theorems';

/** What the contract cannot do, as tabs: each line in plain words, and beside it the theorem, as Lean
 * states it, in a panel like Lean's own infoview. */
export function Proofs() {
  const [at, setAt] = useState(0);
  const tabs = useRef<(HTMLButtonElement | null)[]>([]);
  const proof = PROOFS[at]!;

  function key(e: React.KeyboardEvent, i: number) {
    const go = e.key === 'ArrowDown' || e.key === 'ArrowRight' ? 1 : e.key === 'ArrowUp' || e.key === 'ArrowLeft' ? -1 : 0;
    const to = e.key === 'Home' ? 0 : e.key === 'End' ? PROOFS.length - 1 : go ? (i + go + PROOFS.length) % PROOFS.length : -1;
    if (to < 0) return;
    e.preventDefault();
    setAt(to);
    tabs.current[to]?.focus();
  }

  return (
    <div className="proofs-grid">
      <ul className="claims" role="tablist" aria-label="What this contract cannot do" aria-orientation="vertical">
        {PROOFS.map((p, i) => (
          <li key={p.name} role="presentation">
            <button
              ref={(el) => { tabs.current[i] = el; }}
              type="button"
              role="tab"
              id={`claim-${i}`}
              className="claim"
              aria-selected={i === at}
              aria-controls="claim-panel"
              tabIndex={i === at ? 0 : -1}
              onClick={() => setAt(i)}
              onKeyDown={(e) => key(e, i)}
            >
              <span className="claim-x"><Cross /></span>
              <span className="claim-what">{p.what}</span>
              <span className="claim-name">Proven as {p.name}</span>
            </button>
          </li>
        ))}
      </ul>

      <div className="infoview" role="tabpanel" id="claim-panel" aria-labelledby={`claim-${at}`}>
        <div className="infoview-bar">
          <a className="file" href={sourceOf(proof)}>contract/{proof.file}</a>
          <span>Lean 4</span>
        </div>
        <div className="infoview-body">
          <p className="infoview-gloss">{proof.gloss}</p>
          <pre className="lean" tabIndex={0} aria-label={`The statement of ${proof.name}`}>
            <code>
              {tokens(proof.statement, proof.name).map((t, i) => (t.kind ? <span key={i} className={t.kind}>{t.text}</span> : t.text))}
            </code>
          </pre>
          <p className="goals"><Check /> Proven, and the proof checked by Lean’s kernel.</p>
        </div>
      </div>
    </div>
  );
}
