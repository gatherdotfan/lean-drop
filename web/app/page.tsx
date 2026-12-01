import Link from 'next/link';
import { PrintStack } from '@/components/PrintStack';
import { Proofs } from '@/components/Proofs';
import { PROGRAM, REPOSITORY, explorer } from '@/lib/config';

export default function Home() {
  return (
    <>
      <section className="wrap hero" aria-labelledby="hero-title">
        <div className="stack" style={{ '--gap': '1.6rem' } as React.CSSProperties}>
          <h1 id="hero-title">Open an NFT drop from one image.</h1>
          <p className="hero-lede">
            Upload a picture, say how many there are and what one costs, and share the link. The contract behind it is
            written in Lean, a language for mathematical proof, and <span className="mark">what it can and cannot do is
            proven</span>, not only tested.
          </p>
          <div className="hero-actions">
            <Link href="/create" className="button big">Create a drop</Link>
            <a href="#proofs">What it cannot do</a>
          </div>
        </div>
        <PrintStack />
      </section>

      <section className="proofs" id="proofs" aria-labelledby="cannot-title">
        <div className="wrap">
          <div className="proofs-head">
            <h2 id="cannot-title">What this contract cannot do</h2>
            <p>
              Each line is a theorem about the contract’s Lean source, and Lean’s kernel has checked its proof. Pick one
              to read it as Lean states it.
            </p>
          </div>
          <Proofs />
          <p className="proofs-foot">
            These are five of the hundreds of theorems in the repository, which also lists plainly{' '}
            <a href={REPOSITORY}>what the proofs do not cover</a>.
          </p>
        </div>
      </section>

      <section className="wrap how" aria-labelledby="how-title">
        <h2 id="how-title">How a drop goes</h2>
        <ol className="steps">
          <li>
            <h3>You create it</h3>
            <p>
              Your picture is stored on Arweave, where it stays for good. Your wallet approves one transaction, and the
              drop exists.
            </p>
          </li>
          <li>
            <h3>People mint</h3>
            <p>
              Anyone with the link pays the price and gets the next numbered NFT. The price goes straight to your wallet;
              nobody takes a cut.
            </p>
          </li>
          <li>
            <h3>It ends</h3>
            <p>
              When every NFT is minted, or the end time you set has passed, you can take control of the collection. Not
              before.
            </p>
          </li>
        </ol>
      </section>

      <section className="wrap where page" style={{ paddingTop: 'clamp(2rem, 5vw, 3.5rem)' }} aria-labelledby="where-title">
        <div className="where-card">
          <div>
            <h2 id="where-title">Where it runs</h2>
            <p>
              On Solana devnet, at{' '}
              <a className="address" href={explorer('address', PROGRAM)}>
                {PROGRAM}
              </a>
              . The NFTs are <a href="https://developers.metaplex.com/core">Metaplex Core</a> assets. The{' '}
              <a href={REPOSITORY}>repository</a> has the contract, the proofs, and a plain list of what they do not cover.
            </p>
          </div>
          <Link href="/create" className="button quiet">Create a drop</Link>
        </div>
      </section>
    </>
  );
}
