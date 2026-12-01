import Link from 'next/link';
import { PROGRAM, REPOSITORY, explorer } from '@/lib/config';

const CANNOT = [
  ['Mint more than the number you set.', 'History.counts'],
  ['Give two NFTs the same number.', 'History.numbered'],
  ['Change the price, the supply or where the money goes after the drop opens.', 'History.terms'],
  ['Hand a buyer anything but the NFT that was asked for.', 'claim_leaves_the_nft'],
  ['Let anyone change the collection while the drop is running.', 'openDrop_checks_its_collection'],
] as const;

export default function Home() {
  return (
    <div className="stack" style={{ '--gap': 'clamp(3rem, 8vw, 5.5rem)' } as React.CSSProperties}>
      <section className="opening">
        <div className="stack" style={{ '--gap': '1.4rem' } as React.CSSProperties}>
          <h1>Open an NFT drop from one image.</h1>
          <p>
            Upload a picture, say how many there are and what one costs, and share the link. The contract behind it is
            written in Lean, a language for mathematical proof, and <span className="mark">what it can and cannot do is
            proven</span>, not only tested.
          </p>
          <p>
            <Link href="/create" className="button">
              Create a drop
            </Link>
          </p>
        </div>
        <aside className="cannot" aria-labelledby="cannot-title">
          <h2 id="cannot-title">What this contract cannot do</h2>
          <ul>
            {CANNOT.map(([what, theorem]) => (
              <li key={theorem}>
                {what}
                <span className="proof">
                  Proven as <code>{theorem}</code>
                </span>
              </li>
            ))}
          </ul>
        </aside>
      </section>

      <section aria-labelledby="how-title">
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

      <section className="stack" aria-labelledby="where-title">
        <h2 id="where-title">Where it runs</h2>
        <p>
          On Solana devnet, at{' '}
          <a className="address" href={explorer('address', PROGRAM)}>
            {PROGRAM}
          </a>
          . The NFTs are <a href="https://developers.metaplex.com/core">Metaplex Core</a> assets. The{' '}
          <a href={REPOSITORY}>repository</a> has the contract, the proofs, and a plain list of what they do not cover.
        </p>
      </section>
    </div>
  );
}
