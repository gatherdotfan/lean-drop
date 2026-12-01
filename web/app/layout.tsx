import type { Metadata } from 'next';
import type { ReactNode } from 'react';
import Link from 'next/link';
import { Providers } from './providers';
import { WalletControl } from '@/components/WalletControl';
import { REPOSITORY } from '@/lib/config';
// the two typefaces, served by the app itself
import '@fontsource-variable/bricolage-grotesque/standard.css';
import '@fontsource-variable/atkinson-hyperlegible-next';
import './globals.css';

export const metadata: Metadata = {
  title: { default: 'Lean Drop', template: '%s | Lean Drop' },
  description: 'Open an NFT drop from one image, on a contract written in Lean with machine-checked proofs. Solana devnet.',
};

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="en">
      <body>
        <Providers>
          <div className="notice" role="note">
            <p>This runs on Solana devnet, a test network. Nothing here costs or is worth real money.</p>
          </div>
          <header className="bar">
            <Link href="/" className="brand">
              Lean Drop
            </Link>
            <nav aria-label="Main">
              <Link href="/create">Create a drop</Link>
              <Link href="/mine">My drops</Link>
              <WalletControl />
            </nav>
          </header>
          <main className="page">{children}</main>
          <footer className="foot">
            <p>
              The contract is written in Lean 4 and its proofs are checked by Lean’s kernel. It is experimental and
              unaudited. <a href={REPOSITORY}>Source, proofs and what they do not cover</a>.
            </p>
          </footer>
        </Providers>
      </body>
    </html>
  );
}
