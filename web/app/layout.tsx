import type { Metadata, Viewport } from 'next';
import type { ReactNode } from 'react';
import Link from 'next/link';
import { Providers } from './providers';
import { Logo } from '@/components/Icons';
import { Nav } from '@/components/Nav';
import { WalletControl } from '@/components/WalletControl';
import { PROGRAM, REPOSITORY, explorer } from '@/lib/config';
// the typefaces, served by the app itself
import '@fontsource-variable/bricolage-grotesque/standard.css';
import '@fontsource-variable/atkinson-hyperlegible-next';
import '@fontsource-variable/jetbrains-mono';
import './globals.css';

export const metadata: Metadata = {
  title: { default: 'Lean Drop', template: '%s | Lean Drop' },
  description: 'Open an NFT drop from one image, on a contract written in Lean with machine-checked proofs. Solana devnet.',
};

export const viewport: Viewport = { themeColor: '#eef0f4' };

export default function RootLayout({ children }: { children: ReactNode }) {
  return (
    <html lang="en">
      <body>
        <Providers>
          <a className="skip" href="#main">Skip to the page</a>
          <div className="ribbon" role="note">
            <span className="ribbon-tag">Devnet</span>
            <p>This runs on Solana devnet, a test network. Nothing here costs or is worth real money.</p>
          </div>
          <header className="bar">
            <div className="wrap bar-inner">
              <Link href="/" className="brand">
                <Logo />
                Lean Drop
              </Link>
              <Nav />
              <WalletControl />
            </div>
          </header>
          <main id="main" className="main">{children}</main>
          <footer className="foot">
            <div className="wrap foot-inner">
              <div className="foot-brand">
                <Logo />
                <p>
                  The contract is written in Lean 4 and its proofs are checked by Lean’s kernel. It is experimental and
                  unaudited. <a href={REPOSITORY}>Source, proofs and what they do not cover</a>.
                </p>
              </div>
              <ul className="foot-links">
                <li><a href={REPOSITORY}>Repository</a></li>
                <li><a href={explorer('address', PROGRAM)}>The program on the explorer</a></li>
              </ul>
            </div>
          </footer>
        </Providers>
      </body>
    </html>
  );
}
