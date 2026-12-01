import type { Metadata } from 'next';
import Link from 'next/link';
import { MyDrops } from './MyDrops';

export const metadata: Metadata = { title: 'My drops' };

export default function MinePage() {
  return (
    <div className="wrap page">
      <div className="page-head">
        <div>
          <h1>My drops</h1>
          <p>The drops your wallet created, read from devnet.</p>
        </div>
        <Link href="/create" className="button quiet">Create a drop</Link>
      </div>
      <MyDrops />
    </div>
  );
}
