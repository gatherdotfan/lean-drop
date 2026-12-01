import type { Metadata } from 'next';
import { MyDrops } from './MyDrops';

export const metadata: Metadata = { title: 'My drops' };

export default function MinePage() {
  return (
    <div className="stack" style={{ '--gap': '2rem' } as React.CSSProperties}>
      <h1>My drops</h1>
      <MyDrops />
    </div>
  );
}
