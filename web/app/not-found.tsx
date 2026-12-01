import Link from 'next/link';
import { WaitingArt } from '@/components/Art';

export default function NotFound() {
  return (
    <div className="wrap page">
      <div className="empty">
        <div className="empty-art" aria-hidden="true" style={{ borderRadius: 'var(--r)', overflow: 'hidden', aspectRatio: '1' }}><WaitingArt seed="not-found" /></div>
        <h1>Nothing here</h1>
        <p>This page does not exist. A drop’s link looks like <code>/d/</code> and then its address.</p>
        <Link href="/" className="button">Go to the start</Link>
      </div>
    </div>
  );
}
