import type { Metadata } from 'next';
import { Suspense } from 'react';
import { DropView } from './DropView';

export const metadata: Metadata = { title: 'A drop' };

export default function DropPage() {
  return (
    <Suspense fallback={<p className="muted">Reading the drop…</p>}>
      <DropView />
    </Suspense>
  );
}
