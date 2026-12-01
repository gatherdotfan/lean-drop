import type { Metadata } from 'next';
import { CreateForm } from './CreateForm';

export const metadata: Metadata = { title: 'Create a drop' };

export default function CreatePage() {
  return (
    <div className="stack" style={{ '--gap': '2rem' } as React.CSSProperties}>
      <div className="stack">
        <h1>Create a drop</h1>
        <p>
          One picture, as many numbered NFTs of it as you say. Once the drop is created its supply, price and dates
          cannot be changed by anyone, you included.
        </p>
      </div>
      <CreateForm />
    </div>
  );
}
