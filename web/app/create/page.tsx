import type { Metadata } from 'next';
import { CreateForm } from './CreateForm';

export const metadata: Metadata = { title: 'Create a drop' };

export default function CreatePage() {
  return (
    <div className="wrap page">
      <div className="page-head">
        <div>
          <h1>Create a drop</h1>
          <p>
            One picture and as many numbered NFTs of it as you say, or several pictures drawn at random, in five steps.
            Your wallet is needed only at the last one. Once the drop is created its pictures, supply, price and dates
            cannot be changed by anyone, you included.
          </p>
        </div>
      </div>
      <CreateForm />
    </div>
  );
}
