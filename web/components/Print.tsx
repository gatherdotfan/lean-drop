import type { ReactNode } from 'react';
import { WaitingArt } from './Art';

type Props = {
  /** The picture's address, or undefined while it is on its way. */
  picture?: string;
  alt: string;
  /** Different for each drop: the stand-in drawn while the picture is on its way. */
  seed: string;
  /** Said over the stand-in. */
  waiting?: ReactNode;
  title: ReactNode;
  subtitle?: ReactNode;
  number?: ReactNode;
  of?: ReactNode;
  stamp?: string;
  /** Laid over the picture: the chooser's hint, the progress of a creation. */
  over?: ReactNode;
  footer?: ReactNode;
  className?: string;
};

/** A picture on its mat, with its title and number pencilled under it. */
export function Print({ picture, alt, seed, waiting, title, subtitle, number, of, stamp, over, footer, className }: Props) {
  return (
    <figure className={`print ${className ?? ''}`}>
      {stamp && <span className="stamp">{stamp}</span>}
      <div className="print-picture">
        {picture ? (
          // eslint-disable-next-line @next/next/no-img-element
          <img src={picture} alt={alt} />
        ) : (
          <>
            <span className="picture-art"><WaitingArt seed={seed} /></span>
            {waiting && <p className="picture-wait">{waiting}</p>}
          </>
        )}
        {over}
      </div>
      {(title || number !== undefined) && <figcaption className="print-caption">
        <span className="print-title">
          {title}
          {subtitle && <small>{subtitle}</small>}
        </span>
        {number !== undefined && (
          <span className="edition"><b>{number}</b>{of !== undefined && <span>/{of}</span>}</span>
        )}
      </figcaption>}
      {footer}
    </figure>
  );
}
