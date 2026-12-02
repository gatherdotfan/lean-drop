import type { SVGProps } from 'react';

type P = SVGProps<SVGSVGElement>;
const base = { viewBox: '0 0 24 24', fill: 'none', stroke: 'currentColor', strokeWidth: 2, strokeLinecap: 'round', strokeLinejoin: 'round', 'aria-hidden': true } as const;

/** The mark: a drop that is also the square a proof ends with. */
export function Logo(props: P) {
  return (
    <svg viewBox="0 0 32 32" aria-hidden="true" {...props}>
      <path d="M16 3.5 23.07 10.93A10 10 0 1 1 8.93 10.93Z" fill="#2f3cf5" />
      <rect x="12.4" y="14.4" width="7.2" height="7.2" rx="0.6" fill="#ffd84a" />
    </svg>
  );
}

export const Check = (p: P) => (<svg {...base} strokeWidth={3} {...p}><path d="m5 12.5 4.5 4.5L19 7.5" /></svg>);
export const Cross = (p: P) => (<svg {...base} strokeWidth={3} {...p}><path d="M6.5 6.5l11 11M17.5 6.5l-11 11" /></svg>);
export const Info = (p: P) => (<svg {...base} {...p}><circle cx="12" cy="12" r="9.5" /><path d="M12 11v5.5M12 7.6v.2" /></svg>);
export const Alert = (p: P) => (<svg {...base} {...p}><path d="M12 3.5 22 20.5H2Z" /><path d="M12 10v4.5M12 17.4v.2" /></svg>);
export const Lock = (p: P) => (<svg {...base} {...p}><rect x="4.5" y="10.5" width="15" height="10" rx="2" /><path d="M8 10.5V8a4 4 0 0 1 8 0v2.5" /></svg>);
export const Image = (p: P) => (<svg {...base} {...p}><rect x="3" y="3.5" width="18" height="17" rx="2.5" /><circle cx="9" cy="9.5" r="1.8" /><path d="m4 18 5-5 3.5 3.5L16 13l4 4" /></svg>);
export const Chevron = (p: P) => (<svg {...base} {...p}><path d="m6 9 6 6 6-6" /></svg>);
export const Copy = (p: P) => (<svg {...base} {...p}><rect x="8.5" y="8.5" width="12" height="12" rx="2" /><path d="M15.5 8.5V5.5a2 2 0 0 0-2-2h-8a2 2 0 0 0-2 2v8a2 2 0 0 0 2 2h3" /></svg>);
export const Turnstile = (p: P) => (<svg {...base} {...p}><path d="M6 4v16M6 12h12" /></svg>);
export const ArrowUp = (p: P) => (<svg {...base} {...p}><path d="M12 19V5M6 11l6-6 6 6" /></svg>);
export const ArrowDown = (p: P) => (<svg {...base} {...p}><path d="M12 5v14M6 13l6 6 6-6" /></svg>);
export const Shuffle = (p: P) => (<svg {...base} {...p}><path d="M3 7h3.5c4.5 0 6.5 10 11 10H21M3 17h3.5c1.7 0 3-1.4 4.1-3.2M13.4 10.2C14.5 8.4 15.8 7 17.5 7H21M18 4l3 3-3 3M18 14l3 3-3 3" /></svg>);
