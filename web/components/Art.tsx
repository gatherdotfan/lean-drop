/** Pictures drawn by the app itself: the example print on the home page, and a stand-in for a drop
 * whose picture has not arrived. Nothing here is fetched. */

/** A small whole number from a string, the same every time. */
function hash(text: string): number {
  let h = 2166136261;
  for (let i = 0; i < text.length; i++) h = Math.imul(h ^ text.charCodeAt(i), 16777619);
  return h >>> 0;
}

/** Two colours for an address, for the wallet's little disc. */
export function avatarStyle(address: string): React.CSSProperties {
  const h = hash(address);
  const a = h % 360;
  const b = (a + 60 + ((h >>> 9) % 120)) % 360;
  return { background: `conic-gradient(from ${(h >>> 3) % 360}deg, hsl(${a} 80% 62%), hsl(${b} 85% 58%), hsl(${a} 80% 62%))` };
}

/** The example drop's picture: a sun over the sea, the same on every print of it. */
export function SampleArt({ id = 'sample' }: { id?: string }) {
  return (
    <svg viewBox="0 0 400 400" role="img" aria-label="An example picture: a yellow sun over blue waves">
      <defs>
        <linearGradient id={`${id}-sky`} x1="0" y1="0" x2="0" y2="1">
          <stop offset="0" stopColor="#2f3cf5" />
          <stop offset="1" stopColor="#151a3d" />
        </linearGradient>
        <clipPath id={`${id}-clip`}><rect width="400" height="400" /></clipPath>
      </defs>
      <g clipPath={`url(#${id}-clip)`}>
        <rect width="400" height="400" fill={`url(#${id}-sky)`} />
        <g fill="none" stroke="#ffffff" strokeOpacity="0.16" strokeWidth="1.5">
          <circle cx="200" cy="190" r="120" />
          <circle cx="200" cy="190" r="150" />
          <circle cx="200" cy="190" r="182" />
        </g>
        <circle cx="200" cy="190" r="92" fill="#ffd84a" />
        <path d="M0 252c50-22 100-22 150 0s100 22 150 0 70-22 100-12V400H0Z" fill="#5865ff" />
        <path d="M0 292c50-20 100-20 150 0s100 20 150 0 70-20 100-10V400H0Z" fill="#3a46f0" />
        <path d="M0 334c50-18 100-18 150 0s100 18 150 0 70-18 100-8V400H0Z" fill="#232b9e" />
        <rect x="178" y="252" width="44" height="6" rx="3" fill="#ffd84a" opacity="0.7" />
        <rect x="186" y="270" width="28" height="5" rx="2.5" fill="#ffd84a" opacity="0.45" />
      </g>
    </svg>
  );
}

/** A quiet pattern of rings for a picture that is on its way, different for each drop. */
export function WaitingArt({ seed }: { seed: string }) {
  const h = hash(seed);
  const hue = h % 360;
  const cx = 120 + (h % 160);
  const cy = 120 + ((h >>> 8) % 160);
  return (
    <svg viewBox="0 0 400 400" aria-hidden="true" preserveAspectRatio="xMidYMid slice">
      <rect width="400" height="400" fill={`hsl(${hue} 45% 93%)`} />
      <g fill="none" stroke={`hsl(${hue} 55% 70%)`} strokeWidth="2">
        {[40, 80, 120, 160, 200, 240, 280].map((r) => (
          <circle key={r} cx={cx} cy={cy} r={r} strokeOpacity={1 - r / 320} />
        ))}
      </g>
      <circle cx={cx} cy={cy} r="18" fill={`hsl(${hue} 60% 62%)`} />
    </svg>
  );
}
