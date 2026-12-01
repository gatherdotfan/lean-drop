const LAMPORTS_PER_SOL = 1_000_000_000n;

/** Lamports as SOL, exactly, with no trailing zeros: 1500000 is "0.0015". */
export function sol(lamports: bigint): string {
  const whole = lamports / LAMPORTS_PER_SOL;
  const rest = (lamports % LAMPORTS_PER_SOL).toString().padStart(9, '0').replace(/0+$/, '');
  return rest ? `${whole}.${rest}` : `${whole}`;
}

/** An amount of SOL typed by a person, as lamports; undefined if it is not one. */
export function lamportsFromSol(text: string): bigint | undefined {
  const m = /^\s*(\d+)(?:\.(\d{1,9}))?\s*$/.exec(text);
  if (!m) return undefined;
  return BigInt(m[1]!) * LAMPORTS_PER_SOL + BigInt((m[2] ?? '').padEnd(9, '0') || '0');
}

export const shortAddress = (a: string) => `${a.slice(0, 4)}…${a.slice(-4)}`;

/** Seconds since 1970 as a date and time in the reader's own zone. */
export function when(seconds: bigint): string {
  return new Date(Number(seconds) * 1000).toLocaleString(undefined, { dateStyle: 'medium', timeStyle: 'short' });
}

/** The value of a `datetime-local` field as seconds since 1970; 0 for an empty one. */
export function secondsFromLocal(value: string): bigint {
  if (!value) return 0n;
  const ms = new Date(value).getTime();
  return Number.isFinite(ms) ? BigInt(Math.floor(ms / 1000)) : 0n;
}

export const utf8Length = (s: string) => new TextEncoder().encode(s).length;
