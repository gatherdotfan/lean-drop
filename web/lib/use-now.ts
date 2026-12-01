'use client';

import { useEffect, useState } from 'react';

/** The time, in seconds since 1970, kept current. */
export function useNow(everyMs = 15_000): bigint {
  const [now, setNow] = useState(() => BigInt(Math.floor(Date.now() / 1000)));
  useEffect(() => {
    const id = setInterval(() => setNow(BigInt(Math.floor(Date.now() / 1000))), everyMs);
    return () => clearInterval(id);
  }, [everyMs]);
  return now;
}
