'use client';

import { useEffect, useState } from 'react';
import { type PackArtInput, drawPackArt } from '@/lib/pack-art';

/** The pack's art for a draft, drawn again (a moment after the last change) whenever what it shows
 * changes: the drop's name, the cards a pack has, how many designs, and the first three designs. An
 * object URL of the PNG, and the PNG itself. */
export function usePackArt(input: PackArtInput | undefined, key: string): { url?: string; blob?: Blob } {
  const [art, setArt] = useState<{ url?: string; blob?: Blob }>({});
  useEffect(() => {
    if (!input) return;
    let live = true;
    let made: string | undefined;
    const timer = setTimeout(() => {
      void drawPackArt(input)
        .then(({ blob }) => {
          if (!live) return;
          made = URL.createObjectURL(blob);
          setArt({ url: made, blob });
        })
        .catch(() => {});
    }, 200);
    return () => {
      live = false;
      clearTimeout(timer);
      // the old picture stays on screen until the new one is drawn, and is let go of after
      if (made) setTimeout(() => URL.revokeObjectURL(made!), 2000);
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [key]);
  return art;
}
