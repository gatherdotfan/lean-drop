/**
 * The art of a drop of packs' packs, drawn by the app in the browser: the creator does not provide it.
 *
 * A sealed foil wrapper on the studio's mat, between crop marks: ultramarine foil crimped at both ends,
 * a perforation to tear along and a notch to start it, the drop's name set in the display face, and a
 * die-cut window through which the first designs show, fanned, printed in halftone as a proof is. The
 * number of cards is a yellow sticker over the window's corner. The same inputs draw the same picture,
 * so the create page's preview is the file stored for the packs.
 *
 * It is a PNG under 100 KB (Arweave's free tier): drawn at 640 pixels a side, and smaller if it does not
 * fit. Flat colour and regular dots keep it small.
 */

export type PackArtInput = {
  /** The drop's name, set on the pack. */
  name: string;
  /** How many cards a pack has. */
  cards: number;
  /** How many designs the cards are drawn from. */
  designs: number;
  /** Up to three of the designs' pictures, shown through the window; fewer, or none, are fine. */
  glimpses: (Blob | undefined)[];
};

const INK = '#151a3d';
const MAT = '#eef0f4';
const MARK = '#ffd84a';
const NIGHT_MUTED = '#a9b0e0';
const DISPLAY = "'Bricolage Grotesque Variable', 'Arial Narrow', sans-serif";
const BODY = "'Atkinson Hyperlegible Next Variable', system-ui, sans-serif";
const MAX_BYTES = 100 * 1024;

/** A design's picture as dots: its darkness on a grid, `cells` a side, cropped to a square. */
type Halftone = { cells: number; dark: Float32Array };

async function halftoneOf(blob: Blob, cells = 26): Promise<Halftone | undefined> {
  try {
    const bitmap = await createImageBitmap(blob);
    const c = document.createElement('canvas');
    c.width = c.height = cells;
    const x = c.getContext('2d', { willReadFrequently: true });
    if (!x) return undefined;
    const side = Math.min(bitmap.width, bitmap.height);
    x.fillStyle = '#fff';
    x.fillRect(0, 0, cells, cells);
    x.drawImage(bitmap, (bitmap.width - side) / 2, (bitmap.height - side) / 2, side, side, 0, 0, cells, cells);
    const px = x.getImageData(0, 0, cells, cells).data;
    const dark = new Float32Array(cells * cells);
    for (let i = 0; i < dark.length; i++) {
      const l = (0.2126 * px[4 * i]! + 0.7152 * px[4 * i + 1]! + 0.0722 * px[4 * i + 2]!) / 255;
      // a little contrast, so that a pale picture still reads
      dark[i] = Math.min(1, Math.max(0, (1 - l - 0.06) * 1.25));
    }
    return { cells, dark };
  } catch {
    return undefined;
  }
}

function roundRect(x: CanvasRenderingContext2D, left: number, top: number, w: number, h: number, r: number) {
  x.beginPath();
  x.roundRect(left, top, w, h, r);
}

/** The wrapper's outline: straight sides, crimped teeth at the top and bottom, a notch on the right. */
function packPath(x: CanvasRenderingContext2D, u: number, x0: number, x1: number, y0: number, y1: number) {
  const teeth = 15;
  const step = (x1 - x0) / teeth;
  const t = 1.1 * u;
  x.beginPath();
  x.moveTo(x0, y0 + t);
  for (let i = 0; i < teeth; i++) {
    x.lineTo(x0 + step * (i + 0.5), y0);
    x.lineTo(x0 + step * (i + 1), y0 + t);
  }
  // the notch to tear from, under the top crimp
  x.lineTo(x1, y0 + 9.2 * u);
  x.lineTo(x1 - 1.5 * u, y0 + 10.2 * u);
  x.lineTo(x1, y0 + 11.2 * u);
  x.lineTo(x1, y1 - t);
  for (let i = teeth; i > 0; i--) {
    x.lineTo(x0 + step * (i - 0.5), y1);
    x.lineTo(x0 + step * (i - 1), y1 - t);
  }
  x.closePath();
}

/** Words broken into at most `lines` lines that fit `width`, at the largest size from `start` down. */
function fitText(x: CanvasRenderingContext2D, text: string, width: number, start: number, least: number, lines: number, font: (px: number) => string) {
  const words = text.split(/\s+/).filter(Boolean);
  for (let size = start; size >= least; size -= Math.max(1, start / 40)) {
    x.font = font(size);
    const out: string[] = [];
    let line = '';
    let fits = true;
    for (const word of words) {
      const next = line ? `${line} ${word}` : word;
      if (x.measureText(next).width <= width) line = next;
      else {
        if (line) out.push(line);
        line = word;
        if (x.measureText(word).width > width) fits = false;
      }
    }
    if (line) out.push(line);
    if (fits && out.length <= lines) return { size, lines: out };
  }
  // the smallest size, the last line cut short
  x.font = font(least);
  const out: string[] = [];
  let line = '';
  for (const word of words) {
    const next = line ? `${line} ${word}` : word;
    if (x.measureText(next).width <= width) line = next;
    else { out.push(line || word); line = line ? word : ''; }
  }
  if (line) out.push(line);
  const kept = out.slice(0, lines);
  while (kept.length && x.measureText(`${kept[kept.length - 1]}…`).width > width) kept[kept.length - 1] = kept[kept.length - 1]!.slice(0, -1);
  if (out.length > lines && kept.length) kept[kept.length - 1] = `${kept[kept.length - 1]!.trimEnd()}…`;
  return { size: least, lines: kept };
}

/** Draws the pack on a square canvas `size` pixels a side. */
function draw(c: HTMLCanvasElement, size: number, input: PackArtInput, tones: (Halftone | undefined)[]) {
  c.width = c.height = size;
  const x = c.getContext('2d')!;
  const u = size / 100;
  x.fillStyle = MAT;
  x.fillRect(0, 0, size, size);

  const x0 = 21 * u, x1 = 79 * u, y0 = 5.5 * u, y1 = 94.5 * u;

  // crop marks at the wrapper's corners, as on a sheet at the printer's
  x.strokeStyle = 'rgba(21, 26, 61, 0.45)';
  x.lineWidth = Math.max(1, 0.28 * u);
  x.beginPath();
  for (const [cx, dx] of [[x0, -1], [x1, 1]] as const) {
    for (const [cy, dy] of [[y0, -1], [y1, 1]] as const) {
      x.moveTo(cx + dx * 1.6 * u, cy); x.lineTo(cx + dx * 5 * u, cy);
      x.moveTo(cx, cy + dy * 1.6 * u); x.lineTo(cx, cy + dy * 4.4 * u);
    }
  }
  x.stroke();

  // the foil, printed flat as a screen print is, with a hard shadow on the mat a pass out of register
  x.save();
  x.translate(1.4 * u, 1.4 * u);
  packPath(x, u, x0, x1, y0, y1);
  x.fillStyle = 'rgba(21, 26, 61, 0.16)';
  x.fill();
  x.restore();
  packPath(x, u, x0, x1, y0, y1);
  x.fillStyle = '#2f3cf5';
  x.fill();

  x.save();
  packPath(x, u, x0, x1, y0, y1);
  x.clip();
  // the foil's sheen and its shade: flat diagonal bands, hard-edged
  const band = (from: number, to: number, colour: string) => {
    x.beginPath();
    x.moveTo(x0 + from * u, y1 + 2 * u);
    x.lineTo(x0 + (from + 70) * u, y0 - 2 * u);
    x.lineTo(x0 + (to + 70) * u, y0 - 2 * u);
    x.lineTo(x0 + to * u, y1 + 2 * u);
    x.closePath();
    x.fillStyle = colour;
    x.fill();
  };
  band(-40, -22, '#4553ff');
  band(-19, -16, '#5865ff');
  band(8, 120, '#2733d6');
  band(30, 120, '#2430c9');
  // the crimped ends: darker, ridged
  for (const [top, bottom] of [[y0, y0 + 6 * u], [y1 - 6 * u, y1]] as const) {
    x.fillStyle = 'rgba(21, 26, 61, 0.28)';
    x.fillRect(x0, top, x1 - x0, bottom - top);
    x.strokeStyle = 'rgba(255, 255, 255, 0.14)';
    x.lineWidth = Math.max(1, 0.3 * u);
    x.beginPath();
    for (let rx = x0 + 1 * u; rx < x1; rx += 1.3 * u) { x.moveTo(rx, top); x.lineTo(rx, bottom); }
    x.stroke();
  }
  // the perforation to tear along
  x.strokeStyle = 'rgba(255, 255, 255, 0.55)';
  x.lineWidth = Math.max(1, 0.32 * u);
  x.setLineDash([1.1 * u, 0.9 * u]);
  x.beginPath();
  x.moveTo(x0, y0 + 10.2 * u);
  x.lineTo(x1 - 1.5 * u, y0 + 10.2 * u);
  x.stroke();
  x.setLineDash([]);
  x.restore();

  // the window, and the designs fanned behind it
  const wx = 28 * u, wy = 20 * u, ww = 44 * u, wh = 37 * u, wr = 2.4 * u;
  x.save();
  roundRect(x, wx, wy, ww, wh, wr);
  x.clip();
  x.fillStyle = MAT;
  x.fillRect(wx, wy, ww, wh);
  const n = Math.max(1, Math.min(3, tones.length));
  const fan = n === 1 ? [[0, 0, 0]] : n === 2 ? [[-7, -6.5, 1.5], [7, 6.5, 1.5]] : [[-13, -11.5, 3.2], [13, 11.5, 3.2], [0, 0, 0]];
  const order = n === 3 ? [0, 2, 1] : [...Array(n).keys()];
  fan.forEach(([deg, dx, dy], k) => {
    const tone = tones[order[k]!];
    const cw = 23 * u, ch = 30 * u;
    x.save();
    x.translate(50 * u + dx! * u, 44.5 * u + dy! * u);
    x.rotate((deg! * Math.PI) / 180);
    x.shadowColor = 'rgba(21, 26, 61, 0.22)';
    x.shadowBlur = 1.4 * u;
    x.shadowOffsetY = 0.5 * u;
    x.fillStyle = '#fff';
    roundRect(x, -cw / 2, -ch / 2, cw, ch, 1 * u);
    x.fill();
    x.shadowColor = 'transparent';
    const side = cw - 3 * u;
    const left = -side / 2, top = -ch / 2 + 1.5 * u;
    if (tone) {
      const pitch = side / tone.cells;
      x.fillStyle = INK;
      for (let row = 0; row < tone.cells; row++) {
        for (let col = 0; col < tone.cells; col++) {
          const d = tone.dark[row * tone.cells + col]!;
          if (d < 0.04) continue;
          x.beginPath();
          x.arc(left + (col + 0.5) * pitch, top + (row + 0.5) * pitch, pitch * 0.62 * Math.sqrt(d), 0, Math.PI * 2);
          x.fill();
        }
      }
    } else {
      // no picture yet: rings, as a picture on its way is shown
      x.fillStyle = '#e4e7ff';
      x.fillRect(left, top, side, side);
      x.strokeStyle = '#9aa3f7';
      x.lineWidth = Math.max(1, 0.3 * u);
      for (let r = 2 * u; r < side; r += 2.6 * u) { x.beginPath(); x.arc(left + side * 0.55, top + side * 0.45, r, 0, Math.PI * 2); x.stroke(); }
    }
    // the pencilled title line under the picture
    x.fillStyle = 'rgba(21, 26, 61, 0.28)';
    x.fillRect(left, top + side + 1.6 * u, side * 0.55, 0.7 * u);
    x.restore();
  });
  // the window's depth: a shadow along its top edge
  const depth = x.createLinearGradient(0, wy, 0, wy + 3.2 * u);
  depth.addColorStop(0, 'rgba(21, 26, 61, 0.34)');
  depth.addColorStop(1, 'rgba(21, 26, 61, 0)');
  x.fillStyle = depth;
  x.fillRect(wx, wy, ww, 3.2 * u);
  x.restore();
  x.strokeStyle = 'rgba(255, 255, 255, 0.9)';
  x.lineWidth = Math.max(1, 0.55 * u);
  roundRect(x, wx, wy, ww, wh, wr);
  x.stroke();

  // the drop's name, set in the display face, and what the pack holds
  (x as CanvasRenderingContext2D & { fontStretch?: string }).fontStretch = 'condensed';
  const name = input.name.trim() || 'Your drop';
  const set = fitText(x, name, 44 * u, 10 * u, 5 * u, 2, (px) => `750 condensed ${px}px ${DISPLAY}`);
  x.fillStyle = '#fff';
  x.textBaseline = 'alphabetic';
  x.textAlign = 'left';
  x.font = `750 condensed ${set.size}px ${DISPLAY}`;
  // set from the bottom: the last line just above what the pack holds
  let ty = y1 - 15.5 * u - (set.lines.length - 1) * set.size * 0.9;
  for (const line of set.lines) {
    x.fillText(line, wx, ty);
    ty += set.size * 0.9;
  }
  (x as CanvasRenderingContext2D & { fontStretch?: string }).fontStretch = 'normal';
  x.font = `600 ${3.5 * u}px ${BODY}`;
  x.fillStyle = NIGHT_MUTED;
  const holds = `${input.cards} ${input.cards === 1 ? 'card' : 'cards'}, drawn from ${input.designs} ${input.designs === 1 ? 'design' : 'designs'}`;
  x.fillText(holds, wx, y1 - 9.8 * u);

  // the sticker: how many cards, in the highlighter's yellow, over the window's corner
  x.save();
  x.translate(72.5 * u, 57 * u);
  x.rotate(-0.14);
  x.shadowColor = 'rgba(21, 26, 61, 0.35)';
  x.shadowBlur = 1.6 * u;
  x.shadowOffsetY = 0.6 * u;
  x.beginPath();
  x.arc(0, 0, 9 * u, 0, Math.PI * 2);
  x.fillStyle = MARK;
  x.fill();
  x.shadowColor = 'transparent';
  x.lineWidth = Math.max(1, 0.5 * u);
  x.strokeStyle = INK;
  x.beginPath();
  x.arc(0, 0, 7.7 * u, 0, Math.PI * 2);
  x.stroke();
  x.fillStyle = INK;
  x.textAlign = 'center';
  (x as CanvasRenderingContext2D & { fontStretch?: string }).fontStretch = 'condensed';
  x.font = `800 condensed ${10 * u}px ${DISPLAY}`;
  x.fillText(String(input.cards), 0, 2.2 * u);
  (x as CanvasRenderingContext2D & { fontStretch?: string }).fontStretch = 'normal';
  x.font = `700 ${2.7 * u}px ${BODY}`;
  x.fillText(input.cards === 1 ? 'card' : 'cards', 0, 5.4 * u);
  x.restore();
}

const toPng = (c: HTMLCanvasElement) => new Promise<Blob | null>((resolve) => c.toBlob(resolve, 'image/png'));

/** The pack's art as a PNG under 100 KB, and the size it was drawn at. */
export async function drawPackArt(input: PackArtInput): Promise<{ blob: Blob; size: number }> {
  try {
    await Promise.all([document.fonts.load(`750 64px ${DISPLAY}`, input.name || 'A'), document.fonts.load(`600 24px ${BODY}`, 'cards')]);
  } catch {}
  const tones = await Promise.all(input.glimpses.slice(0, 3).map((b) => (b ? halftoneOf(b) : Promise.resolve(undefined))));
  const c = document.createElement('canvas');
  for (const size of [640, 560, 480, 400, 320]) {
    draw(c, size, input, tones);
    const blob = await toPng(c);
    if (blob && blob.size <= MAX_BYTES) return { blob, size };
  }
  throw new Error('The pack’s picture could not be drawn small enough to store for free.');
}
