/** The most bytes Arweave's free tier stores for one file, less a margin for its tags. */
export const FREE_FILE_BYTES = 100 * 1024;

export type Picture = { blob: Blob; width: number; height: number; type: string };

function encode(canvas: HTMLCanvasElement, type: string, quality: number): Promise<Blob | null> {
  return new Promise((resolve) => canvas.toBlob(resolve, type, quality));
}

/** A picture small enough to store for free: the file as it is if it already fits, and otherwise
 * redrawn smaller and more compressed, step by step, until it does. */
export async function fitPicture(file: File): Promise<Picture> {
  const bitmap = await createImageBitmap(file);
  if (file.size <= FREE_FILE_BYTES && /^image\/(png|jpeg|webp|gif)$/.test(file.type)) {
    return { blob: file, width: bitmap.width, height: bitmap.height, type: file.type };
  }
  const canvas = document.createElement('canvas');
  const context = canvas.getContext('2d');
  if (!context) throw new Error('This browser cannot redraw the picture.');
  for (const side of [1200, 1000, 800, 640, 512, 400, 320]) {
    const scale = Math.min(1, side / Math.max(bitmap.width, bitmap.height));
    canvas.width = Math.max(1, Math.round(bitmap.width * scale));
    canvas.height = Math.max(1, Math.round(bitmap.height * scale));
    context.clearRect(0, 0, canvas.width, canvas.height);
    context.drawImage(bitmap, 0, 0, canvas.width, canvas.height);
    for (const quality of [0.9, 0.8, 0.7, 0.6]) {
      for (const type of ['image/webp', 'image/jpeg']) {
        const blob = await encode(canvas, type, quality);
        if (blob && blob.type === type && blob.size <= FREE_FILE_BYTES) {
          return { blob, width: canvas.width, height: canvas.height, type };
        }
      }
    }
  }
  throw new Error('This picture could not be made small enough to store. Try a simpler one.');
}
