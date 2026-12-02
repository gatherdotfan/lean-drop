/**
 * A small key-value store in this browser's IndexedDB, for what is too large for `localStorage`: the
 * pictures of a draft of many, and a new drop's pictures until Arweave serves them. Nothing here leaves
 * the machine. Every call settles: if IndexedDB is off or full, reads give undefined and writes false.
 */

const NAME = 'lean-drop';
const STORE = 'files';

let opening: Promise<IDBDatabase> | undefined;

function db(): Promise<IDBDatabase> {
  return (opening ??= new Promise<IDBDatabase>((resolve, reject) => {
    const request = indexedDB.open(NAME, 1);
    request.onupgradeneeded = () => request.result.createObjectStore(STORE);
    request.onsuccess = () => resolve(request.result);
    request.onerror = () => reject(request.error ?? new Error('IndexedDB would not open'));
  }).catch((e) => {
    opening = undefined;
    throw e;
  }));
}

function run<T>(mode: IDBTransactionMode, work: (store: IDBObjectStore) => IDBRequest<T> | void): Promise<T | undefined> {
  return db().then(
    (d) =>
      new Promise<T | undefined>((resolve, reject) => {
        const tx = d.transaction(STORE, mode);
        const request = work(tx.objectStore(STORE));
        tx.oncomplete = () => resolve(request ? request.result : undefined);
        tx.onerror = () => reject(tx.error ?? new Error('IndexedDB failed'));
        tx.onabort = () => reject(tx.error ?? new Error('IndexedDB gave up'));
      }),
  );
}

export async function idbGet<T>(key: string): Promise<T | undefined> {
  try {
    return (await run<T>('readonly', (s) => s.get(key) as IDBRequest<T>)) ?? undefined;
  } catch {
    return undefined;
  }
}

export async function idbSet(key: string, value: unknown): Promise<boolean> {
  try {
    await run('readwrite', (s) => void s.put(value, key));
    return true;
  } catch {
    return false;
  }
}

/** Removes every key that begins with `prefix`. */
export async function idbDeleteAll(prefix: string): Promise<void> {
  try {
    await run('readwrite', (s) => void s.delete(IDBKeyRange.bound(prefix, `${prefix}￿`)));
  } catch {}
}

export async function idbDelete(key: string): Promise<void> {
  try {
    await run('readwrite', (s) => void s.delete(key));
  } catch {}
}
