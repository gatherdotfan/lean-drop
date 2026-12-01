/** One tiny file through lib/storage.ts, to see the upload service takes what it builds.
 *  The file stays on Arweave for good: run it when the upload code changes, not for fun. */
import { makeUploader } from '../lib/storage';

const uploader = await makeUploader();
const stored = await uploader.store(JSON.stringify({ name: 'Lean Drop test', description: 'A test file from the Lean Drop project.' }), 'application/json');
console.log(stored);
