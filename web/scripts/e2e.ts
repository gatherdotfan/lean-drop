/**
 * The client library against the program itself, end to end: open drops, claim from them, be
 * refused where the program refuses, hand a collection back, and read everything back.
 *
 *   npm run e2e:local    in LiteSVM, with ../contract/build/lean_drop.so beside the real Metaplex Core
 *                        (../contract/tests/fixtures/mpl_core.so): `make test` in contract/ makes both
 *   npm run e2e:devnet   on devnet, against the deployed program, paid by ../keys/devnet-deployer.json
 *                        (costs about 0.01 SOL of devnet SOL)
 */
import {
  type Address,
  type Instruction,
  type TransactionSigner,
  createClient,
  fetchEncodedAccount,
  generateKeyPairSigner,
  lamports,
} from '@solana/kit';
import { solanaDevnetRpc } from '@solana/kit-plugin-rpc';
import { airdropSigner, generatedSigner, signerFromFile } from '@solana/kit-plugin-signer';
import { getTransferSolInstruction } from '@solana-program/system';
import {
  CORE,
  DEVNET_PROGRAM,
  DROP_SIZE,
  RECEIPT_SIZE,
  type Drop,
  claimInstructions,
  decodeAsset,
  decodeCollection,
  decodeDrop,
  dropAddresses,
  handBackInstruction,
  openDropInstructions,
  programError,
  phaseAt,
  priceAt,
  receiptAddress,
  splitOf,
} from '../lib/lean-drop';

const mode = process.argv[2];
if (mode !== 'local' && mode !== 'devnet') {
  console.error('usage: tsx scripts/e2e.ts local|devnet');
  process.exit(2);
}

type Client = {
  payer: TransactionSigner;
  rpc: Parameters<typeof fetchEncodedAccount>[0];
  sendTransaction: (instructions: Instruction[]) => Promise<unknown>;
  getMinimumBalance: (size: number) => Promise<bigint> | bigint;
};

async function connect(): Promise<{ client: Client; program: Address }> {
  if (mode === 'devnet') {
    const client = await createClient()
      .use(signerFromFile(new URL('../../keys/devnet-deployer.json', import.meta.url).pathname))
      .use(solanaDevnetRpc({ transactionConfig: { version: 0 } }));
    // The public devnet RPC answers 429 to bursts, and its websocket sometimes fails to connect. Either
    // can happen after a transaction went out, so a transaction that may have been sent is looked up
    // by its signature, and sent again only if it never landed: sending one that did a second time
    // runs it twice.
    const send = client.sendTransaction.bind(client);
    const patient = async (ixs: Instruction[]) => {
      for (let i = 0; ; i++) {
        try {
          return await send(ixs as never);
        } catch (e) {
          const said = String(e) + JSON.stringify(e, (_, v) => (typeof v === 'bigint' ? String(v) : v));
          const busy = /429|Too Many Requests/.test(said);
          const lost = /WebSocket failed to connect/.test(said);
          if (!busy && !lost) throw e;
          const signature = /Failed to send transaction \(([1-9A-HJ-NP-Za-km-z]{64,90})\)/.exec(said)?.[1];
          if (signature) {
            const landed = await statusOf(signature, lost ? 30 : 8);
            if (landed === 'ok') return signature;
            if (landed) throw new Error(`${signature} failed: ${landed}`, { cause: e });
          }
          if (lost || i >= 6) throw e;
          await new Promise((r) => setTimeout(r, 4000 * (i + 1)));
        }
      }
    };
    // 'ok', what went wrong, or undefined if it is nowhere to be seen after that many looks
    const statusOf = async (signature: string, looks: number) => {
      for (let i = 0; i < looks; i++) {
        await new Promise((r) => setTimeout(r, 2000));
        try {
          const status = (await client.rpc.getSignatureStatuses([signature as never], { searchTransactionHistory: true }).send()).value[0];
          if (status?.err) return JSON.stringify(status.err, (_, v) => (typeof v === 'bigint' ? String(v) : v));
          if (status?.confirmationStatus === 'confirmed' || status?.confirmationStatus === 'finalized') return 'ok';
        } catch {
          // a 429 on the lookup itself: look again
        }
      }
      return undefined;
    };
    return { client: { ...client, sendTransaction: patient } as unknown as Client, program: DEVNET_PROGRAM };
  }
  const { litesvm } = await import('@solana/kit-plugin-litesvm');
  const client = await createClient()
    .use(generatedSigner())
    .use(litesvm({ transactionConfig: { version: 0 } }))
    .use(airdropSigner(lamports(100_000_000_000n)));
  const program = (await generateKeyPairSigner()).address;
  const here = (p: string) => new URL(p, import.meta.url).pathname;
  client.svm.addProgramFromFile(program, here('../../contract/build/lean_drop.so'));
  client.svm.addProgramFromFile(CORE, here('../../contract/tests/fixtures/mpl_core.so'));
  // a clock that reads a time of today's, as devnet's does
  const clock = client.svm.getClock();
  clock.unixTimestamp = BigInt(Math.floor(Date.now() / 1000));
  client.svm.setClock(clock);
  return { client: client as unknown as Client, program };
}

let passed = 0;
let failed = 0;
function check(what: string, ok: boolean, detail = '') {
  if (ok) passed += 1;
  else failed += 1;
  console.log(`${ok ? 'ok   ' : 'FAIL '} ${what}${detail ? ` (${detail})` : ''}`);
}

async function main() {
  const { client, program } = await connect();
  const payer = client.payer;
  console.log(`${mode}: program ${program}, paid by ${payer.address}\n`);

  const data = async (a: Address) => {
    let account;
    // the public devnet RPC answers 429 to bursts of reads too: wait and read again
    for (let i = 0; ; i++) {
      try {
        account = await fetchEncodedAccount(client.rpc, a);
        break;
      } catch (e) {
        if (mode !== 'devnet' || i >= 6 || !/429|Too Many Requests/.test(String(e))) throw e;
        await new Promise((r) => setTimeout(r, 4000 * (i + 1)));
      }
    }
    return account.exists ? { owner: account.programAddress, data: account.data, lamports: account.lamports } : undefined;
  };
  const readDrop = async (a: Address): Promise<Drop> => {
    const account = await data(a);
    const drop = account && account.owner === program ? decodeDrop(account.data) : undefined;
    if (!drop) throw new Error(`${a} is not a drop of the program`);
    return drop;
  };
  const refusedWith = async (what: string, code: number, instructions: Instruction[]) => {
    try {
      await client.sendTransaction(instructions);
      check(what, false, 'it went through');
    } catch (e) {
      const err = programError(e);
      check(what, err?.code === code, err ? `error ${err.code}: ${err.message}` : String(e).slice(0, 200));
    }
  };
  const dropRent = BigInt(await client.getMinimumBalance(Number(DROP_SIZE)));
  const receiptRent = BigInt(await client.getMinimumBalance(Number(RECEIPT_SIZE)));

  // two more wallets: one to buy with, and one for the price to go to
  const buyer = await generateKeyPairSigner();
  const treasury = await generateKeyPairSigner();
  await client.sendTransaction([
    getTransferSolInstruction({ source: payer, destination: buyer.address, amount: lamports(40_000_000n) }),
    getTransferSolInstruction({ source: payer, destination: treasury.address, amount: lamports(10_000_000n) }),
  ]);

  // ---- a drop of two at 0.001 SOL, whose creator is the payer
  const price = 1_000_000n;
  const dropKey = await generateKeyPairSigner();
  await client.sendTransaction(
    await openDropInstructions({
      program,
      drop: dropKey,
      payer,
      treasury: treasury.address,
      creator: payer.address,
      cap: 2n,
      price,
      namePrefix: 'E2E Café #',
      uriPrefix: 'https://example.com/e2e/',
      collectionName: 'End to End',
      collectionUri: 'https://example.com/e2e/collection.json',
      dropRent,
    }),
  );
  const drop = dropKey.address;
  const addresses = await dropAddresses(program, drop);
  let state = await readDrop(drop);
  check(
    'a drop opens, and reads back as it was opened',
    state.cap === 2n && state.price === price && state.minted === 0n && state.collected === 0n && state.perWallet === 0 &&
      state.treasury === treasury.address && state.creator === payer.address && state.collection === addresses.collection &&
      state.namePrefix === 'E2E Café #' && state.uriPrefix === 'https://example.com/e2e/' && !state.hasAllowlist,
    drop,
  );
  let collection = decodeCollection((await data(addresses.collection))!.data);
  check(
    'its collection is Core’s, at the program’s address, with the drop’s authority as its update authority',
    (await data(addresses.collection))!.owner === CORE && collection?.updateAuthority === addresses.authority &&
      collection?.name === 'End to End' && collection?.minted === 0 && collection?.held === 0,
  );

  // the buyer claims number 1
  const treasuryBefore = (await data(treasury.address))!.lamports;
  const asset1 = await generateKeyPairSigner();
  await client.sendTransaction(await claimInstructions({ program, drop, state, buyer, asset: asset1 }));
  const nft1 = await data(asset1.address);
  const read1 = nft1 ? decodeAsset(nft1.data) : undefined;
  check(
    'a claim mints "E2E Café #1" to its buyer, in the collection',
    nft1?.owner === CORE && read1?.owner === buyer.address && read1?.collection === addresses.collection &&
      read1?.name === 'E2E Café #1' && read1?.uri === 'https://example.com/e2e/1.json',
    read1 ? `${read1.name}, ${read1.uri}` : 'no NFT',
  );
  state = await readDrop(drop);
  check('the drop counts one minted and the price collected', state.minted === 1n && state.collected === price);
  check('the treasury has exactly the price more', (await data(treasury.address))!.lamports - treasuryBefore === price);

  // the treasury claims number 2 from its own drop
  const asset2 = await generateKeyPairSigner();
  const ownBefore = (await data(treasury.address))!.lamports;
  await client.sendTransaction(await claimInstructions({ program, drop, state, buyer: treasury, asset: asset2 }));
  const read2 = decodeAsset((await data(asset2.address))!.data);
  const cost2 = ownBefore - (await data(treasury.address))!.lamports;
  check('and pays for the NFT only, not the price', cost2 === (await data(asset2.address))!.lamports, `${cost2} lamports`);
  state = await readDrop(drop);
  check(
    'the treasury claims number 2 from its own drop',
    read2?.owner === treasury.address && read2?.name === 'E2E Café #2' && state.minted === 2n && state.collected === 2n * price,
  );
  collection = decodeCollection((await data(addresses.collection))!.data);
  check('the collection counts two minted and two held', collection?.minted === 2 && collection?.held === 2);

  // sold out
  const asset3 = await generateKeyPairSigner();
  await refusedWith('a third claim is refused: sold out', 6001, await claimInstructions({ program, drop, state, buyer, asset: asset3 }));

  // handing back: not by a stranger, then by the creator
  try {
    await client.sendTransaction([await handBackInstruction({ program, drop, state, creator: buyer })]);
    check('someone else cannot take the collection', false, 'it went through');
  } catch {
    check('someone else cannot take the collection', true);
  }
  await client.sendTransaction([await handBackInstruction({ program, drop, state, creator: payer })]);
  collection = decodeCollection((await data(addresses.collection))!.data);
  check('the creator takes the collection of the sold out drop', collection?.updateAuthority === payer.address);

  // ---- a free drop of five, one to a wallet
  const limitedKey = await generateKeyPairSigner();
  await client.sendTransaction(
    await openDropInstructions({
      program,
      drop: limitedKey,
      payer,
      treasury: payer.address,
      creator: payer.address,
      cap: 5n,
      price: 0n,
      perWallet: 1,
      namePrefix: 'One Each #',
      uriPrefix: 'https://example.com/one/',
      collectionName: 'One Each',
      collectionUri: 'https://example.com/one/collection.json',
      dropRent,
    }),
  );
  const limited = limitedKey.address;
  let limitedState = await readDrop(limited);
  check('a free drop with one to a wallet opens', limitedState.perWallet === 1 && limitedState.price === 0n && limitedState.cap === 5n);
  const receipt = await receiptAddress(program, limited, buyer.address);
  const first = await generateKeyPairSigner();
  await client.sendTransaction(
    await claimInstructions({ program, drop: limited, state: limitedState, buyer, asset: first, receiptExists: false, receiptRent }),
  );
  const receiptAccount = await data(receipt);
  check(
    'a wallet’s first claim makes its receipt and counts one',
    receiptAccount?.owner === program && receiptAccount.data.length === 8 && receiptAccount.data[0] === 1 &&
      decodeAsset((await data(first.address))!.data)?.name === 'One Each #1',
  );
  limitedState = await readDrop(limited);
  const second = await generateKeyPairSigner();
  await refusedWith(
    'its second claim is refused: the wallet has its one',
    6002,
    await claimInstructions({ program, drop: limited, state: limitedState, buyer, asset: second, receiptExists: true }),
  );
  try {
    await client.sendTransaction([await handBackInstruction({ program, drop: limited, state: limitedState, creator: payer })]);
    check('its collection cannot be taken back while it runs', false, 'it went through');
  } catch (e) {
    const err = programError(e);
    check('its collection cannot be taken back while it runs', err?.code === 6005, err ? `error ${err.code}` : String(e).slice(0, 200));
  }

  // ---- a drop of three whose price is split: 70 and 30 percent, then a price that does not divide
  const partner = await generateKeyPairSigner();
  await client.sendTransaction([getTransferSolInstruction({ source: payer, destination: partner.address, amount: lamports(10_000_000n) })]);
  const splitKey = await generateKeyPairSigner();
  await client.sendTransaction(
    await openDropInstructions({
      program,
      drop: splitKey,
      payer,
      treasury: treasury.address,
      others: [{ address: partner.address, share: 30 }],
      creator: payer.address,
      cap: 3n,
      price: 1_000_001n,
      namePrefix: 'Split #',
      uriPrefix: 'https://example.com/split/',
      collectionName: 'Split',
      collectionUri: 'https://example.com/split/collection.json',
      dropRent,
    }),
  );
  const splitDrop = splitKey.address;
  let splitState = await readDrop(splitDrop);
  check(
    'a drop opens with its price split 70 and 30 percent, and reads back so',
    splitState.treasuryShare === 70 && splitState.others.length === 1 && splitState.others[0]?.address === partner.address && splitState.others[0]?.share === 30,
  );
  const shares = splitOf(splitState);
  const firstBefore = (await data(treasury.address))!.lamports;
  const secondBefore = (await data(partner.address))!.lamports;
  const splitAsset = await generateKeyPairSigner();
  await client.sendTransaction(await claimInstructions({ program, drop: splitDrop, state: splitState, buyer, asset: splitAsset }));
  const firstGot = (await data(treasury.address))!.lamports - firstBefore;
  const secondGot = (await data(partner.address))!.lamports - secondBefore;
  check(
    'a claim pays 1,000,001 lamports as 700,001 and 300,000, as the library works it out',
    firstGot === 700_001n && secondGot === 300_000n && shares[0]?.amount === firstGot && shares[1]?.amount === secondGot,
    `${firstGot} and ${secondGot}`,
  );
  splitState = await readDrop(splitDrop);
  check('and the drop counts the whole price', splitState.collected === 1_000_001n && splitState.minted === 1n);

  // ---- a drop of five, its price split 70 and 30 percent: one claim of three, then three more when two are left
  const manyKey = await generateKeyPairSigner();
  await client.sendTransaction(
    await openDropInstructions({
      program,
      drop: manyKey,
      payer,
      treasury: treasury.address,
      others: [{ address: partner.address, share: 30 }],
      cap: 5n,
      price: 2_000n,
      namePrefix: 'Many #',
      uriPrefix: 'https://example.com/many/',
      collectionName: 'Many',
      collectionUri: 'https://example.com/many/collection.json',
      dropRent,
    }),
  );
  const many = manyKey.address;
  let manyState = await readDrop(many);
  const three = [await generateKeyPairSigner(), await generateKeyPairSigner(), await generateKeyPairSigner()];
  const manyFirst = (await data(treasury.address))!.lamports;
  const manySecond = (await data(partner.address))!.lamports;
  await client.sendTransaction(
    await claimInstructions({ program, drop: many, state: manyState, buyer, asset: three[0]!, moreAssets: three.slice(1) }),
  );
  manyState = await readDrop(many);
  const got1 = (await data(treasury.address))!.lamports - manyFirst;
  const got2 = (await data(partner.address))!.lamports - manySecond;
  check(
    'one claim mints three NFTs, each paid for and split 70 and 30 percent',
    manyState.minted === 3n && manyState.collected === 6_000n && got1 === 4_200n && got2 === 1_800n,
    `${got1} and ${got2}`,
  );
  const numbers = await Promise.all(three.map(async (k) => decodeAsset((await data(k.address))!.data)?.name));
  check('numbered one after another', numbers.join() === 'Many #1,Many #2,Many #3', numbers.join());
  const another = [await generateKeyPairSigner(), await generateKeyPairSigner(), await generateKeyPairSigner()];
  await refusedWith(
    'a claim of three more, when two are left, is refused whole',
    6001,
    await claimInstructions({ program, drop: many, state: manyState, buyer, asset: another[0]!, moreAssets: another.slice(1) }),
  );
  check('and mints none of them', (await readDrop(many)).minted === 3n);

  // ---- a drop of five in three phases: the second has begun, the third is years away; a claim of two
  const now = BigInt(Math.floor(Date.now() / 1000));
  const phasedKey = await generateKeyPairSigner();
  await client.sendTransaction(
    await openDropInstructions({
      program,
      drop: phasedKey,
      payer,
      treasury: treasury.address,
      cap: 5n,
      price: 1_000n,
      phases: [
        { start: now - 600n, price: 2_000n },
        { start: now + 10n * 365n * 86_400n, price: 5_000n },
      ],
      namePrefix: 'Phase #',
      uriPrefix: 'https://example.com/phase/',
      collectionName: 'Phases',
      collectionUri: 'https://example.com/phase/collection.json',
      dropRent,
    }),
  );
  const phased = phasedKey.address;
  let phasedState = await readDrop(phased);
  check(
    'a drop opens in three phases, and reads back in the second, at its price',
    phasedState.phases.length === 3 && phasedState.phases[2]?.price === 5_000n && phaseAt(phasedState, now) === 1 && priceAt(phasedState, now) === 2_000n,
  );
  const two = [await generateKeyPairSigner(), await generateKeyPairSigner()];
  const phasedBefore = (await data(treasury.address))!.lamports;
  await client.sendTransaction(
    await claimInstructions({ program, drop: phased, state: phasedState, buyer, asset: two[0]!, moreAssets: two.slice(1) }),
  );
  phasedState = await readDrop(phased);
  const phasedGot = (await data(treasury.address))!.lamports - phasedBefore;
  check(
    'a claim of two pays the second phase’s price for each, and the drop counts what they sold for',
    phasedState.minted === 2n && phasedState.collected === 4_000n && phasedGot === 4_000n,
    `${phasedGot} lamports`,
  );

  // on devnet, the test's own wallets hand back what they have left to the wallet that paid for them
  if (mode === 'devnet') {
    for (const wallet of [buyer, treasury, partner]) {
      const left = (await data(wallet.address))?.lamports ?? 0n;
      if (left > 0n) {
        await client.sendTransaction([getTransferSolInstruction({ source: wallet, destination: payer.address, amount: lamports(left) })]);
      }
    }
  }

  console.log(`\n${passed} passed, ${failed} failed`);
  if (mode === 'devnet') {
    console.log(`\nthe drops: ${drop} and ${limited}\nthe NFTs: ${asset1.address}, ${asset2.address}, ${first.address}`);
  }
  process.exit(failed === 0 ? 0 : 1);
}

/** Every list of program logs anywhere in an error's causes and contexts. */
function logsOf(e: unknown, seen = new Set<unknown>()): string[] {
  if (!e || typeof e !== 'object' || seen.has(e)) return [];
  seen.add(e);
  const out: string[] = [];
  for (const [k, v] of Object.entries(e)) {
    if (k === 'logs' && Array.isArray(v)) out.push(...v.map(String));
    else out.push(...logsOf(v, seen));
  }
  const cause = (e as { cause?: unknown }).cause;
  if (cause) out.push(...logsOf(cause, seen));
  return out;
}

main().catch((e) => {
  console.error(e);
  const logs = logsOf(e);
  if (logs.length > 0) console.error(`\nthe program's logs:\n${logs.join('\n')}`);
  process.exit(1);
});
