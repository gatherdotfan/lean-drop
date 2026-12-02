/**
 * The client library against the program itself, end to end: open drops, claim from them, be
 * refused where the program refuses, hand a collection back, and read everything back; a drop of
 * random pictures, loaded in batches and claimed out; and a drop of packs, its packs claimed, one sent
 * on, and every one opened into its cards.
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
  type PictureInput,
  assetSize,
  cardOf,
  isPackOf,
  openPackInstructions,
  openingCost,
  rentFrom,
  packUri,
  addPicturesInstruction,
  addPicturesInstructions,
  claimInstructions,
  decodeAsset,
  decodeCollection,
  decodeDrop,
  decodePictures,
  dropAddresses,
  handBackInstruction,
  mostThatFit,
  openDropInstructions,
  programError,
  phaseAt,
  pictureOf,
  picturesAddress,
  picturesSize,
  priceAt,
  receiptAddress,
  splitOf,
  TRANSACTION_LIMIT,
  transactionSize,
} from '../lib/lean-drop';

const SYSTEM_ADDRESS = '11111111111111111111111111111111' as Address;
/** The SPL Memo program: on every cluster, and in LiteSVM. */
const MEMO = 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr' as Address;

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

  // ---- a drop of three random pictures, 1, 2 and 3 of them: no claim until they are all added, which
  // takes two batches; then claimed out in claims of one and of several, each NFT named after its picture
  const colours: PictureInput[] = [{ name: 'Red', supply: 1 }, { name: 'Green', supply: 2 }, { name: 'Blue', supply: 3 }];
  // the buyer's six NFTs more cost about 0.02 SOL
  await client.sendTransaction([getTransferSolInstruction({ source: payer, destination: buyer.address, amount: lamports(25_000_000n) })]);
  const randomKey = await generateKeyPairSigner();
  await client.sendTransaction(
    await openDropInstructions({
      program,
      drop: randomKey,
      payer,
      treasury: treasury.address,
      cap: 6n,
      price: 1_000n,
      namePrefix: 'Colours #',
      uriPrefix: 'https://example.com/colours/',
      collectionName: 'Colours',
      collectionUri: 'https://example.com/colours/collection.json',
      dropRent,
      pictureCount: 3,
      picturesRent: BigInt(await client.getMinimumBalance(Number(picturesSize(3)))),
    }),
  );
  const random = randomKey.address;
  const picsAddress = await picturesAddress(program, random);
  const readPictures = async () => {
    const account = await data(picsAddress);
    return account && account.owner === program ? decodePictures(account.data) : undefined;
  };
  let randomState = await readDrop(random);
  let pics = await readPictures();
  check(
    'a drop of three pictures opens, with its pictures account empty and the payer as who adds them',
    randomState.pictures === 3 && randomState.cap === 6n && pics?.count === 3 && pics.loaded === 0 && pics.sum === 0n && pics.loader === payer.address,
    random,
  );
  const claimOn = async (k: number) => {
    const assets = await Promise.all(Array.from({ length: k }, () => generateKeyPairSigner()));
    return { assets, instructions: await claimInstructions({ program, drop: random, state: randomState, buyer, asset: assets[0]!, moreAssets: assets.slice(1) }) };
  };
  await refusedWith('a claim before its pictures are added is refused', 6009, (await claimOn(1)).instructions);
  // the first batch by hand, of one picture; then the rest, as the library batches them
  await client.sendTransaction([addPicturesInstruction(program, random, picsAddress, payer, 0, colours.slice(0, 1))]);
  pics = await readPictures();
  check('a first batch adds one picture', pics?.loaded === 1 && pics.added[0]?.name === 'Red' && pics.added[0]?.supply === 1 && pics.sum === 1n);
  await refusedWith('a claim with one of the three added is refused', 6009, (await claimOn(1)).instructions);
  const rest = await addPicturesInstructions({ program, drop: random, loader: payer, pictures: colours, from: pics?.loaded ?? 0 });
  for (const batch of rest) await client.sendTransaction([batch]);
  pics = await readPictures();
  check(
    'the second batch adds the other two: all three, 1, 2 and 3 of them',
    rest.length === 1 && pics?.loaded === 3 && pics.sum === 6n && pics.added.map((p) => `${p.name} ${p.supply} ${p.minted}`).join() === 'Red 1 0,Green 2 0,Blue 3 0',
  );
  // claims of 1, 3 and 2: every NFT is one of the pictures, its name the picture's and its number
  const names: string[] = [];
  let named = true;
  for (const k of [1, 3, 2]) {
    randomState = await readDrop(random);
    const before = randomState.minted;
    const { assets, instructions } = await claimOn(k);
    await client.sendTransaction(instructions);
    for (const [j, asset] of assets.entries()) {
      const nft = decodeAsset((await data(asset.address))!.data);
      const i = nft ? pictureOf(randomState, nft.uri) : undefined;
      named &&= nft !== undefined && i !== undefined && nft.name === `${colours[i]!.name} #${before + 1n + BigInt(j)}` && nft.owner === buyer.address;
      names.push(nft?.name ?? '?');
    }
    if (k === 1) {
      // a claim with another program's instruction in its transaction: a wallet that adds its own
      randomState = await readDrop(random);
      const memo: Instruction = { programAddress: MEMO, data: new TextEncoder().encode('a wallet’s own instruction') };
      await refusedWith('a claim with a Memo instruction added to its transaction is refused', 6010, [...(await claimOn(1)).instructions, memo]);
    }
  }
  randomState = await readDrop(random);
  pics = await readPictures();
  const count = (name: string) => names.filter((n) => n.startsWith(`${name} #`)).length;
  check('claims of 1, 3 and 2 mint six NFTs, each named after a picture and numbered 1 to 6', named && names.length === 6 && randomState.minted === 6n, names.join(', '));
  check(
    'one Red, two Green and three Blue, by their names and by the pictures account',
    count('Red') === 1 && count('Green') === 2 && count('Blue') === 3 && pics?.added.map((p) => p.minted).join() === '1,2,3',
  );
  await refusedWith('a seventh claim is refused: sold out', 6001, (await claimOn(1)).instructions);
  // how many one claim may ask for: as many as fit in a transaction (all five, without an allowlist)
  const fits = await mostThatFit(program, random, randomState, buyer, 5);
  const five = await claimOn(5);
  check('a claim of five on a drop of random pictures fits in one transaction', fits === 5 && transactionSize(buyer, five.instructions) <= TRANSACTION_LIMIT, `${transactionSize(buyer, five.instructions)} bytes of ${TRANSACTION_LIMIT}`);

  // ---- a drop of packs: three packs of two cards, drawn from three designs of 1, 2 and 3
  const deck: PictureInput[] = [{ name: 'Ace', supply: 1 }, { name: 'King', supply: 2 }, { name: 'Queen', supply: 3 }];
  const friend = await generateKeyPairSigner();
  await client.sendTransaction([
    getTransferSolInstruction({ source: payer, destination: buyer.address, amount: lamports(30_000_000n) }),
    getTransferSolInstruction({ source: payer, destination: friend.address, amount: lamports(15_000_000n) }),
  ]);
  const packsKey = await generateKeyPairSigner();
  const packsInput = {
    program,
    drop: packsKey,
    payer,
    treasury: treasury.address,
    cap: 3n,
    price: 1_000n,
    namePrefix: 'Cards Pack #',
    uriPrefix: 'https://example.com/cards/',
    collectionName: 'Cards',
    collectionUri: 'https://example.com/cards/collection.json',
    dropRent,
    pictureCount: 3,
    picturesRent: BigInt(await client.getMinimumBalance(Number(picturesSize(3)))),
    cardsPerPack: 2,
  };
  try {
    await openDropInstructions({ ...packsInput, creator: payer.address });
    check('the library will not open a drop of packs that names a creator', false, 'it made the instructions');
  } catch (e) {
    check('the library will not open a drop of packs that names a creator', /names no creator/.test(String(e)));
  }
  await client.sendTransaction(await openDropInstructions(packsInput));
  const packs = packsKey.address;
  const packsAddresses = await dropAddresses(program, packs);
  const deckAddress = await picturesAddress(program, packs);
  const readDeck = async () => {
    const account = await data(deckAddress);
    return account && account.owner === program ? decodePictures(account.data) : undefined;
  };
  let packsState = await readDrop(packs);
  let deckState = await readDeck();
  check(
    'a drop of three packs of two cards opens, with three designs to add, no creator and none opened',
    packsState.cardsPerPack === 2 && packsState.pictures === 3 && packsState.cap === 3n && packsState.creator === undefined &&
      deckState?.count === 3 && deckState.loaded === 0 && deckState.opened === 0n,
    packs,
  );
  const claimPacks = async (who: TransactionSigner, k: number) => {
    const assets = await Promise.all(Array.from({ length: k }, () => generateKeyPairSigner()));
    return { assets, instructions: await claimInstructions({ program, drop: packs, state: packsState, buyer: who, asset: assets[0]!, moreAssets: assets.slice(1) }) };
  };
  await refusedWith('a claim of a pack before the designs are added is refused', 6009, (await claimPacks(buyer, 1)).instructions);
  for (const batch of await addPicturesInstructions({ program, drop: packs, loader: payer, pictures: deck })) await client.sendTransaction([batch]);
  deckState = await readDeck();
  check('the designs are added: 1, 2 and 3 of them, six cards for three packs of two', deckState?.loaded === 3 && deckState.sum === 6n);

  // a claim of two packs, and one of a single pack with a Memo beside it, which a drop of packs takes
  const fitPacks = await mostThatFit(program, packs, packsState, buyer, 5);
  check('a claim of five packs fits in one transaction', fitPacks === 5);
  const firstTwo = await claimPacks(buyer, 2);
  await client.sendTransaction(firstTwo.instructions);
  packsState = await readDrop(packs);
  const memoNote: Instruction = { programAddress: MEMO, data: new TextEncoder().encode('a wallet’s own instruction') };
  const third = await claimPacks(buyer, 1);
  await client.sendTransaction([...third.instructions, memoNote]);
  packsState = await readDrop(packs);
  const packAssets = [...firstTwo.assets, ...third.assets];
  const packNfts = await Promise.all(packAssets.map(async (k) => decodeAsset((await data(k.address))!.data)));
  check(
    'a claim of two packs and one of one beside a Memo mint "Cards Pack #1" to "#3", each with the pack’s URI',
    packNfts.map((n) => n?.name).join() === 'Cards Pack #1,Cards Pack #2,Cards Pack #3' &&
      packNfts.every((n) => n?.uri === 'https://example.com/cards/pack.json' && n.uri === packUri(packsState) && n.owner === buyer.address && n.collection === packsAddresses.collection && isPackOf(packsState, n)),
    packNfts.map((n) => `${n?.name} ${n?.uri}`).join(', '),
  );
  deckState = await readDeck();
  check(
    'the drop counts three packs sold and their price, and no card is drawn yet',
    packsState.minted === 3n && packsState.collected === 3_000n && deckState?.added.every((p) => p.minted === 0) === true && deckState.opened === 0n,
  );
  await refusedWith('a fourth pack is refused: sold out', 6001, (await claimPacks(buyer, 1)).instructions);

  const opening = async (holder: TransactionSigner, pack: Address) => {
    const cards = await Promise.all(Array.from({ length: packsState.cardsPerPack }, () => generateKeyPairSigner()));
    return { cards, instructions: await openPackInstructions({ program, drop: packs, state: packsState, holder, pack, cards }) };
  };
  const refusedAs = async (what: string, pattern: RegExp, instructions: Instruction[]) => {
    try {
      await client.sendTransaction(instructions);
      check(what, false, 'it went through');
    } catch (e) {
      const said = String(e) + ' ' + JSON.stringify(e, (_, v) => (typeof v === 'bigint' ? String(v) : v)) + ' ' + logsOf(e).join(' ');
      check(what, pattern.test(said), (pattern.exec(said)?.[0] ?? said).slice(0, 200));
    }
  };
  // someone else may not open the buyer's pack; nor may the buyer beside another program's instruction
  await refusedAs('an opening by someone other than the pack’s holder is refused', /IllegalOwner|ILLEGAL_OWNER|owner is not allowed/i, (await opening(friend, packAssets[0]!.address)).instructions);
  await refusedWith('an opening with a Memo instruction added to its transaction is refused', 6010, [...(await opening(buyer, packAssets[0]!.address)).instructions, memoNote]);
  await refusedWith('an NFT of another drop given as the pack is refused', 6011, (await opening(buyer, asset1.address)).instructions);

  // pack #3 is sent to the friend, with Core's TransferV1: it then opens for the friend, and no longer for the buyer
  await client.sendTransaction([
    {
      programAddress: CORE,
      accounts: [
        { address: packAssets[2]!.address, role: 1 },
        { address: packsAddresses.collection, role: 0 },
        { address: buyer.address, role: 3, signer: buyer },
        { address: CORE, role: 0 },
        { address: friend.address, role: 0 },
        { address: SYSTEM_ADDRESS, role: 0 },
        { address: CORE, role: 0 },
      ],
      data: new Uint8Array([14, 0]),
    } as Instruction,
  ]);
  check('pack #3 is sent to another wallet', decodeAsset((await data(packAssets[2]!.address))!.data)?.owner === friend.address);
  await refusedAs('the wallet that sent it can no longer open it', /IllegalOwner|ILLEGAL_OWNER|owner is not allowed/i, (await opening(buyer, packAssets[2]!.address)).instructions);

  // every pack opened by its holder: two cards each, numbered across the drop, owned by the holder, the pack burned
  const cardNames: string[] = [];
  let cardsRight = true;
  let costRight = true;
  const costs: string[] = [];
  for (const [i, [holder, pack]] of ([[buyer, packAssets[0]!], [buyer, packAssets[1]!], [friend, packAssets[2]!]] as const).entries()) {
    packsState = await readDrop(packs);
    deckState = await readDeck();
    const estimate = openingCost(packsState, deckState, rentFrom(BigInt(await client.getMinimumBalance(0)), BigInt(await client.getMinimumBalance(1))));
    const before = (await data(holder.address))!.lamports;
    const { cards, instructions } = await opening(holder, pack.address);
    await client.sendTransaction(instructions);
    const spent = before - (await data(holder.address))!.lamports;
    // at most, and short of it only by the bytes of the longest names not drawn
    costRight &&= spent <= estimate.cost && estimate.cost - spent < 40_000n;
    costs.push(`${spent} of ${estimate.cost}`);
    for (const [j, card] of cards.entries()) {
      const account = await data(card.address);
      const nft = account ? decodeAsset(account.data) : undefined;
      const design = nft ? cardOf(packsState, nft) : undefined;
      const number = 2 * i + j + 1;
      cardsRight &&=
        nft !== undefined && design !== undefined && nft.name === `${deck[design]!.name} #${number}` && nft.owner === holder.address &&
        nft.collection === packsAddresses.collection && !isPackOf(packsState, nft) &&
        BigInt(account!.data.length) === assetSize(new TextEncoder().encode(nft.name).length, new TextEncoder().encode(nft.uri).length);
      cardNames.push(nft?.name ?? '?');
    }
    const burned = await data(pack.address);
    cardsRight &&= burned !== undefined && burned.data.length === 1 && burned.data[0] === 0 && decodeAsset(burned.data) === undefined;
    deckState = await readDeck();
    cardsRight &&= deckState?.opened === BigInt(i + 1);
    if (i === 0) await refusedWith('the pack just opened cannot be opened again', 6011, (await opening(buyer, pack.address)).instructions);
    if (i === 0) await refusedWith('a card given as the pack is refused', 6011, (await opening(buyer, cards[0]!.address)).instructions);
  }
  check(
    'each opening burns its pack and mints two cards to its holder, named after their designs and numbered 1 to 6 across the drop',
    cardsRight && cardNames.length === 6,
    cardNames.join(', '),
  );
  check('the friend opened the pack it was sent', cardNames.slice(4).length === 2);
  check('each opening cost its holder no more than the library said, and close to it', costRight, costs.join('; '));
  deckState = await readDeck();
  const ofDesign = (name: string) => cardNames.filter((n) => n.startsWith(`${name} #`)).length;
  check(
    'with every pack opened, each design minted exactly its supply: one Ace, two Kings, three Queens',
    ofDesign('Ace') === 1 && ofDesign('King') === 2 && ofDesign('Queen') === 3 && deckState?.added.map((p) => p.minted).join() === '1,2,3' && deckState.opened === 3n,
  );
  const packsCollection = decodeCollection((await data(packsAddresses.collection))!.data);
  check('the collection counts three packs and six cards minted, and holds the six cards', packsCollection?.minted === 9 && packsCollection.held === 6, `${packsCollection?.minted} and ${packsCollection?.held}`);
  try {
    await client.sendTransaction([await handBackInstruction({ program, drop: packs, state: packsState, creator: payer })]);
    check('the collection of a drop of packs is never handed back', false, 'it went through');
  } catch (e) {
    const after = decodeCollection((await data(packsAddresses.collection))!.data);
    check('the collection of a drop of packs is never handed back', after?.updateAuthority === packsAddresses.authority, programError(e) ? `error ${programError(e)!.code}` : String(e).slice(0, 120));
  }

  // on devnet, the test's own wallets hand back what they have left to the wallet that paid for them
  if (mode === 'devnet') {
    for (const wallet of [buyer, treasury, partner, friend]) {
      const left = (await data(wallet.address))?.lamports ?? 0n;
      if (left > 0n) {
        await client.sendTransaction([getTransferSolInstruction({ source: wallet, destination: payer.address, amount: lamports(left) })]);
      }
    }
  }

  console.log(`\n${passed} passed, ${failed} failed`);
  if (mode === 'devnet') {
    console.log(`\nthe drops: ${drop}, ${limited} and ${random}\nthe NFTs: ${asset1.address}, ${asset2.address}, ${first.address}`);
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
