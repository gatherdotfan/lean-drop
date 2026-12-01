import { REPOSITORY } from '@/lib/config';

/** What the contract cannot do, each with the theorem that says so. The statements are copied from
 * the contract's source as they are there; the glosses follow each theorem's own comment. */
export type Proof = { what: string; name: string; gloss: string; file: string; statement: string };

const source = (file: string) => `${REPOSITORY}/blob/main/contract/${file}`;
export const sourceOf = (p: Proof) => source(p.file);

export const PROOFS: Proof[] = [
  {
    what: 'Mint more than the number you set.',
    name: 'History.counts',
    gloss: 'After any sequence of claims and handings back, a drop has minted no more than its cap, and counts as collected exactly its price times what it has minted.',
    file: 'LeanDrop/VerifyHistory.lean',
    statement: `theorem History.counts {b0 b : List UInt8} (h : History b0 b) :
    minted b ≤ cap b ∧ collected b = price b * minted b ∧
    0 < cap b ∧ cap b ≤ 4294967295 ∧ price b * cap b < 18446744073709551616`,
  },
  {
    what: 'Give two NFTs the same number.',
    name: 'History.numbered',
    gloss: 'The claims in a drop’s history minted 1, 2, 3, …, each number once, and each between 1 and the cap.',
    file: 'LeanDrop/VerifyHistory.lean',
    statement: `theorem History.numbered {b0 b : List UInt8} {ns : List Nat} (ho : Opens b0) (hs : Steps b0 ns b) :
    ns.length = minted b ∧ ns = List.range' 1 (minted b) ∧ ns.Nodup ∧
    (∀ n ∈ ns, 1 ≤ n ∧ n ≤ cap b0) ∧
    ns = (Math.claims (Math.opened (cap b0) (price b0)) (minted b)).1`,
  },
  {
    what: 'Change the price, the supply or where the money goes after the drop opens.',
    name: 'History.terms',
    gloss: 'After any sequence of claims and handings back, the drop’s terms are those it opened with: everything in its account but the count minted and the amount collected.',
    file: 'LeanDrop/VerifyHistory.lean',
    statement: `theorem History.terms {b0 b : List UInt8} (h : History b0 b) : terms b = terms b0`,
  },
  {
    what: 'Hand a buyer anything but the NFT that was asked for.',
    name: 'claim_leaves_the_nft',
    gloss: 'A claim that goes through leaves an asset owned by Metaplex Core’s address whose data is exactly an asset owned by the buyer, in the drop’s collection, named with the drop’s name and the NFT’s number, and nothing after.',
    file: 'LeanDrop/VerifyNft.lean',
    statement: `theorem claim_leaves_the_nft (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (Setting s c → Lengths s (AccountView.dataPtr c.drop) →
        (SystemModelled s ∨ NoTransfer s c) →
        IsCore s' (AccountView.ownerPtr c.asset) ∧
        (s'.readU64 (c.asset + ABI.accDataLenOffset)).toNat
          = 75 + (nftName s (AccountView.dataPtr c.drop)).length
            + (nftUri s (AccountView.dataPtr c.drop)).length ∧
        s'.readBytes (AccountView.dataPtr c.asset)
            (75 + (nftName s (AccountView.dataPtr c.drop)).length
              + (nftUri s (AccountView.dataPtr c.drop)).length)
          = assetV1 (s.readBytes (AccountView.keyPtr c.buyer) 32)
              (s.readBytes (AccountView.keyPtr c.collection) 32)
              (nftName s (AccountView.dataPtr c.drop)) (nftUri s (AccountView.dataPtr c.drop)))`,
  },
  {
    what: 'Let anyone change the collection while the drop is running.',
    name: 'openDrop_checks_its_collection',
    gloss: 'An opening that goes through checked the collection it was given: its address is the program’s own address for the seeds “coll”, the drop’s address and a bump, which makes it the drop’s own collection.',
    file: 'LeanDrop/VerifyCollection.lean',
    statement: `theorem openDrop_checks_its_collection (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (CollectionSetting s o progId →
        s.readBytes (AccountView.keyPtr o.collection) 32 =
          Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
            ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker))`,
  },
];

export type Token = { kind: 'kw' | 'nm' | 'op' | 'ty' | 'num' | ''; text: string };

/** A light colouring of a Lean statement: keywords, the theorem's name, connectives, types, numbers. */
export function tokens(statement: string, name: string): Token[] {
  const out: Token[] = [];
  const re = /(\btheorem\b)|([∀∃∧∨→↔≤<≥=∈]|\+\+)|(\b[A-Z][A-Za-z0-9]*(?:\.[A-Za-z0-9_']+)*\b)|(\b\d+\b)/g;
  let at = 0;
  for (let m = re.exec(statement); m; m = re.exec(statement)) {
    if (m.index > at) out.push({ kind: '', text: statement.slice(at, m.index) });
    const text = m[0];
    const kind = m[1] ? 'kw' : m[2] ? 'op' : m[3] ? (text === name ? 'nm' : 'ty') : 'num';
    out.push({ kind, text });
    at = m.index + text.length;
  }
  if (at < statement.length) out.push({ kind: '', text: statement.slice(at) });
  // a theorem's name that does not start with a capital is found in the plain text
  return out.flatMap((t) => {
    if (t.kind !== '' || !t.text.includes(name)) return [t];
    const [before, ...rest] = t.text.split(name);
    return [{ kind: '' as const, text: before! }, { kind: 'nm' as const, text: name }, { kind: '' as const, text: rest.join(name) }];
  });
}
