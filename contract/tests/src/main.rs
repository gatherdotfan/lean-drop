//! Lean Drop in LiteSVM: Agave's runtime, with the real Metaplex Core program (dumped from mainnet).
//! A simple drop is opened and claimed from, the NFTs Core creates are read back and compared with
//! what the drop promised, every misuse the program must refuse is tried, and a long random run checks
//! after each step that the counts, the treasury and the collection agree.
//!
//!     cargo run --release --manifest-path tests/Cargo.toml

mod diff;

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const CORE: Address = address!("CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d");
const SYSTEM: Address = address!("11111111111111111111111111111111");
const TOKEN: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SLOT_HASHES: Address = address!("SysvarS1otHashes111111111111111111111111111");
const INSTRUCTIONS: Address = address!("Sysvar1nstructions1111111111111111111111111");
const SYSVAR: Address = address!("Sysvar1111111111111111111111111111111111111");
const COMPUTE_BUDGET: Address = address!("ComputeBudget111111111111111111111111111111");
const MEMO: Address = address!("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
const DROP_SIZE: usize = 560;
/// Where an opening's name prefix begins in its data, after what has a fixed place.
const OPEN_HEADER: usize = 352;
const SOL: u64 = 1_000_000_000;

// ---------------------------------------------------------------- the chain

/// Features mainnet has activated since LiteSVM's own list of them was made (its features.rs says
/// 2026-10-26), with the slots they were activated at: the two that change how a program's memory is
/// mapped and checked (SIMD-0459 and SIMD-0460). Each is a feature account on mainnet whose
/// `activated_at` can be read with getAccountInfo.
const SINCE_LITESVM: [(Address, u64); 2] = [
    (address!("7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz"), 473_472_000), // virtual_address_space_adjustments
    (address!("CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"), 473_904_000), // account_data_direct_mapping
];

/// The features active on mainnet: LiteSVM's list, and those activated since.
fn mainnet_features() -> agave_feature_set::FeatureSet {
    let mut features = LiteSVM::mainnet_feature_set();
    for (id, slot) in SINCE_LITESVM {
        features.activate(&id, slot);
    }
    features
}

struct Chain {
    svm: LiteSVM,
    payer: Keypair,
    program: Address,
}

impl Chain {
    fn new(drop_so: &[u8], core_so: &[u8]) -> Chain {
        let mut svm = LiteSVM::default()
            .with_feature_set(mainnet_features())
            .with_builtins()
            .with_lamports(1_000_000 * SOL)
            .with_sysvars()
            .with_feature_accounts()
            .with_default_programs()
            .with_sigverify(true)
            .with_blockhash_check(true);
        let payer = Keypair::new();
        let program = Address::new_unique();
        svm.add_program(program, drop_so).expect("the program does not load");
        svm.add_program(CORE, core_so).expect("Metaplex Core does not load");
        svm.set_account(payer.pubkey(), Account { lamports: 1_000_000 * SOL, ..Default::default() }).unwrap();
        Chain { svm, payer, program }
    }

    /// Sends a transaction paid for by the chain's payer, so that a buyer's balance changes only by
    /// what the instructions take. Ok: the compute units used. Err: the error and the last logs.
    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let msg = Message::new(ixs, Some(&self.payer.pubkey()));
        let mut all: Vec<&Keypair> = vec![&self.payer];
        all.extend_from_slice(signers);
        let tx = Transaction::new(&all, msg, self.svm.latest_blockhash());
        match self.svm.send_transaction(tx) {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => {
                let logs: Vec<&String> = e.meta.logs.iter().rev().take(3).collect();
                Err(format!("{:?} {:?}", e.err, logs))
            }
        }
    }

    fn data(&self, a: &Address) -> Vec<u8> {
        self.svm.get_account(a).map(|x| x.data).unwrap_or_default()
    }

    fn owner(&self, a: &Address) -> Address {
        self.svm.get_account(a).map(|x| x.owner).unwrap_or(SYSTEM)
    }

    fn balance(&self, a: &Address) -> u64 {
        self.svm.get_balance(a).unwrap_or(0)
    }

    fn u64_at(&self, a: &Address, o: usize) -> u64 {
        u64::from_le_bytes(self.data(a)[o..o + 8].try_into().unwrap())
    }

    /// The time, as Solana's clock tells it to programs.
    fn now(&self) -> u64 {
        self.svm.get_sysvar::<Clock>().unix_timestamp as u64
    }

    fn set_time(&mut self, t: u64) {
        let mut clock: Clock = self.svm.get_sysvar();
        clock.unix_timestamp = t as i64;
        self.svm.set_sysvar(&clock);
    }

    fn funded(&mut self, lamports: u64) -> Keypair {
        let k = Keypair::new();
        self.svm.set_account(k.pubkey(), Account { lamports, ..Default::default() }).unwrap();
        k
    }
}

// ---------------------------------------------------------------- Metaplex Core, read and written by hand

fn borsh_str(out: &mut Vec<u8>, s: &[u8]) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s);
}

/// Core's CreateCollectionV1: a collection whose update authority is `authority`.
fn create_collection_ix(collection: &Address, authority: &Address, payer: &Address, name: &str) -> Instruction {
    create_collection_with_ix(collection, authority, payer, name, &[])
}

/// One of Core's plugins, as CreateCollectionV1 takes it: the plugin, and who its authority is
/// (`None`: whoever the plugin's kind says, which for the kinds here is the update authority).
fn plugin(kind: u8, body: &[u8], authority: Option<&Address>) -> Vec<u8> {
    let mut p = vec![kind];
    p.extend_from_slice(body);
    match authority {
        None => p.push(0),
        Some(a) => {
            p.extend_from_slice(&[1, 3]); // Some(Authority::Address)
            p.extend_from_slice(a.as_ref());
        }
    }
    p
}

/// Core's UpdateDelegate plugin (kind 4): its body is the list of additional delegates.
fn update_delegate(additional: &[Address], authority: Option<&Address>) -> Vec<u8> {
    let mut body = (additional.len() as u32).to_le_bytes().to_vec();
    for a in additional {
        body.extend_from_slice(a.as_ref());
    }
    plugin(4, &body, authority)
}

/// Core's CreateCollectionV1, with plugins.
fn create_collection_with_ix(collection: &Address, authority: &Address, payer: &Address, name: &str, plugins: &[Vec<u8>]) -> Instruction {
    let mut data = vec![1u8];
    borsh_str(&mut data, name.as_bytes());
    borsh_str(&mut data, b"https://example.com/collection.json");
    if plugins.is_empty() {
        data.push(0);
    } else {
        data.push(1);
        data.extend_from_slice(&(plugins.len() as u32).to_le_bytes());
        for p in plugins {
            data.extend_from_slice(p);
        }
    }
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*collection, true),
            AccountMeta::new_readonly(*authority, false),
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(SYSTEM, false),
        ],
        data,
    }
}

/// Core's CreateV1 sent directly, with `authority` signing: what someone would try in order to mint
/// into a drop's collection without going through the drop.
fn core_create_ix(asset: &Address, collection: &Address, authority: &Address, name: &str) -> Instruction {
    let mut data = vec![0u8, 0u8];
    borsh_str(&mut data, name.as_bytes());
    borsh_str(&mut data, b"https://example.com/forged.json");
    data.push(0);
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*asset, true),
            AccountMeta::new(*collection, false),
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new(*authority, true),
            AccountMeta::new_readonly(*authority, false),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data,
    }
}

/// A Core asset, as much of it as a drop decides.
#[derive(Debug, PartialEq)]
struct Asset {
    owner: Address,
    collection: Address,
    name: String,
    uri: String,
}

fn read_str(d: &[u8], at: usize) -> Option<(String, usize)> {
    let len = u32::from_le_bytes(d.get(at..at + 4)?.try_into().ok()?) as usize;
    let s = String::from_utf8(d.get(at + 4..at + 4 + len)?.to_vec()).ok()?;
    Some((s, at + 4 + len))
}

/// AssetV1: key (1), owner, update authority (2: its collection), name, uri.
fn read_asset(c: &Chain, a: &Address) -> Option<Asset> {
    if c.owner(a) != CORE {
        return None;
    }
    let d = c.data(a);
    if d.len() < 66 || d[0] != 1 || d[33] != 2 {
        return None;
    }
    let owner = Address::new_from_array(d[1..33].try_into().unwrap());
    let collection = Address::new_from_array(d[34..66].try_into().unwrap());
    let (name, at) = read_str(&d, 66)?;
    let (uri, _) = read_str(&d, at)?;
    Some(Asset { owner, collection, name, uri })
}

/// CollectionV1: how many assets were ever minted into it, and how many it holds.
fn collection_counts(c: &Chain, a: &Address) -> (u32, u32) {
    let d = c.data(a);
    let (_, at) = read_str(&d, 33).unwrap();
    let (_, at) = read_str(&d, at).unwrap();
    (u32::from_le_bytes(d[at..at + 4].try_into().unwrap()), u32::from_le_bytes(d[at + 4..at + 8].try_into().unwrap()))
}

// ---------------------------------------------------------------- a drop and its instructions

#[derive(Clone)]
struct Drop {
    key: Address,
    auth: Address,
    bump: u8,
    treasury: Address,
    /// the treasuries the price is split with besides the first, with their shares in percent; the
    /// first has what is left of 100 (none: the first has it all)
    others: Vec<(Address, u8)>,
    /// the phases after the first: when each starts, its price, and the wallets of its allowlist
    /// (none: anyone)
    phases: Vec<(u64, u64, Vec<Address>)>,
    /// who may take the collection once the drop is over (zeros: no one)
    creator: Address,
    /// the wallets that may claim (none: anyone)
    list: Vec<Address>,
    /// its pictures, each a name and a supply (none: a drop of numbered NFTs, as every drop was)
    pictures: Vec<(String, u32)>,
    /// cards per pack (0: a drop claimed directly; 1 to 5: a drop of packs, its pictures the designs)
    cards: u8,
    /// the collection the opening makes: the program's address for the seeds "coll" and the drop
    collection: Address,
    coll_bump: u8,
    coll_name: String,
    coll_uri: String,
    /// royalties, in hundredths of a percent, and who they go to with what share (none: no royalties)
    royalty: u16,
    creators: Vec<(Address, u8)>,
    /// who pays for the collection
    payer: Address,
    cap: u64,
    price: u64,
    /// how many one wallet may claim (0: as many as it likes)
    limit: u32,
    /// when claims start and stop, in seconds since 1970 (0: no such time)
    start: u64,
    stop: u64,
    name: String,
    uri: String,
}

/// The system program's CreateAccount, for the drop's own account.
fn create_account_ix(payer: &Address, new: &Address, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let mut data = 0u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*payer, true), AccountMeta::new(*new, true)], data }
}

fn open_data(d: &Drop) -> Vec<u8> {
    let mut data = vec![0u8, d.bump, d.name.len() as u8, d.uri.len() as u8];
    data.extend_from_slice(&d.cap.to_le_bytes());
    data.extend_from_slice(&d.price.to_le_bytes());
    data.extend_from_slice(&d.limit.to_le_bytes());
    data.extend_from_slice(&d.start.to_le_bytes());
    data.extend_from_slice(&d.stop.to_le_bytes());
    data.extend_from_slice(&[d.coll_bump, d.coll_name.len() as u8, d.coll_uri.len() as u8, d.creators.len() as u8]);
    data.extend_from_slice(&d.royalty.to_le_bytes());
    data.extend_from_slice(&[0, 0]);
    data.extend_from_slice(d.treasury.as_ref());
    data.extend_from_slice(d.creator.as_ref());
    data.extend_from_slice(&allow_root(&d.list));
    // the other treasuries, the four shares, and how many treasuries; then bytes not used yet
    for i in 0..3 {
        data.extend_from_slice(d.others.get(i).map(|(a, _)| a.as_ref()).unwrap_or(&[0u8; 32]));
    }
    let first = 100 - d.others.iter().map(|(_, s)| *s as u32).sum::<u32>().min(100);
    data.push(first as u8);
    for i in 0..3 {
        data.push(d.others.get(i).map(|(_, s)| *s).unwrap_or(0));
    }
    data.push(1 + d.others.len() as u8);
    // then the phases after the first, and how many phases there are
    data.resize(248, 0);
    for i in 0..2 {
        match d.phases.get(i) {
            Some((start, price, list)) => {
                data.extend_from_slice(&start.to_le_bytes());
                data.extend_from_slice(&price.to_le_bytes());
                data.extend_from_slice(&allow_root(list));
            }
            None => data.extend_from_slice(&[0u8; 48]),
        }
    }
    data.push(1 + d.phases.len() as u8);
    // how many pictures (0: none)
    data.push(d.pictures.len() as u8);
    // cards per pack (0: none)
    data.push(d.cards);
    data.resize(OPEN_HEADER, 0);
    data.extend_from_slice(d.name.as_bytes());
    data.extend_from_slice(d.uri.as_bytes());
    data.extend_from_slice(d.coll_name.as_bytes());
    data.extend_from_slice(d.coll_uri.as_bytes());
    for (who, share) in &d.creators {
        data.extend_from_slice(who.as_ref());
        data.push(*share);
    }
    data
}

fn open_ix(c: &Chain, d: &Drop) -> Instruction {
    let mut ix = Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(d.key, true),
            AccountMeta::new(d.collection, false),
            AccountMeta::new_readonly(d.auth, false),
            AccountMeta::new(d.payer, true),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data: open_data(d),
    };
    // a drop of pictures names its pictures account
    if !d.pictures.is_empty() {
        ix.accounts.push(AccountMeta::new(pictures_address(c, d), false));
    }
    ix
}

fn claim_ix(c: &Chain, d: &Drop, buyer: &Address, asset: &Address) -> Instruction {
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(*buyer, true),
            AccountMeta::new(d.key, false),
            AccountMeta::new_readonly(d.auth, false),
            AccountMeta::new(d.treasury, false),
            AccountMeta::new(d.collection, false),
            AccountMeta::new(*asset, true),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data: vec![1],
    }
}

/// HandBack: the creator takes the collection of a drop that is over.
fn hand_back_ix(c: &Chain, d: &Drop, creator: &Address) -> Instruction {
    Instruction {
        program_id: c.program,
        accounts: vec![
            AccountMeta::new(*creator, true),
            AccountMeta::new(d.key, false),
            AccountMeta::new_readonly(d.auth, false),
            AccountMeta::new(d.collection, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data: vec![2],
    }
}

// ---------------------------------------------------------------- allowlists

type Hash = [u8; 32];

/// The leaf of a wallet in a drop's allowlist: the SHA-256 of a zero byte and its address.
fn allow_leaf(w: &Address) -> Hash {
    solana_sha256_hasher::hashv(&[&[0], w.as_ref()]).to_bytes()
}

/// What is above two hashes: the SHA-256 of a one byte and the two.
fn allow_node(l: &Hash, r: &Hash) -> Hash {
    solana_sha256_hasher::hashv(&[&[1], l, r]).to_bytes()
}

/// The tree of a list of wallets, lowest level first: their leaves in the list's order, filled up to a
/// power of two with 32 zeros (the leaf of no wallet), and each level above the pairs of the one below.
fn allow_tree(list: &[Address]) -> Vec<Vec<Hash>> {
    let mut level: Vec<Hash> = list.iter().map(allow_leaf).collect();
    level.resize(level.len().next_power_of_two(), [0; 32]);
    let mut levels = vec![level];
    while levels.last().unwrap().len() > 1 {
        let below = levels.last().unwrap();
        let above = below.chunks(2).map(|p| allow_node(&p[0], &p[1])).collect();
        levels.push(above);
    }
    levels
}

/// The root of a list's tree; of no list, zeros, which is how a drop says it has none.
fn allow_root(list: &[Address]) -> Hash {
    if list.is_empty() {
        return [0; 32];
    }
    allow_tree(list).last().unwrap()[0]
}

/// The proof for the wallet at `at` in the list: at each level the hash beside its own. Its path is
/// `at` itself: bit `i` says whether, at level `i`, it is the right one of the two.
fn allow_proof(list: &[Address], at: usize) -> Vec<Hash> {
    let levels = allow_tree(list);
    (0..levels.len() - 1).map(|i| levels[i][(at >> i) ^ 1]).collect()
}

/// A claim's data on a drop with an allowlist.
fn claim_data(path: u32, proof: &[Hash]) -> Vec<u8> {
    let mut data = vec![1u8];
    data.extend_from_slice(&path.to_le_bytes());
    for h in proof {
        data.extend_from_slice(h);
    }
    data
}

/// A drop ready to open: a new address for it, and the two addresses of the program's that go with
/// it, its authority and its collection, which the opening will make. The treasury is a wallet that
/// already exists, and the chain's payer pays for the collection and is the drop's creator.
fn prepare(c: &mut Chain, cap: u64, price: u64, name: &str, uri: &str) -> (Drop, Keypair) {
    let key = Keypair::new();
    let (auth, bump) = Address::find_program_address(&[b"auth", key.pubkey().as_ref()], &c.program);
    let (collection, coll_bump) = Address::find_program_address(&[b"coll", key.pubkey().as_ref()], &c.program);
    let treasury = c.funded(SOL).pubkey();
    let d = Drop {
        key: key.pubkey(),
        auth,
        bump,
        treasury,
        others: vec![],
        phases: vec![],
        creator: c.payer.pubkey(),
        list: vec![],
        pictures: vec![],
        cards: 0,
        collection,
        coll_bump,
        coll_name: "Lean Apes".into(),
        coll_uri: "https://example.com/collection.json".into(),
        royalty: 0,
        creators: vec![],
        payer: c.payer.pubkey(),
        cap,
        price,
        limit: 0,
        start: 0,
        stop: 0,
        name: name.into(),
        uri: uri.into(),
    };
    (d, key)
}

/// Opens it the way a client would: the drop's account made and the drop opened in one transaction.
fn open(c: &mut Chain, d: &Drop, key: &Keypair) -> Result<u64, String> {
    let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
    let make = create_account_ix(&c.payer.pubkey(), &d.key, rent, DROP_SIZE as u64, &c.program);
    let ix = open_ix(c, d);
    if d.pictures.is_empty() {
        c.send(&[make, ix], &[key])
    } else {
        // a drop of pictures: its pictures account too, made with the drop's own keypair
        let pics = create_pictures_ix(c, d, d.pictures.len());
        c.send(&[make, pics, ix], &[key])
    }
}

fn opened_with_limit(c: &mut Chain, cap: u64, price: u64, limit: u32, name: &str, uri: &str) -> Drop {
    let (mut d, key) = prepare(c, cap, price, name, uri);
    d.limit = limit;
    open(c, &d, &key).expect("the drop does not open");
    d
}

fn opened(c: &mut Chain, cap: u64, price: u64, name: &str, uri: &str) -> Drop {
    let (d, key) = prepare(c, cap, price, name, uri);
    open(c, &d, &key).expect("the drop does not open");
    d
}

// ---------------------------------------------------------------- receipts: a wallet's count on a drop with a limit

/// The seed of a drop's receipts: the first 16 bytes of its address, in hexadecimal.
fn receipt_seed(d: &Drop) -> String {
    d.key.as_ref()[..16].iter().map(|b| format!("{b:02x}")).collect()
}

/// Where a buyer's receipt for a drop is: the address the system program derives from the buyer, that
/// seed and the program.
fn receipt_address(c: &Chain, d: &Drop, buyer: &Address) -> Address {
    Address::create_with_seed(buyer, &receipt_seed(d), &c.program).unwrap()
}

fn with_seed(op: u32, base: &Address, seed: &str) -> Vec<u8> {
    let mut data = op.to_le_bytes().to_vec();
    data.extend_from_slice(base.as_ref());
    data.extend_from_slice(&(seed.len() as u64).to_le_bytes());
    data.extend_from_slice(seed.as_bytes());
    data
}

/// The system program's CreateAccountWithSeed: the buyer makes their receipt, of `space` bytes.
fn create_receipt_ix(c: &Chain, d: &Drop, buyer: &Address, space: u64) -> Instruction {
    let mut data = with_seed(3, buyer, &receipt_seed(d));
    data.extend_from_slice(&c.svm.minimum_balance_for_rent_exemption(space as usize).to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(c.program.as_ref());
    Instruction {
        program_id: SYSTEM,
        accounts: vec![AccountMeta::new(*buyer, true), AccountMeta::new(receipt_address(c, d, buyer), false)],
        data,
    }
}

/// The same in three steps, which also work on an address someone has already sent lamports to: a
/// transfer of the rent, AllocateWithSeed and AssignWithSeed.
fn create_receipt_slowly_ixs(c: &Chain, d: &Drop, buyer: &Address) -> Vec<Instruction> {
    let receipt = receipt_address(c, d, buyer);
    let seed = receipt_seed(d);
    let mut transfer = 2u32.to_le_bytes().to_vec();
    transfer.extend_from_slice(&c.svm.minimum_balance_for_rent_exemption(8).to_le_bytes());
    let mut allocate = with_seed(9, buyer, &seed);
    allocate.extend_from_slice(&8u64.to_le_bytes());
    allocate.extend_from_slice(c.program.as_ref());
    let mut assign = with_seed(10, buyer, &seed);
    assign.extend_from_slice(c.program.as_ref());
    let metas = vec![AccountMeta::new(receipt, false), AccountMeta::new_readonly(*buyer, true)];
    vec![
        Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(*buyer, true), AccountMeta::new(receipt, false)], data: transfer },
        Instruction { program_id: SYSTEM, accounts: metas.clone(), data: allocate },
        Instruction { program_id: SYSTEM, accounts: metas, data: assign },
    ]
}

/// A claim's instruction as the drop needs it: with the buyer's receipt if the drop has a limit.
/// The allowlist of the phase a drop is in at a time: of the first phase until the second starts.
fn phase_list(d: &Drop, now: u64) -> &[Address] {
    d.phases.iter().rev().find(|(start, _, _)| *start <= now).map(|(_, _, list)| &list[..]).unwrap_or(&d.list)
}

fn claim_ix_for(c: &Chain, d: &Drop, buyer: &Address, asset: &Address) -> Instruction {
    let mut ix = claim_ix(c, d, buyer, asset);
    // on a drop of pictures, its pictures account and the two sysvars; on a drop of packs, its
    // pictures account alone, which the claim only reads
    if d.cards > 0 {
        ix.accounts.push(AccountMeta::new_readonly(pictures_address(c, d), false));
    } else if !d.pictures.is_empty() {
        ix.accounts.push(AccountMeta::new(pictures_address(c, d), false));
        ix.accounts.push(AccountMeta::new_readonly(SLOT_HASHES, false));
        ix.accounts.push(AccountMeta::new_readonly(INSTRUCTIONS, false));
    }
    // on a drop with an allowlist, the buyer's proof; or, for a buyer not on it, the first wallet's
    let list = phase_list(d, c.now());
    if !list.is_empty() {
        let at = list.iter().position(|w| w == buyer).unwrap_or(0);
        ix.data = claim_data(at as u32, &allow_proof(list, at));
    }
    if d.limit > 0 {
        ix.accounts.push(AccountMeta::new(receipt_address(c, d, buyer), false));
    }
    for (other, _) in &d.others {
        ix.accounts.push(AccountMeta::new(*other, false));
    }
    ix
}

/// What a buyer's receipt counts (0 if there is none).
fn receipt_count(c: &Chain, d: &Drop, buyer: &Address) -> u64 {
    let data = c.data(&receipt_address(c, d, buyer));
    if data.len() == 8 { u64::from_le_bytes(data[..].try_into().unwrap()) } else { 0 }
}

/// A claim as a wallet would send it: on a drop with a limit, the receipt is made first if it is not
/// there, in the same transaction.
fn claim(c: &mut Chain, d: &Drop, buyer: &Keypair) -> Result<(Address, u64), String> {
    let asset = Keypair::new();
    let mut ixs = vec![];
    if d.limit > 0 && c.svm.get_account(&receipt_address(c, d, &buyer.pubkey())).is_none() {
        ixs.push(create_receipt_ix(c, d, &buyer.pubkey(), 8));
    }
    ixs.push(claim_ix_for(c, d, &buyer.pubkey(), &asset.pubkey()));
    c.send(&ixs, &[buyer, &asset]).map(|cu| (asset.pubkey(), cu))
}

/// What the drop counts: minted, collected.
fn counts(c: &Chain, d: &Drop) -> (u64, u64) {
    (c.u64_at(&d.key, 32), c.u64_at(&d.key, 40))
}

// ---------------------------------------------------------------- pictures: a drop of random pictures

/// Where a drop's pictures account is: the address the system program derives from the drop's, the
/// seed "pictures" and the program.
fn pictures_address(c: &Chain, d: &Drop) -> Address {
    Address::create_with_seed(&d.key, "pictures", &c.program).unwrap()
}

/// How long the pictures account of `n` pictures is.
fn pictures_size(n: usize) -> usize {
    64 + 48 * n
}

/// The system program's CreateAccountWithSeed: the pictures account for `n` pictures, which only the
/// drop's keypair can make, paid for by the chain's payer.
fn create_pictures_ix(c: &Chain, d: &Drop, n: usize) -> Instruction {
    let size = pictures_size(n);
    let mut data = with_seed(3, &d.key, "pictures");
    data.extend_from_slice(&c.svm.minimum_balance_for_rent_exemption(size).to_le_bytes());
    data.extend_from_slice(&(size as u64).to_le_bytes());
    data.extend_from_slice(c.program.as_ref());
    Instruction {
        program_id: SYSTEM,
        accounts: vec![
            AccountMeta::new(c.payer.pubkey(), true),
            AccountMeta::new(pictures_address(c, d), false),
            AccountMeta::new_readonly(d.key, true),
        ],
        data,
    }
}

/// AddPictures' data: the first picture's number, how many, and each picture's name and supply.
fn add_pictures_data(first: usize, pictures: &[(Vec<u8>, u32)]) -> Vec<u8> {
    let mut data = vec![3u8, first as u8, pictures.len() as u8];
    for (name, supply) in pictures {
        data.push(name.len() as u8);
        data.extend_from_slice(name);
        data.extend_from_slice(&supply.to_le_bytes());
    }
    data
}

fn add_pictures_ix(c: &Chain, d: &Drop, loader: &Address, first: usize, pictures: &[(String, u32)]) -> Instruction {
    let raw: Vec<(Vec<u8>, u32)> = pictures.iter().map(|(n, s)| (n.as_bytes().to_vec(), *s)).collect();
    Instruction {
        program_id: c.program,
        accounts: vec![AccountMeta::new_readonly(*loader, true), AccountMeta::new_readonly(d.key, false), AccountMeta::new(pictures_address(c, d), false)],
        data: add_pictures_data(first, &raw),
    }
}

/// Adds all of a drop's pictures, 25 to a transaction, as its payer (the chain's): the units each
/// batch took.
fn load_pictures(c: &mut Chain, d: &Drop) -> Result<Vec<u64>, String> {
    let mut cus = vec![];
    for (k, batch) in d.pictures.chunks(25).enumerate() {
        let ix = add_pictures_ix(c, d, &d.payer, 25 * k, batch);
        cus.push(c.send(&[ix], &[])?);
    }
    Ok(cus)
}

/// A drop of pictures, opened and with all its pictures added.
fn opened_pictures(c: &mut Chain, cap: u64, price: u64, uri: &str, pictures: Vec<(String, u32)>) -> Drop {
    let (mut d, key) = prepare(c, cap, price, "", uri);
    d.pictures = pictures;
    open(c, &d, &key).expect("the drop does not open");
    load_pictures(c, &d).expect("the pictures are not added");
    d
}

/// What a pictures account holds: who may add, the sum of the supplies added, how many pictures, how
/// many added, and each picture's name, supply and count minted.
struct Pics {
    loader: Address,
    sum: u64,
    count: u8,
    loaded: u8,
    /// on a drop of packs, how many packs have been opened
    opened: u64,
    pics: Vec<(String, u32, u32)>,
}

fn pictures_state(c: &Chain, d: &Drop) -> Pics {
    let data = c.data(&pictures_address(c, d));
    let count = data.get(48).copied().unwrap_or(0);
    let pics = (0..count as usize)
        .map(|i| {
            let e = &data[64 + 48 * i..64 + 48 * (i + 1)];
            let len = e[8] as usize;
            (String::from_utf8_lossy(&e[16..16 + len.min(32)]).into_owned(), u32::from_le_bytes(e[0..4].try_into().unwrap()), u32::from_le_bytes(e[4..8].try_into().unwrap()))
        })
        .collect();
    Pics {
        loader: Address::new_from_array(data.get(8..40).map(|s| s.try_into().unwrap()).unwrap_or([0; 32])),
        sum: data.get(40..48).map(|s| u64::from_le_bytes(s.try_into().unwrap())).unwrap_or(0),
        count,
        loaded: data.get(49).copied().unwrap_or(0),
        opened: data.get(56..64).map(|s| u64::from_le_bytes(s.try_into().unwrap())).unwrap_or(0),
        pics,
    }
}

/// Sets the SlotHashes sysvar to one slot hash, so that the draws are reproducible.
fn set_slot_hash(c: &mut Chain, slot: u64, hash: [u8; 32]) {
    c.svm.set_sysvar(&solana_slot_hashes::SlotHashes::new(&[(slot, solana_hash::Hash::new_from_array(hash))]));
}

/// The most recent slot hash, as the SlotHashes account has it.
fn slot_hash(c: &Chain) -> [u8; 32] {
    c.data(&SLOT_HASHES)[16..48].try_into().unwrap()
}

/// The pictures a claim of `k` on a drop of pictures should draw, worked out here as the program is
/// meant to: for each NFT, the SHA-256 of the most recent slot hash, the drop's address and the count
/// minted before it, its first 8 bytes as a number modulo what the drop has left, and the picture that
/// number falls in, by what each has left; each draw counting before the next.
fn expected_draws(c: &Chain, d: &Drop, k: usize) -> Vec<usize> {
    let hash = slot_hash(c);
    let (mut minted, _) = counts(c, d);
    let mut left: Vec<u64> = pictures_state(c, d).pics.iter().map(|(_, s, m)| (*s - *m) as u64).collect();
    let mut out = vec![];
    for _ in 0..k {
        let h = solana_sha256_hasher::hashv(&[&hash, d.key.as_ref(), &minted.to_le_bytes()]).to_bytes();
        let mut x = u64::from_le_bytes(h[..8].try_into().unwrap()) % (d.cap - minted);
        let mut i = 0;
        while x >= left[i] {
            x -= left[i];
            i += 1;
        }
        left[i] -= 1;
        minted += 1;
        out.push(i);
    }
    out
}

/// A claim of `k`: the first new asset in its usual place, the others after everything else. On a
/// drop with a limit, the receipt is made first if it is not there, in the same transaction.
fn claim_k(c: &mut Chain, d: &Drop, buyer: &Keypair, k: usize) -> Result<(Vec<Address>, u64), String> {
    let assets: Vec<Keypair> = (0..k).map(|_| Keypair::new()).collect();
    let mut ixs = vec![];
    if d.limit > 0 && c.svm.get_account(&receipt_address(c, d, &buyer.pubkey())).is_none() {
        ixs.push(create_receipt_ix(c, d, &buyer.pubkey(), 8));
    }
    let mut ix = claim_ix_for(c, d, &buyer.pubkey(), &assets[0].pubkey());
    for a in &assets[1..] {
        ix.accounts.push(AccountMeta::new(a.pubkey(), true));
    }
    ixs.push(ix);
    let mut signers: Vec<&Keypair> = vec![buyer];
    signers.extend(assets.iter());
    c.send(&ixs, &signers).map(|cu| (assets.iter().map(|a| a.pubkey()).collect(), cu))
}

/// The size of a transaction of `ixs` paid for by `payer`, as it goes over the wire: its signatures
/// (a byte for how many, and 64 each) and its message.
fn tx_size(ixs: &[Instruction], payer: &Address) -> usize {
    let msg = Message::new(ixs, Some(payer));
    let sigs = msg.header.num_required_signatures as usize;
    1 + 64 * sigs + msg.serialize().len()
}

// ---------------------------------------------------------------- the report

struct Report {
    passed: u32,
    failed: u32,
}

impl Report {
    fn check(&mut self, what: &str, ok: bool, detail: String) {
        if ok {
            self.passed += 1;
            println!("ok    {what}{}", if detail.is_empty() { String::new() } else { format!(" ({detail})") });
        } else {
            self.failed += 1;
            println!("FAIL  {what}{}", if detail.is_empty() { String::new() } else { format!(" ({detail})") });
        }
    }
    fn refused<T>(&mut self, what: &str, r: Result<T, String>) {
        match r {
            Ok(_) => self.check(what, false, "it went through".into()),
            Err(e) => self.check(what, true, format!("refused: {}", e.chars().take(60).collect::<String>())),
        }
    }
    /// Refused, and by the error named: so that a refusal for some other reason does not pass.
    fn refused_with<T>(&mut self, what: &str, r: Result<T, String>, error: &str) {
        match r {
            Ok(_) => self.check(what, false, "it went through".into()),
            Err(e) => self.check(what, e.contains(error), format!("refused: {}", e.chars().take(60).collect::<String>())),
        }
    }
}

// ---------------------------------------------------------------- the tests

/// A simple drop: three NFTs at 0.1 SOL each.
fn simple_drop(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- a simple drop: 3 NFTs at 0.1 SOL");
    let mut c = Chain::new(drop_so, core_so);
    let price = SOL / 10;
    let (d, key) = prepare(&mut c, 3, price, "Lean Ape #", "https://example.com/apes/");
    let cu = open(&mut c, &d, &key);
    r.check("the drop opens", cu.is_ok(), cu.clone().map(|u| format!("{u} CU, with its account's creation")).unwrap_or_else(|e| e));
    r.check("it starts with nothing minted and nothing collected", counts(&c, &d) == (0, 0), String::new());
    r.check("it recorded its cap and its price", c.u64_at(&d.key, 16) == 3 && c.u64_at(&d.key, 24) == price, String::new());

    let treasury_before = c.balance(&d.treasury);
    let mut assets = vec![];
    for n in 1..=3u64 {
        let buyer = c.funded(SOL);
        let before = c.balance(&buyer.pubkey());
        let res = claim(&mut c, &d, &buyer);
        let Ok((asset, cu)) = res else {
            r.check(&format!("claim {n} goes through"), false, res.unwrap_err());
            return;
        };
        let got = read_asset(&c, &asset);
        let want = Asset {
            owner: buyer.pubkey(),
            collection: d.collection,
            name: format!("Lean Ape #{n}"),
            uri: format!("https://example.com/apes/{n}.json"),
        };
        r.check(
            &format!("claim {n} mints \"{}\" to its buyer, in the collection", want.name),
            got.as_ref() == Some(&want),
            match &got {
                Some(a) if *a == want => format!("{cu} CU, {}", a.uri),
                other => format!("{other:?}"),
            },
        );
        let rent = c.balance(&asset);
        r.check(
            &format!("claim {n} costs its buyer the price, and the NFT's rent and Core's fee"),
            before - c.balance(&buyer.pubkey()) == price + rent,
            format!("{} lamports beside the price", rent),
        );
        r.check(&format!("after claim {n} the drop counts {n} minted and {n} × the price"), counts(&c, &d) == (n, n * price), String::new());
        assets.push(asset);
    }
    r.check("the treasury received 3 × the price", c.balance(&d.treasury) - treasury_before == 3 * price, String::new());
    r.check("the collection counts 3 minted and holds 3", collection_counts(&c, &d.collection) == (3, 3), String::new());

    let late = c.funded(SOL);
    let before = c.balance(&late.pubkey());
    let res = claim(&mut c, &d, &late);
    r.refused_with("a fourth claim, on a drop of three", res, "Custom(6001)");
    r.check("and it cost its buyer nothing", c.balance(&late.pubkey()) == before && counts(&c, &d) == (3, 3 * price), String::new());

    // the collection is the drop's alone
    let forger = c.funded(SOL);
    let asset = Keypair::new();
    let ix = core_create_ix(&asset.pubkey(), &d.collection, &forger.pubkey(), "Lean Ape #4");
    let res = c.send(&[ix], &[&forger, &asset]);
    r.refused("minting into the collection directly, around the drop", res);
}

/// Free drops, numbers of more than one digit, and names and URIs as long as they can be.
fn names(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- names and numbers");
    let mut c = Chain::new(drop_so, core_so);
    let d = opened(&mut c, 12, 0, "Free #", "ipfs://bafy/");
    let buyer = c.funded(SOL);
    let treasury_before = c.balance(&d.treasury);
    let mut ok = true;
    let mut last = String::new();
    for n in 1..=12u64 {
        match claim(&mut c, &d, &buyer) {
            Ok((asset, _)) => {
                let a = read_asset(&c, &asset);
                ok &= a.as_ref().map(|a| a.name == format!("Free #{n}") && a.uri == format!("ipfs://bafy/{n}.json") && a.owner == buyer.pubkey()) == Some(true);
                last = a.map(|a| a.name).unwrap_or_default();
            }
            Err(e) => {
                ok = false;
                last = e;
            }
        }
    }
    r.check("a free drop of 12, all to one buyer: \"Free #1\" to \"Free #12\"", ok, format!("the last: {last}"));
    r.check("a free drop collects nothing and moves nothing to the treasury", counts(&c, &d) == (12, 0) && c.balance(&d.treasury) == treasury_before, String::new());

    // the longest name and URI there can be: 32 and 128 bytes of prefix and a number of 20 digits.
    // No drop can reach such a number by claims, so this one's account is written here as it would be.
    let name = "N".repeat(32);
    let uri = "u".repeat(128);
    let (mut d, key) = prepare(&mut c, u32::MAX as u64, 0, &name, &uri);
    open(&mut c, &d, &key).expect("the drop does not open");
    let mut acct = c.svm.get_account(&d.key).unwrap();
    acct.data[16..24].copy_from_slice(&u64::MAX.to_le_bytes());
    acct.data[32..40].copy_from_slice(&(u64::MAX - 1).to_le_bytes());
    c.svm.set_account(d.key, acct).unwrap();
    d.cap = u64::MAX;
    let res = claim(&mut c, &d, &buyer);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check(
        "the longest name and URI: 32 and 128 bytes, and number 18446744073709551615",
        a.as_ref().map(|a| a.name == format!("{name}18446744073709551615") && a.uri == format!("{uri}18446744073709551615.json")) == Some(true),
        res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e),
    );
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("and the claim after the last number there is", res, "Custom(6001)");

    // no prefixes at all
    let d = opened(&mut c, 1, 0, "", "");
    let res = claim(&mut c, &d, &buyer);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check("no prefixes: the NFT is \"1\", at \"1.json\"", a.map(|a| a.name == "1" && a.uri == "1.json") == Some(true), String::new());
}

/// `n` bytes that are text: characters of one to four bytes. With `wrong`, now and then a byte or a
/// few that are no character, or a character cut short.
fn nearly_text(rng: &mut Rng, n: usize, wrong: bool) -> Vec<u8> {
    const NOT: [&[u8]; 14] = [
        &[0x80], &[0xBF], &[0xC0, 0x80], &[0xC1, 0xBF], &[0xE0, 0x9F, 0xBF], &[0xED, 0xA0, 0x80], &[0xF0, 0x8F, 0xBF, 0xBF],
        &[0xF4, 0x90, 0x80, 0x80], &[0xF5], &[0xFF], &[0xC2], &[0xE2, 0x82], &[0xF0, 0x9F, 0x98], &[0xE2, 0x41],
    ];
    let mut out = Vec::new();
    while out.len() < n {
        let left = n - out.len();
        if wrong && rng.below(12) == 0 {
            let bad = NOT[rng.below(NOT.len() as u64) as usize];
            out.extend_from_slice(&bad[..bad.len().min(left)]);
            continue;
        }
        let ch = match rng.below(4) {
            0 => 0x20 + rng.below(0x5F) as u32,
            1 => 0x80 + rng.below(0x780) as u32,
            2 => {
                let v = 0x800 + rng.below(0xF800) as u32;
                if (0xD800..0xE000).contains(&v) { 0xFFFD } else { v }
            }
            _ => 0x10000 + rng.below(0x100000) as u32,
        };
        let mut buf = [0u8; 4];
        let s = char::from_u32(ch).unwrap().encode_utf8(&mut buf).as_bytes();
        if s.len() <= left {
            out.extend_from_slice(s);
        } else if wrong {
            out.extend_from_slice(&s[..left]);
        } else {
            out.push(b'x');
        }
    }
    out
}

/// An opening with these bytes as its name prefix and its URI prefix, whatever they are; `then` may
/// change the instruction's data further.
fn open_with_prefixes(c: &mut Chain, name: &[u8], uri: &[u8], then: impl FnOnce(&mut Vec<u8>)) -> Result<u64, String> {
    let (d, key) = prepare(c, 1, 0, &"n".repeat(name.len()), &"u".repeat(uri.len()));
    let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
    let make = create_account_ix(&c.payer.pubkey(), &d.key, rent, DROP_SIZE as u64, &c.program);
    let mut ix = open_ix(c, &d);
    ix.data[OPEN_HEADER..OPEN_HEADER + name.len()].copy_from_slice(name);
    ix.data[OPEN_HEADER + name.len()..OPEN_HEADER + name.len() + uri.len()].copy_from_slice(uri);
    then(&mut ix.data);
    c.send(&[make, ix], &[&key])
}

/// Core's CreateV1 for an asset on its own, in no collection, with these bytes as its name.
fn core_create_alone_ix(asset: &Address, payer: &Address, name: &[u8]) -> Instruction {
    let mut data = vec![0u8, 0u8];
    borsh_str(&mut data, name);
    borsh_str(&mut data, b"https://example.com/1.json");
    data.push(0);
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*asset, true),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data,
    }
}

/// Prefixes that are text, and prefixes that are not: an opening takes exactly what Rust's
/// `str::from_utf8` takes, which is what Core reads a name and a URI with.
fn text(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- prefixes are text");
    let mut c = Chain::new(drop_so, core_so);
    let buyer = c.funded(SOL);

    let d = opened(&mut c, 2, 0, "Café №", "https://例え.jp/🦀/");
    let res = claim(&mut c, &d, &buyer);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check(
        "prefixes in other letters than ASCII: the NFT is \"Café №1\", at \"https://例え.jp/🦀/1.json\"",
        a.map(|a| a.name == "Café №1" && a.uri == "https://例え.jp/🦀/1.json") == Some(true),
        res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e),
    );

    // the first and the last character of each length, and those either side of the surrogates
    let edges: String = ['\u{0}', '\u{7F}', '\u{80}', '\u{7FF}', '\u{800}', '\u{D7FF}', '\u{E000}', '\u{FFFF}', '\u{10000}', '\u{10FFFF}'].iter().collect();
    let res = open_with_prefixes(&mut c, edges.as_bytes(), edges.as_bytes(), |_| ());
    r.check("the first and last character of each length, as both prefixes", res.is_ok(), res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e));
    let name = "é".repeat(16);
    let uri = "🦀".repeat(32);
    let res = open_with_prefixes(&mut c, name.as_bytes(), uri.as_bytes(), |_| ());
    r.check("the longest prefixes, all of characters of several bytes", res.is_ok(), res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e));

    // what is not text
    let not: [(&str, &[u8]); 24] = [
        ("a continuation byte alone", &[0x80]),
        ("the last continuation byte alone", &[0xBF]),
        ("two bytes for what fits in one", &[0xC0, 0x80]),
        ("two bytes for what fits in one, the last", &[0xC1, 0xBF]),
        ("three bytes for what fits in two", &[0xE0, 0x80, 0x80]),
        ("three bytes for what fits in two, the last", &[0xE0, 0x9F, 0xBF]),
        ("the first surrogate", &[0xED, 0xA0, 0x80]),
        ("the last surrogate", &[0xED, 0xBF, 0xBF]),
        ("four bytes for what fits in three", &[0xF0, 0x80, 0x80, 0x80]),
        ("four bytes for what fits in three, the last", &[0xF0, 0x8F, 0xBF, 0xBF]),
        ("one past the last character there is", &[0xF4, 0x90, 0x80, 0x80]),
        ("a first byte past the last there is", &[0xF5, 0x80, 0x80, 0x80]),
        ("the byte 0xFF", &[0xFF]),
        ("a character of two bytes cut short", &[0xC2]),
        ("a character of three bytes cut short", &[0xE2, 0x82]),
        ("a character of four bytes cut short", &[0xF0, 0x9F, 0x98]),
        ("a letter where the second byte should be", &[0xC2, 0x41]),
        ("a letter where the third byte should be", &[0xE2, 0x82, 0x41]),
        ("a letter where the fourth byte should be", &[0xF0, 0x9F, 0x98, 0x41]),
        ("a letter in the middle of a character", &[0xE2, 0x41, 0xAC]),
        ("text and then a byte that is none", b"ok\xFF"),
        ("a byte that is no text and then text", b"\xFFok"),
        ("a character cut short and then text", b"\xE2\x82ok"),
        ("five bytes in the old way", &[0xF8, 0x88, 0x80, 0x80, 0x80]),
    ];
    let mut wrong = Vec::new();
    for (what, bytes) in not {
        assert!(std::str::from_utf8(bytes).is_err(), "{what} is text");
        for as_name in [true, false] {
            let res = if as_name { open_with_prefixes(&mut c, bytes, b"u/", |_| ()) } else { open_with_prefixes(&mut c, b"N #", bytes, |_| ()) };
            if !matches!(&res, Err(e) if e.contains("Custom(6007)")) {
                wrong.push(format!("{what} as the {}: {res:?}", if as_name { "name" } else { "URI" }));
            }
        }
    }
    r.check(&format!("{} kinds of bytes that are not text, as the name prefix and as the URI prefix: all refused with error 6007", not.len()), wrong.is_empty(), wrong.join("; "));

    // a character cut short at the end of one prefix is not made whole by what comes after it
    let res = open_with_prefixes(&mut c, &[b'N', 0xE2, 0x82], &[0xAC, b'/'], |_| ());
    r.refused_with("a name prefix that ends in the middle of a character the URI prefix goes on with", res, "Custom(6007)");
    let res = open_with_prefixes(&mut c, b"N #", &[b'u', 0xE2, 0x82], |data| data[OPEN_HEADER + 6] = 0xAC);
    r.refused_with("a URI prefix that ends in the middle of one the collection's name goes on with", res, "Custom(6007)");

    // what Core does with what is not text: the collection's name and URI go to it as they are
    let res = open_with_prefixes(&mut c, b"N #", b"u/", |data| data[OPEN_HEADER + 5] = 0xFF);
    let by_core = matches!(&res, Err(e) if !e.contains("Custom(6007)"));
    r.check("a collection name that is not text is refused too, by Core", by_core, res.map(|_| "it went through".to_string()).unwrap_or_else(|e| e.chars().take(60).collect()));
    let asset = Keypair::new();
    let res = c.send(&[core_create_alone_ix(&asset.pubkey(), &c.payer.pubkey(), b"Alone")], &[&asset]);
    r.check("Core makes an NFT with a name that is text", res.is_ok(), res.err().unwrap_or_default());
    let asset = Keypair::new();
    let res = c.send(&[core_create_alone_ix(&asset.pubkey(), &c.payer.pubkey(), b"Alone\xFF")], &[&asset]);
    r.refused("and none with a name that is not: a drop with such a prefix could never mint", res);

    // at random: an opening goes through exactly when Rust says both prefixes are text
    let mut rng = Rng(0x7e47_0f_u64 * 0x9E37_79B9);
    let (mut went, mut refused) = (0, 0);
    let mut wrong = Vec::new();
    for _ in 0..600 {
        let (n, u) = (rng_len(&mut rng, 32), rng_len(&mut rng, 128));
        let (wrong_name, wrong_uri) = (rng.below(3) == 0, rng.below(3) == 0);
        let name = nearly_text(&mut rng, n, wrong_name);
        let uri = nearly_text(&mut rng, u, wrong_uri);
        let is_text = std::str::from_utf8(&name).is_ok() && std::str::from_utf8(&uri).is_ok();
        let res = open_with_prefixes(&mut c, &name, &uri, |_| ());
        let agrees = match &res {
            Ok(_) => is_text,
            Err(e) => !is_text && e.contains("Custom(6007)"),
        };
        if res.is_ok() { went += 1 } else { refused += 1 }
        if !agrees && wrong.len() < 3 {
            wrong.push(format!("{name:02x?} {uri:02x?}: {res:?}"));
        }
    }
    r.check(
        "600 openings with prefixes of random characters and random bytes: through when Rust reads both as text, refused with 6007 when not",
        wrong.is_empty() && went >= 100 && refused >= 100,
        if wrong.is_empty() { format!("{went} went through, {refused} refused") } else { wrong.join("; ") },
    );
}

/// A length up to `most`, the two ends more often than the rest.
fn rng_len(rng: &mut Rng, most: u64) -> usize {
    match rng.below(6) {
        0 => 0,
        1 => most as usize,
        _ => rng.below(most + 1) as usize,
    }
}

fn refusals(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- what must be refused: opening");
    let mut c = Chain::new(drop_so, core_so);
    let program = c.program;

    // a drop account made beforehand, so that only the opening is in question
    let made = |c: &mut Chain, d: &Drop, key: &Keypair, size: usize, owner: Address| {
        let rent = c.svm.minimum_balance_for_rent_exemption(size);
        let ix = create_account_ix(&c.payer.pubkey(), &d.key, rent, size as u64, &owner);
        c.send(&[ix], &[key]).expect("the account");
    };

    let (d, key) = prepare(&mut c, 0, 1, "A #", "u/");
    let res = open(&mut c, &d, &key);
    r.refused_with("a drop of no NFTs", res, "InvalidArgument");

    let most = u32::MAX as u64;
    let (d, key) = prepare(&mut c, most, (1 << 32) + 2, "A #", "u/");
    let res = open(&mut c, &d, &key);
    r.refused_with("a drop whose whole sale does not fit in 64 bits (4,294,967,295 NFTs at 2^32 + 2 lamports)", res, "InvalidArgument");
    let (d, key) = prepare(&mut c, most, (1 << 32) + 1, "A #", "u/");
    let res = open(&mut c, &d, &key);
    r.check("and the largest one that does fit, at a lamport less, opens", res.is_ok(), res.err().unwrap_or_default());
    let (d, key) = prepare(&mut c, most + 1, 0, "A #", "u/");
    let res = open(&mut c, &d, &key);
    r.refused_with("a drop of 4,294,967,296 NFTs, one more than Core can count in a collection", res, "InvalidArgument");
    let (d, key) = prepare(&mut c, u64::MAX, 0, "A #", "u/");
    let res = open(&mut c, &d, &key);
    r.refused_with("a drop of as many NFTs as 64 bits can count", res, "InvalidArgument");

    let (d, key) = prepare(&mut c, 5, 1, &"N".repeat(33), "u/");
    let res = open(&mut c, &d, &key);
    r.refused_with("a name prefix of 33 bytes", res, "InvalidArgument");
    let (d, key) = prepare(&mut c, 5, 1, "A #", &"u".repeat(129));
    let res = open(&mut c, &d, &key);
    r.refused_with("a URI prefix of 129 bytes", res, "InvalidArgument");

    let (d, key) = prepare(&mut c, 5, 1, "A #", "u/");
    made(&mut c, &d, &key, DROP_SIZE, program);
    let mut ix = open_ix(&c, &d);
    ix.data.push(0);
    let res = c.send(&[ix], &[&key]);
    r.refused_with("an opening with a byte more than its name and URI", res, "InvalidInstructionData");
    let mut ix = open_ix(&c, &d);
    ix.data.pop();
    let res = c.send(&[ix], &[&key]);
    r.refused_with("an opening with a byte less", res, "InvalidInstructionData");
    let mut ix = open_ix(&c, &d);
    ix.accounts[0] = AccountMeta::new(d.key, false);
    let res = c.send(&[ix], &[]);
    r.refused_with("an opening without the drop account's signature", res, "MissingRequiredSignature");
    let wallet = c.funded(SOL).pubkey();
    let mut ix = open_ix(&c, &d);
    ix.accounts[1] = AccountMeta::new_readonly(wallet, false);
    let res = c.send(&[ix], &[&key]);
    r.refused("an opening whose collection is some other address (a wallet)", res);
    let mut ix = open_ix(&c, &d);
    ix.accounts.insert(1, AccountMeta::new_readonly(d.treasury, false));
    let res = c.send(&[ix], &[&key]);
    r.refused_with("an opening that names its treasury as an account, as openings once did", res, "NotEnoughAccountKeys");
    let mut ix = open_ix(&c, &d);
    ix.accounts.push(AccountMeta::new_readonly(SYSTEM, false));
    let res = c.send(&[ix], &[&key]);
    r.refused_with("an opening with an account too many", res, "NotEnoughAccountKeys");
    let res = c.send(&[open_ix(&c, &d)], &[&key]);
    r.check("the same drop, opened properly", res.is_ok(), res.err().unwrap_or_default());
    let mut again = d.clone();
    again.cap = 1_000_000;
    let res = c.send(&[open_ix(&c, &again)], &[&key]);
    r.refused_with("opening it a second time, with a larger cap", res, "AccountAlreadyInitialized");
    r.check("and its cap is what it was", c.u64_at(&d.key, 16) == 5, String::new());

    // an NFT of the collection, passed off as a collection
    let buyer = c.funded(SOL);
    let d1 = opened(&mut c, 2, 0, "A #", "u/");
    let (asset, _) = claim(&mut c, &d1, &buyer).expect("a claim");
    let (mut d, key) = prepare(&mut c, 5, 1, "A #", "u/");
    d.collection = asset;
    let res = open(&mut c, &d, &key);
    r.refused("an opening whose collection is an NFT of another drop", res);

    let (d, key) = prepare(&mut c, 5, 1, "A #", "u/");
    made(&mut c, &d, &key, DROP_SIZE + 8, program);
    let res = c.send(&[open_ix(&c, &d)], &[&key]);
    r.refused_with("a drop account of another size", res, "InvalidAccountData");
    let (d, key) = prepare(&mut c, 5, 1, "A #", "u/");
    made(&mut c, &d, &key, DROP_SIZE, TOKEN);
    let res = c.send(&[open_ix(&c, &d)], &[&key]);
    r.refused_with("a drop account that belongs to another program", res, "IllegalOwner");

    println!("--- what must be refused: claiming");
    let price = SOL / 100;
    let d = opened(&mut c, 100, price, "A #", "u/");
    let other = opened(&mut c, 100, price, "B #", "u/");
    let buyer = c.funded(10 * SOL);
    let b = buyer.pubkey();
    let thief = c.funded(SOL).pubkey();
    // each attempt with a new asset address, and one change from a claim that would go through
    let attempt = |c: &mut Chain, change: &dyn Fn(&mut Instruction, &Address)| {
        let asset = Keypair::new();
        let mut ix = claim_ix(c, &d, &b, &asset.pubkey());
        change(&mut ix, &asset.pubkey());
        let asset_signs = ix.accounts.iter().any(|m| m.pubkey == asset.pubkey() && m.is_signer);
        let buyer_signs = ix.accounts.iter().any(|m| m.pubkey == b && m.is_signer);
        let mut signers: Vec<&Keypair> = vec![];
        if buyer_signs {
            signers.push(&buyer);
        }
        if asset_signs {
            signers.push(&asset);
        }
        c.send(&[ix], &signers)
    };
    let res = attempt(&mut c, &|ix, _| ix.accounts[3] = AccountMeta::new(thief, false));
    r.refused_with("a claim that pays someone other than the treasury", res, "InvalidAccountData");
    let res = attempt(&mut c, &|ix, _| ix.accounts[4] = AccountMeta::new(other.collection, false));
    r.refused_with("a claim that names another collection", res, "InvalidAccountData");
    let res = attempt(&mut c, &|ix, _| ix.accounts[2] = AccountMeta::new_readonly(other.auth, false));
    r.refused("a claim with another drop's authority", res);
    let res = attempt(&mut c, &|ix, _| ix.accounts[7] = AccountMeta::new_readonly(TOKEN, false));
    r.refused_with("a claim with another program in Metaplex Core's place", res, "IncorrectProgramId");
    let res = attempt(&mut c, &|ix, _| ix.accounts[6] = AccountMeta::new_readonly(TOKEN, false));
    r.refused_with("a claim with another program in the system program's place", res, "IncorrectProgramId");
    let res = attempt(&mut c, &|ix, _| ix.accounts[3] = AccountMeta::new(b, false));
    r.refused("a claim whose buyer is also named as the treasury", res);
    let res = attempt(&mut c, &|ix, a| ix.accounts[5] = AccountMeta::new(*a, false));
    r.refused("a claim whose new asset did not sign", res);
    let res = attempt(&mut c, &|ix, _| ix.accounts[1] = AccountMeta::new_readonly(d.key, false));
    r.refused_with("a claim with the drop not writable", res, "InvalidAccountData");
    let res = attempt(&mut c, &|ix, _| ix.accounts.pop().map(|_| ()).unwrap());
    r.refused_with("a claim with an account missing", res, "NotEnoughAccountKeys");
    let res = attempt(&mut c, &|ix, _| ix.data = vec![5]);
    r.refused_with("an instruction the program does not have", res, "InvalidInstructionData");
    let res = attempt(&mut c, &|ix, _| ix.data = vec![2]);
    r.refused_with("a claim's accounts sent as a handing back", res, "NotEnoughAccountKeys");
    let res = attempt(&mut c, &|ix, _| ix.data = vec![]);
    r.refused_with("an instruction with no data", res, "InvalidInstructionData");
    r.check("none of which minted, collected or paid anything", counts(&c, &d) == (0, 0) && collection_counts(&c, &d.collection) == (0, 0) && c.balance(&b) == 10 * SOL, String::new());

    // the buyer's signature
    let free = opened(&mut c, 5, 0, "F #", "u/");
    let asset = Keypair::new();
    let mut ix = claim_ix(&c, &free, &b, &asset.pubkey());
    ix.accounts[0] = AccountMeta::new(b, false);
    let res = c.send(&[ix], &[&asset]);
    r.refused_with("a claim in someone's name without their signature (on a free drop)", res, "MissingRequiredSignature");

    // a buyer who cannot pay
    let poor = c.funded(price / 2);
    let res = claim(&mut c, &d, &poor);
    r.refused("a claim by a buyer with half the price", res);
    let nearly = c.funded(price + 1000);
    let res = claim(&mut c, &d, &nearly);
    r.refused("a claim by a buyer with the price but not the NFT's rent", res);
    r.check("and the treasury was paid nothing for either", counts(&c, &d) == (0, 0), String::new());

    // a treasury that does not exist yet cannot be paid less than an account's rent
    let (mut empty, key) = prepare(&mut c, 5, 1000, "A #", "u/");
    empty.treasury = Keypair::new().pubkey();
    open(&mut c, &empty, &key).expect("the drop does not open");
    let res = claim(&mut c, &empty, &buyer);
    r.refused("a claim of 1000 lamports to a treasury address that holds nothing", res);
    c.svm.set_account(empty.treasury, Account { lamports: SOL, ..Default::default() }).unwrap();
    let res = claim(&mut c, &empty, &buyer);
    r.check("and the same claim once the treasury exists", res.is_ok() && counts(&c, &empty) == (1, 1000), res.err().unwrap_or_default());

    // an asset address already in use
    let (asset, _) = claim(&mut c, &free, &buyer).expect("a claim");
    let _ = asset;
    let used = Keypair::new();
    let ix = claim_ix(&c, &free, &b, &used.pubkey());
    c.send(&[ix.clone()], &[&buyer, &used]).expect("a claim");
    let res = c.send(&[ix], &[&buyer, &used]);
    r.refused("a second claim into the same asset address", res);
    r.check("which the drop did not count", counts(&c, &free).0 == 2, String::new());

    // a drop account that was never opened
    let (never, key) = prepare(&mut c, 5, 0, "A #", "u/");
    made(&mut c, &never, &key, DROP_SIZE, program);
    let res = claim(&mut c, &never, &buyer);
    r.refused_with("a claim on a drop that was never opened", res, "UninitializedAccount");

    // a wrong bump for the authority: what it names is not the drop's authority
    let (mut wrong, key) = prepare(&mut c, 5, 0, "A #", "u/");
    wrong.bump = wrong.bump.wrapping_sub(1);
    let res = open(&mut c, &wrong, &key);
    r.refused_with("a drop opened with the wrong bump for its authority", res, "InvalidSeeds");
}

/// The collection is the drop's alone: the opening makes it, at an address of the program's, and takes
/// no other. What Core would allow on a collection made by someone else is shown at the end.
fn around_the_drop(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- the collection: made by the opening, and no other taken");
    let mut c = Chain::new(drop_so, core_so);
    let creator = c.funded(10 * SOL);
    let who = creator.pubkey();
    let d = opened(&mut c, 3, 0, "Own #", "u/");
    let data = c.data(&d.collection);
    let (name, at) = read_str(&data, 33).unwrap_or_default();
    let (uri, at) = read_str(&data, at).unwrap_or_default();
    r.check(
        "the opening made the collection: Core's, at the program's address, with the name and URI given",
        c.owner(&d.collection) == CORE && data[0] == 5 && name == d.coll_name && uri == d.coll_uri,
        format!("\"{name}\", {} bytes", data.len()),
    );
    r.check("its update authority is the drop's authority", data[1..33] == *d.auth.as_ref(), String::new());
    r.check("it is empty, and has no plugins", collection_counts(&c, &d.collection) == (0, 0) && data.len() == at + 8, String::new());

    // an authority that is not the drop's
    let (mut other, key) = prepare(&mut c, 3, 0, "Own #", "u/");
    other.auth = who;
    let res = open(&mut c, &other, &key);
    r.refused_with("an opening that names the creator as the collection's update authority", res, "InvalidSeeds");
    let (mut other, key) = prepare(&mut c, 3, 0, "Own #", "u/");
    other.auth = d.auth;
    let res = open(&mut c, &other, &key);
    r.refused_with("an opening that names another drop's authority", res, "InvalidSeeds");

    // a collection that is not the one the program can sign for
    let made = Keypair::new();
    let (mut other, key) = prepare(&mut c, 3, 0, "Own #", "u/");
    let ix = create_collection_with_ix(&made.pubkey(), &other.auth, &who, "Open Door", &[update_delegate(&[who], None)]);
    c.send(&[ix], &[&creator, &made]).expect("Core does not make the collection");
    other.collection = made.pubkey();
    let res = open(&mut c, &other, &key);
    r.refused("an opening on a collection made beforehand, with an UpdateDelegate naming its creator", res);
    let (mut other, key) = prepare(&mut c, 3, 0, "Own #", "u/");
    other.collection = d.collection;
    let res = open(&mut c, &other, &key);
    r.refused("an opening on another drop's collection", res);
    let (mut other, key) = prepare(&mut c, 3, 0, "Own #", "u/");
    other.coll_bump = other.coll_bump.wrapping_sub(1);
    let res = open(&mut c, &other, &key);
    r.refused("an opening with the wrong bump for its collection", res);
    // a collection at a keypair's address, the keypair signing the transaction: the runtime lets a
    // program pass on a signature the transaction already has, so it is the program that must refuse
    let (mut other, key) = prepare(&mut c, 3, 0, "Own #", "u/");
    let kept = Keypair::new();
    other.collection = kept.pubkey();
    let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
    let make = create_account_ix(&c.payer.pubkey(), &other.key, rent, DROP_SIZE as u64, &c.program);
    let mut ix = open_ix(&c, &other);
    ix.accounts[1] = AccountMeta::new(kept.pubkey(), true);
    let res = c.send(&[make, ix], &[&key, &kept]);
    r.refused_with("an opening whose collection is at a keypair's address, the keypair signing", res, "InvalidSeeds");

    // the collection's address, sent lamports before the drop opens: Core alone would refuse to make
    // a collection there, so the opening sends them to the payer first
    for (sent, what) in [(1u64, "a lamport"), (5 * SOL, "5 SOL")] {
        let (d, key) = prepare(&mut c, 3, 0, "Own #", "u/");
        c.svm.set_account(d.collection, Account { lamports: sent, ..Default::default() }).unwrap();
        // the drop's account is made first, apart, so that the payer's balance changes by the opening alone
        let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
        let make = create_account_ix(&c.payer.pubkey(), &d.key, rent, DROP_SIZE as u64, &c.program);
        c.send(&[make], &[&key]).expect("the drop's account");
        let before = c.balance(&d.payer);
        let res = c.send(&[open_ix(&c, &d)], &[&key]);
        let paid = c.balance(&d.collection);
        // the payer paid the collection's rent and the transaction's fee, and was sent what was there
        let fee = 2 * 5000;
        r.check(
            &format!("an opening whose collection's address someone has sent {what} to goes through, and the payer has them"),
            res.is_ok() && c.owner(&d.collection) == CORE && c.balance(&d.payer) + paid + fee == before + sent,
            res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e),
        );
        let buyer = c.funded(SOL);
        let res = claim(&mut c, &d, &buyer);
        r.check("and a claim on it", res.is_ok(), res.err().unwrap_or_default());
    }

    // royalties
    let (mut paid, key) = prepare(&mut c, 3, 0, "Paid #", "u/");
    let partner = c.funded(SOL).pubkey();
    paid.royalty = 500;
    paid.creators = vec![(who, 70), (partner, 30)];
    let res = open(&mut c, &paid, &key);
    let data = c.data(&paid.collection);
    // Core keeps a collection's plugins after its two counts: a header (3, where the registry is), the
    // plugins, and the registry (4, how many, and for each its kind, its authority and where it is)
    let registry = data.len().checked_sub(4 + 1 + 4 + 1 + 1 + 8).filter(|_| res.is_ok());
    let record = registry.map(|at| (data[at], u32::from_le_bytes(data[at + 1..at + 5].try_into().unwrap()), data[at + 5], data[at + 6]));
    r.check(
        "a drop with royalties of 5%, 70 and 30 to two creators: its collection has one plugin, Royalties, with no authority",
        record == Some((4, 1, 0, 0)),
        res.map(|cu| format!("{cu} CU, with the drop account's creation; {} bytes", data.len())).unwrap_or_else(|e| e),
    );
    let buyer = c.funded(SOL);
    let res = claim(&mut c, &paid, &buyer);
    r.check("and a claim on it goes through", res.is_ok(), res.err().unwrap_or_default());
    let (mut bad, key) = prepare(&mut c, 3, 0, "Paid #", "u/");
    bad.royalty = 500;
    bad.creators = vec![(who, 70), (partner, 20)];
    let res = open(&mut c, &bad, &key);
    r.refused("royalties whose shares do not add up to 100", res);
    let (mut bad, key) = prepare(&mut c, 3, 0, "Paid #", "u/");
    bad.royalty = 500;
    bad.creators = (0..6).map(|_| (Keypair::new().pubkey(), 16)).collect();
    let res = open(&mut c, &bad, &key);
    r.refused_with("royalties to six creators", res, "InvalidArgument");

    // why the program makes the collection: on one made by someone else, Core lets a delegate mint
    let made = Keypair::new();
    let ix = create_collection_with_ix(&made.pubkey(), &Keypair::new().pubkey(), &who, "Open Door", &[update_delegate(&[who], None)]);
    c.send(&[ix], &[&creator, &made]).expect("Core does not make the collection");
    let asset = Keypair::new();
    let ix = core_create_ix(&asset.pubkey(), &made.pubkey(), &who, "Not from any drop");
    let res = c.send(&[ix], &[&creator, &asset]);
    r.check("what Core allows on a collection made by someone else: its delegate mints into it directly", res.is_ok() && collection_counts(&c, &made.pubkey()) == (1, 1), res.err().unwrap_or_default());
}

/// A time to start and a time to stop.
fn window(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- a start and a stop");
    let mut c = Chain::new(drop_so, core_so);
    let t = 1_800_000_000;
    c.set_time(t);
    r.check("the clock can be set", c.now() == t, String::new());
    let buyer = c.funded(10 * SOL);
    let (mut d, key) = prepare(&mut c, 10, SOL / 100, "Timed #", "u/");
    d.start = t + 100;
    d.stop = t + 200;
    let res = open(&mut c, &d, &key);
    r.check("a drop that starts in 100 seconds and stops in 200 opens", res.is_ok() && c.u64_at(&d.key, 272) == t + 100 && c.u64_at(&d.key, 280) == t + 200, res.err().unwrap_or_default());
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim before its start", res, "Custom(6003)");
    c.set_time(t + 99);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim a second before its start", res, "Custom(6003)");
    c.set_time(t + 100);
    let res = claim(&mut c, &d, &buyer);
    r.check("a claim at its start", res.is_ok(), res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e));
    c.set_time(t + 199);
    let res = claim(&mut c, &d, &buyer);
    r.check("a claim a second before its stop", res.is_ok(), res.err().unwrap_or_default());
    c.set_time(t + 200);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim at its stop", res, "Custom(6004)");
    c.set_time(t + 100_000);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim long after", res, "Custom(6004)");
    r.check("it minted the two in between and no other", counts(&c, &d).0 == 2, String::new());

    c.set_time(t);
    let (mut d, key) = prepare(&mut c, 10, 0, "Later #", "u/");
    d.start = t + 50;
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a drop with a start and no stop: a claim before", res, "Custom(6003)");
    c.set_time(t + 1_000_000_000);
    let res = claim(&mut c, &d, &buyer);
    r.check("and one thirty years after", res.is_ok(), res.err().unwrap_or_default());

    c.set_time(t);
    let (mut d, key) = prepare(&mut c, 10, 0, "Early #", "u/");
    d.stop = t + 50;
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &buyer);
    r.check("a drop with a stop and no start: a claim before", res.is_ok(), res.err().unwrap_or_default());
    c.set_time(t + 50);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("and one at the stop", res, "Custom(6004)");

    for (start, stop, what) in [(t + 10, t + 10, "a drop that stops when it starts"), (t + 10, t + 9, "a drop that stops before it starts"), (u64::MAX, 1, "a drop that starts at the end of time and stops at its beginning")] {
        let (mut d, key) = prepare(&mut c, 10, 0, "Never #", "u/");
        d.start = start;
        d.stop = stop;
        let res = open(&mut c, &d, &key);
        r.refused_with(what, res, "InvalidArgument");
    }
    let (mut d, key) = prepare(&mut c, 10, 0, "Past #", "u/");
    d.start = 1;
    d.stop = 2;
    let res = open(&mut c, &d, &key);
    r.check("a drop whose time has already passed opens", res.is_ok(), res.err().unwrap_or_default());
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("and mints nothing", res, "Custom(6004)");
}

/// Core's UpdateCollectionV1 with a new name, as a collection's update authority would send it.
fn core_rename_collection_ix(collection: &Address, authority: &Address, name: &str) -> Instruction {
    let mut data = vec![16u8, 1];
    borsh_str(&mut data, name.as_bytes());
    data.push(0);
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*collection, false),
            AccountMeta::new(*authority, true),
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data,
    }
}

/// Handing the collection back to the drop's creator, once the drop is over and not before.
fn hand_back(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- handing the collection back");
    let mut c = Chain::new(drop_so, core_so);
    let t = 1_800_000_000;
    c.set_time(t);
    let buyer = c.funded(10 * SOL);
    let creator = c.funded(10 * SOL);
    let who = creator.pubkey();
    let authority_of = |c: &Chain, d: &Drop| c.data(&d.collection)[1..33].to_vec();

    // a drop of two, with no stop: over when it is sold out
    let (mut d, key) = prepare(&mut c, 2, SOL / 100, "Back #", "u/");
    d.creator = who;
    d.treasury = who;
    d.royalty = 500;
    d.creators = vec![(who, 100)];
    let res = open(&mut c, &d, &key);
    r.check(
        "a drop opens whose creator is also its treasury, and records both",
        res.is_ok() && c.data(&d.key)[288..320] == *who.as_ref() && c.data(&d.key)[48..80] == *who.as_ref(),
        res.err().unwrap_or_default(),
    );
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused_with("handing back a drop that has minted none of its two", res, "Custom(6005)");
    claim(&mut c, &d, &buyer).expect("a claim");
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused_with("and one that has minted one of its two", res, "Custom(6005)");
    let res = c.send(&[core_rename_collection_ix(&d.collection, &who, "Mine")], &[&creator]);
    r.refused("the creator renaming the collection before it is theirs", res);
    let (asset, _) = claim(&mut c, &d, &buyer).expect("a claim");
    let stranger = c.funded(SOL);
    let res = c.send(&[hand_back_ix(&c, &d, &stranger.pubkey())], &[&stranger]);
    r.refused_with("someone else taking the collection of a sold out drop", res, "InvalidAccountData");
    let mut ix = hand_back_ix(&c, &d, &who);
    ix.accounts[0] = AccountMeta::new(who, false);
    let res = c.send(&[ix], &[]);
    r.refused_with("the creator's address without their signature", res, "MissingRequiredSignature");
    let other = opened(&mut c, 1, 0, "Other #", "u/");
    let mut ix = hand_back_ix(&c, &d, &who);
    ix.accounts[3] = AccountMeta::new(other.collection, false);
    let res = c.send(&[ix], &[&creator]);
    r.refused_with("the creator asking for another drop's collection", res, "InvalidAccountData");
    let mut ix = hand_back_ix(&c, &d, &who);
    ix.accounts[2] = AccountMeta::new_readonly(other.auth, false);
    let res = c.send(&[ix], &[&creator]);
    r.refused("with another drop's authority", res);
    let mut ix = hand_back_ix(&c, &d, &who);
    ix.accounts[5] = AccountMeta::new_readonly(TOKEN, false);
    let res = c.send(&[ix], &[&creator]);
    r.refused_with("with another program in Core's place", res, "IncorrectProgramId");
    let mut ix = hand_back_ix(&c, &d, &who);
    ix.accounts.push(AccountMeta::new_readonly(TOKEN, false));
    let res = c.send(&[ix], &[&creator]);
    r.refused_with("with an account too many", res, "NotEnoughAccountKeys");
    let before = c.data(&d.key);
    let royalties = c.data(&d.collection)[33..].to_vec();
    r.check("until then the collection is the drop's authority's", authority_of(&c, &d) == d.auth.as_ref(), String::new());
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.check(
        "the creator takes the collection of a sold out drop",
        res.is_ok() && authority_of(&c, &d) == who.as_ref(),
        res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e),
    );
    r.check("the drop's account is as it was", c.data(&d.key) == before, String::new());
    r.check("and so is the rest of the collection: its name, its URI, its counts and its royalties", c.data(&d.collection)[33..] == royalties[..], String::new());
    let res = c.send(&[core_rename_collection_ix(&d.collection, &who, "Mine")], &[&creator]);
    r.check("the collection is the creator's to rename", res.is_ok(), res.err().unwrap_or_default());
    let res = c.send(&[core_rename_ix(&asset, &d.collection, &who, &who, "Renamed")], &[&creator]);
    r.check(
        "and so are its NFTs",
        res.is_ok() && read_asset(&c, &asset).map(|a| a.name) == Some("Renamed".into()),
        res.err().unwrap_or_default(),
    );
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused("a second handing back, the program's authority being no longer the collection's", res);
    // Core reads its own address as "no authority given" and would take the payer, who now holds the
    // collection. But that is Core's program account named twice, and the program refuses that.
    let mut ix = hand_back_ix(&c, &d, &who);
    ix.accounts[2] = AccountMeta::new_readonly(CORE, false);
    let res = c.send(&[ix], &[&creator]);
    r.refused("nor with Core's own account in the authority's place", res);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim after that", res, "Custom(6001)");

    // a drop with a stop: over at its stop, sold out or not
    let (mut d, key) = prepare(&mut c, 10, 0, "Timed #", "u/");
    d.creator = who;
    d.start = t + 100;
    d.stop = t + 200;
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused_with("handing back a drop that has not started", res, "Custom(6005)");
    c.set_time(t + 150);
    claim(&mut c, &d, &buyer).expect("a claim");
    c.set_time(t + 199);
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused_with("and a second before its stop", res, "Custom(6005)");
    c.set_time(t + 200);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("at its stop a claim is refused", res, "Custom(6004)");
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.check(
        "and the creator takes the collection, one minted of ten",
        res.is_ok() && authority_of(&c, &d) == who.as_ref() && counts(&c, &d).0 == 1,
        res.err().unwrap_or_default(),
    );

    // a drop with a start and no stop is over only when it is sold out
    c.set_time(t);
    let (mut d, key) = prepare(&mut c, 2, 0, "Open #", "u/");
    d.creator = who;
    d.start = t + 10;
    open(&mut c, &d, &key).expect("the drop does not open");
    c.set_time(t + 1_000_000_000);
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused_with("a drop with no stop, thirty years on and not sold out", res, "Custom(6005)");

    // no creator: no one
    c.set_time(t);
    let (mut d, key) = prepare(&mut c, 1, 0, "Kept #", "u/");
    d.creator = Address::default();
    open(&mut c, &d, &key).expect("the drop does not open");
    claim(&mut c, &d, &buyer).expect("a claim");
    let res = c.send(&[hand_back_ix(&c, &d, &who)], &[&creator]);
    r.refused_with("a sold out drop that names no creator: a wallet asking", res, "InvalidAccountData");
    let mut ix = hand_back_ix(&c, &d, &SYSTEM);
    ix.accounts[0] = AccountMeta::new_readonly(SYSTEM, false);
    let res = c.send(&[ix], &[]);
    r.refused("and the address of 32 zeros, which is the system program's and signs nothing", res);
    r.check("its collection stays the program's", authority_of(&c, &d) == d.auth.as_ref(), String::new());

    // the chain's payer as creator, as `prepare` has it: one wallet opens, and takes back
    let d = opened(&mut c, 1, 0, "Solo #", "u/");
    claim(&mut c, &d, &buyer).expect("a claim");
    let me = c.payer.pubkey();
    let res = c.send(&[hand_back_ix(&c, &d, &me)], &[]);
    r.check("one wallet that pays for the opening and is its creator takes the collection back", res.is_ok() && authority_of(&c, &d) == me.as_ref(), res.err().unwrap_or_default());
}

/// Lamports sent to the address of a claim's new NFT before the claim lands: Core will not make an NFT
/// at an address that holds any, so the claim first sends them to the buyer.
fn sent_beforehand(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- lamports sent to a new NFT's address beforehand");
    let mut c = Chain::new(drop_so, core_so);
    for (price, what) in [(SOL / 100, "a drop at 0.01 SOL"), (0, "a free drop")] {
        let d = opened(&mut c, 9, price, "Sent #", "u/");
        let buyer = c.funded(10 * SOL);
        // what a claim costs its buyer when nothing was sent (the names to come are as long as this one)
        let before = c.balance(&buyer.pubkey());
        claim(&mut c, &d, &buyer).expect("a claim");
        let cost = before - c.balance(&buyer.pubkey());
        for stray in [1, 5 * SOL] {
            let asset = Keypair::new();
            c.svm.set_account(asset.pubkey(), Account { lamports: stray, ..Default::default() }).unwrap();
            let before = c.balance(&buyer.pubkey());
            let ix = claim_ix_for(&c, &d, &buyer.pubkey(), &asset.pubkey());
            let res = c.send(&[ix], &[&buyer, &asset]);
            let made = read_asset(&c, &asset.pubkey()).map(|a| a.owner == buyer.pubkey()).unwrap_or(false);
            r.check(
                &format!("{what}: a claim whose new address someone sent {stray} lamports to goes through, and the buyer has them"),
                res.is_ok() && made && c.balance(&buyer.pubkey()) + cost == before + stray,
                res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e),
            );
        }
        r.check(&format!("{what}: it counts the three claims"), counts(&c, &d) == (3, 3 * price), String::new());
    }
}

/// An allowlist: a drop that only the wallets of a list may claim from.
fn allowlist(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- an allowlist");
    let mut c = Chain::new(drop_so, core_so);
    let wallets: Vec<Keypair> = (0..5).map(|_| c.funded(10 * SOL)).collect();
    let stranger = c.funded(10 * SOL);
    let (mut d, key) = prepare(&mut c, 20, SOL / 100, "Listed #", "u/");
    d.list = wallets.iter().map(|k| k.pubkey()).collect();
    let root = allow_root(&d.list);
    let res = open(&mut c, &d, &key);
    r.check("a drop with a list of five wallets opens, and records the root of their tree", res.is_ok() && c.data(&d.key)[320..352] == root, res.err().unwrap_or_default());

    // a claim by `who`, whose data is what `data` makes of the right one for the first wallet
    let attempt = |c: &mut Chain, who: &Keypair, data: Vec<u8>| {
        let asset = Keypair::new();
        let mut ix = claim_ix(c, &d, &who.pubkey(), &asset.pubkey());
        ix.data = data;
        c.send(&[ix], &[who, &asset])
    };
    let proof = allow_proof(&d.list, 0);
    r.check("its tree is three levels deep", proof.len() == 3, format!("{}", proof.len()));
    let res = claim(&mut c, &d, &wallets[0]);
    r.check("the first wallet of the list claims, with its proof", res.is_ok(), res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e));
    let res = claim(&mut c, &d, &wallets[4]);
    r.check("and the last", res.is_ok(), res.err().unwrap_or_default());
    let res = claim(&mut c, &d, &wallets[0]);
    r.check("and the first again: the list says who, not how many", res.is_ok(), res.err().unwrap_or_default());
    let res = attempt(&mut c, &stranger, vec![1]);
    r.refused_with("a wallet not on the list, with no proof", res, "InvalidInstructionData");
    let res = attempt(&mut c, &stranger, claim_data(0, &proof));
    r.refused_with("with the first wallet's proof", res, "Custom(6006)");
    let res = attempt(&mut c, &stranger, claim_data(5, &allow_proof(&d.list, 5)));
    r.refused_with("with the proof of a place in the tree that no wallet has", res, "Custom(6006)");
    let res = attempt(&mut c, &wallets[0], claim_data(1, &proof));
    r.refused_with("the first wallet with its proof and another path", res, "Custom(6006)");
    let res = attempt(&mut c, &wallets[0], claim_data(0, &allow_proof(&d.list, 1)));
    r.refused_with("with the second wallet's proof", res, "Custom(6006)");
    let mut bad = proof.clone();
    bad[1][7] ^= 1;
    let res = attempt(&mut c, &wallets[0], claim_data(0, &bad));
    r.refused_with("with a bit of its proof changed", res, "Custom(6006)");
    let res = attempt(&mut c, &wallets[0], claim_data(0, &proof[..2]));
    r.refused_with("with a proof that stops a level short", res, "Custom(6006)");
    let mut long = proof.clone();
    long.push([0; 32]);
    let res = attempt(&mut c, &wallets[0], claim_data(0, &long));
    r.refused_with("with a level too many", res, "Custom(6006)");
    let mut data = claim_data(0, &proof);
    data.pop();
    let res = attempt(&mut c, &wallets[0], data);
    r.refused_with("with a byte missing", res, "InvalidInstructionData");
    let res = attempt(&mut c, &wallets[0], claim_data(0, &[[0; 32]; 33]));
    r.refused("with a proof of 33 hashes, one more than a claim may carry", res);
    r.check("it minted the three that went through and no other", counts(&c, &d).0 == 3, String::new());

    // a list of one: the root is its leaf, and its proof is empty
    let (mut d, key) = prepare(&mut c, 5, 0, "Only #", "u/");
    d.list = vec![wallets[2].pubkey()];
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &wallets[2]);
    r.check("a list of one wallet: it claims with an empty proof", res.is_ok(), res.err().unwrap_or_default());
    let res = claim(&mut c, &d, &wallets[3]);
    r.refused_with("and another does not", res, "Custom(6006)");

    // with a limit per wallet: the list says who, the limit how many
    let (mut d, key) = prepare(&mut c, 5, 0, "Both #", "u/");
    d.list = wallets.iter().map(|k| k.pubkey()).collect();
    d.limit = 1;
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &wallets[1]);
    r.check("a list and a limit of one: a wallet on the list claims", res.is_ok(), res.err().unwrap_or_default());
    let res = claim(&mut c, &d, &wallets[1]);
    r.refused_with("once", res, "Custom(6002)");
    let res = claim(&mut c, &d, &stranger);
    r.refused_with("and a wallet not on it, with a receipt of its own, not at all", res, "Custom(6006)");

    // a thousand wallets
    let mut many: Vec<Address> = (0..1000).map(|_| Keypair::new().pubkey()).collect();
    many[776] = wallets[3].pubkey();
    let (mut d, key) = prepare(&mut c, 5, 0, "Many #", "u/");
    d.list = many;
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &wallets[3]);
    r.check("a list of a thousand: the 777th claims, with a proof of ten hashes", res.is_ok() && allow_proof(&d.list, 776).len() == 10, res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e));
    let res = claim(&mut c, &d, &stranger);
    r.refused_with("and a wallet not among them does not", res, "Custom(6006)");

    // no list: a claim's data past its first byte is not looked at
    let d = opened(&mut c, 5, 0, "Anyone #", "u/");
    let asset = Keypair::new();
    let mut ix = claim_ix(&c, &d, &stranger.pubkey(), &asset.pubkey());
    ix.data = claim_data(3, &proof);
    let res = c.send(&[ix], &[&stranger, &asset]);
    r.check("a drop with no list: anyone claims, a proof or none", res.is_ok(), res.err().unwrap_or_default());

    // scripts/allowlist.py, which is what someone running a drop would use: the same root and the
    // same claims as the tree made here, and the program takes them
    let list: Vec<Address> = (0..7).map(|i| if i == 5 { wallets[4].pubkey() } else { Keypair::new().pubkey() }).collect();
    let file = std::env::temp_dir().join(format!("lean-drop-allowlist-{}.txt", std::process::id()));
    let lines: Vec<String> = list.iter().map(|a| a.to_string()).collect();
    std::fs::write(&file, format!("# seven wallets\n{}\n", lines.join("\n\n"))).unwrap();
    let script = |args: &[&str]| -> Result<std::collections::HashMap<String, Vec<String>>, String> {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../scripts/allowlist.py");
        let out = std::process::Command::new("python3").arg(path).arg(&file).args(args).output().map_err(|e| e.to_string())?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stderr).trim().to_string());
        }
        let mut said = std::collections::HashMap::<String, Vec<String>>::new();
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            if let Some((k, v)) = line.split_once(' ') {
                said.entry(k.to_string()).or_default().push(v.to_string());
            }
        }
        Ok(said)
    };
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    let unhex = |s: &str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
    let said = script(&[]);
    r.check(
        "scripts/allowlist.py on a list of seven: the root is the one of the tree made here",
        said.as_ref().map(|s| s.get("root").map(|v| v[0].as_str()) == Some(hex(&allow_root(&list)).as_str())) == Ok(true),
        said.err().unwrap_or_default(),
    );
    let mut same = true;
    let mut detail = String::new();
    for (at, w) in list.iter().enumerate() {
        match script(&["--wallet", &w.to_string()]) {
            Ok(s) => same &= s.get("claim_data").map(|v| v[0].as_str()) == Some(hex(&claim_data(at as u32, &allow_proof(&list, at))).as_str()),
            Err(e) => {
                same = false;
                detail = e;
            }
        }
    }
    r.check("and each wallet's claim data is the same", same, detail);
    let (mut d, key) = prepare(&mut c, 5, 0, "Scripted #", "u/");
    d.list = list.clone();
    open(&mut c, &d, &key).expect("the drop does not open");
    let mine = script(&["--wallet", &wallets[4].pubkey().to_string()]).map(|s| unhex(&s["claim_data"][0]));
    let res = mine.clone().and_then(|data| {
        let asset = Keypair::new();
        let mut ix = claim_ix(&c, &d, &wallets[4].pubkey(), &asset.pubkey());
        ix.data = data;
        c.send(&[ix], &[&wallets[4], &asset])
    });
    r.check("a drop opened with that root: the sixth wallet claims with the script's data", res.is_ok(), res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e));
    let res = mine.and_then(|data| {
        let asset = Keypair::new();
        let mut ix = claim_ix(&c, &d, &stranger.pubkey(), &asset.pubkey());
        ix.data = data;
        c.send(&[ix], &[&stranger, &asset])
    });
    r.refused_with("and nobody else does with it", res, "Custom(6006)");
    let res = script(&["--wallet", &stranger.pubkey().to_string()]);
    r.check("the script gives no proof to a wallet that is not on the list", res.is_err(), res.err().unwrap_or_default());
    std::fs::write(&file, format!("{}\n{}\n", lines[0], lines[0])).unwrap();
    let res = script(&[]);
    r.check("and refuses a list that names a wallet twice", res.is_err(), res.err().unwrap_or_default());
    std::fs::write(&file, "# nobody\n").unwrap();
    let res = script(&[]);
    r.check("or nobody", res.is_err(), res.err().unwrap_or_default());
    let _ = std::fs::remove_file(&file);
}

/// The wallet a drop pays claims from it.
fn own_drop(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- the treasury claims from its own drop");
    let mut c = Chain::new(drop_so, core_so);
    let price = SOL / 10;
    let owner = c.funded(10 * SOL);
    let other = c.funded(10 * SOL);
    let (mut d, key) = prepare(&mut c, 5, price, "Own #", "u/");
    d.treasury = owner.pubkey();
    open(&mut c, &d, &key).expect("the drop does not open");

    // someone else first, to know what a claim costs beside the price
    let (before, treasury_before) = (c.balance(&other.pubkey()), c.balance(&owner.pubkey()));
    let res = claim(&mut c, &d, &other);
    let beside = res.as_ref().map(|(asset, _)| c.balance(asset)).unwrap_or(0);
    r.check(
        "another wallet claims: it pays the price and the NFT's cost, and the treasury has the price",
        res.is_ok() && before - c.balance(&other.pubkey()) == price + beside && c.balance(&owner.pubkey()) - treasury_before == price,
        res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()),
    );

    let before = c.balance(&owner.pubkey());
    let res = claim(&mut c, &d, &owner);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check(
        "the treasury claims from its own drop: the NFT is its own, \"Own #2\"",
        a.as_ref().map(|a| a.owner == owner.pubkey() && a.name == "Own #2" && a.collection == d.collection) == Some(true),
        res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()),
    );
    r.check(
        "it is out the NFT's cost and nothing else: the price it would pay is its own",
        res.is_ok() && before - c.balance(&owner.pubkey()) == beside,
        format!("{} lamports", before.saturating_sub(c.balance(&owner.pubkey()))),
    );
    r.check("the drop counts it as any other claim: two minted, twice the price", counts(&c, &d) == (2, 2 * price), String::new());
    r.check("and so does the collection", collection_counts(&c, &d.collection) == (2, 2), String::new());

    // the treasury's place can name the buyer and no other account twice
    let attempt = |c: &mut Chain, who: &Keypair, change: &dyn Fn(&mut Instruction, &Address)| {
        let asset = Keypair::new();
        let mut ix = claim_ix(c, &d, &who.pubkey(), &asset.pubkey());
        change(&mut ix, &asset.pubkey());
        c.send(&[ix], &[who, &asset])
    };
    let res = attempt(&mut c, &other, &|ix, _| ix.accounts[3] = AccountMeta::new(other.pubkey(), false));
    r.refused_with("a buyer who is not the treasury, named as it", res, "InvalidAccountData");
    let res = attempt(&mut c, &owner, &|ix, _| ix.accounts[3] = AccountMeta::new(d.key, false));
    r.refused_with("the drop named as its own treasury", res, "InvalidAccountData");
    let res = attempt(&mut c, &owner, &|ix, _| ix.accounts[4] = AccountMeta::new(owner.pubkey(), false));
    r.refused_with("the treasury named as the collection too", res, "InvalidAccountData");
    let res = attempt(&mut c, &owner, &|ix, a| ix.accounts[3] = AccountMeta::new(*a, false));
    r.refused_with("the new NFT's address named as the treasury", res, "InvalidAccountData");
    r.check("none of those minted", counts(&c, &d) == (2, 2 * price), String::new());

    // with a limit per wallet and an allowlist: the receipt and the proof are found as before
    let (mut d, key) = prepare(&mut c, 5, price, "Mine #", "u/");
    d.treasury = owner.pubkey();
    d.limit = 1;
    d.list = vec![other.pubkey(), owner.pubkey(), Keypair::new().pubkey()];
    open(&mut c, &d, &key).expect("the drop does not open");
    let before = c.balance(&owner.pubkey());
    let res = claim(&mut c, &d, &owner);
    let receipt = c.balance(&receipt_address(&c, &d, &owner.pubkey()));
    let nft = res.as_ref().map(|(asset, _)| c.balance(asset)).unwrap_or(0);
    r.check(
        "on a drop with a limit and an allowlist, the treasury claims with its receipt and its proof",
        res.is_ok() && before - c.balance(&owner.pubkey()) == nft + receipt && counts(&c, &d) == (1, price),
        res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()),
    );
    let res = claim(&mut c, &d, &owner);
    r.refused_with("and once only", res, "Custom(6002)");

    // a free drop
    let (mut d, key) = prepare(&mut c, 2, 0, "Gift #", "u/");
    d.treasury = owner.pubkey();
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &owner);
    r.check("and from a free drop of its own", res.is_ok() && counts(&c, &d) == (1, 0), res.err().unwrap_or_default());
}

/// A claim reads back the NFT it asked Core for. Beside the real Core that never refuses anything,
/// so here Core's address is given to a stand-in (LeanDrop/StandIn.lean) that says yes to everything
/// and leaves at the asset's address whatever bytes the test put in the collection's account.
fn checks_the_nft(r: &mut Report, drop_so: &[u8], core_so: &[u8], stand_in_so: &[u8]) {
    println!("--- a claim does not take Core's word for the NFT");
    let mut c = Chain::new(drop_so, core_so);
    let d = opened(&mut c, 5, 0, "Read #", "https://example.com/r/");
    let buyer = c.funded(100 * SOL);
    let other = c.funded(SOL);
    let real = claim(&mut c, &d, &buyer).ok().and_then(|(asset, _)| c.svm.get_account(&asset)).map(|a| a.data);
    // the NFT Core should leave for number `n`, as Core keeps one
    let nft = |n: u64| -> Vec<u8> {
        let mut b = vec![1u8];
        b.extend_from_slice(buyer.pubkey().as_ref());
        b.push(2);
        b.extend_from_slice(d.collection.as_ref());
        borsh_str(&mut b, format!("Read #{n}").as_bytes());
        borsh_str(&mut b, format!("https://example.com/r/{n}.json").as_bytes());
        b.push(0);
        b
    };
    r.check("the real Core's NFT number 1 is the bytes this test expects of one", real == Some(nft(1)), String::new());

    // from here on, the stand-in answers at Core's address
    c.svm.add_program(CORE, stand_in_so).expect("the stand-in does not load");
    let attempt = |c: &mut Chain, left: Vec<u8>| -> Result<(Address, u64), String> {
        let lamports = c.svm.minimum_balance_for_rent_exemption(left.len());
        c.svm.set_account(d.collection, Account { lamports, data: left, owner: CORE, ..Default::default() }).unwrap();
        claim(c, &d, &buyer)
    };
    let res = attempt(&mut c, nft(2));
    let made = res.as_ref().ok().and_then(|(asset, _)| c.svm.get_account(asset));
    r.check(
        "the stand-in leaves the right NFT for number 2: the claim goes through",
        made.map(|a| a.owner == CORE && a.data == nft(2)) == Some(true) && counts(&c, &d).0 == 2,
        res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e),
    );

    let right = nft(3);
    let name_at = 66 + 4;
    let uri_len_at = 66 + 4 + "Read #3".len();
    let mut wrong: Vec<(&str, Vec<u8>)> = vec![("nothing at all: Core says yes and makes no account", vec![])];
    let mut change = |what: &'static str, f: &dyn Fn(&mut Vec<u8>)| {
        let mut b = right.clone();
        f(&mut b);
        wrong.push((what, b));
    };
    change("an account that is not an asset", &|b| b[0] = 5);
    change("an NFT owned by someone else", &|b| b[1..33].copy_from_slice(other.pubkey().as_ref()));
    change("an NFT whose owner differs in its last byte", &|b| b[32] ^= 1);
    change("an NFT with an update authority of its own", &|b| b[33] = 1);
    change("an NFT in no collection", &|b| b[33] = 0);
    change("an NFT in another collection", &|b| b[34] ^= 0x80);
    change("an NFT whose collection differs in its last byte", &|b| b[65] ^= 1);
    change("another name", &|b| b[name_at] = b'r');
    change("another number", &|b| b[name_at + 6] = b'4');
    change("a name said to be a byte shorter", &|b| b[66] -= 1);
    change("another URI", &|b| b[uri_len_at + 4] = b'H');
    change("a URI that ends otherwise", &|b| {
        let at = b.len() - 2;
        b[at] = b'm'
    });
    change("something after the URI", &|b| {
        let at = b.len() - 1;
        b[at] = 1
    });
    change("a byte more", &|b| b.push(0));
    change("a byte fewer", &|b| {
        b.pop();
    });
    change("the name alone, and no URI", &|b| b.truncate(uri_len_at));
    let mut passed = Vec::new();
    for (what, left) in &wrong {
        let res = attempt(&mut c, left.clone());
        if !matches!(&res, Err(e) if e.contains("Custom(6008)")) {
            passed.push(format!("{what}: {:?}", res.map(|(_, cu)| cu)));
        }
    }
    r.check(
        &format!("{} things Core could leave that are not the NFT asked for: each claim refused with error 6008", wrong.len()),
        passed.is_empty(),
        passed.join("; "),
    );
    r.check("none of them counted: the drop has still minted 2", counts(&c, &d).0 == 2, String::new());
    let res = attempt(&mut c, right.clone());
    r.check("and with the right NFT for number 3 the claim goes through", res.is_ok() && counts(&c, &d).0 == 3, res.err().unwrap_or_default());
}

/// A drop whose price is split among several wallets.
fn split(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- the price split among wallets");
    let mut c = Chain::new(drop_so, core_so);
    let buyer = c.funded(10 * SOL);
    let wallets: Vec<Keypair> = (0..4).map(|_| c.funded(SOL)).collect();
    let balances = |c: &Chain| wallets.iter().map(|w| c.balance(&w.pubkey())).collect::<Vec<u64>>();
    let (mut d, key) = prepare(&mut c, 10, SOL / 10, "Split #", "u/");
    d.treasury = wallets[0].pubkey();
    d.others = vec![(wallets[1].pubkey(), 30), (wallets[2].pubkey(), 15), (wallets[3].pubkey(), 5)];
    let res = open(&mut c, &d, &key);
    let data = c.data(&d.key);
    r.check(
        "a drop opens with its price split four ways, 50, 30, 15 and 5 percent, and records them",
        res.is_ok() && data.len() == DROP_SIZE && data[352..384] == *wallets[1].pubkey().as_ref() && data[448..453] == [50, 30, 15, 5, 4],
        res.err().unwrap_or_default(),
    );
    let before = balances(&c);
    let res = claim(&mut c, &d, &buyer);
    let after = balances(&c);
    let got: Vec<u64> = after.iter().zip(&before).map(|(a, b)| a - b).collect();
    r.check(
        "a claim pays each wallet its share of 0.1 SOL, to the lamport",
        res.is_ok() && got == vec![SOL / 20, 3 * SOL / 100, 15 * SOL / 1000, 5 * SOL / 1000],
        format!("{got:?}"),
    );
    r.check("and the drop counts the whole price collected", counts(&c, &d) == (1, SOL / 10), String::new());

    // a price that does not divide: what rounding leaves goes to the first wallet
    let (mut d2, key) = prepare(&mut c, 10, 101, "Odd #", "u/");
    d2.treasury = wallets[0].pubkey();
    d2.others = vec![(wallets[1].pubkey(), 33), (wallets[2].pubkey(), 33)];
    open(&mut c, &d2, &key).expect("the drop does not open");
    let before = balances(&c);
    let res = claim(&mut c, &d2, &buyer);
    let after = balances(&c);
    let got: Vec<u64> = after.iter().zip(&before).map(|(a, b)| a - b).collect();
    r.check(
        "a price of 101 lamports split 34, 33 and 33 percent: 35, 33 and 33, which add up to 101",
        res.is_ok() && got == vec![35, 33, 33, 0],
        format!("{got:?}"),
    );

    // one of the wallets claims: it pays its own share to no one, and the others theirs
    let buyer_too = &wallets[1];
    let before = balances(&c);
    let res = claim(&mut c, &d, buyer_too);
    let after = balances(&c);
    let nft = res.as_ref().map(|(a, _)| c.balance(a)).unwrap_or(0);
    r.check(
        "the second wallet claims: it pays the others their shares and itself nothing",
        res.is_ok() && after[0] - before[0] == SOL / 20 && after[2] - before[2] == 15 * SOL / 1000 && after[3] - before[3] == 5 * SOL / 1000
            && before[1] - after[1] == SOL / 20 + 15 * SOL / 1000 + 5 * SOL / 1000 + nft,
        res.err().unwrap_or_default(),
    );

    // what an opening refuses
    let refuse = |c: &mut Chain, what: &str, r: &mut Report, change: &dyn Fn(&mut Drop, &mut Vec<u8>)| {
        let (mut d, key) = prepare(c, 10, SOL / 10, "No #", "u/");
        d.treasury = wallets[0].pubkey();
        d.others = vec![(wallets[1].pubkey(), 40)];
        let mut data = open_data(&d);
        change(&mut d, &mut data);
        let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
        let make = create_account_ix(&c.payer.pubkey(), &d.key, rent, DROP_SIZE as u64, &c.program);
        let mut ix = open_ix(c, &d);
        ix.data = data;
        let res = c.send(&[make, ix], &[&key]);
        r.refused_with(what, res, "InvalidArgument");
    };
    refuse(&mut c, "an opening whose shares add up to 99", r, &|_, data| data[240] -= 1);
    refuse(&mut c, "one whose shares add up to 101", r, &|_, data| data[240] += 1);
    refuse(&mut c, "one with a second wallet at 0 percent", r, &|_, data| {
        data[240] = 100;
        data[241] = 0
    });
    refuse(&mut c, "one that says one wallet but gives two shares", r, &|_, data| data[244] = 1);
    refuse(&mut c, "one with no wallet at all", r, &|_, data| data[244] = 0);
    refuse(&mut c, "one with five", r, &|_, data| data[244] = 5);
    refuse(&mut c, "one that names the same wallet twice", r, &|d, data| data[144..176].copy_from_slice(d.treasury.as_ref()));

    // what a claim refuses
    let attempt = |c: &mut Chain, r: &mut Report, what: &str, error: &str, change: &dyn Fn(&mut Instruction)| {
        let asset = Keypair::new();
        let mut ix = claim_ix_for(c, &d, &buyer.pubkey(), &asset.pubkey());
        change(&mut ix);
        let res = c.send(&[ix], &[&buyer, &asset]);
        r.refused_with(what, res, error);
    };
    attempt(&mut c, r, "a claim that leaves out the last wallet", "NotEnoughAccountKeys", &|ix| { ix.accounts.pop(); });
    attempt(&mut c, r, "one that names another wallet in its place", "InvalidAccountData", &|ix| {
        ix.accounts[8] = AccountMeta::new(Keypair::new().pubkey(), false)
    });
    attempt(&mut c, r, "one that names two of the wallets the other way round", "InvalidAccountData", &|ix| ix.accounts.swap(8, 9));
    r.check("none of those was counted", counts(&c, &d).0 == 2, String::new());
}

/// A claim of several NFTs at once.
fn several(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- several NFTs in one claim");
    let mut c = Chain::new(drop_so, core_so);
    let buyer = c.funded(10 * SOL);
    // a claim of `k` on `d`: the first asset in its usual place, the others after everything else
    let claim_k = |c: &mut Chain, d: &Drop, buyer: &Keypair, k: usize| -> Result<(Vec<Address>, u64), String> {
        let assets: Vec<Keypair> = (0..k).map(|_| Keypair::new()).collect();
        let mut ixs = vec![];
        if d.limit > 0 && c.svm.get_account(&receipt_address(c, d, &buyer.pubkey())).is_none() {
            ixs.push(create_receipt_ix(c, d, &buyer.pubkey(), 8));
        }
        let mut ix = claim_ix_for(c, d, &buyer.pubkey(), &assets[0].pubkey());
        for a in &assets[1..] {
            ix.accounts.push(AccountMeta::new(a.pubkey(), true));
        }
        ixs.push(ix);
        let mut signers: Vec<&Keypair> = vec![buyer];
        signers.extend(assets.iter());
        c.send(&ixs, &signers).map(|cu| (assets.iter().map(|a| a.pubkey()).collect(), cu))
    };
    let (mut d, key) = prepare(&mut c, 12, SOL / 100, "Many #", "u/");
    let partner = c.funded(SOL);
    d.others = vec![(partner.pubkey(), 25)];
    open(&mut c, &d, &key).expect("the drop does not open");
    let (t0, p0, b0) = (c.balance(&d.treasury), c.balance(&partner.pubkey()), c.balance(&buyer.pubkey()));
    let res = claim_k(&mut c, &d, &buyer, 3);
    let names: Vec<String> = res.as_ref().map(|(a, _)| a.iter().filter_map(|x| read_asset(&c, x)).map(|x| x.name).collect()).unwrap_or_default();
    let nfts: u64 = res.as_ref().map(|(a, _)| a.iter().map(|x| c.balance(x)).sum()).unwrap_or(0);
    r.check(
        "a claim of three mints \"Many #1\", \"Many #2\" and \"Many #3\" to its buyer",
        names == vec!["Many #1", "Many #2", "Many #3"],
        res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()),
    );
    r.check(
        "the buyer pays three prices, split 75 and 25 percent each time, and the three NFTs' cost",
        b0 - c.balance(&buyer.pubkey()) == 3 * SOL / 100 + nfts && c.balance(&d.treasury) - t0 == 3 * (SOL / 100 * 3 / 4) && c.balance(&partner.pubkey()) - p0 == 3 * (SOL / 100 / 4),
        String::new(),
    );
    r.check("the drop counts three minted and three prices", counts(&c, &d) == (3, 3 * SOL / 100), String::new());
    r.check("and so does the collection", collection_counts(&c, &d.collection) == (3, 3), String::new());
    let res = claim_k(&mut c, &d, &buyer, 5);
    r.check("a claim of five, the most there may be, goes through: 4 to 8", res.is_ok() && counts(&c, &d).0 == 8, res.err().unwrap_or_default());
    let res = claim_k(&mut c, &d, &buyer, 6);
    r.refused_with("a claim of six is refused", res, "NotEnoughAccountKeys");
    let res = claim_k(&mut c, &d, &buyer, 5);
    r.refused_with("so is a claim of five when four are left: nothing is minted in part", res, "Custom(6001)");
    r.check("and nothing was minted or paid", counts(&c, &d) == (8, 8 * SOL / 100), String::new());
    let res = claim_k(&mut c, &d, &buyer, 4);
    r.check("a claim of the four left goes through, and sells the drop out", res.is_ok() && counts(&c, &d).0 == 12, res.err().unwrap_or_default());

    // with a limit per wallet: the claim counts every NFT it mints
    let (mut d, key) = prepare(&mut c, 20, 0, "Two #", "u/");
    d.limit = 3;
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim_k(&mut c, &d, &buyer, 2);
    r.check("on a drop of 3 to a wallet, a claim of two goes through", res.is_ok() && receipt_count(&c, &d, &buyer.pubkey()) == 2, res.err().unwrap_or_default());
    let res = claim_k(&mut c, &d, &buyer, 2);
    r.refused_with("and a second claim of two is refused, one over the limit", res, "Custom(6002)");
    let res = claim_k(&mut c, &d, &buyer, 1);
    r.check("while a claim of one goes through", res.is_ok() && receipt_count(&c, &d, &buyer.pubkey()) == 3 && counts(&c, &d).0 == 3, res.err().unwrap_or_default());

    // an extra asset that is not a new, signing account
    let (d, key) = prepare(&mut c, 20, 0, "Bad #", "u/");
    open(&mut c, &d, &key).expect("the drop does not open");
    let asset = Keypair::new();
    let mut ix = claim_ix_for(&c, &d, &buyer.pubkey(), &asset.pubkey());
    ix.accounts.push(AccountMeta::new(asset.pubkey(), true));
    let res = c.send(&[ix], &[&buyer, &asset]);
    r.refused("a claim that names its first new asset again as its second", res);
    r.check("none of those minted", counts(&c, &d).0 == 0, String::new());
}

/// A drop that sells in phases.
fn phases(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- phases, each with its own price and allowlist");
    let mut c = Chain::new(drop_so, core_so);
    let t = 1_900_000_000;
    c.set_time(t);
    let listed = c.funded(10 * SOL);
    let anyone = c.funded(10 * SOL);
    // a presale for one listed wallet at 0.01 SOL, then public at 0.02, then a last call at 0.03
    let (mut d, key) = prepare(&mut c, 20, SOL / 100, "Phase #", "u/");
    d.start = t + 100;
    d.list = vec![listed.pubkey()];
    d.phases = vec![(t + 200, 2 * SOL / 100, vec![]), (t + 300, 3 * SOL / 100, vec![])];
    d.stop = t + 400;
    let res = open(&mut c, &d, &key);
    let data = c.data(&d.key);
    r.check(
        "a drop opens in three phases, and records them",
        res.is_ok() && data[552] == 3 && u64::from_le_bytes(data[456..464].try_into().unwrap()) == t + 200 && u64::from_le_bytes(data[512..520].try_into().unwrap()) == 3 * SOL / 100,
        res.err().unwrap_or_default(),
    );
    // a claim in the public phases carries no proof; in the presale the listed wallet's
    let public = |c: &mut Chain, who: &Keypair| {
        let asset = Keypair::new();
        let ix = claim_ix(c, &d, &who.pubkey(), &asset.pubkey());
        let before = c.balance(&d.treasury);
        let res = c.send(&[ix], &[who, &asset]);
        (res, c.balance(&d.treasury) - before)
    };
    let (res, _) = public(&mut c, &listed);
    r.refused_with("before the first phase, nobody claims", res, "Custom(6003)");
    c.set_time(t + 150);
    let asset = Keypair::new();
    let ix = claim_ix_for(&c, &d, &anyone.pubkey(), &asset.pubkey());
    r.refused_with("in the presale, a wallet not on its list, with the listed wallet's proof, is refused", c.send(&[ix], &[&anyone, &asset]), "Custom(6006)");
    let before = c.balance(&d.treasury);
    let res = claim(&mut c, &d, &listed);
    r.check("and the listed wallet claims at the presale's price", res.is_ok() && c.balance(&d.treasury) - before == SOL / 100, res.err().unwrap_or_default());
    c.set_time(t + 200);
    let (res, paid) = public(&mut c, &anyone);
    r.check("when the second phase starts, anyone claims, at its price", res.is_ok() && paid == 2 * SOL / 100, res.err().unwrap_or_default());
    c.set_time(t + 350);
    let (res, paid) = public(&mut c, &anyone);
    r.check("and in the third at the third's", res.is_ok() && paid == 3 * SOL / 100, res.err().unwrap_or_default());
    r.check("the drop counts what each was sold for: 0.06 SOL for three", counts(&c, &d) == (3, 6 * SOL / 100), String::new());
    c.set_time(t + 400);
    let (res, _) = public(&mut c, &anyone);
    r.refused_with("at the stop, the last phase ends", res, "Custom(6004)");

    // what an opening refuses
    let refused = |c: &mut Chain, r: &mut Report, what: &str, change: &dyn Fn(&mut Drop)| {
        let (mut d, key) = prepare(c, 20, SOL / 100, "No #", "u/");
        d.start = t + 1000;
        d.phases = vec![(t + 2000, SOL / 50, vec![])];
        change(&mut d);
        r.refused_with(what, open(c, &d, &key), "InvalidArgument");
    };
    refused(&mut c, r, "an opening whose second phase starts with the first", &|d| d.phases[0].0 = d.start);
    refused(&mut c, r, "one whose second phase starts before the first", &|d| d.phases[0].0 = d.start - 1);
    refused(&mut c, r, "one whose third starts before its second", &|d| d.phases.push((t + 1500, SOL / 50, vec![])));
    refused(&mut c, r, "one that stops before its last phase starts", &|d| d.stop = t + 2000);
    refused(&mut c, r, "one with a phase whose price times the supply does not fit", &|d| d.phases[0].1 = u64::MAX / 10);
    let (mut d, key) = prepare(&mut c, 20, SOL / 100, "Four #", "u/");
    d.phases = vec![(t + 10, 0, vec![]), (t + 20, 0, vec![])];
    let mut data = open_data(&d);
    data[344] = 4;
    let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
    let make = create_account_ix(&c.payer.pubkey(), &d.key, rent, DROP_SIZE as u64, &c.program);
    let mut ix = open_ix(&c, &d);
    ix.data = data;
    r.refused_with("and one that says it has four phases", c.send(&[make, ix], &[&key]), "InvalidArgument");

    // a free first phase, then a paid one: with several per claim, every NFT at the phase's price
    let (mut d, key) = prepare(&mut c, 20, 0, "Free #", "u/");
    d.phases = vec![(t + 5000, SOL / 10, vec![])];
    open(&mut c, &d, &key).expect("the drop does not open");
    let res = claim(&mut c, &d, &anyone);
    r.check("a free first phase: the claim pays nothing", res.is_ok() && counts(&c, &d) == (1, 0), res.err().unwrap_or_default());
    c.set_time(t + 5000);
    let before = c.balance(&d.treasury);
    let res = claim(&mut c, &d, &anyone);
    r.check("then the paid phase: 0.1 SOL", res.is_ok() && c.balance(&d.treasury) - before == SOL / 10 && counts(&c, &d) == (2, SOL / 10), res.err().unwrap_or_default());
}

/// A limit per wallet.
fn wallet_limit(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- a limit per wallet: 10 NFTs, 2 to a wallet");
    let mut c = Chain::new(drop_so, core_so);
    let price = SOL / 100;
    let (mut d, key) = prepare(&mut c, 10, price, "Fair #", "https://example.com/fair/");
    d.limit = 2;
    let res = open(&mut c, &d, &key);
    r.check("a drop with a limit of 2 to a wallet opens", res.is_ok() && c.data(&d.key)[12..16] == 2u32.to_le_bytes(), res.err().unwrap_or_default());
    let ann = c.funded(SOL);
    let bob = c.funded(SOL);
    let res = claim(&mut c, &d, &ann);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check(
        "a wallet's first claim makes its receipt and mints \"Fair #1\"",
        a.map(|a| a.name == "Fair #1" && a.owner == ann.pubkey()) == Some(true) && receipt_count(&c, &d, &ann.pubkey()) == 1,
        res.map(|(_, cu)| format!("{cu} CU, with the receipt's creation")).unwrap_or_else(|e| e),
    );
    let res = claim(&mut c, &d, &ann);
    r.check("its second claim goes through, and its receipt counts 2", res.is_ok() && receipt_count(&c, &d, &ann.pubkey()) == 2, res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e));
    let before = c.balance(&ann.pubkey());
    let res = claim(&mut c, &d, &ann);
    r.refused_with("its third claim", res, "Custom(6002)");
    r.check("which cost it nothing, and changed no count", c.balance(&ann.pubkey()) == before && receipt_count(&c, &d, &ann.pubkey()) == 2 && counts(&c, &d) == (2, 2 * price), String::new());
    let res = claim(&mut c, &d, &bob);
    r.check("another wallet is not held to the first one's count", res.is_ok() && receipt_count(&c, &d, &bob.pubkey()) == 1 && counts(&c, &d).0 == 3, res.err().unwrap_or_default());

    println!("--- what must be refused: receipts");
    let cat = c.funded(SOL);
    let (ann_k, bob_k, cat_k) = (ann.pubkey(), bob.pubkey(), cat.pubkey());
    // each attempt is a claim by `cat` that would go through, with one thing changed
    let attempt = |c: &mut Chain, who: &Keypair, change: &dyn Fn(&mut Instruction)| {
        let asset = Keypair::new();
        let mut ix = claim_ix_for(c, &d, &who.pubkey(), &asset.pubkey());
        change(&mut ix);
        c.send(&[ix], &[who, &asset])
    };
    let res = attempt(&mut c, &cat, &|_| ());
    r.refused_with("a claim before the wallet has made its receipt", res, "IllegalOwner");
    let ix = create_receipt_ix(&c, &d, &cat_k, 8);
    c.send(&[ix], &[&cat]).expect("the receipt");
    let res = attempt(&mut c, &cat, &|ix| ix.accounts.pop().map(|_| ()).unwrap());
    r.refused_with("a claim without its receipt, on a drop with a limit", res, "NotEnoughAccountKeys");
    let bobs = receipt_address(&c, &d, &bob_k);
    let res = attempt(&mut c, &cat, &|ix| ix.accounts[8] = AccountMeta::new(bobs, false));
    r.refused_with("a claim with another wallet's receipt", res, "InvalidSeeds");
    let other = opened_with_limit(&mut c, 10, 0, 5, "Other #", "u/");
    let ix = create_receipt_ix(&c, &other, &cat_k, 8);
    c.send(&[ix], &[&cat]).expect("the receipt");
    let elsewhere = receipt_address(&c, &other, &cat_k);
    let res = attempt(&mut c, &cat, &|ix| ix.accounts[8] = AccountMeta::new(elsewhere, false));
    r.refused_with("a claim with the wallet's receipt for another drop", res, "InvalidSeeds");
    let fake = Keypair::new().pubkey();
    let rent = c.svm.minimum_balance_for_rent_exemption(8);
    c.svm.set_account(fake, Account { lamports: rent, data: vec![0; 8], owner: c.program, ..Default::default() }).unwrap();
    let res = attempt(&mut c, &cat, &|ix| ix.accounts[8] = AccountMeta::new(fake, false));
    r.refused_with("a claim with an account of the program's that is at no receipt's address", res, "InvalidSeeds");
    let cats = receipt_address(&c, &d, &cat_k);
    let res = attempt(&mut c, &cat, &|ix| ix.accounts[8] = AccountMeta::new_readonly(cats, false));
    r.refused_with("a claim with its receipt not writable", res, "InvalidAccountData");
    let res = attempt(&mut c, &cat, &|ix| ix.accounts[8] = AccountMeta::new(d.key, false));
    r.refused("a claim with the drop named as the receipt", res);
    r.check("none of which counted", receipt_count(&c, &d, &cat_k) == 0 && counts(&c, &d).0 == 3, String::new());
    let res = attempt(&mut c, &cat, &|_| ());
    r.check("and the same claim as it should be", res.is_ok() && receipt_count(&c, &d, &cat_k) == 1, res.err().unwrap_or_default());

    // a receipt of the wrong size: the wallet can make one, and then cannot claim
    let dan = c.funded(SOL);
    let ix = create_receipt_ix(&c, &d, &dan.pubkey(), 16);
    c.send(&[ix], &[&dan]).expect("the receipt");
    let res = attempt(&mut c, &dan, &|_| ());
    r.refused_with("a claim with a receipt of 16 bytes", res, "InvalidAccountData");

    // a receipt's address someone else has sent lamports to
    let eve = c.funded(SOL);
    let eves = receipt_address(&c, &d, &eve.pubkey());
    c.svm.set_account(eves, Account { lamports: 1, ..Default::default() }).unwrap();
    let ix = create_receipt_ix(&c, &d, &eve.pubkey(), 8);
    let res = c.send(&[ix], &[&eve]);
    r.refused("making a receipt at an address someone has sent a lamport to, in one step", res);
    let ixs = create_receipt_slowly_ixs(&c, &d, &eve.pubkey());
    let res = c.send(&ixs, &[&eve]);
    r.check("making it in three steps instead", res.is_ok(), res.err().unwrap_or_default());
    let res = attempt(&mut c, &eve, &|_| ());
    r.check("and then claiming", res.is_ok() && receipt_count(&c, &d, &eve.pubkey()) == 1, res.err().unwrap_or_default());

    // a drop with no limit takes no receipt
    let free = opened(&mut c, 5, 0, "Open #", "u/");
    let asset = Keypair::new();
    let mut ix = claim_ix(&c, &free, &ann_k, &asset.pubkey());
    ix.accounts.push(AccountMeta::new(receipt_address(&c, &d, &ann_k), false));
    let res = c.send(&[ix], &[&ann, &asset]);
    // a ninth account on a drop with no limit is read as a second new asset, and a receipt does not sign
    r.refused_with("a claim with a receipt, on a drop with no limit", res, "MissingRequiredSignature");

    // a limit of one, and more wallets than NFTs
    let one = opened_with_limit(&mut c, 3, 0, 1, "One #", "u/");
    let wallets: Vec<Keypair> = (0..4).map(|_| c.funded(SOL)).collect();
    let mut ok = true;
    for (i, w) in wallets[..3].iter().enumerate() {
        ok &= claim(&mut c, &one, w).is_ok();
        // a second is refused for the wallet's limit, or, once the last is gone, for the drop's
        let why = if i < 2 { "Custom(6002)" } else { "Custom(6001)" };
        ok &= claim(&mut c, &one, w).map_err(|e| e.contains(why)) == Err(true);
    }
    r.check("a drop of 3 with 1 to a wallet: three wallets get one each, and no second", ok && counts(&c, &one).0 == 3, String::new());
    let res = claim(&mut c, &one, &wallets[3]);
    r.refused_with("and a fourth wallet finds it sold out", res, "Custom(6001)");
}

/// Core's UpdateV1: a new name for an asset of a collection, with `authority` signing.
fn core_rename_ix(asset: &Address, collection: &Address, payer: &Address, authority: &Address, name: &str) -> Instruction {
    let mut data = vec![15u8, 1];
    borsh_str(&mut data, name.as_bytes());
    data.extend_from_slice(&[0, 0]);
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*asset, false),
            AccountMeta::new_readonly(*collection, false),
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(*authority, true),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data,
    }
}

/// Who can change an NFT after it is claimed? Core takes an asset's update authority to be its
/// collection's own address. A collection made with a keypair leaves that key with its maker, who can
/// then rename the asset. The drop's collection is at an address only the program can sign for.
fn after_the_claim(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- who can change a claimed NFT");
    let mut c = Chain::new(drop_so, core_so);
    let d = opened(&mut c, 2, 0, "Mine #", "u/");
    let buyer = c.funded(SOL);
    let (asset, _) = claim(&mut c, &d, &buyer).expect("a claim");
    let payer = c.payer.insecure_clone();
    for (who, what) in [(&payer, "whoever opened the drop and paid for its collection"), (&buyer, "its owner"), (&c.funded(SOL), "a stranger")] {
        let ix = core_rename_ix(&asset, &d.collection, &who.pubkey(), &who.pubkey(), "Renamed");
        let res = c.send(&[ix], &[who]);
        r.refused(&format!("renaming a claimed NFT: {what}"), res);
    }
    r.check("it is still \"Mine #1\"", read_asset(&c, &asset).map(|a| a.name) == Some("Mine #1".into()), String::new());

    // what an owner can do: burn their own NFT. Core then takes one from the collection's count of
    // NFTs held, and leaves its count of NFTs minted and the drop's alone: the first is not the drop's
    // to keep, and the numbering goes on from where it was.
    let before = collection_counts(&c, &d.collection);
    let burn = Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(asset, false),
            AccountMeta::new(d.collection, false),
            AccountMeta::new(buyer.pubkey(), true),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data: vec![12, 0],
    };
    let res = c.send(&[burn], &[&buyer]);
    let after = collection_counts(&c, &d.collection);
    r.check(
        "its owner burns it: the collection holds one fewer, and has still minted as many as the drop",
        res.is_ok() && before == (1, 1) && after == (1, 0) && counts(&c, &d).0 == 1,
        res.err().unwrap_or_else(|| format!("minted and held: {before:?}, then {after:?}")),
    );
    let res = claim(&mut c, &d, &buyer);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check(
        "and the next claim is \"Mine #2\": a burn frees no number",
        a.map(|a| a.name) == Some("Mine #2".into()) && collection_counts(&c, &d.collection) == (2, 1),
        res.err().unwrap_or_default(),
    );

    // why: with a collection made by keypair, that key renames what is in it
    let creator = c.funded(SOL);
    let made = Keypair::new();
    let ix = create_collection_ix(&made.pubkey(), &creator.pubkey(), &creator.pubkey(), "Kept Key");
    c.send(&[ix], &[&creator, &made]).expect("the collection");
    let asset = Keypair::new();
    let ix = core_create_ix(&asset.pubkey(), &made.pubkey(), &creator.pubkey(), "Before");
    c.send(&[ix], &[&creator, &asset]).expect("the asset");
    let other = c.funded(SOL);
    let ix = core_rename_ix(&asset.pubkey(), &made.pubkey(), &other.pubkey(), &made.pubkey(), "After");
    let res = c.send(&[ix], &[&other, &made]);
    r.check(
        "what Core allows on a collection made with a keypair: that key alone renames an NFT in it",
        res.is_ok() && read_asset(&c, &asset.pubkey()).map(|a| a.name) == Some("After".into()),
        res.err().unwrap_or_default(),
    );
}

/// How many NFTs can a drop's collection hold? Core counts a collection's NFTs in 32 bits, which is
/// why no drop opens for more than those can count.
fn core_counts_in_32_bits(r: &mut Report, drop_so: &[u8], core_so: &[u8]) {
    println!("--- the cap and Core's count");
    let mut c = Chain::new(drop_so, core_so);
    let buyer = c.funded(10 * SOL);
    // No drop can mint four thousand million NFTs here, so this one's accounts are written as they
    // would be near the end of the largest drop there can be: its collection has counted all but one.
    let most = u32::MAX as u64;
    let d = opened(&mut c, most, 0, "Many #", "u/");
    let near = |c: &mut Chain, cap: u64, minted: u64, counted: u32| {
        let mut collection = c.svm.get_account(&d.collection).unwrap();
        let at = collection.data.len() - 8;
        collection.data[at..at + 4].copy_from_slice(&counted.to_le_bytes());
        collection.data[at + 4..].copy_from_slice(&counted.to_le_bytes());
        c.svm.set_account(d.collection, collection).unwrap();
        let mut drop = c.svm.get_account(&d.key).unwrap();
        drop.data[16..24].copy_from_slice(&cap.to_le_bytes());
        drop.data[32..40].copy_from_slice(&minted.to_le_bytes());
        c.svm.set_account(d.key, drop).unwrap();
    };
    near(&mut c, most, most - 1, u32::MAX - 1);
    let res = claim(&mut c, &d, &buyer);
    let a = res.as_ref().ok().and_then(|(asset, _)| read_asset(&c, asset));
    r.check(
        "the last NFT of the largest drop there can be, \"Many #4294967295\", is minted",
        a.map(|a| a.name == "Many #4294967295") == Some(true) && collection_counts(&c, &d.collection) == (u32::MAX, u32::MAX),
        res.err().unwrap_or_default(),
    );
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("and the drop is then sold out", res, "Custom(6001)");
    // why the cap stops there: were the drop to go on, Core would not
    near(&mut c, most + 1, most, u32::MAX);
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("what Core does past that: with the drop's own cap written one higher, Core refuses the mint", res, "Custom(16)");
}

/// A drop of random pictures: its pictures added in batches, the claim's three more accounts and the
/// transaction it must be alone in, the draws, and every other rule on top.
fn random_pictures(r: &mut Report, drop_so: &[u8], core_so: &[u8], relay_so: &[u8]) {
    println!("--- random pictures: opening, and adding the pictures in batches");
    let mut c = Chain::new(drop_so, core_so);
    let buyer = c.funded(100 * SOL);
    set_slot_hash(&mut c, 41, [7; 32]);
    let rgb = || vec![("Red".to_string(), 1), ("Green".to_string(), 2), ("Blue".to_string(), 3)];
    let (mut d, key) = prepare(&mut c, 6, SOL / 100, "", "ar://pics/");
    d.pictures = rgb();
    let res = open(&mut c, &d, &key);
    let st = pictures_state(&c, &d);
    r.check(
        "a drop of three pictures opens: it records 3, and its pictures account has none added and the payer as who may add them",
        res.is_ok() && c.data(&d.key)[553] == 3 && c.owner(&pictures_address(&c, &d)) == c.program && st.count == 3 && st.loaded == 0 && st.sum == 0 && st.loader == c.payer.pubkey() && c.data(&pictures_address(&c, &d)).len() == pictures_size(3),
        res.map(|cu| format!("{cu} CU, with the two accounts' creation")).unwrap_or_else(|e| e),
    );
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim before any picture is added", res, "Custom(6009)");
    let payer = c.payer.pubkey();
    let res = c.send(&[add_pictures_ix(&c, &d, &payer, 0, &d.pictures[..1])], &[]);
    let st = pictures_state(&c, &d);
    r.check("a first batch of one picture", res.is_ok() && st.loaded == 1 && st.sum == 1 && st.pics[0].0 == "Red" && st.pics[0].1 == 1, res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e));
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim with one of the three added", res, "Custom(6009)");

    // what AddPictures refuses, with one of three added
    let opener = c.funded(SOL);
    let stranger = c.funded(SOL);
    let attempt = |c: &mut Chain, r: &mut Report, what: &str, error: &str, data: Vec<u8>| {
        let mut ix = add_pictures_ix(c, &d, &payer, 0, &[]);
        ix.data = data;
        r.refused_with(what, c.send(&[ix], &[]), error);
    };
    let pic = |n: &str, s: u32| (n.as_bytes().to_vec(), s);
    attempt(&mut c, r, "a batch that begins past the first picture not yet added", "InvalidArgument", add_pictures_data(2, &[pic("Blue", 3)]));
    attempt(&mut c, r, "a batch that begins again at the first", "InvalidArgument", add_pictures_data(0, &[pic("Red", 1), pic("Green", 2), pic("Blue", 3)]));
    attempt(&mut c, r, "a batch that goes past the drop's last picture", "InvalidArgument", add_pictures_data(1, &[pic("Green", 2), pic("Blue", 2), pic("Gray", 1)]));
    attempt(&mut c, r, "an empty batch", "InvalidArgument", add_pictures_data(1, &[]));
    attempt(&mut c, r, "a picture with an empty name", "InvalidArgument", add_pictures_data(1, &[pic("", 2)]));
    attempt(&mut c, r, "a picture whose name is 33 bytes", "InvalidArgument", add_pictures_data(1, &[pic(&"g".repeat(33), 2)]));
    attempt(&mut c, r, "a picture whose name is not text", "Custom(6007)", add_pictures_data(1, &[(vec![b'G', 0xff, b'n'], 2)]));
    attempt(&mut c, r, "a picture whose name ends in the middle of a character", "Custom(6007)", add_pictures_data(1, &[(vec![b'G', 0xc3], 2)]));
    attempt(&mut c, r, "a picture with a supply of 0", "InvalidArgument", add_pictures_data(1, &[pic("Green", 0)]));
    attempt(&mut c, r, "a batch whose supplies go past the cap", "InvalidArgument", add_pictures_data(1, &[pic("Green", 6)]));
    attempt(&mut c, r, "a last batch whose supplies come to less than the cap", "InvalidArgument", add_pictures_data(1, &[pic("Green", 2), pic("Blue", 2)]));
    attempt(&mut c, r, "a last batch whose supplies come to more than the cap", "InvalidArgument", add_pictures_data(1, &[pic("Green", 2), pic("Blue", 4)]));
    let mut cut = add_pictures_data(1, &[pic("Green", 2)]);
    cut.pop();
    attempt(&mut c, r, "a batch whose data is cut short", "InvalidInstructionData", cut);
    let mut long = add_pictures_data(1, &[pic("Green", 2)]);
    long.push(0);
    attempt(&mut c, r, "a batch with a byte too many", "InvalidInstructionData", long);
    let ix = add_pictures_ix(&c, &d, &stranger.pubkey(), 1, &d.pictures[1..2]);
    r.refused_with("a batch from a wallet that is not the one the opening recorded", c.send(&[ix], &[&stranger]), "InvalidAccountData");
    let other = opened_pictures(&mut c, 6, 0, "o/", rgb());
    let mut ix = add_pictures_ix(&c, &d, &payer, 1, &d.pictures[1..2]);
    ix.accounts[2] = AccountMeta::new(pictures_address(&c, &other), false);
    r.refused_with("a batch with another drop's pictures account", c.send(&[ix], &[]), "InvalidSeeds");
    let mut ix = add_pictures_ix(&c, &d, &payer, 1, &d.pictures[1..2]);
    ix.accounts[2] = AccountMeta::new_readonly(pictures_address(&c, &d), false);
    r.refused_with("a batch with the pictures account not writable", c.send(&[ix], &[]), "InvalidAccountData");
    let plain = opened(&mut c, 6, 0, "Plain #", "p/");
    let mut ix = add_pictures_ix(&c, &plain, &payer, 0, &d.pictures[..1]);
    ix.accounts[2] = AccountMeta::new(pictures_address(&c, &d), false);
    r.refused_with("a batch for a drop that has no pictures", c.send(&[ix], &[]), "InvalidArgument");
    // the wallet the opening recorded, when it is not the fee payer: it must sign
    let (mut e, ekey) = prepare(&mut c, 6, 0, "", "e/");
    e.pictures = rgb();
    e.payer = opener.pubkey();
    let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
    let ixs = [create_account_ix(&c.payer.pubkey(), &e.key, rent, DROP_SIZE as u64, &c.program), create_pictures_ix(&c, &e, 3), open_ix(&c, &e)];
    let res = c.send(&ixs, &[&ekey, &opener]);
    r.check("a drop of pictures whose payer is another wallet opens, and records that wallet", res.is_ok() && pictures_state(&c, &e).loader == opener.pubkey(), res.err().unwrap_or_default());
    let mut ix = add_pictures_ix(&c, &e, &opener.pubkey(), 0, &e.pictures);
    ix.accounts[0].is_signer = false;
    r.refused_with("a batch from that wallet without its signature", c.send(&[ix], &[]), "MissingRequiredSignature");
    let ix = add_pictures_ix(&c, &e, &opener.pubkey(), 0, &e.pictures);
    let res = c.send(&[ix], &[&opener]);
    r.check("and with it: all three in one batch", res.is_ok() && pictures_state(&c, &e).loaded == 3, res.err().unwrap_or_default());
    r.check("none of the refused batches changed the pictures account", pictures_state(&c, &d).loaded == 1 && pictures_state(&c, &d).sum == 1, String::new());

    let res = c.send(&[add_pictures_ix(&c, &d, &payer, 1, &d.pictures[1..])], &[]);
    let st = pictures_state(&c, &d);
    r.check(
        "the last batch, of the other two: their supplies with the first come to the cap",
        res.is_ok() && st.loaded == 3 && st.sum == 6 && st.pics.iter().map(|p| (p.0.clone(), p.1, p.2)).collect::<Vec<_>>() == vec![("Red".into(), 1, 0), ("Green".into(), 2, 0), ("Blue".into(), 3, 0)],
        res.err().unwrap_or_default(),
    );
    attempt(&mut c, r, "once all are in, another batch", "InvalidArgument", add_pictures_data(3, &[pic("Gray", 1)]));
    attempt(&mut c, r, "or the same last batch again", "InvalidArgument", add_pictures_data(1, &[pic("Green", 2), pic("Blue", 3)]));
    attempt(&mut c, r, "or the first again", "InvalidArgument", add_pictures_data(0, &[pic("Rose", 1)]));

    println!("--- random pictures: what an opening refuses");
    let refuse = |c: &mut Chain, r: &mut Report, what: &str, error: &str, n: usize, cap: u64, change: &dyn Fn(&Chain, &Drop, &mut Vec<Instruction>)| {
        let (mut e, ekey) = prepare(c, cap, 0, "", "x/");
        e.pictures = (0..n).map(|i| (format!("P{i}"), 1)).collect();
        let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
        let mut ixs = vec![create_account_ix(&c.payer.pubkey(), &e.key, rent, DROP_SIZE as u64, &c.program), create_pictures_ix(c, &e, n), open_ix(c, &e)];
        change(c, &e, &mut ixs);
        r.refused_with(what, c.send(&ixs, &[&ekey]), error);
    };
    refuse(&mut c, r, "an opening of pictures without its pictures account", "NotEnoughAccountKeys", 3, 6, &|_, _, ixs| {
        ixs[2].accounts.pop();
    });
    refuse(&mut c, r, "an opening of 101 pictures", "InvalidArgument", 101, 200, &|_, _, _| ());
    refuse(&mut c, r, "an opening of more pictures than its cap", "InvalidArgument", 3, 2, &|_, _, _| ());
    refuse(&mut c, r, "an opening whose pictures account is of the size for another number of pictures", "InvalidAccountData", 3, 6, &|c, e, ixs| {
        ixs[1] = create_pictures_ix(c, e, 4);
    });
    refuse(&mut c, r, "an opening whose pictures account was never made", "IllegalOwner", 3, 6, &|_, _, ixs| {
        ixs.remove(1);
    });
    let stray = Keypair::new();
    let rent3 = c.svm.minimum_balance_for_rent_exemption(pictures_size(3));
    c.svm.set_account(stray.pubkey(), Account { lamports: rent3, data: vec![0; pictures_size(3)], owner: c.program, ..Default::default() }).unwrap();
    let stray = stray.pubkey();
    refuse(&mut c, r, "an opening whose pictures account is one of the program's at another address", "InvalidSeeds", 3, 6, &|_, _, ixs| {
        *ixs[2].accounts.last_mut().unwrap() = AccountMeta::new(stray, false);
    });
    let theirs = pictures_address(&c, &other);
    refuse(&mut c, r, "an opening with another drop's pictures account", "AccountAlreadyInitialized", 3, 6, &|_, _, ixs| {
        *ixs[2].accounts.last_mut().unwrap() = AccountMeta::new(theirs, false);
    });
    refuse(&mut c, r, "an opening with no pictures and a seventh account", "NotEnoughAccountKeys", 3, 6, &|_, _, ixs| {
        ixs[2].data[345] = 0;
    });

    println!("--- random pictures: three pictures, 1, 2 and 3 of them, sold out");
    let price = SOL / 100;
    let t0 = c.balance(&d.treasury);
    let mut names = vec![];
    let mut fair = true;
    for k in [1usize, 2, 3] {
        let want = expected_draws(&c, &d, k);
        let before = counts(&c, &d).0;
        let res = claim_k(&mut c, &d, &buyer, k);
        let got: Vec<Option<Asset>> = res.as_ref().map(|(a, _)| a.iter().map(|x| read_asset(&c, x)).collect()).unwrap_or_default();
        for (j, a) in got.iter().enumerate() {
            let i = want[j];
            let n = before + 1 + j as u64;
            let expect = Asset { owner: buyer.pubkey(), collection: d.collection, name: format!("{} #{n}", d.pictures[i].0), uri: format!("ar://pics/{i}.json") };
            fair &= a.as_ref() == Some(&expect);
            names.push(a.as_ref().map(|a| a.name.clone()).unwrap_or_default());
        }
        fair &= res.is_ok() && got.len() == k;
        if k == 1 {
            r.check("a claim of one goes through", res.is_ok(), res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()));
        }
    }
    let st = pictures_state(&c, &d);
    r.check(
        "claims of 1, 2 and 3 sell it out: each NFT is its drawn picture's name and its number, at the prefix, its picture's number and .json, as read back from Core",
        fair,
        names.join(", "),
    );
    r.check("each picture has minted exactly its supply: 1, 2 and 3", st.pics.iter().map(|p| p.2).collect::<Vec<_>>() == vec![1, 2, 3], format!("{:?}", st.pics));
    let by_name = |p: &str| names.iter().filter(|n| n.starts_with(&format!("{p} #"))).count();
    r.check("and the NFTs are so named: one Red, two Green, three Blue", (by_name("Red"), by_name("Green"), by_name("Blue")) == (1, 2, 3), String::new());
    r.check("the drop counts six minted and six prices, the treasury has them, and the collection counts six", counts(&c, &d) == (6, 6 * price) && c.balance(&d.treasury) - t0 == 6 * price && collection_counts(&c, &d.collection) == (6, 6), String::new());
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a seventh claim", res, "Custom(6001)");
    r.check("the drop's account is 560 bytes still, and its pictures account no longer than it was", c.data(&d.key).len() == DROP_SIZE && c.data(&pictures_address(&c, &d)).len() == pictures_size(3), String::new());

    println!("--- random pictures: what a claim refuses");
    let d = opened_pictures(&mut c, 30, SOL / 100, "ar://more/", (0..5).map(|i| (format!("Pic{i}"), 6)).collect());
    let twin = opened_pictures(&mut c, 30, SOL / 100, "ar://more/", (0..5).map(|i| (format!("Pic{i}"), 6)).collect());
    let relay = Address::new_unique();
    c.svm.add_program(relay, relay_so).expect("the relay does not load");
    let attempt = |c: &mut Chain, r: &mut Report, what: &str, error: &str, change: &dyn Fn(&mut Vec<Instruction>)| {
        let asset = Keypair::new();
        let mut ixs = vec![claim_ix_for(c, &d, &buyer.pubkey(), &asset.pubkey())];
        change(&mut ixs);
        r.refused_with(what, c.send(&ixs, &[&buyer, &asset]), error);
    };
    attempt(&mut c, r, "a claim without its three accounts for the pictures", "NotEnoughAccountKeys", &|ixs| ixs[0].accounts.truncate(8));
    attempt(&mut c, r, "a claim without the Instructions sysvar", "NotEnoughAccountKeys", &|ixs| ixs[0].accounts.truncate(10));
    attempt(&mut c, r, "a claim with the Clock sysvar in SlotHashes' place", "InvalidArgument", &|ixs| {
        ixs[0].accounts[9] = AccountMeta::new_readonly(address!("SysvarC1ock11111111111111111111111111111111"), false)
    });
    let fake = Keypair::new().pubkey();
    let mut fake_hashes = c.svm.get_account(&SLOT_HASHES).unwrap();
    fake_hashes.owner = SYSTEM;
    c.svm.set_account(fake, fake_hashes).unwrap();
    attempt(&mut c, r, "a claim with an account holding the same bytes as SlotHashes in its place", "InvalidArgument", &|ixs| ixs[0].accounts[9] = AccountMeta::new_readonly(fake, false));
    attempt(&mut c, r, "a claim with the Clock sysvar in Instructions' place", "InvalidArgument", &|ixs| {
        ixs[0].accounts[10] = AccountMeta::new_readonly(address!("SysvarC1ock11111111111111111111111111111111"), false)
    });
    attempt(&mut c, r, "a claim with the two sysvars the other way round", "InvalidArgument", &|ixs| ixs[0].accounts.swap(9, 10));
    let theirs = pictures_address(&c, &twin);
    attempt(&mut c, r, "a claim with another drop's pictures account, of as many pictures", "InvalidSeeds", &|ixs| ixs[0].accounts[8] = AccountMeta::new(theirs, false));
    let theirs = pictures_address(&c, &other);
    attempt(&mut c, r, "a claim with another drop's pictures account, of fewer pictures", "InvalidAccountData", &|ixs| ixs[0].accounts[8] = AccountMeta::new(theirs, false));
    attempt(&mut c, r, "a claim with its pictures account not writable", "InvalidAccountData", &|ixs| ixs[0].accounts[8].is_writable = false);
    attempt(&mut c, r, "a claim with another program's instruction after it in its transaction", "InstructionError(0, Custom(6010))", &|ixs| {
        ixs.push(Instruction { program_id: MEMO, accounts: vec![], data: b"hi".to_vec() })
    });
    attempt(&mut c, r, "a claim with another program's instruction before it", "InstructionError(1, Custom(6010))", &|ixs| {
        ixs.insert(0, Instruction { program_id: MEMO, accounts: vec![], data: b"hi".to_vec() })
    });
    attempt(&mut c, r, "a claim with an SPL Token instruction after it", "InstructionError(0, Custom(6010))", &|ixs| {
        ixs.push(Instruction { program_id: TOKEN, accounts: vec![AccountMeta::new(fake, false)], data: vec![17] })
    });
    attempt(&mut c, r, "a claim called by another program", "Custom(6010)", &|ixs| {
        let mut call = ixs[0].clone();
        call.program_id = relay;
        call.accounts.insert(0, AccountMeta::new_readonly(ixs[0].program_id, false));
        ixs[0] = call;
    });
    r.check("none of those was counted, and no picture", counts(&c, &d).0 == 0 && pictures_state(&c, &d).pics.iter().all(|p| p.2 == 0), String::new());
    // what may share the transaction: Compute Budget, the System program, and this program
    let asset = Keypair::new();
    let ixs = vec![
        Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [vec![2], 400_000u32.to_le_bytes().to_vec()].concat() },
        Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(buyer.pubkey(), true), AccountMeta::new(c.payer.pubkey(), false)], data: [vec![2, 0, 0, 0], 1000u64.to_le_bytes().to_vec()].concat() },
        claim_ix_for(&c, &d, &buyer.pubkey(), &asset.pubkey()),
    ];
    let res = c.send(&ixs, &[&buyer, &asset]);
    r.check("a claim with Compute Budget's instruction and a System program transfer in its transaction goes through", res.is_ok() && counts(&c, &d).0 == 1, res.err().unwrap_or_default());
    let (a1, a2) = (Keypair::new(), Keypair::new());
    let ixs = vec![claim_ix_for(&c, &d, &buyer.pubkey(), &a1.pubkey()), claim_ix_for(&c, &d, &buyer.pubkey(), &a2.pubkey())];
    let res = c.send(&ixs, &[&buyer, &a1, &a2]);
    r.check("and so do two claims in one transaction, the second of them instruction 1", res.is_ok() && counts(&c, &d).0 == 3, res.err().unwrap_or_default());

    println!("--- random pictures: draws within each picture's supply");
    // ten pictures, 1 to 10 of each, claimed out at random, the slot hash changing as it does
    let mut c = Chain::new(drop_so, core_so);
    let buyers: Vec<Keypair> = (0..3).map(|_| c.funded(100 * SOL)).collect();
    let pictures: Vec<(String, u32)> = (1..=10).map(|i| (format!("Card {i}"), i)).collect();
    let d = opened_pictures(&mut c, 55, 0, "https://cards.example/", pictures);
    let mut rng = Rng(0x5EED_CA2D);
    let (mut within, mut as_drawn, mut claims, mut five, mut mixed) = (true, true, 0, 0, 0);
    let mut cu1 = vec![];
    let mut cu5 = vec![];
    while counts(&c, &d).0 < 55 {
        let mut h = [0u8; 32];
        for b in h.iter_mut() {
            *b = rng.below(256) as u8;
        }
        set_slot_hash(&mut c, 100 + claims, h);
        let left = 55 - counts(&c, &d).0 as usize;
        let k = (1 + rng.below(5) as usize).min(left);
        let want = expected_draws(&c, &d, k);
        let before = counts(&c, &d).0;
        let res = claim_k(&mut c, &d, &buyers[rng.below(3) as usize], k);
        claims += 1;
        match &res {
            Ok((assets, cu)) => {
                if k == 1 {
                    cu1.push(*cu);
                }
                if k == 5 {
                    cu5.push(*cu);
                    five += 1;
                    if want.iter().any(|i| *i != want[0]) {
                        mixed += 1;
                    }
                }
                for (j, a) in assets.iter().enumerate() {
                    let i = want[j];
                    let asset = read_asset(&c, a);
                    as_drawn &= asset.map(|a| a.name == format!("Card {} #{}", i + 1, before + 1 + j as u64) && a.uri == format!("https://cards.example/{i}.json")) == Some(true);
                }
            }
            Err(_) => as_drawn = false,
        }
        within &= pictures_state(&c, &d).pics.iter().all(|p| p.2 <= p.1);
        if claims > 200 {
            break;
        }
    }
    let st = pictures_state(&c, &d);
    r.check("after every claim, no picture has minted more than its supply", within, format!("{claims} claims"));
    r.check("every NFT is the picture the draw says, named and numbered as it should be", as_drawn, String::new());
    r.check("sold out, each picture has minted exactly its supply, 1 to 10", counts(&c, &d).0 == 55 && st.pics.iter().all(|p| p.2 == p.1), format!("{:?}", st.pics.iter().map(|p| p.2).collect::<Vec<_>>()));
    r.check(
        "each NFT of a claim of several is drawn on its own: claims of five with more than one picture among them",
        mixed >= 1,
        format!("{mixed} of {five} claims of five"),
    );
    let res = claim(&mut c, &d, &buyers[0]);
    r.refused_with("and the next claim", res, "Custom(6001)");
    let avg = |v: &[u64]| if v.is_empty() { 0 } else { v.iter().sum::<u64>() / v.len() as u64 };
    println!("      compute units on a drop of ten pictures: a claim of one {} on average ({:?}), of five {} ({:?})", avg(&cu1), cu1, avg(&cu5), cu5);

    println!("--- random pictures: a hundred pictures, 25 to a batch");
    // each name 32 bytes: its number, then as many two-byte characters as fit, and an "e" if one byte is left
    let name32 = |i: usize| {
        let n = i.to_string();
        format!("{n}{}{}", "é".repeat((32 - n.len()) / 2), if n.len() % 2 == 1 { "e" } else { "" })
    };
    let names: Vec<(String, u32)> = (0..100).map(|i| (name32(i), 1 + (i % 3) as u32)).collect();
    let cap: u64 = names.iter().map(|p| p.1 as u64).sum();
    let (mut d, key) = prepare(&mut c, cap, 0, "", &"u".repeat(128));
    d.pictures = names;
    let res = open(&mut c, &d, &key);
    r.check("a drop of 100 pictures opens", res.is_ok(), res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e));
    let sizes: Vec<usize> = d.pictures.chunks(25).enumerate().map(|(k, b)| tx_size(&[add_pictures_ix(&c, &d, &d.payer, 25 * k, b)], &d.payer)).collect();
    let longest: Vec<(String, u32)> = (0..25).map(|_| ("é".repeat(16), u32::MAX)).collect();
    let most = tx_size(&[add_pictures_ix(&c, &d, &d.payer, 0, &longest)], &d.payer);
    let res = load_pictures(&mut c, &d);
    r.check(
        "its pictures added in four batches of 25, each name 32 bytes of characters of two bytes",
        res.is_ok() && pictures_state(&c, &d).loaded == 100 && pictures_state(&c, &d).pics.iter().enumerate().all(|(i, p)| p.0 == name32(i) && p.0.len() == 32),
        format!("{} CU each; transactions of {sizes:?} bytes; with 25 names of 32 bytes and the largest supplies, {most} bytes of 1232", res.as_ref().map(|v| format!("{v:?}")).unwrap_or_else(|e| e.clone())),
    );
    r.check("a batch of 25 pictures with the longest names fits in a transaction", most <= 1232, format!("{most} bytes"));
    // the last picture drawn: the walk goes through all hundred
    let mut seen = std::collections::HashSet::new();
    let (mut matched, mut worst, mut first) = (0, 0, 0);
    for n in 0..20u64 {
        set_slot_hash(&mut c, 5000 + n, [n as u8; 32]);
        let want = expected_draws(&c, &d, 1)[0];
        let number = counts(&c, &d).0 + 1;
        let res = claim_k(&mut c, &d, &buyers[0], 1);
        if let Ok((a, cu)) = &res {
            let asset = read_asset(&c, &a[0]);
            if asset.map(|x| x.name == format!("{} #{number}", name32(want)) && x.uri == format!("{}{want}.json", "u".repeat(128))) == Some(true) {
                matched += 1;
                seen.insert(want);
            }
            if want >= 90 {
                worst = worst.max(*cu);
            }
            if want < 10 {
                first = first.max(*cu);
            }
        }
    }
    r.check(
        "twenty claims on it, each the picture drawn, its name 32 bytes and \" #\" and the number, its URI 128 bytes and the picture's number",
        matched == 20,
        format!("{} different pictures among them; a claim whose draw went past picture 90 took {worst} CU, one that stopped within the first ten {first} CU", seen.len()),
    );

    println!("--- random pictures: with a split, phases and a limit");
    let mut c = Chain::new(drop_so, core_so);
    let t = 1_900_000_000;
    c.set_time(t);
    set_slot_hash(&mut c, 9, [3; 32]);
    let ann = c.funded(10 * SOL);
    let bob = c.funded(10 * SOL);
    let partners: Vec<Keypair> = (0..2).map(|_| c.funded(SOL)).collect();
    let (mut d, key) = prepare(&mut c, 6, SOL / 100, "", "ar://split/");
    d.pictures = vec![("Sun".into(), 2), ("Moon".into(), 2), ("Star".into(), 2)];
    d.others = vec![(partners[0].pubkey(), 30), (partners[1].pubkey(), 20)];
    d.phases = vec![(t + 100, 2 * SOL / 100, vec![])];
    d.limit = 3;
    d.list = vec![ann.pubkey()];
    open(&mut c, &d, &key).expect("the drop does not open");
    load_pictures(&mut c, &d).expect("the pictures");
    let bal = |c: &Chain| [c.balance(&d.treasury), c.balance(&partners[0].pubkey()), c.balance(&partners[1].pubkey())];
    let b0 = bal(&c);
    let res = claim_k(&mut c, &d, &bob, 1);
    r.refused_with("in the first phase, a wallet not on its list", res, "Custom(6006)");
    let res = claim_k(&mut c, &d, &ann, 2);
    let b1 = bal(&c);
    r.check(
        "the listed wallet claims two in the first phase, with its receipt made in the same transaction: each split 50, 30 and 20",
        res.is_ok() && receipt_count(&c, &d, &ann.pubkey()) == 2 && b1[0] - b0[0] == 2 * SOL / 200 && b1[1] - b0[1] == 2 * 3 * SOL / 1000 && b1[2] - b0[2] == 2 * 2 * SOL / 1000,
        res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()),
    );
    c.set_time(t + 100);
    let res = claim_k(&mut c, &d, &ann, 2);
    r.refused_with("in the second phase, two more for it is over its limit of three", res, "Custom(6002)");
    let res = claim_k(&mut c, &d, &ann, 1);
    let b2 = bal(&c);
    r.check("one more goes through, at the second phase's price", res.is_ok() && receipt_count(&c, &d, &ann.pubkey()) == 3 && b2[0] - b1[0] == SOL / 100, res.err().unwrap_or_default());
    let res = claim_k(&mut c, &d, &bob, 3);
    let st = pictures_state(&c, &d);
    r.check(
        "another wallet claims the last three: sold out, two of each picture",
        res.is_ok() && counts(&c, &d) == (6, 2 * SOL / 100 + 4 * 2 * SOL / 100) && st.pics.iter().all(|p| p.2 == 2),
        res.err().unwrap_or_default(),
    );

    println!("--- random pictures: the largest claim");
    let mut c = Chain::new(drop_so, core_so);
    set_slot_hash(&mut c, 77, [9; 32]);
    let buyer = c.funded(10 * SOL);
    let others: Vec<Keypair> = (0..3).map(|_| c.funded(SOL)).collect();
    let (mut d, key) = prepare(&mut c, 100, SOL / 100, "", "ar://big/");
    d.pictures = (0..20).map(|i| (format!("Big {i}"), 5)).collect();
    d.others = others.iter().map(|o| (o.pubkey(), 10)).collect();
    d.limit = 10;
    open(&mut c, &d, &key).expect("the drop does not open");
    load_pictures(&mut c, &d).expect("the pictures");
    c.send(&[create_receipt_ix(&c, &d, &buyer.pubkey(), 8)], &[&buyer]).expect("the receipt");
    let assets: Vec<Address> = (0..5).map(|_| Keypair::new().pubkey()).collect();
    let mut ix = claim_ix_for(&c, &d, &buyer.pubkey(), &assets[0]);
    for a in &assets[1..] {
        ix.accounts.push(AccountMeta::new(*a, true));
    }
    let plain = tx_size(&[ix.clone()], &buyer.pubkey());
    let with_proof = |k: usize| {
        let mut ix = ix.clone();
        ix.data = claim_data(0, &vec![[0u8; 32]; k]);
        tx_size(&[ix], &buyer.pubkey())
    };
    let fits = (0..=32).filter(|k| with_proof(*k) <= 1232).max().unwrap_or(0);
    r.check(
        "a claim of five on a drop of pictures with four treasuries and a limit, paid for by its buyer, fits in a transaction",
        plain <= 1232,
        format!("{} accounts, {plain} bytes of 1232; with an allowlist proof of k hashes, {} bytes for k = 1, {} for k = 4, {} for k = 5: it fits with up to {fits}", ix.accounts.len(), with_proof(1), with_proof(4), with_proof(5)),
    );
    let first_claim = tx_size(&[create_receipt_ix(&c, &d, &buyer.pubkey(), 8), ix.clone()], &buyer.pubkey());
    r.check(
        "and so does the wallet's first, with its receipt made in the same transaction",
        first_claim <= 1232,
        format!("{first_claim} bytes"),
    );
    let res = claim_k(&mut c, &d, &buyer, 5);
    r.check("and it goes through", res.is_ok() && counts(&c, &d).0 == 5, res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e));
    let res = claim_k(&mut c, &d, &buyer, 1);
    r.check("a claim of one on it", res.is_ok() && counts(&c, &d).0 == 6, res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e));
    // the same drop with no pictures, for the cost of the pictures
    let (mut p, key) = prepare(&mut c, 100, SOL / 100, "Big #", "ar://big/");
    p.others = d.others.clone();
    p.limit = 10;
    open(&mut c, &p, &key).expect("the drop does not open");
    c.send(&[create_receipt_ix(&c, &p, &buyer.pubkey(), 8)], &[&buyer]).expect("the receipt");
    let five = claim_k(&mut c, &p, &buyer, 5).map(|(_, cu)| cu);
    let one = claim_k(&mut c, &p, &buyer, 1).map(|(_, cu)| cu);
    r.check("the same claims on the same drop with no pictures", five.is_ok() && one.is_ok(), format!("{five:?} CU for five, {one:?} for one"));
}

// ---------------------------------------------------------------- pack drops

/// OpenPack: the holder opens the pack at `pack`, its cards made at the new assets `cards`.
fn open_pack_ix(c: &Chain, d: &Drop, holder: &Address, pack: &Address, cards: &[Address]) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new(*holder, true),
        AccountMeta::new_readonly(d.key, false),
        AccountMeta::new_readonly(d.auth, false),
        AccountMeta::new(d.collection, false),
        AccountMeta::new(*pack, false),
        AccountMeta::new_readonly(SYSTEM, false),
        AccountMeta::new_readonly(CORE, false),
        AccountMeta::new(pictures_address(c, d), false),
        AccountMeta::new_readonly(SLOT_HASHES, false),
        AccountMeta::new_readonly(INSTRUCTIONS, false),
    ];
    for a in cards {
        accounts.push(AccountMeta::new(*a, true));
    }
    Instruction { program_id: c.program, accounts, data: vec![4] }
}

/// Opens a pack as its holder would: as many new keypairs as the drop's packs have cards. The cards'
/// addresses and the compute units.
fn open_pack(c: &mut Chain, d: &Drop, holder: &Keypair, pack: &Address) -> Result<(Vec<Address>, u64), String> {
    let cards: Vec<Keypair> = (0..d.cards).map(|_| Keypair::new()).collect();
    let keys: Vec<Address> = cards.iter().map(|k| k.pubkey()).collect();
    let ix = open_pack_ix(c, d, &holder.pubkey(), pack, &keys);
    let mut signers: Vec<&Keypair> = vec![holder];
    signers.extend(cards.iter());
    c.send(&[ix], &signers).map(|cu| (keys, cu))
}

/// The designs the next pack opened should draw, worked out here as the program is meant to: for each
/// card, the SHA-256 of the most recent slot hash, the drop's address and the count of cards minted
/// before it (the packs opened times the cards per pack, and those of this pack before it), modulo the
/// cards left, and the design that falls in, by what each has left.
fn expected_cards(c: &Chain, d: &Drop) -> Vec<usize> {
    let hash = slot_hash(c);
    let st = pictures_state(c, d);
    let mut count = st.opened * d.cards as u64;
    let mut left: Vec<u64> = st.pics.iter().map(|(_, s, m)| (*s - *m) as u64).collect();
    let mut out = vec![];
    for _ in 0..d.cards {
        let h = solana_sha256_hasher::hashv(&[&hash, d.key.as_ref(), &count.to_le_bytes()]).to_bytes();
        let mut x = u64::from_le_bytes(h[..8].try_into().unwrap()) % (st.sum - count);
        let mut i = 0;
        while x >= left[i] {
            x -= left[i];
            i += 1;
        }
        left[i] -= 1;
        count += 1;
        out.push(i);
    }
    out
}

/// A drop of packs, opened and with all its designs added.
fn opened_packs(c: &mut Chain, packs: u64, cards: u8, price: u64, name: &str, uri: &str, designs: Vec<(String, u32)>) -> Drop {
    let (mut d, key) = prepare(c, packs, price, name, uri);
    d.pictures = designs;
    d.cards = cards;
    d.creator = Address::default();
    open(c, &d, &key).expect("the drop of packs does not open");
    load_pictures(c, &d).expect("the designs are not added");
    d
}

/// Core's TransferV1 of an asset in a collection, by its owner.
fn core_transfer_ix(asset: &Address, collection: &Address, owner: &Address, to: &Address) -> Instruction {
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*asset, false),
            AccountMeta::new_readonly(*collection, false),
            AccountMeta::new(*owner, true),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(*to, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data: vec![14, 0],
    }
}

/// Core's BurnV1 of an asset in a collection, by its owner, sent directly.
fn core_burn_ix(asset: &Address, collection: &Address, owner: &Address) -> Instruction {
    Instruction {
        program_id: CORE,
        accounts: vec![
            AccountMeta::new(*asset, false),
            AccountMeta::new(*collection, false),
            AccountMeta::new(*owner, true),
            AccountMeta::new_readonly(CORE, false),
            AccountMeta::new_readonly(SYSTEM, false),
            AccountMeta::new_readonly(CORE, false),
        ],
        data: vec![12, 0],
    }
}

/// Drops of packs: their openings, their designs, their claims, opening packs, and handing back.
fn pack_drops(r: &mut Report, drop_so: &[u8], core_so: &[u8], relay_so: &[u8]) {
    println!("--- pack drops: openings");
    let mut c = Chain::new(drop_so, core_so);
    set_slot_hash(&mut c, 11, [5; 32]);
    let buyer = c.funded(100 * SOL);
    let designs = || vec![("Ace".to_string(), 5), ("King".to_string(), 4), ("Queen".to_string(), 3)];
    let (mut d, key) = prepare(&mut c, 4, SOL / 100, "Pack #", "ar://packs/");
    d.pictures = designs();
    d.cards = 3;
    d.creator = Address::default();
    let res = open(&mut c, &d, &key);
    let st = pictures_state(&c, &d);
    r.check(
        "a drop of 4 packs of 3 cards opens: it records 3 cards a pack and 3 designs, none added, none opened",
        res.is_ok() && c.data(&d.key)[554] == 3 && c.data(&d.key)[553] == 3 && st.count == 3 && st.loaded == 0 && st.opened == 0,
        res.map(|cu| format!("{cu} CU")).unwrap_or_else(|e| e),
    );
    let refuse = |c: &mut Chain, r: &mut Report, what: &str, cap: u64, cards: u8, n: usize| {
        let (mut e, ekey) = prepare(c, cap, 0, "P #", "p/");
        e.pictures = (0..n).map(|i| (format!("D{i}"), 1)).collect();
        e.cards = cards;
        e.creator = Address::default();
        r.refused_with(what, open(c, &e, &ekey), "InvalidArgument");
    };
    refuse(&mut c, r, "an opening of packs of 6 cards", 4, 6, 3);
    refuse(&mut c, r, "an opening of packs of 255 cards", 4, 255, 3);
    refuse(&mut c, r, "an opening of packs with no designs", 4, 2, 0);
    refuse(&mut c, r, "an opening of packs of 2 cards, 1 pack, with 3 designs: more designs than cards", 1, 2, 3);
    let most = u32::MAX as u64 / 6;
    refuse(&mut c, r, "an opening of packs of 5 whose packs and cards Core could not count in 32 bits", most + 1, 5, 1);
    let (mut e, ekey) = prepare(&mut c, most, 0, "P #", "p/");
    e.pictures = vec![("D".into(), 1)];
    e.cards = 5;
    e.creator = Address::default();
    let res = open(&mut c, &e, &ekey);
    r.check("and one of as many as Core can count opens", res.is_ok(), res.err().unwrap_or_default());
    let (mut e, ekey) = prepare(&mut c, 1, 0, "P #", "p/");
    e.pictures = (0..5).map(|i| (format!("D{i}"), 1)).collect();
    e.cards = 5;
    e.creator = Address::default();
    let res = open(&mut c, &e, &ekey);
    r.check("an opening of one pack of 5 cards with 5 designs, more designs than packs, opens", res.is_ok(), res.err().unwrap_or_default());
    let (mut e, ekey) = prepare(&mut c, 4, 0, "P #", "p/");
    e.pictures = designs();
    e.cards = 3;
    e.creator = c.payer.pubkey();
    r.refused_with("an opening of packs that names a creator: a drop of packs never hands its collection back", open(&mut c, &e, &ekey), "InvalidArgument");
    e.cards = 0;
    e.pictures = vec![("Ace".into(), 4)];
    let res = open(&mut c, &e, &ekey);
    r.check("and the same opening with no packs, the same creator, opens", res.is_ok(), res.err().unwrap_or_default());
    r.check("the drop of packs records no creator: 32 zeros", c.data(&d.key)[288..320] == [0u8; 32], String::new());

    println!("--- pack drops: the designs");
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim of a pack before any design is added", res, "Custom(6009)");
    let payer = c.payer.pubkey();
    let pic = |n: &str, s: u32| (n.as_bytes().to_vec(), s);
    let attempt = |c: &mut Chain, r: &mut Report, what: &str, data: Vec<u8>| {
        let mut ix = add_pictures_ix(c, &d, &payer, 0, &[]);
        ix.data = data;
        r.refused_with(what, c.send(&[ix], &[]), "InvalidArgument");
    };
    attempt(&mut c, r, "a last batch whose supplies come to the cap, 4, and not the cap times the cards, 12", add_pictures_data(0, &[pic("Ace", 2), pic("King", 1), pic("Queen", 1)]));
    attempt(&mut c, r, "a last batch whose supplies come to 11", add_pictures_data(0, &[pic("Ace", 5), pic("King", 4), pic("Queen", 2)]));
    attempt(&mut c, r, "a batch whose supplies come to 13", add_pictures_data(0, &[pic("Ace", 13)]));
    let res = c.send(&[add_pictures_ix(&c, &d, &payer, 0, &d.pictures[..1])], &[]);
    r.check("a first batch of one design, of 5", res.is_ok(), res.err().unwrap_or_default());
    let res = claim(&mut c, &d, &buyer);
    r.refused_with("a claim of a pack with one of the three designs added", res, "Custom(6009)");
    let res = c.send(&[add_pictures_ix(&c, &d, &payer, 1, &d.pictures[1..])], &[]);
    let st = pictures_state(&c, &d);
    r.check("the last batch brings the supplies to 12, the cap times the cards per pack", res.is_ok() && st.loaded == 3 && st.sum == 12, res.err().unwrap_or_default());

    println!("--- pack drops: claiming packs");
    let t0 = c.balance(&d.treasury);
    let res = claim(&mut c, &d, &buyer);
    let pack1 = res.as_ref().map(|(a, _)| *a).unwrap_or_default();
    r.check(
        "a claim of one pack: \"Pack #1\", at the URI prefix and pack.json, the buyer's, in the drop's collection",
        read_asset(&c, &pack1) == Some(Asset { owner: buyer.pubkey(), collection: d.collection, name: "Pack #1".into(), uri: "ar://packs/pack.json".into() }),
        res.map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e),
    );
    r.check(
        "the drop counts one pack minted and its price, the treasury has it, the collection counts one, and no card is drawn",
        counts(&c, &d) == (1, SOL / 100) && c.balance(&d.treasury) - t0 == SOL / 100 && collection_counts(&c, &d.collection) == (1, 1) && pictures_state(&c, &d).pics.iter().all(|p| p.2 == 0),
        String::new(),
    );
    let attempt = |c: &mut Chain, r: &mut Report, what: &str, error: &str, change: &dyn Fn(&mut Vec<Instruction>)| {
        let asset = Keypair::new();
        let mut ixs = vec![claim_ix_for(c, &d, &buyer.pubkey(), &asset.pubkey())];
        change(&mut ixs);
        r.refused_with(what, c.send(&ixs, &[&buyer, &asset]), error);
    };
    attempt(&mut c, r, "a claim of a pack without the pictures account", "NotEnoughAccountKeys", &|ixs| ixs[0].accounts.truncate(8));
    let other = opened_packs(&mut c, 4, 3, 0, "Pack #", "ar://packs/", designs());
    let theirs = pictures_address(&c, &other);
    attempt(&mut c, r, "a claim of a pack with another drop's pictures account", "InvalidSeeds", &|ixs| ixs[0].accounts[8] = AccountMeta::new_readonly(theirs, false));
    // what a claim of packs may share its transaction with: anything, since it draws nothing
    let asset = Keypair::new();
    let ixs = vec![claim_ix_for(&c, &d, &buyer.pubkey(), &asset.pubkey()), Instruction { program_id: MEMO, accounts: vec![], data: b"hi".to_vec() }];
    let res = c.send(&ixs, &[&buyer, &asset]);
    let pack2 = asset.pubkey();
    r.check("a claim of a pack with another program's instruction in its transaction goes through: nothing is drawn", res.is_ok() && counts(&c, &d).0 == 2, res.err().unwrap_or_default());
    let res = claim_k(&mut c, &d, &buyer, 2);
    let more = res.as_ref().map(|(a, _)| a.clone()).unwrap_or_default();
    let names: Vec<String> = more.iter().filter_map(|a| read_asset(&c, a)).map(|a| a.name).collect();
    r.check("a claim of two packs: \"Pack #3\" and \"Pack #4\", and the drop is sold out", names == vec!["Pack #3", "Pack #4"] && counts(&c, &d).0 == 4, names.join(", "));
    r.refused_with("a fifth pack", claim(&mut c, &d, &buyer), "Custom(6001)");

    println!("--- pack drops: opening a pack");
    let want = expected_cards(&c, &d);
    let before = c.balance(&buyer.pubkey());
    let pack_lamports = c.balance(&pack1);
    let pack_len = c.data(&pack1).len();
    let res = open_pack(&mut c, &d, &buyer, &pack1);
    let cards = res.as_ref().map(|(a, _)| a.clone()).unwrap_or_default();
    let got: Vec<Option<Asset>> = cards.iter().map(|a| read_asset(&c, a)).collect();
    let expect: Vec<Option<Asset>> = want
        .iter()
        .enumerate()
        .map(|(j, i)| Some(Asset { owner: buyer.pubkey(), collection: d.collection, name: format!("{} #{}", d.pictures[*i].0, j + 1), uri: format!("ar://packs/{i}.json") }))
        .collect();
    r.check(
        "a pack opened: its three cards are the designs the draw says, named after them and numbered 1 to 3 in the drop, at the design's URI, the holder's",
        res.is_ok() && got == expect,
        format!("{}; {:?}", res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()), got.iter().map(|a| a.as_ref().map(|a| a.name.clone()).unwrap_or_default()).collect::<Vec<_>>()),
    );
    let rent1 = c.svm.minimum_balance_for_rent_exemption(1);
    let back = c.svm.minimum_balance_for_rent_exemption(pack_len) - rent1;
    r.check(
        "the pack is burned: Core's account of one byte, a 0, holding the rent of a byte and Core's fee",
        c.owner(&pack1) == CORE && c.data(&pack1) == vec![0] && c.balance(&pack1) == pack_lamports - back && read_asset(&c, &pack1).is_none(),
        format!("{} lamports, {:?}", c.balance(&pack1), c.data(&pack1)),
    );
    let card_cost: u64 = cards.iter().map(|a| c.balance(a)).sum();
    r.check(
        "the holder paid the cards' rent and Core's fees, and was sent back the rent of the pack's bytes but one",
        before + back - card_cost == c.balance(&buyer.pubkey()),
        format!("{back} lamports back, {card_cost} paid"),
    );
    let st = pictures_state(&c, &d);
    let mut by_design = vec![0u32; 3];
    for i in &want {
        by_design[*i] += 1;
    }
    r.check(
        "the collection has minted 4 packs and 3 cards and holds 6; the pictures account counts one pack opened and each card's design",
        collection_counts(&c, &d.collection) == (7, 6) && st.opened == 1 && st.pics.iter().map(|p| p.2).collect::<Vec<_>>() == by_design,
        format!("{:?}, {:?}", collection_counts(&c, &d.collection), st.pics),
    );
    r.check("the drop's own account is not changed by an opening: 4 packs minted", counts(&c, &d) == (4, 4 * SOL / 100), String::new());

    println!("--- pack drops: what an opening of a pack refuses");
    let stranger = c.funded(10 * SOL);
    let relay = Address::new_unique();
    c.svm.add_program(relay, relay_so).expect("the relay does not load");
    let attempt = |c: &mut Chain, r: &mut Report, what: &str, error: &str, holder: &Keypair, d: &Drop, pack: &Address, change: &dyn Fn(&mut Vec<Instruction>, &mut Vec<Keypair>)| {
        let mut cards: Vec<Keypair> = (0..d.cards).map(|_| Keypair::new()).collect();
        let keys: Vec<Address> = cards.iter().map(|k| k.pubkey()).collect();
        let mut ixs = vec![open_pack_ix(c, d, &holder.pubkey(), pack, &keys)];
        change(&mut ixs, &mut cards);
        let mut signers: Vec<&Keypair> = vec![holder];
        signers.extend(cards.iter());
        // only the keys the transaction asks a signature of
        signers.retain(|k| ixs.iter().any(|ix| ix.accounts.iter().any(|m| m.pubkey == k.pubkey() && m.is_signer)));
        r.refused_with(what, c.send(&ixs, &signers), error);
    };
    let none = |_: &mut Vec<Instruction>, _: &mut Vec<Keypair>| ();
    attempt(&mut c, r, "an opening by someone who does not hold the pack", "IllegalOwner", &stranger, &d, &pack2, &none);
    attempt(&mut c, r, "an opening of a card of the drop given as the pack", "Custom(6011)", &buyer, &d, &cards[0], &none);
    let theirs = claim(&mut c, &other, &buyer).expect("a pack of the other drop").0;
    attempt(&mut c, r, "an opening of another drop's pack, of the same name and URI, as this drop's", "Custom(6011)", &buyer, &d, &theirs, &none);
    attempt(&mut c, r, "an opening of the pack already opened, which is burned", "Custom(6011)", &buyer, &d, &pack1, &none);
    attempt(&mut c, r, "an opening with a wallet in the pack's place", "Custom(6011)", &buyer, &d, &stranger.pubkey(), &none);
    attempt(&mut c, r, "an opening with one card fewer than a pack has", "NotEnoughAccountKeys", &buyer, &d, &pack2, &|ixs, cards| {
        ixs[0].accounts.pop();
        cards.pop();
    });
    attempt(&mut c, r, "an opening with one card more", "NotEnoughAccountKeys", &buyer, &d, &pack2, &|ixs, cards| {
        let k = Keypair::new();
        ixs[0].accounts.push(AccountMeta::new(k.pubkey(), true));
        cards.push(k);
    });
    attempt(&mut c, r, "an opening with a card that did not sign", "MissingRequiredSignature", &buyer, &d, &pack2, &|ixs, cards| {
        ixs[0].accounts[11].is_signer = false;
        cards.remove(1);
    });
    attempt(&mut c, r, "an opening with the same card twice", "InvalidAccountData", &buyer, &d, &pack2, &|ixs, cards| {
        ixs[0].accounts[12] = ixs[0].accounts[11].clone();
        cards.remove(2);
    });
    attempt(&mut c, r, "an opening with another program's instruction after it", "InstructionError(0, Custom(6010))", &buyer, &d, &pack2, &|ixs, _| {
        ixs.push(Instruction { program_id: MEMO, accounts: vec![], data: b"hi".to_vec() })
    });
    attempt(&mut c, r, "an opening called by another program", "Custom(6010)", &buyer, &d, &pack2, &|ixs, _| {
        let mut call = ixs[0].clone();
        call.program_id = relay;
        call.accounts.insert(0, AccountMeta::new_readonly(ixs[0].program_id, false));
        ixs[0] = call;
    });
    attempt(&mut c, r, "an opening with the Clock sysvar in SlotHashes' place", "InvalidArgument", &buyer, &d, &pack2, &|ixs, _| {
        ixs[0].accounts[8] = AccountMeta::new_readonly(address!("SysvarC1ock11111111111111111111111111111111"), false)
    });
    let theirs_pics = pictures_address(&c, &other);
    attempt(&mut c, r, "an opening with another drop's pictures account", "InvalidSeeds", &buyer, &d, &pack2, &|ixs, _| ixs[0].accounts[7] = AccountMeta::new(theirs_pics, false));
    attempt(&mut c, r, "an opening with the pictures account not writable", "InvalidAccountData", &buyer, &d, &pack2, &|ixs, _| ixs[0].accounts[7].is_writable = false);
    let coll = other.collection;
    attempt(&mut c, r, "an opening with another drop's collection", "InvalidAccountData", &buyer, &d, &pack2, &|ixs, _| ixs[0].accounts[3] = AccountMeta::new(coll, false));
    attempt(&mut c, r, "an opening without the holder's signature", "MissingRequiredSignature", &buyer, &d, &pack2, &|ixs, _| ixs[0].accounts[0].is_signer = false);
    let plain = opened(&mut c, 3, 0, "Plain #", "ar://packs/");
    let (nft, _) = claim(&mut c, &plain, &buyer).expect("an NFT of a drop claimed directly");
    let mut as_pack = plain.clone();
    as_pack.cards = 3;
    attempt(&mut c, r, "an opening on a drop claimed directly, of one of its NFTs", "Custom(6011)", &buyer, &as_pack, &nft, &none);
    let (mut unloaded, ukey) = prepare(&mut c, 2, 0, "Pack #", "ar://packs/");
    unloaded.pictures = designs();
    unloaded.cards = 3;
    unloaded.creator = Address::default();
    open(&mut c, &unloaded, &ukey).expect("a drop of packs");
    attempt(&mut c, r, "an opening on a drop of packs whose designs are not all added", "Custom(6009)", &buyer, &unloaded, &pack2, &none);
    r.check("none of those opened a pack or drew a card", pictures_state(&c, &d).opened == 1 && collection_counts(&c, &d.collection) == (7, 6) && read_asset(&c, &pack2).is_some(), String::new());

    println!("--- pack drops: a pack changes hands");
    let friend = c.funded(SOL);
    let res = c.send(&[core_transfer_ix(&pack2, &d.collection, &buyer.pubkey(), &friend.pubkey())], &[&buyer]);
    r.check("the buyer sends a pack to another wallet through Core", res.is_ok() && read_asset(&c, &pack2).map(|a| a.owner) == Some(friend.pubkey()), res.err().unwrap_or_default());
    let res = open_pack(&mut c, &d, &buyer, &pack2);
    r.refused_with("the buyer can no longer open it", res, "IllegalOwner");
    let want = expected_cards(&c, &d);
    let res = open_pack(&mut c, &d, &friend, &pack2);
    let got: Vec<Option<Asset>> = res.as_ref().map(|(a, _)| a.iter().map(|x| read_asset(&c, x)).collect()).unwrap_or_default();
    let ok = got.iter().zip(&want).enumerate().all(|(j, (a, i))| a.as_ref().map(|a| a.owner == friend.pubkey() && a.name == format!("{} #{}", d.pictures[*i].0, 4 + j)) == Some(true));
    r.check("the new holder opens it: cards 4 to 6 of the drop, theirs", res.is_ok() && ok && got.len() == 3, res.err().unwrap_or_default());

    println!("--- pack drops: never handed back");
    for p in &more {
        open_pack(&mut c, &d, &buyer, p).expect("the last packs open");
    }
    let st = pictures_state(&c, &d);
    r.check(
        "every pack opened: each design has minted exactly its supply, 5, 4 and 3, and the collection has minted 16 and holds 12",
        st.opened == 4 && st.pics.iter().map(|p| p.2).collect::<Vec<_>>() == vec![5, 4, 3] && collection_counts(&c, &d.collection) == (16, 12),
        format!("{:?}", st.pics),
    );
    let res = c.send(&[hand_back_ix(&c, &d, &payer)], &[]);
    r.refused_with("sold out and every pack opened, the wallet that opened the drop asks for its collection: refused, it names no creator", res, "InvalidAccountData");
    let res = c.send(&[hand_back_ix(&c, &d, &buyer.pubkey())], &[&buyer]);
    r.refused_with("and so is anyone else", res, "InvalidAccountData");
    r.check("the collection is still the drop's authority's", c.data(&d.collection)[1..33] == d.auth.as_ref()[..], String::new());

    println!("--- pack drops: opening after the drop is sold out and after its stop");
    let mut c = Chain::new(drop_so, core_so);
    let t = 1_800_000_000;
    c.set_time(t);
    set_slot_hash(&mut c, 3, [1; 32]);
    let ann = c.funded(10 * SOL);
    let (mut s, key) = prepare(&mut c, 3, 0, "Stop #", "s/");
    s.pictures = vec![("One".into(), 3), ("Two".into(), 3)];
    s.cards = 2;
    s.creator = Address::default();
    s.stop = t + 100;
    open(&mut c, &s, &key).expect("the drop opens");
    load_pictures(&mut c, &s).expect("the designs");
    let (packs, _) = claim_k(&mut c, &s, &ann, 2).expect("two packs");
    c.set_time(t + 100);
    r.refused_with("at the stop, a claim of a pack is refused", claim(&mut c, &s, &ann), "Custom(6004)");
    let res = open_pack(&mut c, &s, &ann, &packs[0]);
    r.check("and a pack is still opened, after the stop", res.is_ok(), res.err().unwrap_or_default());
    let payer = c.payer.pubkey();
    r.refused_with("past the stop, the collection is not handed back", c.send(&[hand_back_ix(&c, &s, &payer)], &[]), "InvalidAccountData");
    c.set_time(t + 100 * 365 * 86400);
    let res = open_pack(&mut c, &s, &ann, &packs[1]);
    r.check("and the other a hundred years on", res.is_ok() && pictures_state(&c, &s).opened == 2, res.err().unwrap_or_default());
    let (mut q, key) = prepare(&mut c, 2, 0, "Out #", "o/");
    q.pictures = vec![("X".into(), 4)];
    q.cards = 2;
    q.creator = Address::default();
    open(&mut c, &q, &key).expect("the drop opens");
    load_pictures(&mut c, &q).expect("the designs");
    let (packs, _) = claim_k(&mut c, &q, &ann, 2).expect("sold out");
    open_pack(&mut c, &q, &ann, &packs[0]).expect("one opened");
    let res = open_pack(&mut c, &q, &ann, &packs[1]);
    r.check("on a sold out drop, the last pack opens, its cards the last of the supply", res.is_ok() && pictures_state(&c, &q).pics[0].2 == 4, res.err().unwrap_or_default());

    println!("--- pack drops: a pack burned through Core itself");
    let (mut b, key) = prepare(&mut c, 2, 0, "Burn #", "b/");
    b.pictures = vec![("X".into(), 2)];
    b.cards = 1;
    b.creator = Address::default();
    open(&mut c, &b, &key).expect("the drop opens");
    load_pictures(&mut c, &b).expect("the designs");
    let (packs, _) = claim_k(&mut c, &b, &ann, 2).expect("its two packs");
    let res = c.send(&[core_burn_ix(&packs[0], &b.collection, &ann.pubkey())], &[&ann]);
    r.check("its holder can burn a pack through Core, without opening it", res.is_ok(), res.err().unwrap_or_default());
    r.refused_with("it can then never be opened", open_pack(&mut c, &b, &ann, &packs[0]), "Custom(6011)");
    let res = open_pack(&mut c, &b, &ann, &packs[1]);
    r.check("the other pack opens", res.is_ok(), res.err().unwrap_or_default());
    r.refused_with("the drop is sold out", claim(&mut c, &b, &ann), "Custom(6001)");
    let st = pictures_state(&c, &b);
    r.check(
        "and the burned pack's card stays in the pool for good, never minted: one of the design's two",
        st.opened == 1 && st.pics[0].1 == 2 && st.pics[0].2 == 1,
        format!("{:?}", st.pics),
    );
    r.refused_with("nothing is left sealed, so no opening goes through again", open_pack(&mut c, &b, &ann, &packs[1]), "Custom(6011)");

    println!("--- pack drops: with a split, phases and a limit, which counts packs");
    let mut c = Chain::new(drop_so, core_so);
    let t = 1_900_000_000;
    c.set_time(t);
    set_slot_hash(&mut c, 9, [3; 32]);
    let ann = c.funded(10 * SOL);
    let bob = c.funded(10 * SOL);
    let partners: Vec<Keypair> = (0..2).map(|_| c.funded(SOL)).collect();
    let (mut d, key) = prepare(&mut c, 6, SOL / 100, "Split #", "ar://split/");
    d.pictures = vec![("Sun".into(), 10), ("Moon".into(), 10), ("Star".into(), 10)];
    d.cards = 5;
    d.creator = Address::default();
    d.others = vec![(partners[0].pubkey(), 30), (partners[1].pubkey(), 20)];
    d.phases = vec![(t + 100, 2 * SOL / 100, vec![])];
    d.limit = 3;
    d.list = vec![ann.pubkey()];
    open(&mut c, &d, &key).expect("the drop does not open");
    load_pictures(&mut c, &d).expect("the designs");
    let bal = |c: &Chain| [c.balance(&d.treasury), c.balance(&partners[0].pubkey()), c.balance(&partners[1].pubkey())];
    let b0 = bal(&c);
    r.refused_with("in the first phase, a wallet not on its list", claim_k(&mut c, &d, &bob, 1), "Custom(6006)");
    let res = claim_k(&mut c, &d, &ann, 2);
    let b1 = bal(&c);
    let packs_ann = res.as_ref().map(|(a, _)| a.clone()).unwrap_or_default();
    r.check(
        "the listed wallet claims two packs in the first phase: its receipt counts two, each price split 50, 30 and 20",
        res.is_ok() && receipt_count(&c, &d, &ann.pubkey()) == 2 && b1[0] - b0[0] == 2 * SOL / 200 && b1[1] - b0[1] == 2 * 3 * SOL / 1000 && b1[2] - b0[2] == 2 * 2 * SOL / 1000,
        res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone()),
    );
    open_pack(&mut c, &d, &ann, &packs_ann[0]).expect("a pack of five opens");
    c.set_time(t + 100);
    r.refused_with("in the second phase, two more packs is over its limit of three, opening one notwithstanding", claim_k(&mut c, &d, &ann, 2), "Custom(6002)");
    let res = claim_k(&mut c, &d, &ann, 1);
    let b2 = bal(&c);
    r.check("one more pack goes through, at the second phase's price", res.is_ok() && receipt_count(&c, &d, &ann.pubkey()) == 3 && b2[0] - b1[0] == SOL / 100, res.err().unwrap_or_default());
    let res = claim_k(&mut c, &d, &bob, 3);
    r.check("another wallet claims the last three packs: sold out", res.is_ok() && counts(&c, &d) == (6, 2 * SOL / 100 + 4 * 2 * SOL / 100), res.err().unwrap_or_default());

    println!("--- pack drops: drawn within each design's supply, sold out and every pack opened");
    let mut c = Chain::new(drop_so, core_so);
    let buyers: Vec<Keypair> = (0..3).map(|_| c.funded(100 * SOL)).collect();
    // 11 packs of 5: 55 cards, designs of 1 to 10
    let d = opened_packs(&mut c, 11, 5, 0, "Box #", "https://cards.example/", (1..=10).map(|i| (format!("Card {i}"), i)).collect());
    let mut rng = Rng(0xB0C5_5EED);
    let mut held: Vec<(usize, Address)> = vec![];
    while counts(&c, &d).0 < 11 {
        let left = 11 - counts(&c, &d).0 as usize;
        let k = (1 + rng.below(5) as usize).min(left);
        let who = rng.below(3) as usize;
        let (packs, _) = claim_k(&mut c, &d, &buyers[who], k).expect("packs");
        held.extend(packs.into_iter().map(|p| (who, p)));
    }
    let (mut within, mut as_drawn, mut numbered) = (true, true, true);
    let mut cu5 = vec![];
    let mut seen = std::collections::HashSet::new();
    for (n, (who, pack)) in held.iter().enumerate() {
        let mut h = [0u8; 32];
        for b in h.iter_mut() {
            *b = rng.below(256) as u8;
        }
        set_slot_hash(&mut c, 100 + n as u64, h);
        let want = expected_cards(&c, &d);
        let first = pictures_state(&c, &d).opened * 5 + 1;
        match open_pack(&mut c, &d, &buyers[*who], pack) {
            Ok((cards, cu)) => {
                cu5.push(cu);
                for (j, a) in cards.iter().enumerate() {
                    let i = want[j];
                    let asset = read_asset(&c, a);
                    as_drawn &= asset.as_ref().map(|a| a.name.starts_with(&format!("Card {} #", i + 1)) && a.uri == format!("https://cards.example/{i}.json") && a.owner == buyers[*who].pubkey()) == Some(true);
                    let number = first + j as u64;
                    numbered &= asset.map(|a| a.name.ends_with(&format!(" #{number}"))) == Some(true) && seen.insert(number);
                }
            }
            Err(_) => as_drawn = false,
        }
        within &= pictures_state(&c, &d).pics.iter().all(|p| p.2 <= p.1);
    }
    let st = pictures_state(&c, &d);
    r.check("after every opening, no design has minted more than its supply", within, format!("{} packs opened", held.len()));
    r.check("every card is the design the draw says, the holder's", as_drawn, String::new());
    r.check("the cards are numbered 1 to 55 across the drop, each once", numbered && seen.len() == 55, String::new());
    r.check("every pack opened, each design has minted exactly its supply, 1 to 10", st.opened == 11 && st.pics.iter().all(|p| p.2 == p.1), format!("{:?}", st.pics.iter().map(|p| p.2).collect::<Vec<_>>()));
    r.check("and the collection has minted 11 packs and 55 cards, and holds the 55 cards", collection_counts(&c, &d.collection) == (66, 55), format!("{:?}", collection_counts(&c, &d.collection)));
    let avg = |v: &[u64]| if v.is_empty() { 0 } else { v.iter().sum::<u64>() / v.len() as u64 };
    println!("      compute units of an opening of a pack of five on a drop of ten designs: {} on average, {} at most", avg(&cu5), cu5.iter().max().unwrap_or(&0));

    println!("--- pack drops: the largest opening and the largest claim");
    let mut c = Chain::new(drop_so, core_so);
    set_slot_hash(&mut c, 77, [9; 32]);
    let buyer = c.funded(10 * SOL);
    let others: Vec<Keypair> = (0..3).map(|_| c.funded(SOL)).collect();
    // 100 designs of 32-byte names, the longest URI prefix, packs of five
    let name32 = |i: usize| format!("{i:0>32}");
    let (mut d, key) = prepare(&mut c, 20, SOL / 100, &"N".repeat(31), &"u".repeat(128));
    d.pictures = (0..100).map(|i| (name32(i), 1)).collect();
    d.cards = 5;
    d.creator = Address::default();
    d.others = others.iter().map(|o| (o.pubkey(), 10)).collect();
    d.limit = 10;
    open(&mut c, &d, &key).expect("the drop does not open");
    load_pictures(&mut c, &d).expect("the designs");
    c.send(&[create_receipt_ix(&c, &d, &buyer.pubkey(), 8)], &[&buyer]).expect("the receipt");
    let assets: Vec<Address> = (0..5).map(|_| Keypair::new().pubkey()).collect();
    let mut ix = claim_ix_for(&c, &d, &buyer.pubkey(), &assets[0]);
    for a in &assets[1..] {
        ix.accounts.push(AccountMeta::new(*a, true));
    }
    let size = tx_size(&[ix.clone()], &buyer.pubkey());
    let res = claim_k(&mut c, &d, &buyer, 5);
    let packs = res.as_ref().map(|(a, _)| a.clone()).unwrap_or_default();
    r.check(
        "a claim of five packs with four treasuries and a limit, paid for by its buyer, fits in a transaction and goes through",
        size <= 1232 && res.is_ok(),
        format!("{} accounts, {size} bytes of 1232, {}", ix.accounts.len(), res.as_ref().map(|(_, cu)| format!("{cu} CU")).unwrap_or_else(|e| e.clone())),
    );
    let keys: Vec<Address> = (0..5).map(|_| Keypair::new().pubkey()).collect();
    let size = tx_size(&[open_pack_ix(&c, &d, &buyer.pubkey(), &packs[0], &keys)], &buyer.pubkey());
    let budget = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [vec![2], 1_400_000u32.to_le_bytes().to_vec()].concat() };
    let with_budget = tx_size(&[budget, open_pack_ix(&c, &d, &buyer.pubkey(), &packs[0], &keys)], &buyer.pubkey());
    let mut cus = vec![];
    for (n, p) in packs.iter().enumerate() {
        set_slot_hash(&mut c, 200 + n as u64, [n as u8 * 40 + 1; 32]);
        if let Ok((_, cu)) = open_pack(&mut c, &d, &buyer, p) {
            cus.push(cu);
        }
    }
    r.check(
        "an opening of a pack of five, paid for by its holder, fits in a transaction, and each of five goes through well within 1,400,000 compute units",
        size <= 1232 && cus.len() == 5 && cus.iter().all(|cu| *cu < 1_400_000),
        format!("16 accounts and 6 signatures, {size} bytes of 1232 ({with_budget} with a Compute Budget instruction); {cus:?} CU, with names of 32 bytes, a URI prefix of 128 and 100 designs"),
    );
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Several drops open at once, claimed from at random by a few buyers until all are sold out and
/// beyond. After every claim: the drop counts one more and its price more, or nothing if it was
/// refused; what it has collected is its price times what it has minted, and is what its treasury
/// received; its collection counts the same; and the NFT is the next number, its buyer's.
fn random_run(r: &mut Report, drop_so: &[u8], core_so: &[u8], steps: u32) {
    println!("--- {steps} random claims on 6 drops");
    let mut c = Chain::new(drop_so, core_so);
    let mut rng = Rng(0x9E3779B97F4A7C15);
    let mut drops = vec![];
    for i in 0..6 {
        let cap = 1 + rng.below(120);
        let price = if i == 0 { 0 } else { 1_000_000 + rng.below(50_000_000) };
        let d = opened(&mut c, cap, price, &format!("Run{i} #"), &format!("https://run{i}.example/"));
        let start = c.balance(&d.treasury);
        drops.push((d, start));
    }
    let buyers: Vec<Keypair> = (0..5).map(|_| c.funded(1000 * SOL)).collect();
    let (mut went, mut refused, mut bad) = (0u32, 0u32, 0u32);
    let mut names = std::collections::HashSet::new();
    let mut first_bad = String::new();
    for _ in 0..steps {
        let (d, start) = &drops[rng.below(6) as usize];
        let (d, start) = (d.clone(), *start);
        let buyer = &buyers[rng.below(5) as usize];
        let (minted, collected) = counts(&c, &d);
        let res = claim(&mut c, &d, buyer);
        let (minted2, collected2) = counts(&c, &d);
        let mut ok = match &res {
            Ok((asset, _)) => {
                went += 1;
                let a = read_asset(&c, asset);
                let name = format!("{}{}", d.name, minted + 1);
                let fresh = names.insert(name.clone());
                minted < d.cap
                    && minted2 == minted + 1
                    && collected2 == collected + d.price
                    && fresh
                    && a == Some(Asset { owner: buyer.pubkey(), collection: d.collection, name, uri: format!("{}{}.json", d.uri, minted + 1) })
            }
            Err(e) => {
                refused += 1;
                minted == d.cap && e.contains("Custom(6001)") && (minted2, collected2) == (minted, collected)
            }
        };
        ok &= minted2 <= d.cap && collected2 == d.price * minted2;
        ok &= c.balance(&d.treasury) - start == collected2;
        ok &= collection_counts(&c, &d.collection) == (minted2 as u32, minted2 as u32);
        if !ok {
            bad += 1;
            if first_bad.is_empty() {
                first_bad = format!("{} at {minted}/{}: {:?}", d.name, d.cap, res.map(|x| x.1));
            }
        }
    }
    r.check(
        "after every claim: the counts, the treasury, the collection and the NFT agree",
        bad == 0,
        if bad == 0 { format!("{went} minted, {refused} refused as sold out") } else { format!("{bad} did not; the first: {first_bad}") },
    );
    let sold_out = drops.iter().filter(|(d, _)| counts(&c, d).0 == d.cap).count();
    let total: u64 = drops.iter().map(|(d, _)| d.cap).sum();
    r.check("every drop sold exactly its cap", sold_out == 6 && went as u64 == total, format!("{sold_out} of 6 sold out, {total} NFTs in all"));
}

/// `-- features`: every runtime feature this version of Agave's crates knows, and whether the tests
/// have it on, one to a line: its address, 1 or 0, its name. `scripts/features.py` compares that with
/// what mainnet has on.
fn list_features() {
    let ours = mainnet_features();
    let mut all: Vec<_> = agave_feature_set::FEATURE_NAMES.iter().collect();
    all.sort_by_key(|(id, _)| id.to_string());
    for (id, name) in all {
        println!("{id} {} {name}", ours.is_active(id) as u8);
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("features") {
        return list_features();
    }
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = dir.join("../build/lean_drop.so");
    let drop_so = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (build it first: make)", path.display()));
    let path = dir.join("fixtures/mpl_core.so");
    let core_so = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (fetch it first: make fixtures)", path.display()));
    let path = dir.join("../build/core_stand_in.so");
    let stand_in_so = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (build it first: make test)", path.display()));
    let path = dir.join("../build/relay.so");
    let relay_so = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (build it first: make build/relay.so)", path.display()));
    assert_eq!(&drop_so[0..4], b"\x7fELF");
    assert_eq!(u32::from_le_bytes(drop_so[48..52].try_into().unwrap()), 3, "not sBPF v3");
    println!("lean_drop.so: {} bytes, sBPF v3; Metaplex Core: {} bytes, as on mainnet\n", drop_so.len(), core_so.len());
    let mut r = Report { passed: 0, failed: 0 };
    // `-- diff [n]`: the program as Lean beside the program as compiled, on n random instructions
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("diff") {
        let n = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3000);
        diff::run(&mut r, &drop_so, &core_so, &dir.join("../.lake/build/bin/drop-model"), n);
        println!("\n{} passed, {} failed", r.passed, r.failed);
        std::process::exit(if r.failed == 0 { 0 } else { 1 });
    }
    simple_drop(&mut r, &drop_so, &core_so);
    names(&mut r, &drop_so, &core_so);
    text(&mut r, &drop_so, &core_so);
    around_the_drop(&mut r, &drop_so, &core_so);
    window(&mut r, &drop_so, &core_so);
    hand_back(&mut r, &drop_so, &core_so);
    allowlist(&mut r, &drop_so, &core_so);
    sent_beforehand(&mut r, &drop_so, &core_so);
    own_drop(&mut r, &drop_so, &core_so);
    checks_the_nft(&mut r, &drop_so, &core_so, &stand_in_so);
    split(&mut r, &drop_so, &core_so);
    several(&mut r, &drop_so, &core_so);
    phases(&mut r, &drop_so, &core_so);
    wallet_limit(&mut r, &drop_so, &core_so);
    after_the_claim(&mut r, &drop_so, &core_so);
    core_counts_in_32_bits(&mut r, &drop_so, &core_so);
    refusals(&mut r, &drop_so, &core_so);
    random_pictures(&mut r, &drop_so, &core_so, &relay_so);
    pack_drops(&mut r, &drop_so, &core_so, &relay_so);
    random_run(&mut r, &drop_so, &core_so, 1500);
    println!("\n{} passed, {} failed", r.passed, r.failed);
    std::process::exit(if r.failed == 0 { 0 } else { 1 });
}
