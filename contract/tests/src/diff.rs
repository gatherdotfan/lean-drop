//! The program as Lean beside the program as compiled.
//!
//! Every theorem of this repository is about `LeanDrop.Program` as a Lean definition. What runs on
//! chain is the sBPF that lean-svm compiled it to, and no theorem here says the two agree. This is a
//! test of exactly that: random instructions, valid and mangled, are given both to
//! `build/lean_drop.so` in LiteSVM and to the Lean definition itself (`Model.lean`, built as
//! `drop-model`), and what each returns and leaves behind is compared.
//!
//! The Lean side is handed the input a validator would hand the program, serialized here as Agave
//! does it. Its calls to other programs are answered by models: lean-svm's of the system program, and
//! this repository's of Metaplex Core (`LeanDrop/CoreModel.lean`). So the two sides are compared
//!
//! * exactly, on every instruction that goes through or that the program itself refuses: the same
//!   return code, and after one that goes through the same owner, lamports, length and data in every
//!   account the instruction names, which is what the program did and what the system program and
//!   Core did when it called them;
//! * up to the call, where the real instruction fails inside the system program or Core or at the
//!   runtime's own checks on a call: the models refuse less than the real programs do, so there the
//!   Lean side must have got as far as the call, and may have gone on.

use {
    super::*,
    std::{
        collections::HashMap,
        io::{BufRead, BufReader, Write},
        path::Path,
        process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    },
};

// ---------------------------------------------------------------- the Lean side

struct Model {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

impl Model {
    fn start(path: &Path) -> Model {
        let mut child = Command::new(path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("{}: {e} (build it first: make diff)", path.display()));
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Model { child, stdin, stdout }
    }

    /// Runs the program as Lean on `input` at time `now`, on a cluster asking `rent` lamports for a byte
    /// of an account: its return code, and of the account at each offset its owner, lamports, length
    /// and data (up to a cap), in that order.
    fn run(&mut self, input: &[u8], now: u64, rent: u64, regions: &[(usize, usize)]) -> (u64, bool, bool, Vec<Vec<u8>>) {
        let mut line = hex(input);
        line.push_str(&format!(" {now} {rent}"));
        for (o, l) in regions {
            line.push_str(&format!(" {o} {l}"));
        }
        line.push('\n');
        self.stdin.write_all(line.as_bytes()).unwrap();
        self.stdin.flush().unwrap();
        let mut out = String::new();
        self.stdout.read_line(&mut out).unwrap();
        let mut it = out.split_whitespace();
        let rc: u64 = it.next().expect("the Lean side answered nothing").parse().unwrap();
        let ready = it.next() == Some("1");
        let called = it.next() == Some("1");
        let all = unhex(it.next().unwrap_or(""));
        // of each account: owner, lamports, length, and min(length, cap) bytes of data
        let mut parts = vec![];
        let mut at = 0;
        for (_, cap) in regions {
            parts.push(all[at..at + 32].to_vec());
            parts.push(all[at + 32..at + 40].to_vec());
            parts.push(all[at + 40..at + 48].to_vec());
            let len = u64::from_le_bytes(all[at + 40..at + 48].try_into().unwrap()) as usize;
            let n = len.min(*cap);
            parts.push(all[at + 48..at + 48 + n].to_vec());
            at += 48 + n;
        }
        (rc, ready, called, parts)
    }
}

impl std::ops::Drop for Model {
    fn drop(&mut self) {
        let _ = self.child.kill();
    }
}

// ---------------------------------------------------------------- the input, as a validator writes it

/// Where one of an instruction's accounts is in the input: `None` if it was named before.
struct Entry {
    key: Address,
    at: Option<usize>,
}

/// The time the instructions are tried around.
const NOON: u64 = 1_800_000_000;

/// How much of each account's data is compared. A drop is 352 bytes; what is sent to Core at most 216.
const DATA: usize = 512;

/// Keys a transaction cannot have writable, whatever an instruction asks: the runtime's reserved keys,
/// of which the system program, the two sysvars, Compute Budget and the Memo program (as a program the
/// transaction calls) are the ones used here, and the program the transaction calls. Another program
/// named as an account, such as SPL Token or Metaplex Core, can be writable.
fn demoted(c: &Chain, key: &Address) -> bool {
    [SYSTEM, c.program, SLOT_HASHES, INSTRUCTIONS, COMPUTE_BUDGET, MEMO].contains(key)
}

/// The Instructions sysvar's data, as the runtime makes it for a transaction of `ixs` paid for by
/// `payer`, while instruction `at` runs: how many instructions (u16), where each is (u16 each), each
/// instruction (how many accounts, u16; each account's flags, 1 if it signs and 2 if it is writable, as
/// the transaction has it, and its address; the program's address; the data's length, u16, and the
/// data), and last `at` (u16).
fn instructions_sysvar(c: &Chain, ixs: &[Instruction], at: usize, payer: &Address) -> Vec<u8> {
    let signs = |k: &Address| k == payer || ixs.iter().any(|ix| ix.accounts.iter().any(|m| m.pubkey == *k && m.is_signer));
    let writes = |k: &Address| (k == payer || ixs.iter().any(|ix| ix.accounts.iter().any(|m| m.pubkey == *k && m.is_writable))) && !demoted(c, k);
    let mut d = (ixs.len() as u16).to_le_bytes().to_vec();
    d.extend(vec![0u8; 2 * ixs.len()]);
    for (i, ix) in ixs.iter().enumerate() {
        let off = (d.len() as u16).to_le_bytes();
        d[2 + 2 * i..4 + 2 * i].copy_from_slice(&off);
        d.extend((ix.accounts.len() as u16).to_le_bytes());
        for m in &ix.accounts {
            d.push(signs(&m.pubkey) as u8 | (writes(&m.pubkey) as u8) << 1);
            d.extend(m.pubkey.as_ref());
        }
        d.extend(ix.program_id.as_ref());
        d.extend((ix.data.len() as u16).to_le_bytes());
        d.extend(&ix.data);
    }
    d.extend((at as u16).to_le_bytes());
    d
}

/// An account as the runtime hands it to the program: the Instructions sysvar made for the
/// transaction, and every other as it is now.
fn account_for(c: &Chain, key: &Address, sysvar: &[u8]) -> Account {
    if *key == INSTRUCTIONS {
        Account { lamports: 0, data: sysvar.to_vec(), owner: SYSVAR, executable: false, rent_epoch: 0 }
    } else {
        c.svm.get_account(key).unwrap_or_default()
    }
}

/// The input Agave hands a program for `ix` (`serialize_parameters_aligned`), from the accounts as
/// they are now: the count; each account in the instruction's order, as a full entry the first time
/// it is named (marker 0xFF, signer, writable, executable, four bytes of padding, key, owner,
/// lamports, data length, data, 10,240 spare bytes, padding to a multiple of 8, rent epoch) and as the
/// index of that entry after; then the instruction's data and the program's address. An account's
/// privileges are the transaction's, so the union of what the instruction's mentions of it ask for.
fn serialize(c: &Chain, ix: &Instruction, sysvar: &[u8]) -> (Vec<u8>, Vec<Entry>) {
    let mut b: Vec<u8> = vec![];
    let mut entries = vec![];
    b.extend((ix.accounts.len() as u64).to_le_bytes());
    for (i, m) in ix.accounts.iter().enumerate() {
        if let Some(j) = ix.accounts[..i].iter().position(|p| p.pubkey == m.pubkey) {
            b.push(j as u8);
            b.extend([0u8; 7]);
            entries.push(Entry { key: m.pubkey, at: None });
            continue;
        }
        let a = account_for(c, &m.pubkey, sysvar);
        let signer = ix.accounts.iter().any(|p| p.pubkey == m.pubkey && p.is_signer);
        let writable = ix.accounts.iter().any(|p| p.pubkey == m.pubkey && p.is_writable) && !demoted(c, &m.pubkey);
        entries.push(Entry { key: m.pubkey, at: Some(b.len()) });
        b.extend([0xFF, signer as u8, writable as u8, a.executable as u8, 0, 0, 0, 0]);
        b.extend(m.pubkey.as_ref());
        b.extend(a.owner.as_ref());
        b.extend(a.lamports.to_le_bytes());
        b.extend((a.data.len() as u64).to_le_bytes());
        b.extend(&a.data);
        b.extend(vec![0u8; 10240]);
        while b.len() % 8 != 0 {
            b.push(0);
        }
        b.extend(u64::MAX.to_le_bytes());
    }
    b.extend((ix.data.len() as u64).to_le_bytes());
    b.extend(&ix.data);
    b.extend(ix.program_id.as_ref());
    (b, entries)
}

// ---------------------------------------------------------------- what the real side answered

/// A program's return code for an error, as Solana encodes it: a custom code as itself, a built-in
/// error as its number shifted left by 32.
fn code(err: &str, at: usize) -> Option<u64> {
    let inner = err.strip_prefix(&format!("InstructionError({at}, "))?.strip_suffix(')')?;
    if let Some(n) = inner.strip_prefix("Custom(").and_then(|s| s.strip_suffix(')')) {
        return n.parse().ok();
    }
    let n: u64 = match inner {
        "InvalidArgument" => 2,
        "InvalidInstructionData" => 3,
        "InvalidAccountData" => 4,
        "AccountDataTooSmall" => 5,
        "InsufficientFunds" => 6,
        "IncorrectProgramId" => 7,
        "MissingRequiredSignature" => 8,
        "AccountAlreadyInitialized" => 9,
        "UninitializedAccount" => 10,
        "NotEnoughAccountKeys" => 11,
        "InvalidSeeds" => 14,
        "IllegalOwner" => 18,
        "ArithmeticOverflow" => 24,
        _ => return None,
    };
    Some(n << 32)
}

/// Errors that are the runtime's own, raised when a program calls another or when it returns, and so
/// not something the Lean side has.
fn at_a_call(err: &str) -> bool {
    [
        "PrivilegeEscalation",
        "ReadonlyLamportChange",
        "ReadonlyDataModified",
        "ExternalAccountLamportSpend",
        "ExternalAccountDataModified",
        "ExecutableLamportChange",
        "ExecutableDataModified",
        "ExecutableModified",
        "UnbalancedInstruction",
        "MissingAccount",
        "AccountNotExecutable",
        "UnsupportedProgramId",
        "InsufficientFundsForRent",
    ]
    .iter()
    .any(|e| err.contains(e))
}

// ---------------------------------------------------------------- the world the instructions are tried in

struct World {
    c: Chain,
    /// every key there is a keypair for here, and so can sign
    keys: HashMap<Address, Keypair>,
    drops: Vec<super::Drop>,
    /// those of the drops that are drops of pictures, every picture added
    pic_drops: Vec<super::Drop>,
    /// drops of pictures whose pictures are being added
    loading: Vec<super::Drop>,
    /// drops of packs, every design added
    pack_drops: Vec<super::Drop>,
    /// packs minted and not known to be opened: the drop, the holder and the pack
    sealed: Vec<(super::Drop, Address, Address)>,
    /// cards made by openings, to give where a pack belongs
    cards: Vec<Address>,
    wallets: Vec<Address>,
    /// accounts to put where they do not belong
    pool: Vec<Address>,
}

impl World {
    fn new(drop_so: &[u8], core_so: &[u8]) -> World {
        let mut c = Chain::new(drop_so, core_so);
        let mut keys = HashMap::new();
        let mut drops = vec![];
        let long_name = "N".repeat(32);
        let long_uri = "u".repeat(128);
        c.set_time(NOON);
        // cap, price, how many to a wallet (0: any number), start and stop (0: none), name and URI prefixes
        let shapes: [(u64, u64, u32, u64, u64, &str, &str); 13] = [
            (3, SOL / 100, 0, 0, 0, "A #", "https://a.example/"),
            (1, 0, 0, 0, 0, "", ""),
            (40, 1_000_000, 0, 0, 0, &long_name, &long_uri),
            (1000, 5, 0, 0, 0, "B", "b"),
            (2, 3 * SOL, 0, 0, 0, "Dear #", "ar://dear/"),
            (25, 0, 0, 0, 0, "Free #", "ipfs://free/"),
            (u32::MAX as u64, 1, 0, 0, 0, "Max #", "m/"),
            (500, 0, 3, 0, 0, "Three #", "t/"),
            (500, 1_000, 1, 0, 0, "One #", "o/"),
            (500, 0, 0, NOON, NOON + 100, "Hour #", "h/"),
            (500, 7, 0, NOON + 50, 0, "After #", "a/"),
            (500, 0, 0, 0, NOON + 50, "Before #", "b/"),
            (500, 0, 2, NOON - 10, NOON + 10, "Both #", "w/"),
        ];
        let mut wallets = vec![];
        for lamports in [1000 * SOL, 1000 * SOL, 1000 * SOL, 500 * SOL, SOL / 1000, 0] {
            let k = Keypair::new();
            if lamports > 0 {
                c.svm.set_account(k.pubkey(), Account { lamports, ..Default::default() }).unwrap();
            }
            wallets.push(k.pubkey());
            keys.insert(k.pubkey(), k);
        }
        for (i, (cap, price, limit, start, stop, name, uri)) in shapes.into_iter().enumerate() {
            let (mut d, key) = prepare(&mut c, cap, price, name, uri);
            d.limit = limit;
            d.start = start;
            d.stop = stop;
            // every third has one of the wallets as its treasury, so that the treasury claims too
            if i % 3 == 0 {
                d.treasury = wallets[i % 4];
            }
            // a third split their price: with one, two or three wallets besides the treasury
            if i % 3 == 1 {
                let others: Vec<Address> = (1..6).map(|k| wallets[(i + k) % 6]).filter(|w| *w != d.treasury).collect();
                d.others = match i % 9 {
                    1 => vec![(others[0], 50)],
                    4 => vec![(others[0], 33), (others[1], 33)],
                    _ => vec![(others[0], 1), (others[1], 9), (others[2], 40)],
                };
            }
            // each has one of the wallets as its creator, but for one that has none
            d.creator = if i == 5 { Address::default() } else { wallets[i % 5] };
            // three sell in phases: with a list in a later phase, a free one, a dearer one
            d.phases = match i {
                2 => vec![(NOON + 49, 2_000_000, vec![])],
                9 => vec![(NOON + 10, 3, wallets[2..4].to_vec()), (NOON + 50, 9, vec![])],
                12 => vec![(NOON, SOL / 1000, wallets[..2].to_vec())],
                _ => vec![],
            };
            // and three have a list: of some of the wallets, of one, and of many others besides
            d.list = match i {
                3 => wallets[..3].to_vec(),
                7 => vec![wallets[1]],
                10 => (0..50).map(|k| if k % 10 == 3 { wallets[k / 10] } else { Keypair::new().pubkey() }).collect(),
                _ => vec![],
            };
            open(&mut c, &d, &key).expect("a drop does not open");
            keys.insert(d.key, key);
            drops.push(d);
        }
        // drops of random pictures: three pictures, 1, 2 and 3 of them, whose treasury is one of the
        // wallets; twenty of 3 each, with a limit and a split; four with phases and a list; a hundred
        // of one each; and two whose pictures are never all added
        let mut pic_drops = vec![];
        let shapes: [(u64, Vec<u32>, u32, bool); 5] =
            [(SOL / 100, vec![1, 2, 3], 0, true), (1_000, vec![3; 20], 3, true), (0, vec![5, 10, 1, 4], 0, true), (7, vec![1; 100], 0, true), (5, vec![2, 2], 0, false)];
        for (i, (price, supplies, limit, all)) in shapes.into_iter().enumerate() {
            let cap = supplies.iter().map(|s| *s as u64).sum();
            let (mut d, key) = prepare(&mut c, cap, price, "", "ar://pics/");
            d.pictures = supplies.iter().enumerate().map(|(k, s)| (format!("Pic {k}"), *s)).collect();
            d.limit = limit;
            d.creator = wallets[i % 5];
            match i {
                0 => d.treasury = wallets[1],
                1 => d.others = vec![(wallets[2], 30), (wallets[3], 20)],
                2 => {
                    d.phases = vec![(NOON + 10, 9, vec![])];
                    d.list = wallets[..3].to_vec();
                }
                _ => (),
            }
            open(&mut c, &d, &key).expect("a drop of pictures does not open");
            if all {
                super::load_pictures(&mut c, &d).expect("the pictures are not added");
                pic_drops.push(d.clone());
            } else {
                let ix = super::add_pictures_ix(&c, &d, &d.payer, 0, &d.pictures[..1]);
                c.send(&[ix], &[]).expect("a picture is not added");
            }
            keys.insert(d.key, key);
            drops.push(d);
        }
        // drops of packs: 6 packs of 3 cards whose treasury is one of the wallets; 40 of 5, with a limit
        // and a split; 30 of 2, with phases and a list; and one whose designs are never all added. Each
        // starts with two packs of the first wallet's.
        let mut pack_drops = vec![];
        let mut sealed = vec![];
        let shapes: [(u64, u8, Vec<u32>, u64, u32, bool); 4] =
            [(6, 3, vec![5, 5, 8], SOL / 100, 0, true), (40, 5, vec![10; 20], 1_000, 3, true), (30, 2, vec![20, 40], 0, 0, true), (2, 1, vec![1, 1], 5, 0, false)];
        for (i, (cap, cards, supplies, price, limit, all)) in shapes.into_iter().enumerate() {
            let (mut d, key) = prepare(&mut c, cap, price, "Pack #", "ar://packs/");
            d.pictures = supplies.iter().enumerate().map(|(k, s)| (format!("Card {k}"), *s)).collect();
            d.cards = cards;
            d.limit = limit;
            // a drop of packs names no creator
            d.creator = Address::default();
            match i {
                0 => d.treasury = wallets[1],
                1 => d.others = vec![(wallets[2], 30), (wallets[3], 20)],
                2 => {
                    d.phases = vec![(NOON + 10, 9, vec![])];
                    d.list = wallets[..3].to_vec();
                }
                _ => (),
            }
            open(&mut c, &d, &key).expect("a drop of packs does not open");
            if all {
                super::load_pictures(&mut c, &d).expect("the designs are not added");
                let holder = keys[&wallets[0]].insecure_clone();
                let (packs, _) = super::claim_k(&mut c, &d, &holder, 2).expect("two packs");
                sealed.extend(packs.into_iter().map(|p| (d.clone(), wallets[0], p)));
                pack_drops.push(d.clone());
            } else {
                let ix = super::add_pictures_ix(&c, &d, &d.payer, 0, &d.pictures[..1]);
                c.send(&[ix], &[]).expect("a design is not added");
            }
            keys.insert(d.key, key);
            drops.push(d);
        }
        // accounts of the program that are not drops, and one of another program
        let rent = c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
        let mut odd = vec![];
        for (size, owner) in [(DROP_SIZE, c.program), (DROP_SIZE + 8, c.program), (DROP_SIZE - 8, c.program), (DROP_SIZE, TOKEN)] {
            let k = Keypair::new();
            c.svm.set_account(k.pubkey(), Account { lamports: rent, data: vec![0; size], owner, ..Default::default() }).unwrap();
            odd.push(k.pubkey());
            keys.insert(k.pubkey(), k);
        }
        let collections: Vec<Address> = drops.iter().map(|d| d.collection).collect();
        let mut pool = vec![SYSTEM, CORE, TOKEN, c.program, SLOT_HASHES, INSTRUCTIONS];
        pool.extend(&wallets);
        pool.extend(&odd);
        pool.extend(&collections);
        pool.extend(drops.iter().map(|d| d.key));
        pool.extend(drops.iter().map(|d| d.auth));
        pool.extend(drops.iter().map(|d| d.treasury));
        pool.extend(drops.iter().filter(|d| !d.pictures.is_empty()).map(|d| super::pictures_address(&c, d)));
        pool.extend(sealed.iter().map(|(_, _, p)| *p));
        World { c, keys, drops, pic_drops, loading: vec![], pack_drops, sealed, cards: vec![], wallets, pool }
    }

    /// One of the first three wallets that is a wallet still: an instruction that went through may have
    /// made one of them an NFT, its keypair signing as the new asset's. If none is, a new one.
    fn wallet(&mut self, rng: &mut Rng) -> Address {
        let c = &self.c;
        let still: Vec<Address> = self.wallets[..3].iter().copied().filter(|w| c.owner(w) == SYSTEM && c.data(w).is_empty() && c.balance(w) > SOL).collect();
        if still.is_empty() {
            let k = self.c.funded(1000 * SOL);
            let a = k.pubkey();
            self.keys.insert(a, k);
            a
        } else {
            still[rng.below(still.len() as u64) as usize]
        }
    }

    fn pick(&self, rng: &mut Rng) -> Address {
        self.pool[rng.below(self.pool.len() as u64) as usize]
    }

    /// A claim that would go through if nothing else is done to it (and the drop is not sold out, and
    /// the buyer can pay).
    fn claim(&mut self, rng: &mut Rng) -> (Instruction, u8) {
        // two in five on a drop of pictures, one in five on a drop of packs
        let pick = rng.below(5);
        let d = if pick < 2 {
            self.pic_drops[rng.below(self.pic_drops.len() as u64) as usize].clone()
        } else if pick == 2 {
            self.pack_drops[rng.below(self.pack_drops.len() as u64) as usize].clone()
        } else {
            self.drops[rng.below(self.drops.len() as u64) as usize].clone()
        };
        // on a drop of pictures, now and then another slot hash
        if !d.pictures.is_empty() && rng.below(4) == 0 {
            let mut h = [0u8; 32];
            for b in h.iter_mut() {
                *b = rng.below(256) as u8;
            }
            super::set_slot_hash(&mut self.c, rng.below(1 << 40), h);
        }
        let buyer = self.wallets[rng.below(self.wallets.len() as u64) as usize];
        let asset = Keypair::new();
        // on a drop with a limit, the buyer's receipt, made beforehand as a wallet would (if it can pay)
        if d.limit > 0 {
            let receipt = receipt_address(&self.c, &d, &buyer);
            if self.c.svm.get_account(&receipt).is_none() {
                let ix = create_receipt_ix(&self.c, &d, &buyer, 8);
                let key = self.keys[&buyer].insecure_clone();
                if self.c.send(&[ix], &[&key]).is_ok() {
                    self.pool.push(receipt);
                }
            }
        }
        let mut ix = claim_ix_for(&self.c, &d, &buyer, &asset.pubkey());
        // sometimes someone has sent lamports to the new asset's address
        if rng.below(8) == 0 {
            self.c.svm.set_account(asset.pubkey(), Account { lamports: 1 + rng.below(SOL), ..Default::default() }).unwrap();
        }
        self.pool.push(asset.pubkey());
        self.keys.insert(asset.pubkey(), asset);
        // one claim in three mints more than one NFT: up to five, and now and then six, one too many
        if rng.below(3) == 0 {
            let more = if rng.below(10) == 0 { 5 } else { 1 + rng.below(4) as usize };
            for _ in 0..more {
                let extra = Keypair::new();
                ix.accounts.push(AccountMeta::new(extra.pubkey(), true));
                self.pool.push(extra.pubkey());
                self.keys.insert(extra.pubkey(), extra);
            }
        }
        (ix, if d.cards > 0 { 2 } else if !d.pictures.is_empty() { 1 } else { 0 })
    }

    /// An opening of a pack: most often of a sealed pack by its holder, now and then of something that
    /// is not one (a card, an NFT of a drop claimed directly, any account), or by someone else, or on
    /// another drop of packs.
    fn open_pack(&mut self, rng: &mut Rng) -> Instruction {
        if rng.below(3) == 0 {
            let mut h = [0u8; 32];
            for b in h.iter_mut() {
                *b = rng.below(256) as u8;
            }
            super::set_slot_hash(&mut self.c, rng.below(1 << 40), h);
        }
        let (mut d, mut holder, mut pack) = if self.sealed.is_empty() || rng.below(10) == 0 {
            let d = self.pack_drops[rng.below(self.pack_drops.len() as u64) as usize].clone();
            (d, self.wallets[0], self.pick(rng))
        } else {
            self.sealed[rng.below(self.sealed.len() as u64) as usize].clone()
        };
        match rng.below(20) {
            0 => holder = self.wallets[rng.below(self.wallets.len() as u64) as usize],
            1 if !self.cards.is_empty() => pack = self.cards[rng.below(self.cards.len() as u64) as usize],
            2 => d = self.pack_drops[rng.below(self.pack_drops.len() as u64) as usize].clone(),
            3 => d = self.drops[rng.below(self.drops.len() as u64) as usize].clone(),
            _ => (),
        }
        let k = d.cards.max(1) as usize;
        let mut keys = vec![];
        for _ in 0..k {
            let card = Keypair::new();
            // sometimes someone has sent lamports to a card's address
            if rng.below(10) == 0 {
                self.c.svm.set_account(card.pubkey(), Account { lamports: 1 + rng.below(SOL), ..Default::default() }).unwrap();
            }
            keys.push(card.pubkey());
            self.pool.push(card.pubkey());
            self.keys.insert(card.pubkey(), card);
        }
        super::open_pack_ix(&self.c, &d, &holder, &pack, &keys)
    }

    /// After an instruction that went through: the packs it minted, and the packs it opened and the
    /// cards it made.
    fn after(&mut self, ix: &Instruction) {
        for m in &ix.accounts {
            if let Some(a) = super::read_asset(&self.c, &m.pubkey) {
                if let Some(d) = self.pack_drops.iter().find(|d| d.collection == a.collection) {
                    if a.uri == format!("{}pack.json", d.uri) {
                        if !self.sealed.iter().any(|(_, _, p)| *p == m.pubkey) {
                            self.sealed.push((d.clone(), a.owner, m.pubkey));
                            self.pool.push(m.pubkey);
                        }
                    } else if !self.cards.contains(&m.pubkey) {
                        self.cards.push(m.pubkey);
                    }
                }
            }
        }
        let c = &self.c;
        self.sealed.retain(|(_, _, p)| c.data(p).len() > 1);
    }

    /// A drop of pictures's next batch of pictures, as it should be but now and then with one thing
    /// wrong in it. Now and then the drop is a new one, opened here for it.
    fn add_pictures(&mut self, rng: &mut Rng) -> Instruction {
        if self.loading.is_empty() || rng.below(4) == 0 {
            let n = [1usize, 2, 5, 30, 100][rng.below(5) as usize];
            let supplies: Vec<u32> = (0..n).map(|_| 1 + rng.below(4) as u32).collect();
            let sum: u64 = supplies.iter().map(|s| *s as u64).sum();
            // one in three a drop of packs, of as many cards as divides the supplies' sum
            let cards = if rng.below(3) == 0 {
                let ks: Vec<u64> = (1..=5).filter(|k| sum % k == 0).collect();
                ks[rng.below(ks.len() as u64) as usize]
            } else {
                0
            };
            let cap = if cards > 0 { sum / cards } else { sum };
            let (mut d, key) = prepare(&mut self.c, cap, [0, 1_000][rng.below(2) as usize], "Pack #", "ar://loaded/");
            d.cards = cards as u8;
            d.pictures = supplies
                .iter()
                .map(|s| {
                    let len = 1 + rng.below(32) as usize;
                    let name = super::nearly_text(rng, len, false);
                    (String::from_utf8(name).unwrap_or_else(|_| "x".into()), *s)
                })
                .collect();
            let loader = self.wallet(rng);
            d.payer = loader;
            // a drop of packs names no creator
            d.creator = if cards > 0 { Address::default() } else { loader };
            let rent = self.c.svm.minimum_balance_for_rent_exemption(DROP_SIZE);
            let ixs = [
                super::create_account_ix(&self.c.payer.pubkey(), &d.key, rent, DROP_SIZE as u64, &self.c.program),
                super::create_pictures_ix(&self.c, &d, n),
                open_ix(&self.c, &d),
            ];
            let signer = self.keys[&loader].insecure_clone();
            self.c.send(&ixs, &[&key, &signer]).expect("a drop of pictures does not open");
            self.keys.insert(d.key, key);
            self.pool.push(super::pictures_address(&self.c, &d));
            self.loading.push(d);
        }
        let k = rng.below(self.loading.len() as u64) as usize;
        let d = self.loading[k].clone();
        let n = d.pictures.len();
        let loaded = super::pictures_state(&self.c, &d).loaded as usize;
        let mut first = loaded;
        let mut batch: Vec<(Vec<u8>, u32)> = if loaded == n {
            // all are in: it can be claimed from now, and one more batch is refused
            self.loading.remove(k);
            self.drops.push(d.clone());
            if d.cards > 0 {
                self.pack_drops.push(d.clone());
            } else {
                self.pic_drops.push(d.clone());
            }
            vec![(b"More".to_vec(), 1)]
        } else {
            let m = 1 + rng.below((n - loaded).min(25) as u64) as usize;
            d.pictures[loaded..loaded + m].iter().map(|(name, s)| (name.as_bytes().to_vec(), *s)).collect()
        };
        let last = batch.len() - 1;
        if rng.below(6) == 0 {
            match rng.below(6) {
                0 => first += 1 + rng.below(3) as usize,
                1 => batch[0].1 = 0,
                2 => batch[0].0 = vec![],
                3 => batch[0].0 = vec![b'P', 0xff, b'x'],
                4 => batch[0].0 = vec![b'p'; 33],
                _ => batch[last].1 += 1,
            }
        }
        let loader = if rng.below(10) == 0 { self.wallets[rng.below(3) as usize] } else { d.payer };
        Instruction {
            program_id: self.c.program,
            accounts: vec![AccountMeta::new_readonly(loader, true), AccountMeta::new_readonly(d.key, false), AccountMeta::new(super::pictures_address(&self.c, &d), false)],
            data: super::add_pictures_data(first, &batch),
        }
    }

    /// The handing back of a drop's collection: most often to its creator, and of a drop that may or
    /// may not be over. One in three is of a drop opened here for it, whose stop is already past, so
    /// that enough go through: each of the others' collections can be handed back once.
    fn hand_back(&mut self, rng: &mut Rng) -> (Instruction, bool) {
        let wallet = self.wallets[rng.below(self.wallets.len() as u64) as usize];
        let d = if rng.below(4) == 0 {
            // a drop of packs opened here for it, with no creator: sold out or past its stop, and its
            // packs all opened or some still sealed. None is ever handed back.
            let (cap, cards) = (1 + rng.below(2), 1 + rng.below(2) as u8);
            let (mut d, key) = prepare(&mut self.c, cap, 0, "Box #", "x/");
            d.pictures = vec![("X".into(), (cap * cards as u64) as u32)];
            d.cards = cards;
            d.creator = Address::default();
            d.stop = [NOON - 200, 0][rng.below(2) as usize];
            open(&mut self.c, &d, &key).expect("a drop of packs does not open");
            super::load_pictures(&mut self.c, &d).expect("the designs");
            self.keys.insert(d.key, key);
            let holder = self.c.funded(10 * SOL);
            if d.stop == 0 {
                let minted = if rng.below(4) == 0 { cap - 1 } else { cap };
                if minted > 0 {
                    let (packs, _) = super::claim_k(&mut self.c, &d, &holder, minted as usize).expect("packs");
                    for p in packs {
                        if rng.below(3) != 0 {
                            super::open_pack(&mut self.c, &d, &holder, &p).expect("a pack opens");
                        }
                    }
                }
            }
            d
        } else if rng.below(3) == 0 {
            let now = self.c.now();
            let (mut d, key) = prepare(&mut self.c, 1 + rng.below(3), 0, "Past #", "p/");
            d.creator = wallet;
            d.stop = [NOON - 200, now + 1, 0][rng.below(3) as usize];
            open(&mut self.c, &d, &key).expect("a drop does not open");
            self.keys.insert(d.key, key);
            d
        } else {
            self.drops[rng.below(self.drops.len() as u64) as usize].clone()
        };
        // on a drop with no creator (every drop of packs), a wallet asks
        let creator = if rng.below(5) == 0 || d.creator == Address::default() { wallet } else { d.creator };
        (hand_back_ix(&self.c, &d, &creator), d.cards > 0)
    }

    /// An opening, of a new account of the program's, with what is asked for chosen among the valid
    /// and the invalid.
    fn open(&mut self, rng: &mut Rng) -> Instruction {
        let key = Keypair::new();
        let (size, owner) = match rng.below(12) {
            0 => (DROP_SIZE + 8, self.c.program),
            1 => (DROP_SIZE, TOKEN),
            _ => (DROP_SIZE, self.c.program),
        };
        let rent = self.c.svm.minimum_balance_for_rent_exemption(size);
        self.c.svm.set_account(key.pubkey(), Account { lamports: rent, data: vec![0; size], owner, ..Default::default() }).unwrap();
        // each thing an opening is given is as it should be nine times in ten, so that enough openings
        // go through, and otherwise chosen among values at and past its limits
        let odd = |rng: &mut Rng| rng.below(10) == 0;
        let text = |rng: &mut Rng, n: usize| (0..n).map(|_| (b'a' + rng.below(26) as u8) as char).collect::<String>();
        let cap = if odd(rng) { [0, 1 << 32, 1 << 33, u64::MAX][rng.below(4) as usize] } else { [1, 2, 1000, u32::MAX as u64][rng.below(4) as usize] };
        let price = if odd(rng) { [1 << 32, u64::MAX][rng.below(2) as usize] } else { [0, 1, 5, 1_000_000][rng.below(4) as usize] };
        let name_len = if odd(rng) { [33, 40][rng.below(2) as usize] } else { [0, 1, 7, 31, 32][rng.below(5) as usize] };
        let uri_len = if odd(rng) { [129, 200][rng.below(2) as usize] } else { [0, 1, 20, 127, 128][rng.below(5) as usize] };
        let coll_name_len = if odd(rng) { 33 } else { [0, 1, 9, 32][rng.below(4) as usize] };
        let coll_uri_len = if odd(rng) { 129 } else { [0, 1, 40, 128][rng.below(4) as usize] };
        let (start, stop) = if odd(rng) {
            [(NOON, NOON), (NOON + 60, 1), (u64::MAX, NOON)][rng.below(3) as usize]
        } else {
            [(0, 0), (0, NOON + 60), (NOON, 0), (NOON, NOON + 61), (1, u64::MAX)][rng.below(5) as usize]
        };
        let (auth, bump) = Address::find_program_address(&[b"auth", key.pubkey().as_ref()], &self.c.program);
        let (collection, coll_bump) = Address::find_program_address(&[b"coll", key.pubkey().as_ref()], &self.c.program);
        // royalties: most often none; shares that add up to 100, or sometimes do not
        let n = if odd(rng) { 6 } else { [0, 0, 0, 1, 2, 5][rng.below(6) as usize] };
        let mut creators: Vec<(Address, u8)> = (0..n).map(|_| (Keypair::new().pubkey(), (100 / n.max(1)) as u8)).collect();
        if n > 0 && !odd(rng) {
            creators[0].1 += (100 % n) as u8;
        }
        // sometimes the same creator twice
        if n > 1 && rng.below(4) == 0 {
            creators[1].0 = creators[0].0;
        }
        // the split: most often none; one to three wallets besides the treasury; and now and then one
        // that is not a split (shares that do not add up, a share of 0, a wallet named twice)
        let treasury = self.wallets[rng.below(self.wallets.len() as u64) as usize];
        let besides: Vec<Address> = self.wallets.iter().copied().filter(|w| *w != treasury).collect();
        let k = [0, 0, 0, 1, 2, 3][rng.below(6) as usize];
        let mut others: Vec<(Address, u8)> = (0..k).map(|j| (besides[j], [1u8, 20, 33][rng.below(3) as usize])).collect();
        if k > 0 && odd(rng) {
            match rng.below(3) {
                0 => others[0].1 = 0,
                1 => others[0].0 = treasury,
                _ => others[0].1 = 100,
            }
        }
        // phases: most often one; a second, or a third, that start in order; and now and then ones that
        // do not (at or before the one before, or at or past the stop), or a price that does not fit
        let p = [0, 0, 0, 1, 2][rng.below(5) as usize];
        let mut at = start;
        let mut phases = vec![];
        for _ in 0..p {
            at = at.saturating_add([1, 10, 60][rng.below(3) as usize]);
            let price = [0, 3, 1_000_000][rng.below(3) as usize];
            let list = if rng.below(3) == 0 { self.wallets[..1 + rng.below(3) as usize].to_vec() } else { vec![] };
            phases.push((at, price, list));
        }
        if p > 0 && odd(rng) {
            match rng.below(4) {
                0 => phases[0].0 = start,
                1 => phases[p - 1].0 = if stop > 0 { stop } else { 0 },
                2 => phases[0].1 = u64::MAX,
                _ => phases[0].0 = start.wrapping_sub(1),
            }
        }
        let d = super::Drop {
            key: key.pubkey(),
            phases,
            auth: if odd(rng) { self.pick(rng) } else { auth },
            bump: if odd(rng) { rng.below(256) as u8 } else { bump },
            treasury,
            others,
            creator: if odd(rng) { Address::default() } else { self.wallets[rng.below(self.wallets.len() as u64) as usize] },
            list: if rng.below(3) == 0 { self.wallets[..1 + rng.below(4) as usize].to_vec() } else { vec![] },
            pictures: vec![],
            cards: 0,
            collection: if odd(rng) { self.pick(rng) } else { collection },
            coll_bump: if odd(rng) { rng.below(256) as u8 } else { coll_bump },
            coll_name: text(rng, coll_name_len),
            coll_uri: text(rng, coll_uri_len),
            royalty: if odd(rng) { 10001 } else { [0, 500, 10000][rng.below(3) as usize] },
            creators,
            payer: self.wallets[rng.below(3) as usize],
            cap,
            price,
            limit: [0, 0, 0, 1, 2, 5, u32::MAX][rng.below(7) as usize],
            start,
            stop,
            name: text(rng, name_len),
            uri: text(rng, uri_len),
        };
        // sometimes someone has sent lamports to the collection's address
        if odd(rng) {
            self.c.svm.set_account(collection, Account { lamports: 1 + rng.below(SOL), ..Default::default() }).unwrap();
        }
        // one in two is a drop of pictures, whose pictures account is made as the drop's keypair would,
        // but now and then of the wrong size or not the program's; and of those, one in two a drop of
        // packs, of 1 to 5 cards, and now and then of more
        let mut d = d;
        if odd(rng) && rng.below(2) == 0 {
            // cards per pack with no pictures, which is refused
            d.cards = 1 + rng.below(5) as u8;
        }
        if rng.below(2) == 0 {
            if rng.below(2) == 0 {
                d.cards = if odd(rng) { [0, 6, 255][rng.below(3) as usize] } else { 1 + rng.below(5) as u8 };
                // a drop of packs names no creator, but now and then one, which is refused
                if !odd(rng) {
                    d.creator = Address::default();
                }
                // packs and cards Core can count, but now and then more
                if d.cap > u32::MAX as u64 / 6 && !odd(rng) {
                    d.cap = 1000;
                }
            }
            let n = if odd(rng) { 101 } else { [1usize, 3, 100][rng.below(3) as usize] };
            d.pictures = (0..n).map(|i| (format!("P{i}"), 1)).collect();
            // as many NFTs as pictures at the least, but now and then fewer
            if !odd(rng) {
                d.cap = d.cap.max(n as u64);
            }
            let size = if odd(rng) { super::pictures_size(n + 1) } else { super::pictures_size(n) };
            let owner = if odd(rng) { SYSTEM } else { self.c.program };
            let lamports = self.c.svm.minimum_balance_for_rent_exemption(size);
            self.c.svm.set_account(super::pictures_address(&self.c, &d), Account { lamports, data: vec![0; size], owner, ..Default::default() }).unwrap();
        }
        // sometimes an account that is a drop already
        let d = if rng.below(15) == 0 { super::Drop { key: self.drops[0].key, ..d } } else { d };
        self.keys.insert(key.pubkey(), key);
        let mut ix = open_ix(&self.c, &d);
        // one opening in three has prefixes of more than letters: characters of several bytes, and
        // in a third of those some bytes that are no character at all
        let at = super::OPEN_HEADER;
        if rng.below(3) == 0 && ix.data.len() >= at + name_len + uri_len {
            let wrong = rng.below(3) == 0;
            let name = super::nearly_text(rng, name_len, wrong);
            let uri = super::nearly_text(rng, uri_len, wrong);
            ix.data[at..at + name_len].copy_from_slice(&name);
            ix.data[at + name_len..at + name_len + uri_len].copy_from_slice(&uri);
        }
        ix
    }

    /// One thing done to an instruction that it was not written with. Returns what, for the report.
    fn mangle(&self, ix: &mut Instruction, rng: &mut Rng) -> String {
        let n = ix.accounts.len() as u64;
        match rng.below(9) {
            0 | 1 if n > 0 => {
                let k = rng.below(n) as usize;
                ix.accounts[k].pubkey = self.pick(rng);
                format!("account {k} replaced")
            }
            2 if n > 0 => {
                let k = rng.below(n) as usize;
                ix.accounts[k].is_writable ^= true;
                format!("account {k} writable flipped")
            }
            3 if n > 0 => {
                let k = rng.below(n) as usize;
                ix.accounts[k].is_signer ^= true;
                format!("account {k} signer flipped")
            }
            4 if n > 1 => {
                let (j, k) = (rng.below(n) as usize, rng.below(n) as usize);
                ix.accounts[k].pubkey = ix.accounts[j].pubkey;
                format!("account {k} named as account {j}")
            }
            5 if n > 0 => {
                ix.accounts.pop();
                "the last account left out".into()
            }
            6 => {
                ix.accounts.push(AccountMeta::new_readonly(self.pick(rng), false));
                "an account added".into()
            }
            7 => {
                let variants: [Vec<u8>; 8] = [vec![], vec![0], vec![1], vec![2], vec![255], vec![1, 0], vec![1, 0, 0, 0, 0], claim_data(1, &[[7; 32]; 2])];
                ix.data = variants[rng.below(8) as usize].clone();
                "the data replaced".into()
            }
            _ => {
                if rng.below(2) == 0 && !ix.data.is_empty() {
                    let k = rng.below(ix.data.len() as u64) as usize;
                    ix.data[k] ^= 1 << rng.below(8);
                    format!("a bit of data byte {k} flipped")
                } else {
                    ix.data.push(rng.below(256) as u8);
                    "a byte of data added".into()
                }
            }
        }
    }
}

// ---------------------------------------------------------------- the comparison

#[derive(Default)]
struct Tally {
    went: u32,
    /// of those that went through, how many named an account twice
    twice: u32,
    refused: u32,
    at_call: u32,
    skipped: u32,
    differ: u32,
    /// claims `claimReady` said would go through, and of those, how many the real chain refused
    ready: u32,
    ready_refused: u32,
    first: String,
    codes: std::collections::BTreeMap<String, u32>,
}


/// Tries the instruction `at` of `ixs`, the program's, on both sides and compares them. The others are
/// another program's or Compute Budget's, with no accounts, which the program's own instruction is
/// tried beside.
fn compare(w: &mut World, model: &mut Model, ixs: Vec<Instruction>, at: usize, what: &str, t: &mut Tally) -> bool {
    let mut ixs = ixs;
    // only keys there is a keypair for can sign, and the chain's payer is no instruction's account
    let payer = w.c.payer.pubkey();
    for m in ixs[at].accounts.iter_mut() {
        if m.pubkey == payer {
            m.pubkey = w.wallets[0];
        }
        if m.is_signer && !w.keys.contains_key(&m.pubkey) {
            m.is_signer = false;
        }
    }
    let ix = ixs[at].clone();
    let sysvar = instructions_sysvar(&w.c, &ixs, at, &payer);
    let (input, entries) = serialize(&w.c, &ix, &sysvar);
    let mut regions = vec![];
    for e in &entries {
        if let Some(at) = e.at {
            // the account's owner, lamports, length and data, up to as much as any account here has
            regions.push((at, DATA));
        }
    }
    let rent = w.c.svm.minimum_balance_for_rent_exemption(0) / 128;
    let (rc, ready, called_lean, parts) = model.run(&input, w.c.now(), rent, &regions);
    if ready {
        t.ready += 1;
    }

    // the real side
    let mut signer_keys: Vec<Address> = vec![];
    for m in &ix.accounts {
        if m.is_signer && !signer_keys.contains(&m.pubkey) {
            signer_keys.push(m.pubkey);
        }
    }
    let signers: Vec<&Keypair> = signer_keys.iter().map(|k| &w.keys[k]).collect();
    w.c.svm.expire_blockhash();
    let msg = Message::new(&ixs, Some(&payer));
    let mut all: Vec<&Keypair> = vec![&w.c.payer];
    all.extend(signers);
    let tx = Transaction::new(&all, msg, w.c.svm.latest_blockhash());
    let real = match w.c.svm.send_transaction(tx) {
        Ok(m) => Ok(m.logs),
        Err(e) => Err((format!("{:?}", e.err), e.meta.logs)),
    };

    // for the report: each account as it was before, and how the instruction named it
    let described: Vec<String> = ix
        .accounts
        .iter()
        .map(|m| {
            let a = account_for(&w.c, &m.pubkey, &sysvar);
            let key = m.pubkey.to_string();
            let owner = a.owner.to_string();
            format!("{}{}{} owner {} {}B{}", &key[..6], if m.is_signer { " S" } else { "" }, if m.is_writable { " W" } else { "" }, &owner[..6], a.data.len(), if a.executable { " X" } else { "" })
        })
        .collect();
    let differ = |t: &mut Tally, why: String| {
        t.differ += 1;
        if std::env::var("DIFF_VERBOSE").is_ok() {
            eprintln!("DIFFER {what}: {why}\n      its accounts: {}", described.join(" | "));
        }
        if t.first.is_empty() {
            t.first = format!("{what}: {why}\n      its accounts: {}", described.join(" | "));
        }
    };
    // a claim `claimReady` calls good must go through on the real chain too: under the two models
    // that is a theorem (claim_goes_through), and this is the real Core and the real runtime
    if ready {
        if let Err((err, _)) = &real {
            t.ready_refused += 1;
            differ(t, format!("claimReady or openReady said this goes through, but the real chain refused it: {err}"));
        }
    }
    match real {
        Err((err, logs)) => {
            let called = logs.iter().any(|l| l.contains("invoke [2]"));
            // the runtime refusing the seeds a program signs a call with (they must give an address
            // that is not a point of the curve) is also at the call, though it is reported as the
            // program failing to complete
            let at_call = at_a_call(&err) || logs.iter().any(|l| l.contains("Could not create program address with signer seeds"));
            if !err.starts_with(&format!("InstructionError({at}, ")) && !at_call {
                // the transaction itself was not accepted: nothing ran
                t.skipped += 1;
            } else if called || at_call {
                // it failed inside or at a call: the Lean side must have reached the call, where it
                // either went on, or its model of the system program refused too (which it does with
                // 1, the system program's own code for a transfer that cannot be paid, and its only
                // way to say that an account it must write to is not writable). Having gone on, it
                // may also have been refused later by the program itself, as a claim of several or an
                // opening of a pack can be after its first call: then a call of the Lean side's must
                // have gone through.
                if rc == 0 || rc == 1 || Some(rc) == code(&err, at) || (called_lean && (6000..7000).contains(&rc)) {
                    t.at_call += 1;
                } else {
                    differ(t, format!("failed at a call with {err}, but as Lean returned {rc}"));
                }
            } else {
                match code(&err, at) {
                    Some(c) if c == rc => {
                        t.refused += 1;
                        let name = err.strip_prefix(&format!("InstructionError({at}, ")).and_then(|e| e.strip_suffix(')')).unwrap_or(&err);
                        *t.codes.entry(name.to_string()).or_default() += 1;
                    }
                    Some(_) => differ(t, format!("refused with {err}, but as Lean returned {rc}")),
                    None => differ(t, format!("failed with {err}, which the program has no way to return (as Lean: {rc}); its last logs: {:?}", logs.iter().rev().take(4).collect::<Vec<_>>())),
                }
            }
        }
        Ok(_) => {
            if rc != 0 {
                differ(t, format!("went through, but as Lean returned {rc}"));
                return true;
            }
            let mut part = 0;
            for e in entries.iter() {
                if e.at.is_none() {
                    continue;
                }
                let owner = &parts[part];
                let lamports = u64::from_le_bytes(parts[part + 1][..].try_into().unwrap());
                let len = u64::from_le_bytes(parts[part + 2][..].try_into().unwrap()) as usize;
                let data = &parts[part + 3];
                part += 4;
                // every account, whoever's it is: the Lean side has a model of the System program and
                // one of Core, and they must have left exactly what the real ones did
                let a = account_for(&w.c, &e.key, &sysvar);
                if a.owner.as_ref() != &owner[..] {
                    differ(t, format!("{} is {}'s, but as Lean another program's", e.key, a.owner));
                    return true;
                }
                if a.lamports != lamports {
                    differ(t, format!("{} has {} lamports, but as Lean {}", e.key, a.lamports, lamports));
                    return true;
                }
                if a.data.len() != len || a.data[..len.min(data.len())] != data[..len.min(data.len())] {
                    differ(t, format!("{} has {} bytes of data {:02x?}, but as Lean {} bytes {:02x?}", e.key, a.data.len(), &a.data[..a.data.len().min(DATA)], len, &data[..len.min(data.len())]));
                    return true;
                }
            }
            t.went += 1;
            if entries.iter().any(|e| e.at.is_none()) {
                t.twice += 1;
            }
            return true;
        }
    }
    false
}

pub fn run(r: &mut Report, drop_so: &[u8], core_so: &[u8], model_path: &Path, cases: u32) {
    println!("--- the program as Lean beside the program as compiled: {cases} instructions");
    let mut w = World::new(drop_so, core_so);
    let mut model = Model::start(model_path);
    let mut rng = Rng(0xD1F7_5EED_0BAD_C0DE);
    let mut claims = Tally::default();
    let mut pic_claims = Tally::default();
    let mut opens = Tally::default();
    let mut pic_opens = Tally::default();
    let mut backs = Tally::default();
    let mut adds = Tally::default();
    let mut pack_opens = Tally::default();
    let mut pack_claims = Tally::default();
    let mut openings = Tally::default();
    let mut pack_backs = Tally::default();
    for _ in 0..cases {
        // the time: before, in and after the drops' starts and stops
        let t = [NOON - 100, NOON - 10, NOON, NOON + 9, NOON + 10, NOON + 49, NOON + 50, NOON + 99, NOON + 100, NOON + 1000][rng.below(10) as usize];
        w.c.set_time(t);
        let kind = [0, 0, 0, 1, 1, 1, 1, 2, 2, 3, 4, 4][rng.below(12) as usize];
        // what kind of drop: 0 claimed directly, 1 of pictures, 2 of packs
        let (mut ix, class) = match kind {
            0 => {
                let ix = w.open(&mut rng);
                let class = if ix.data.get(346).is_some_and(|n| *n != 0) { 2 } else if ix.data.get(345).is_some_and(|n| *n != 0) { 1 } else { 0 };
                (ix, class)
            }
            1 => w.claim(&mut rng),
            2 => {
                let (ix, packs) = w.hand_back(&mut rng);
                (ix, if packs { 2 } else { 0 })
            }
            3 => (w.add_pictures(&mut rng), 0),
            _ => (w.open_pack(&mut rng), 2),
        };
        let pictures = class == 1 || kind == 4;
        let mut what = String::from(["an opening", "a claim", "a handing back", "pictures added", "a pack opened"][kind]);
        if class == 1 {
            what.push_str(" on a drop of pictures");
        } else if class == 2 && kind != 4 {
            what.push_str(if kind == 2 { " of a drop of packs" } else { " on a drop of packs" });
        }
        // a third as written, a third with one thing done to them, a third with two
        for _ in 0..rng.below(3) {
            what.push_str(", ");
            what.push_str(&w.mangle(&mut ix, &mut rng));
        }
        // a claim on a drop of pictures, now and then in a transaction with another instruction before
        // or after it: Compute Budget's, which it may share its transaction with, or the Memo program's,
        // which it may not
        let budget = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [vec![2], 400_000u32.to_le_bytes().to_vec()].concat() };
        let memo = Instruction { program_id: MEMO, accounts: vec![], data: b"hello".to_vec() };
        let (ixs, at) = if (pictures || class == 2) && (kind == 1 || kind == 4) && rng.below(5) == 0 {
            let other = if rng.below(2) == 0 { budget } else { memo };
            what.push_str(&format!(", {} {}", if other.program_id == MEMO { "a memo" } else { "Compute Budget" }, if rng.below(2) == 0 { "before" } else { "after" }));
            if what.ends_with("before") { (vec![other, ix], 1) } else { (vec![ix, other], 0) }
        } else {
            (vec![ix], 0)
        };
        let t = match kind {
            0 if class == 2 => &mut pack_opens,
            0 if class == 1 => &mut pic_opens,
            0 => &mut opens,
            1 if class == 2 => &mut pack_claims,
            1 if class == 1 => &mut pic_claims,
            1 => &mut claims,
            2 if class == 2 => &mut pack_backs,
            2 => &mut backs,
            3 => &mut adds,
            _ => &mut openings,
        };
        let mine = ixs[at].clone();
        if compare(&mut w, &mut model, ixs, at, &what, t) {
            w.after(&mine);
        }
    }
    for (name, t) in [
        ("openings", &opens),
        ("openings of drops of pictures", &pic_opens),
        ("openings of drops of packs", &pack_opens),
        ("claims", &claims),
        ("claims on drops of pictures", &pic_claims),
        ("claims on drops of packs", &pack_claims),
        ("openings of packs", &openings),
        ("handings back", &backs),
        ("handings back of drops of packs", &pack_backs),
        ("pictures added", &adds),
    ] {
        r.check(
            &format!("{name}: the compiled program and the Lean definition agree on every one"),
            t.differ == 0,
            if t.differ == 0 {
                format!("{} went through with the same result, {} of them with an account named twice, {} refused with the same error, {} failed at or inside a call, which the Lean side had reached, {} not accepted as transactions{}", t.went, t.twice, t.refused, t.at_call, t.skipped, if t.ready > 0 { format!("; {} were called ready by {}, and the real chain refused {} of those", t.ready, if name == "openings of packs" { "openReady" } else { "claimReady" }, t.ready_refused) } else { String::new() })
            } else {
                format!("{} differ; the first: {}", t.differ, t.first)
            },
        );
        let codes: Vec<String> = t.codes.iter().map(|(k, v)| format!("{k} × {v}")).collect();
        println!("      the errors both sides gave: {}", codes.join(", "));
        // a claim by its drop's own treasury is the one instruction that goes through naming an account twice
        let twice = match name {
            "claims" => t.twice >= 2,
            "claims on drops of pictures" | "claims on drops of packs" => true,
            // fewer are tried: one opening in three, and of those one in two
            "openings of drops of pictures" | "openings of drops of packs" => t.twice == 0 && t.went >= 5,
            _ => t.twice == 0,
        };
        let enough = if name.starts_with("openings of drops") {
            twice && t.refused >= 30
        } else if name == "handings back of drops of packs" {
            // none goes through: a drop of packs names no creator
            twice && t.went == 0 && t.refused >= 30
        } else {
            t.went >= 20 && t.refused >= 50 && twice
        };
        r.check(&format!("{name}: enough of each kind were tried to mean something"), enough, String::new());
        if name.starts_with("claims") || name == "openings of packs" {
            // and enough claims the proof is about, for the test of it to mean something
            r.check(&format!("{name}: {} called enough of them ready", if name == "openings of packs" { "openReady" } else { "claimReady" }), t.ready >= 20, format!("{} ready", t.ready));
        }
    }
}
