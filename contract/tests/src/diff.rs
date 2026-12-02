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
    fn run(&mut self, input: &[u8], now: u64, rent: u64, regions: &[(usize, usize)]) -> (u64, bool, Vec<Vec<u8>>) {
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
        (rc, ready, parts)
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
/// of which the system program is the one used here, and the program the transaction calls. Another
/// program named as an account, such as SPL Token or Metaplex Core, can be writable.
fn demoted(c: &Chain, key: &Address) -> bool {
    *key == SYSTEM || *key == c.program
}

/// The input Agave hands a program for `ix` (`serialize_parameters_aligned`), from the accounts as
/// they are now: the count; each account in the instruction's order, as a full entry the first time
/// it is named (marker 0xFF, signer, writable, executable, four bytes of padding, key, owner,
/// lamports, data length, data, 10,240 spare bytes, padding to a multiple of 8, rent epoch) and as the
/// index of that entry after; then the instruction's data and the program's address. An account's
/// privileges are the transaction's, so the union of what the instruction's mentions of it ask for.
fn serialize(c: &Chain, ix: &Instruction) -> (Vec<u8>, Vec<Entry>) {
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
        let a = c.svm.get_account(&m.pubkey).unwrap_or_default();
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
fn code(err: &str) -> Option<u64> {
    let inner = err.strip_prefix("InstructionError(0, ")?.strip_suffix(')')?;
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
        let mut pool = vec![SYSTEM, CORE, TOKEN, c.program];
        pool.extend(&wallets);
        pool.extend(&odd);
        pool.extend(&collections);
        pool.extend(drops.iter().map(|d| d.key));
        pool.extend(drops.iter().map(|d| d.auth));
        pool.extend(drops.iter().map(|d| d.treasury));
        World { c, keys, drops, wallets, pool }
    }

    fn pick(&self, rng: &mut Rng) -> Address {
        self.pool[rng.below(self.pool.len() as u64) as usize]
    }

    /// A claim that would go through if nothing else is done to it (and the drop is not sold out, and
    /// the buyer can pay).
    fn claim(&mut self, rng: &mut Rng) -> Instruction {
        let d = self.drops[rng.below(self.drops.len() as u64) as usize].clone();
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
        ix
    }

    /// The handing back of a drop's collection: most often to its creator, and of a drop that may or
    /// may not be over. One in three is of a drop opened here for it, whose stop is already past, so
    /// that enough go through: each of the others' collections can be handed back once.
    fn hand_back(&mut self, rng: &mut Rng) -> Instruction {
        let wallet = self.wallets[rng.below(self.wallets.len() as u64) as usize];
        let d = if rng.below(3) == 0 {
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
        let creator = if rng.below(5) == 0 { wallet } else { d.creator };
        hand_back_ix(&self.c, &d, &creator)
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


/// Tries `ix` on both sides and compares them.
fn compare(w: &mut World, model: &mut Model, ix: Instruction, what: &str, t: &mut Tally) {
    let mut ix = ix;
    // only keys there is a keypair for can sign, and the chain's payer is no instruction's account
    let payer = w.c.payer.pubkey();
    for m in ix.accounts.iter_mut() {
        if m.pubkey == payer {
            m.pubkey = w.wallets[0];
        }
        if m.is_signer && !w.keys.contains_key(&m.pubkey) {
            m.is_signer = false;
        }
    }
    let (input, entries) = serialize(&w.c, &ix);
    let mut regions = vec![];
    for e in &entries {
        if let Some(at) = e.at {
            // the account's owner, lamports, length and data, up to as much as any account here has
            regions.push((at, DATA));
        }
    }
    let rent = w.c.svm.minimum_balance_for_rent_exemption(0) / 128;
    let (rc, ready, parts) = model.run(&input, w.c.now(), rent, &regions);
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
    let msg = Message::new(&[ix.clone()], Some(&payer));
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
            let a = w.c.svm.get_account(&m.pubkey).unwrap_or_default();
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
            differ(t, format!("claimReady said this claim goes through, but the real chain refused it: {err}"));
        }
    }
    match real {
        Err((err, logs)) => {
            let called = logs.iter().any(|l| l.contains("invoke [2]"));
            // the runtime refusing the seeds a program signs a call with (they must give an address
            // that is not a point of the curve) is also at the call, though it is reported as the
            // program failing to complete
            let at_call = at_a_call(&err) || logs.iter().any(|l| l.contains("Could not create program address with signer seeds"));
            if !err.starts_with("InstructionError(0, ") && !at_call {
                // the transaction itself was not accepted: nothing ran
                t.skipped += 1;
            } else if called || at_call {
                // it failed inside or at a call: the Lean side must have reached the call, where it
                // either went on, or its model of the system program refused too (which it does with
                // 1, the system program's own code for a transfer that cannot be paid, and its only
                // way to say that an account it must write to is not writable)
                if rc == 0 || rc == 1 || Some(rc) == code(&err) {
                    t.at_call += 1;
                } else {
                    differ(t, format!("failed at a call with {err}, but as Lean returned {rc}"));
                }
            } else {
                match code(&err) {
                    Some(c) if c == rc => {
                        t.refused += 1;
                        let name = err.strip_prefix("InstructionError(0, ").and_then(|e| e.strip_suffix(')')).unwrap_or(&err);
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
                return;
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
                let a = w.c.svm.get_account(&e.key).unwrap_or_default();
                if a.owner.as_ref() != &owner[..] {
                    differ(t, format!("{} is {}'s, but as Lean another program's", e.key, a.owner));
                    return;
                }
                if a.lamports != lamports {
                    differ(t, format!("{} has {} lamports, but as Lean {}", e.key, a.lamports, lamports));
                    return;
                }
                if a.data.len() != len || a.data[..len.min(data.len())] != data[..len.min(data.len())] {
                    differ(t, format!("{} has {} bytes of data {:02x?}, but as Lean {} bytes {:02x?}", e.key, a.data.len(), &a.data[..a.data.len().min(DATA)], len, &data[..len.min(data.len())]));
                    return;
                }
            }
            t.went += 1;
            if entries.iter().any(|e| e.at.is_none()) {
                t.twice += 1;
            }
        }
    }
}

pub fn run(r: &mut Report, drop_so: &[u8], core_so: &[u8], model_path: &Path, cases: u32) {
    println!("--- the program as Lean beside the program as compiled: {cases} instructions");
    let mut w = World::new(drop_so, core_so);
    let mut model = Model::start(model_path);
    let mut rng = Rng(0xD1F7_5EED_0BAD_C0DE);
    let mut claims = Tally::default();
    let mut opens = Tally::default();
    let mut backs = Tally::default();
    for _ in 0..cases {
        // the time: before, in and after the drops' starts and stops
        let t = [NOON - 100, NOON - 10, NOON, NOON + 9, NOON + 10, NOON + 49, NOON + 50, NOON + 99, NOON + 100, NOON + 1000][rng.below(10) as usize];
        w.c.set_time(t);
        let kind = [0, 1, 1, 2][rng.below(4) as usize];
        let mut ix = match kind {
            0 => w.open(&mut rng),
            1 => w.claim(&mut rng),
            _ => w.hand_back(&mut rng),
        };
        let mut what = String::from(["an opening", "a claim", "a handing back"][kind]);
        // a third as written, a third with one thing done to them, a third with two
        for _ in 0..rng.below(3) {
            what.push_str(", ");
            what.push_str(&w.mangle(&mut ix, &mut rng));
        }
        compare(&mut w, &mut model, ix, &what, [&mut opens, &mut claims, &mut backs][kind]);
    }
    for (name, t) in [("openings", &opens), ("claims", &claims), ("handings back", &backs)] {
        r.check(
            &format!("{name}: the compiled program and the Lean definition agree on every one"),
            t.differ == 0,
            if t.differ == 0 {
                format!("{} went through with the same result, {} of them with an account named twice, {} refused with the same error, {} failed at or inside a call, which the Lean side had reached, {} not accepted as transactions{}", t.went, t.twice, t.refused, t.at_call, t.skipped, if t.ready > 0 { format!("; {} were called ready by claimReady, and the real chain refused {} of those", t.ready, t.ready_refused) } else { String::new() })
            } else {
                format!("{} differ; the first: {}", t.differ, t.first)
            },
        );
        let codes: Vec<String> = t.codes.iter().map(|(k, v)| format!("{k} × {v}")).collect();
        println!("      the errors both sides gave: {}", codes.join(", "));
        // a claim by its drop's own treasury is the one instruction that goes through naming an account twice
        let twice = if name == "claims" { t.twice >= 2 } else { t.twice == 0 };
        r.check(&format!("{name}: enough of each kind were tried to mean something"), t.went >= 20 && t.refused >= 50 && twice, String::new());
        if name == "claims" {
            // and enough claims the proof is about, for the test of it to mean something
            r.check("claims: claimReady called enough of them ready", t.ready >= 20, format!("{} ready", t.ready));
        }
    }
}
