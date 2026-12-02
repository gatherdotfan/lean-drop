import LeanDrop.Program

/-!
# A model of Metaplex Core, as far as a drop uses it

lean-svm has a model of the System program and none of Metaplex Core. This is one, of the four
instructions `LeanDrop.Program` sends Core and of nothing else:

* `CreateCollectionV1`, with no plugins or with one `Royalties` plugin that has no rule set and no
  authority;
* `CreateV1`, of an asset into a collection, with no plugins;
* `UpdateCollectionV1`, with no new name and no new URI: a change of update authority, or nothing;
* `BurnV1`, by its owner, of an asset in a collection with no plugins and no compression proof.

For each it says when Core goes through and exactly what it leaves: every byte of the accounts it
writes, their lengths, their owners, and the lamports it moves. It is our reading of Core, not Core:
nothing here is proven of the program at `CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`. What ties the
two together is `make diff`, which runs the real Core in LiteSVM beside this model on the same
instructions and compares every account byte for byte.

What it is and is not:

* **Where the real Core goes through, the model is meant to do exactly the same.** That is what the
  test checks.
* **Where the real Core refuses, the model may still go through.** Core checks more than is here (that
  an address is not already in use by another program in ways the caller's memory cannot show, rules of
  plugins this program never makes, and so on), and the runtime itself checks, before Core runs, that the
  caller may sign for what it marks as signing, which lean-svm does not model. So a theorem that rests on
  this model is about calls that go through: it says what a successful call left, not that a call
  succeeds.
* It covers the encodings this program sends. Anything else (other plugins, a new name in an update,
  an asset with no collection) it refuses, which is not what Core does with them.

`rentPerByte` is what the cluster asks, in lamports, for each byte of an account that is to stay: an
account of `n` bytes needs `(128 + n)` times it. It is a parameter because it is the cluster's to set.
-/

open LeanSVM

namespace LeanDrop.CoreModel

/-- What Core keeps in every asset it makes, beside its rent: 0.0015 SOL. -/
def assetFee : UInt64 := 1500000

/-- The lamports an account of `len` bytes must hold to stay. -/
def rent (rentPerByte len : UInt64) : UInt64 := (128 + len) * rentPerByte

/-- `n` bytes of `mem` from `base`. -/
def bytes (mem : UInt64 → UInt8) (base : UInt64) (n : Nat) : List UInt8 :=
  (List.range n).map fun i => mem (base + i.toUInt64)

/-- `mem`, with `bs` over it from `base`. -/
def write (bs : List UInt8) (base : UInt64) (mem : UInt64 → UInt8) : UInt64 → UInt8 := fun a =>
  let off := a - base
  if off < bs.length.toUInt64 then bs.getD off.toNat 0 else mem a

/-- A 32-bit number, low byte first. -/
def le32 (n : UInt64) : List UInt8 :=
  [n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]

/-- A 64-bit number, low byte first. -/
def le64 (n : UInt64) : List UInt8 := le32 n ++ le32 (n >>> 32)

/-- Are the 32 bytes at `p` and at `q` the same? -/
def keyEq (mem : UInt64 → UInt8) (p q : UInt64) : Bool :=
  memReadU64 mem p == memReadU64 mem q && memReadU64 mem (p + 8) == memReadU64 mem (q + 8) &&
  memReadU64 mem (p + 16) == memReadU64 mem (q + 16) && memReadU64 mem (p + 24) == memReadU64 mem (q + 24)

/-- Is the address at `p` Metaplex Core's? Core reads an optional account as absent when it is given
its own address in its place. -/
def isCore (mem : UInt64 → UInt8) (p : UInt64) : Bool :=
  memReadU64 mem p == CORE_W0 && memReadU64 mem (p + 8) == CORE_W1 &&
  memReadU64 mem (p + 16) == CORE_W2 && memReadU64 mem (p + 24) == CORE_W3

/-- Is the address at `p` the System program's: 32 zeros? -/
def isSystem (mem : UInt64 → UInt8) (p : UInt64) : Bool :=
  memReadU64 mem p == 0 && memReadU64 mem (p + 8) == 0 &&
  memReadU64 mem (p + 16) == 0 && memReadU64 mem (p + 24) == 0

/-- Where the instruction's `i`th account's address is. -/
def metaKey (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : UInt64) : UInt64 :=
  memReadU64 mem (inv.metasPtr + 16 * i)

/-- Did the instruction name its `i`th account as writable? -/
def metaWritable (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : UInt64) : Bool :=
  mem (inv.metasPtr + 16 * i + 8) != 0

/-- Did the instruction name its `i`th account as signing? (That the caller may sign for it is the
runtime's to check before Core runs, and is not modelled.) -/
def metaSigner (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : UInt64) : Bool :=
  mem (inv.metasPtr + 16 * i + 9) != 0

/-- The account the call was handed whose address is the one at `keyPtr`, if it was handed one. -/
def info? (mem : UInt64 → UInt8) (infos : List CpiAccountInfo) (keyPtr : UInt64) :
    Option CpiAccountInfo :=
  infos.find? fun a => keyEq mem a.keyPtr keyPtr

/-- An account nobody has made anything of: no lamports, no data, the System program's. -/
def isEmpty (mem : UInt64 → UInt8) (a : CpiAccountInfo) : Bool :=
  memReadU64 mem a.lamportsPtr == 0 && a.dataLen == 0 && isSystem mem a.ownerPtr

/-- Core's own account, holding a collection? -/
def isCollection (mem : UInt64 → UInt8) (inv : CpiInvocation) (a : CpiAccountInfo) : Bool :=
  keyEq mem a.ownerPtr inv.progKeyPtr && a.dataLen >= 49 && mem a.dataPtr == 5

/-- A write: bytes, and where they go. What a call to Core leaves is given as a list of these, so that
it can be read as data as well as applied to memory. -/
abbrev Patch := UInt64 × List UInt8

/-- `mem` with each of `ps` written over it, in order. -/
def apply (ps : List Patch) (mem : UInt64 → UInt8) : UInt64 → UInt8 :=
  ps.foldl (fun m p => write p.2 p.1 m) mem

/-- The account's data becomes `bs`: the bytes, and their number where the runtime keeps it (after the
lamports) and where the caller's own description of the account has it. -/
def setData (a : CpiAccountInfo) (bs : List UInt8) : List Patch :=
  [(a.dataPtr, bs), (a.lamportsPtr + 8, le64 bs.length.toUInt64), (a.infoPtr + 16, le64 bs.length.toUInt64)]

/-- `payer` pays `lamports` into `into`, which becomes Core's with `bs` as its data. -/
def make (mem : UInt64 → UInt8) (inv : CpiInvocation) (into payer : CpiAccountInfo) (bs : List UInt8)
    (lamports : UInt64) : List Patch :=
  setData into bs ++
    [(into.ownerPtr, bytes mem inv.progKeyPtr 32), (into.lamportsPtr, le64 lamports),
     (payer.lamportsPtr, le64 (memReadU64 mem payer.lamportsPtr - lamports))]

/-- The sum of the shares of the `k` royalty creators at `p`, 33 bytes each: an address and a share. -/
def shares (mem : UInt64 → UInt8) (p : UInt64) (k : Nat) : Nat :=
  ((List.range k).map fun i => (mem (p + 33 * i.toUInt64 + 32)).toNat).sum

/-- Are the addresses of the `k` royalty creators at `p` all different? -/
def distinctCreators (mem : UInt64 → UInt8) (p : UInt64) (k : Nat) : Bool :=
  (List.range k).all fun i => (List.range i).all fun j =>
    !keyEq mem (p + 33 * i.toUInt64) (p + 33 * j.toUInt64)

/-- `CreateCollectionV1`. Accounts: the collection (writable, signing), its update authority (absent:
the payer), the payer (writable, signing), the System program. Data: `[1, name, uri, plugins]`.

The collection must be an empty account, and the payer able to pay its rent. What is made is
`[5, update authority, name, uri, 0 minted, 0 held]`, and after it, if a `Royalties` plugin was asked
for, Core's header (`3` and where its registry is), the plugin as it was given, and the registry (`4`,
one entry: Royalties, no authority, where the plugin is; and no entries of the other kind). -/
def createCollection (rentPerByte : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × List Patch :=
  let d := inv.dataPtr
  let n := (memReadU32 mem (d + 1)).toUInt64
  let u := (memReadU32 mem (d + 5 + n)).toUInt64
  let pl := d + 9 + n + u
  match info? mem inv.infos (metaKey mem inv 0), info? mem inv.infos (metaKey mem inv 2) with
  | some coll, some payer =>
    let auth := if isCore mem (metaKey mem inv 1) then payer.keyPtr else metaKey mem inv 1
    let base := [5] ++ bytes mem auth 32 ++ bytes mem (d + 1) (8 + n + u).toNat ++ le64 0
    let k := (memReadU32 mem (pl + 8)).toUInt64
    let after := pl + 12 + 33 * k
    let royalties := mem pl == 1
    let wellFormed :=
      if royalties then
        -- one plugin, Royalties, with no rule set and an authority that is no one
        memReadU32 mem (pl + 1) == 1 && mem (pl + 5) == 0 && mem after == 0 &&
        mem (after + 1) == 1 && mem (after + 2) == 0 &&
        -- which Core checks: at most 100%, shares that add up to 100, no creator twice
        (mem (pl + 6)).toNat + 256 * (mem (pl + 7)).toNat ≤ 10000 &&
        shares mem (pl + 12) k.toNat == 100 && distinctCreators mem (pl + 12) k.toNat
      else mem pl == 0
    let made :=
      if royalties then
        let plugin := base.length.toUInt64 + 9
        base ++ [3] ++ le64 (plugin + 8 + 33 * k) ++ bytes mem (pl + 5) (8 + 33 * k).toNat
          ++ [4] ++ le32 1 ++ [0, 0] ++ le64 plugin ++ le32 0
      else base
    let cost := rent rentPerByte made.length.toUInt64
    if coll.isWritable && metaWritable mem inv 0 && metaSigner mem inv 0 && isEmpty mem coll &&
        payer.isWritable && metaWritable mem inv 2 && metaSigner mem inv 2 &&
        !keyEq mem coll.keyPtr payer.keyPtr && wellFormed &&
        memReadU64 mem payer.lamportsPtr >= cost then
      (0, make mem inv coll payer made cost)
    else (1, [])
  | _, _ => (1, [])

/-- `CreateV1`, of an asset into a collection. Accounts: the asset (writable, signing), the collection
(writable), the collection's update authority (signing), the payer (writable, signing), the owner
(absent: the payer), the asset's own update authority (which must be absent, the asset taking its
collection's), the System program, a log wrapper. Data: `[0, 0, name, uri, 0]`.

The asset must be an empty account; the collection Core's, a collection, with that authority; and the
payer able to pay the asset's rent and Core's fee, both of which stay in the asset. What is made is
`[1, owner, 2, collection, name, uri, 0]`, and the collection counts one more minted and one more held. -/
def createAsset (rentPerByte : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × List Patch :=
  let d := inv.dataPtr
  let n := (memReadU32 mem (d + 2)).toUInt64
  let u := (memReadU32 mem (d + 6 + n)).toUInt64
  match info? mem inv.infos (metaKey mem inv 0), info? mem inv.infos (metaKey mem inv 1),
      info? mem inv.infos (metaKey mem inv 3) with
  | some asset, some coll, some payer =>
    let owner := if isCore mem (metaKey mem inv 4) then payer.keyPtr else metaKey mem inv 4
    let made := [1] ++ bytes mem owner 32 ++ [2] ++ bytes mem coll.keyPtr 32
      ++ bytes mem (d + 2) (8 + n + u).toNat ++ [0]
    let cost := rent rentPerByte made.length.toUInt64 + assetFee
    -- the collection's two counts, after its name and URI
    let cn := (memReadU32 mem (coll.dataPtr + 33)).toUInt64
    let cu := (memReadU32 mem (coll.dataPtr + 37 + cn)).toUInt64
    let counts := coll.dataPtr + 41 + cn + cu
    let minted := memReadU32 mem counts
    let held := memReadU32 mem (counts + 4)
    if mem (d + 1) == 0 && mem (d + 10 + n + u) == 0 &&
        asset.isWritable && metaWritable mem inv 0 && metaSigner mem inv 0 && isEmpty mem asset &&
        coll.isWritable && metaWritable mem inv 1 && isCollection mem inv coll &&
        metaSigner mem inv 2 && keyEq mem (metaKey mem inv 2) (coll.dataPtr + 1) &&
        payer.isWritable && metaWritable mem inv 3 && metaSigner mem inv 3 &&
        isCore mem (metaKey mem inv 5) &&
        !keyEq mem asset.keyPtr payer.keyPtr && !keyEq mem asset.keyPtr coll.keyPtr &&
        !keyEq mem coll.keyPtr payer.keyPtr &&
        minted != 0xFFFFFFFF && held != 0xFFFFFFFF &&
        memReadU64 mem payer.lamportsPtr >= cost then
      (0, make mem inv asset payer made cost ++
        [(counts, le32 (minted.toUInt64 + 1)), (counts + 4, le32 (held.toUInt64 + 1))])
    else (1, [])
  | _, _, _ => (1, [])

/-- `UpdateCollectionV1`, with no new name and no new URI. Accounts: the collection (writable), the
payer (writable, signing), the authority (signing; absent: the payer), the new update authority
(absent: none), the System program, a log wrapper. Data: `[16, 0, 0]`.

The collection must be Core's, a collection, and the authority its update authority. If a new one is
named, its address is written where the collection keeps its update authority. Nothing else changes,
and no lamports move: the collection is no longer or shorter than it was. -/
def updateCollection (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × List Patch :=
  let d := inv.dataPtr
  match info? mem inv.infos (metaKey mem inv 0), info? mem inv.infos (metaKey mem inv 1) with
  | some coll, some payer =>
    let absent := isCore mem (metaKey mem inv 2)
    let auth := if absent then payer.keyPtr else metaKey mem inv 2
    if mem (d + 1) == 0 && mem (d + 2) == 0 &&
        coll.isWritable && metaWritable mem inv 0 && isCollection mem inv coll &&
        payer.isWritable && metaWritable mem inv 1 && metaSigner mem inv 1 &&
        (absent || metaSigner mem inv 2) && keyEq mem auth (coll.dataPtr + 1) then
      if isCore mem (metaKey mem inv 3) then (0, [])
      else (0, [(coll.dataPtr + 1, bytes mem (metaKey mem inv 3) 32)])
    else (1, [])
  | _, _ => (1, [])

/-- `BurnV1`, of an asset in a collection, by its owner. Accounts: the asset (writable), its collection
(writable), the payer (writable, signing), the authority (signing; absent: the payer), the System
program (absent, or the System program), a log wrapper. Data: `[12, 0]`: no compression proof.

The asset must be Core's, an asset with no plugins (`[1, owner, 2, collection, name, uri, 0]`), in the
collection given, which is Core's and a collection holding at least one; and the authority its owner.
What is left is Core's account of one byte, a 0 (`Key::Uninitialized`), and the rent of the bytes it
no longer holds, `(length − 1) × rentPerByte`, is sent to the payer (`close_program_account`):
whatever else it held, Core's fee among it, stays. The collection holds one fewer; its count of the
assets ever minted into it does not change. -/
def burnAsset (rentPerByte : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × List Patch :=
  let d := inv.dataPtr
  match info? mem inv.infos (metaKey mem inv 0), info? mem inv.infos (metaKey mem inv 1),
      info? mem inv.infos (metaKey mem inv 2) with
  | some asset, some coll, some payer =>
    let a := asset.dataPtr
    let n := (memReadU32 mem (a + 66)).toUInt64
    let u := (memReadU32 mem (a + 70 + n)).toUInt64
    let absent := isCore mem (metaKey mem inv 3)
    let auth := if absent then payer.keyPtr else metaKey mem inv 3
    let cn := (memReadU32 mem (coll.dataPtr + 33)).toUInt64
    let cu := (memReadU32 mem (coll.dataPtr + 37 + cn)).toUInt64
    let counts := coll.dataPtr + 41 + cn + cu
    let held := memReadU32 mem (counts + 4)
    let back := (asset.dataLen - 1) * rentPerByte
    if inv.dataLen == 2 && mem (d + 1) == 0 &&
        asset.isWritable && metaWritable mem inv 0 && keyEq mem asset.ownerPtr inv.progKeyPtr &&
        asset.dataLen >= 75 && mem a == 1 && asset.dataLen == 75 + n + u && mem (a + 74 + n + u) == 0 &&
        mem (a + 33) == 2 && keyEq mem (a + 34) coll.keyPtr &&
        coll.isWritable && metaWritable mem inv 1 && isCollection mem inv coll &&
        49 + cn + cu <= coll.dataLen && held != 0 &&
        payer.isWritable && metaWritable mem inv 2 && metaSigner mem inv 2 &&
        (absent || metaSigner mem inv 3) && keyEq mem auth (a + 1) &&
        (isCore mem (metaKey mem inv 4) || isSystem mem (metaKey mem inv 4)) &&
        !keyEq mem asset.keyPtr payer.keyPtr && !keyEq mem asset.keyPtr coll.keyPtr &&
        !keyEq mem coll.keyPtr payer.keyPtr &&
        memReadU64 mem asset.lamportsPtr >= back then
      (0, setData asset [0] ++
        [(asset.lamportsPtr, le64 (memReadU64 mem asset.lamportsPtr - back)),
         (payer.lamportsPtr, le64 (memReadU64 mem payer.lamportsPtr + back)),
         (counts + 4, le32 (held.toUInt64 - 1))])
    else (1, [])
  | _, _, _ => (1, [])

/-- Core, as far as it is modelled: the four instructions above by their first byte, and a refusal of
everything else. What it answers, and what it writes. -/
def core (rentPerByte : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × List Patch :=
  if inv.dataLen == 0 then (1, [])
  else if mem inv.dataPtr == 0 then createAsset rentPerByte mem inv
  else if mem inv.dataPtr == 1 then createCollection rentPerByte mem inv
  else if mem inv.dataPtr == 12 then burnAsset rentPerByte mem inv
  else if mem inv.dataPtr == 16 then updateCollection mem inv
  else (1, [])

/-- A machine's other programs: the System program as lean-svm models it, and Core as modelled here. -/
def handler (rentPerByte : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × (UInt64 → UInt8) :=
  if isCore mem inv.progKeyPtr then
    ((core rentPerByte mem inv).1, apply (core rentPerByte mem inv).2 mem)
  else defaultCpiHandler mem inv

end LeanDrop.CoreModel
