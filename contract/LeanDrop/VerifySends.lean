import LeanDrop.VerifyCore
import LeanDrop.VerifyText

/-!
# What the program asks of Metaplex Core, verified

The program calls Metaplex Core three times: an opening sends `CreateCollectionV1`, a claim `CreateV1`,
a handing back `UpdateCollectionV1`. Other files prove, separately, what bytes the program has built
when it comes to its call (`LeanDrop.VerifyCollection.collectionData_spec`,
`LeanDrop.VerifyFrame.claim_names_the_nft`) and, on the way to theorems that take Core to be as
`LeanDrop.CoreModel` models it, parts of the `SolInstruction` it lays on its stack
(`LeanDrop.VerifyCore.CollectionCall`, `UpdateCall`). This file joins the two, for an opening and for a
handing back, end to end and with nothing assumed of Core or of any other program: an instruction that
goes through asked Core exactly this. (A claim's call is in `LeanDrop.VerifyClaimSends`, with the
definitions and the lemmas about the layout of a call that are here.)

* `Asked`, `asked`: what a call asks of the program called, with nothing in it of where things were
  in the caller's memory. The address of the program called (32 bytes); the accounts the instruction
  names, in order, each as its address and whether it is writable and whether it signs; the
  instruction's data; and the seeds of each address the caller signs for. `asked mem inv` reads them
  out of a memory and a `CpiInvocation` of lean-svm's.
* `Called handler mem inv mem'`: lean-svm's `sysInvokeSignedC` was run with memory `mem`, on a machine
  whose model of the other programs is `handler`, on arguments it decodes as `inv`; it answered 0 and
  left `mem'`. `Called.answered`, `Called.committed`: so `handler mem inv` is 0 with some proposed
  memory, and `mem'` is `mem` but for the bytes the runtime lets a called program write, which are as
  proposed.
* `openDrop_sends`: an opening that goes through made one such call, and what it asked is Core's
  `CreateCollectionV1`:

      program  Metaplex Core
      accounts the collection (writable, signing), the authority account, the payer (writable,
               signing), the System program
      data     `createCollectionV1` of the collection's name, its URI, the royalty and the royalty
               creators that are in the opening's own data (`LeanDrop.VerifyCollection`)
      signing  for one address, with the seeds "coll", the drop's address, and the collection's bump
               in the opening's data

* `handBack_sends`: a handing back that goes through made one such call, and what it asked is Core's
  `UpdateCollectionV1`:

      program  Metaplex Core
      accounts the collection (writable), the creator (writable, signing: the payer), the authority
               account (signing), the creator again (the new update authority), the System program,
               and Metaplex Core (which Core reads as no log wrapper)
      data     `[16, 0, 0]`: UpdateCollectionV1, no new name, no new URI
      signing  for one address, with the seeds "auth", the drop's address, and the bump the drop's
               account records

  In both, every address is the account's own as it was in the state the instruction began in, and
  so are the opening's data and the drop's bump.
* `openDrop_asks_for_its_authority`: the second account an opening names, which Core makes the
  collection's update authority, is at the address the opening checked by hashing: the program's for
  the seeds "auth", the drop's address and the bump. `openDrop_asks_for_its_collection`: and the
  first, the collection, is at the address the opening checked by hashing: the program's for the
  seeds "coll", the drop's address and the collection's bump, which are the very seeds it signs the
  call with. `handBack_asks_for_the_recorded_creator`: the collection and the creator a handing back
  names are the ones the drop's account records.
* `createCollectionV1_no_creators`, `createCollectionV1_creators`: the data of an opening's call,
  spelled out.
* `openDrop_needs_core`, `handBack_needs_core`: on a machine whose model of the other programs answers
  no call to Core's address with 0, no opening and no handing back goes through.

## How "it made this call" is said

lean-svm's machine has no record of the calls a program made: a call is one application of the
state's `cpiHandler` to the memory and to the call as `decodeCpiInvocation` reads it, inside
`sysInvokeSignedC`. So "the program made this call" is said as: there are a memory `mem` and a call
`inv` such that `Called s.cpiHandler mem inv mem'` and `asked mem inv = …`, where

* `mem` is tied to the state `s` the instruction began in: for a handing back, every byte from the
  stack pointer up is as it was in `s`; for an opening, every such byte but those the sweep of the
  collection's address could change (`BeforeCore`);
* `mem'` is tied to the state `s'` the instruction ended in: for a handing back it is `s'`'s memory;
  for an opening `s'` differs from it only in the 560 bytes of the drop's data, which the opening
  writes after the call.

So the memory an instruction ends with is that one application's answer, `s.cpiHandler mem inv`,
committed as the runtime commits it over `mem` (`Called.committed`), and then, for an opening, the
drop's data written. `mem` itself is described from the stack pointer up, which is where the accounts
and the instruction's data are; below it is the program's own stack, of which these theorems say only
what `asked` reads there. For an opening `mem` also depends on what the sweep before the call did.

What keeps this from being true of a program that calls nobody, or that sends something else, is
that it is proven of every machine. `Called` holds only if `s.cpiHandler mem inv` answered 0. Take a
machine whose model answers 0 to one memory and call alone: an instruction that goes through there
has, by these theorems, a `mem` and an `inv` the model answered 0 to, so they are that one, and it
asks what the theorem says. And on a machine whose model answers 0 to no call to Core, no opening and
no handing back goes through at all (`openDrop_needs_core`, `handBack_needs_core`).

The step before that, in lean-svm's own words, is `coreCreateCollectionSigned_sends` and
`coreUpdateCollectionSigned_sends`: the program's wrapper for the call wrote only its own buffer of
stack and then ran `sysInvokeSignedC` on it, in a state `t`, with the answer 0.

## How `asked` reads a call

A `CpiInvocation` carries pointers: to the address of the program called, to the `SolAccountMeta`s
and how many, to the data and how long, and to the signers' seeds and how many signers. (It also
carries the `SolAccountInfo`s decoded; `asked` does not read those.) So everything in `Asked` is read
from memory through those pointers, following the layouts Solana's `sol_invoke_signed_c` reads: a
`SolAccountMeta` is 16 bytes, the address of the account's address, a byte for writable and a byte for
signing; the signers are an array of `SolSignerSeedsC`, 16 bytes each, the address of an array of
`SolSignerSeedC` and its length; and each of those is 16 bytes, the address of a seed's bytes and
their number. A flag is read as set when its byte is not 0; the program writes 0 or 1.

## What is assumed

For a handing back, `LeanDrop.VerifyHandBack.HandBackSetting`: no account's data is longer than
Solana's 10 MiB, the input is below `2^48`, and the stack is below the input with 576 bytes to take.
It is needed to know that the addresses read through the call's pointers are the accounts' own, as
they were: they are above the stack, which is all the program writes before its call.

For an opening, `LeanDrop.VerifyPayment.OpenSetting` and `LeanDrop.VerifyCore.OpenCallSetting`: the
same of the machine, with 1408 bytes of stack to take, the System program's account no longer than
10 MiB (so that Core's, which comes after it, is where it should be), and the instruction's data
after the accounts. The last is what keeps the collection's name and URI, which the call's data is
made from, clear of what the sweep's callee may write.

Nothing is assumed of Metaplex Core, nor of the System program. `LeanDrop.VerifyFrame.SystemModelled`
appears once, inside `BeforeCore`: with it, the memory Core is called with has no lamports at the
collection's address and the payer has them (`Swept`); without it, that memory is known only outside
the collection's and the payer's entries.

`openDrop_asks_for_its_authority` takes `LeanDrop.VerifyCollection.AuthoritySetting` beside these, as
the theorem it rests on does: the program's own address is not in the 144 bytes of stack the check of
the authority's address takes. `openDrop_asks_for_its_collection` takes
`LeanDrop.VerifyCollection.CollectionSetting` in the same way: the check of the collection's address
takes the 144 bytes below those, so the program's own address is in none of the 288. (That is all it
adds to `OpenSetting`: `LeanDrop.VerifyPayment.OpenSetting.collection_setting`.)

## What these do not say

What Core does with what it is asked: that is `LeanDrop.VerifyCore`, under a model of Core.

That the runtime lets the call through. On Solana the runtime checks, before the program called
runs, that every account the call names as signing either was signing in the instruction that makes
the call or is at an address derived from the caller's own address and one of the lists of seeds it
gave. lean-svm does not model that, so the seeds are stated here as sent and nothing is concluded
from them. What is known of an address is what the program itself works out by hashing, which at an
opening is both of the program's own addresses it uses: the authority's
(`LeanDrop.VerifyCollection.isDropAuthority_ok`) and the collection's
(`LeanDrop.VerifyCollection.openDrop_checks_its_collection`). So the collection account an opening
names is at the address the seeds it sends derive: the program's for "coll", the drop's address and
the bump (`openDrop_asks_for_its_collection`). That is proven of the program's own check and not of
the runtime's: an opening that did not make it would send the same seeds for a collection at a
keypair's address, and on Solana go through if that keypair signed the transaction.

It is not so of a handing back: no theorem here or elsewhere says that the authority account a
handing back names is at the address its seeds derive (a handing back does not look at that
account's address: see the note on `LeanDrop.VerifyCore.handBack_changes_only_the_authority`).

Which accounts the call hands over beside naming them (the `SolAccountInfo`s, of which the program
writes five for each of the two calls). `LeanDrop.VerifyCore` reads the ones its model needs.

That an instruction goes through: these are about one that did.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifySends

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyWrites LeanDrop.VerifyFrame LeanDrop.VerifyPayment
  LeanDrop.VerifyHandBack LeanDrop.VerifyCore
open LeanDrop.VerifyNames (readBytes_eq_of_mem_eq readBytes_append readBytes_length u32Bytes le32)
open LeanDrop.VerifyCollection (u64Bytes authTag pdaMarker le16 createCollectionV1 AuthoritySetting
  CollectionSetting)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## What a call asks -/

/-- `n` bytes of `mem` from `p`, in order. -/
def bytesAt (mem : UInt64 → UInt8) (p : UInt64) : Nat → List UInt8
  | 0 => []
  | k + 1 => mem p :: bytesAt mem (p + 1) k

/-- One account an instruction names: its 32-byte address, whether the instruction may write to it,
and whether it signs. -/
abbrev Meta := List UInt8 × Bool × Bool

/-- The `SolAccountMeta` at `p` (16 bytes: where the address is, a byte for writable, a byte for
signing), as the program called is given it: the 32 bytes of the address, read through the pointer,
and the two flags. -/
def metaAt (mem : UInt64 → UInt8) (p : UInt64) : Meta :=
  (bytesAt mem (memReadU64 mem p) 32, mem (p + 8) != 0, mem (p + 9) != 0)

/-- `n` `SolAccountMeta`s one after another from `p`. -/
def metasAt (mem : UInt64 → UInt8) (p : UInt64) : Nat → List Meta
  | 0 => []
  | k + 1 => metaAt mem p :: metasAt mem (p + 16) k

/-- `n` seeds from `p`: each a `SolSignerSeedC` (16 bytes: where the seed's bytes are, and how many),
read through to its bytes. -/
def seedsAt (mem : UInt64 → UInt8) (p : UInt64) : Nat → List (List UInt8)
  | 0 => []
  | k + 1 => bytesAt mem (memReadU64 mem p) (memReadU64 mem (p + 8)).toNat :: seedsAt mem (p + 16) k

/-- `n` signers from `p`: each a `SolSignerSeedsC` (16 bytes: where its seeds are, and how many),
read through to its seeds. -/
def signersAt (mem : UInt64 → UInt8) (p : UInt64) : Nat → List (List (List UInt8))
  | 0 => []
  | k + 1 => seedsAt mem (memReadU64 mem p) (memReadU64 mem (p + 8)).toNat :: signersAt mem (p + 16) k

/-- What a call asks of the program it calls, with nothing in it of where things were in the caller's
memory. -/
structure Asked where
  /-- the address of the program called -/
  program : List UInt8
  /-- the accounts the instruction names, in order -/
  metas : List Meta
  /-- the instruction's data -/
  data : List UInt8
  /-- the seeds of each address the caller signs for: one list of seeds for each -/
  seeds : List (List (List UInt8))

/-- What the call `inv`, made with memory `mem`, asks. -/
def asked (mem : UInt64 → UInt8) (inv : CpiInvocation) : Asked where
  program := bytesAt mem inv.progKeyPtr 32
  metas := metasAt mem inv.metasPtr inv.metasLen.toNat
  data := bytesAt mem inv.dataPtr inv.dataLen.toNat
  seeds := signersAt mem inv.seedsPtr inv.seedsLen.toNat

/-- A memory laid out by hand, to see `asked` read a call: a `SolAccountMeta` at 0, for the address
at 64, writable and not signing; a `SolSignerSeedsC` at 16, for one seed, whose `SolSignerSeedC` is at
32 and says two bytes at 48, where "AB" is; an address at 64, a 7 and 31 zeros, which is also the
program's; and at 100 the three bytes of data `[16, 0, 0]`. -/
private def exampleMem : UInt64 → UInt8 := fun a =>
  if a = 0 then 64 else if a = 8 then 1 else if a = 9 then 0
  else if a = 16 then 32 else if a = 24 then 1
  else if a = 32 then 48 else if a = 40 then 2
  else if a = 48 then 0x41 else if a = 49 then 0x42
  else if a = 64 then 7
  else if a = 100 then 16 else 0

/-- A call that points into it. -/
private def exampleCall : CpiInvocation :=
  { progKeyPtr := 64, metasPtr := 0, metasLen := 1, dataPtr := 100, dataLen := 3, infos := [],
    seedsPtr := 16, seedsLen := 1 }

example : (asked exampleMem exampleCall).program = 7 :: List.replicate 31 0 := by decide
example : (asked exampleMem exampleCall).metas = [(7 :: List.replicate 31 0, true, false)] := by
  decide
example : (asked exampleMem exampleCall).data = [16, 0, 0] := by decide
example : (asked exampleMem exampleCall).seeds = [[[0x41, 0x42]]] := by decide

/-- **The call was made.** lean-svm's `sysInvokeSignedC` (Solana's `sol_invoke_signed_c`) was run in a
state whose memory is `mem`, on a machine whose model of the other programs is `handler`, on arguments
it decodes as the call `inv`; it answered 0; and it left the memory `mem'`. -/
def Called (handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8))
    (mem : UInt64 → UInt8) (inv : CpiInvocation) (mem' : UInt64 → UInt8) : Prop :=
  ∃ (t t' : SvmState) (ix infos n seeds k : UInt64),
    sysInvokeSignedC ix infos n seeds k t = .ok 0 t' ∧
    t.cpiHandler = handler ∧ t.mem = mem ∧ t'.mem = mem' ∧
    decodeCpiInvocation mem ix infos n seeds k = inv

/-- A call that was made was answered with 0 by the model of the other programs: `handler` was
applied to this memory and this call, and said so. -/
theorem Called.answered {handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)}
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} (h : Called handler mem inv mem') :
    (handler mem inv).1 = 0 := by
  obtain ⟨t, t', ix, infos, n, seeds, k, hrun, rfl, rfl, rfl, rfl⟩ := h
  exact (sysInvoke_commit hrun).1

/-- And the memory after it is the memory before it, but for the bytes the runtime lets a called
program write (`cpiAddrWritable`: bytes of the accounts the call was handed as writable), which are as
`handler`, applied to this memory and this call, proposed. So the memory after depends on the model of
the other programs through that one application and nothing else. -/
theorem Called.committed {handler : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)}
    {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} (h : Called handler mem inv mem') (a : UInt64) :
    mem' a = if cpiAddrWritable (handler mem inv).2 inv.infos a then (handler mem inv).2 a
      else mem a := by
  obtain ⟨t, t', ix, infos, n, seeds, k, hrun, rfl, rfl, rfl, rfl⟩ := h
  exact (sysInvoke_commit hrun).2 a

/-- Every `sysInvokeSignedC` that answers 0 is such a call. -/
theorem called_of_sysInvoke {ix infos n sp sl : UInt64} {t t' : SvmState}
    (h : sysInvokeSignedC ix infos n sp sl t = .ok 0 t') :
    Called t.cpiHandler t.mem (decodeCpiInvocation t.mem ix infos n sp sl) t'.mem :=
  ⟨t, t', ix, infos, n, sp, sl, h, rfl, rfl, rfl, rfl⟩

/-! ## Addresses -/

/-- Metaplex Core's address, `CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d`, as its 32 bytes. -/
def coreAddress : List UInt8 :=
  [0xaf, 0x54, 0xab, 0x10, 0xbd, 0x97, 0xa5, 0x42, 0xa0, 0x9e, 0xf7, 0xb3, 0x98, 0x89, 0xdd, 0x0c,
   0xd3, 0x94, 0xa4, 0xcc, 0xe9, 0xdf, 0xa6, 0xcd, 0xc9, 0x7e, 0xbe, 0x2d, 0x23, 0x5b, 0xa7, 0x48]

/-- The System program's address: 32 zeros. -/
def systemAddress : List UInt8 := List.replicate 32 0

-- "coll", the first seed of a drop's collection, is `LeanDrop.VerifyCollection.collTag`, beside
-- "auth" (`authTag`): the one definition, which the check of the collection's address is stated
-- with. It is still to be had under this file's name, as it was when it was defined here.
export LeanDrop.VerifyCollection (collTag collTag_eq u32Bytes_coll)

/-- `coreAddress` is the four words the program compares an address with (`isCoreKey`), as bytes. -/
theorem coreAddress_eq :
    u64Bytes CORE_W0 ++ u64Bytes CORE_W1 ++ u64Bytes CORE_W2 ++ u64Bytes CORE_W3 = coreAddress := by
  decide

/-- `bytesAt` of a state's memory is the bytes lean-svm reads there. -/
theorem bytesAt_eq (s : SvmState) (p : UInt64) (n : Nat) : bytesAt s.mem p n = s.readBytes p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => simp only [bytesAt, SvmState.readBytes, SvmState.readU8, ih]

/-- A word read from memory is its eight bytes there. -/
theorem readBytes_of_readU64 {s : SvmState} {a v : UInt64} (h : s.readU64 a = v) :
    s.readBytes a 8 = u64Bytes v := by
  have e : (SvmState.empty.writeU64 0 v).readU64 0 = v := readU64_writeU64 _ _ _ (by decide)
  rw [readU64_bytes (h.trans e.symm)]
  exact (VerifyCollection.wrote_writeU64 SvmState.empty 0 v (by decide)).bytes

/-- Four words read from memory are the 32 bytes there. -/
theorem readBytes_of_words {s : SvmState} {p w0 w1 w2 w3 : UInt64}
    (h0 : s.readU64 (p + 0) = w0) (h1 : s.readU64 (p + 8) = w1) (h2 : s.readU64 (p + 16) = w2)
    (h3 : s.readU64 (p + 24) = w3) :
    s.readBytes p 32 = u64Bytes w0 ++ u64Bytes w1 ++ u64Bytes w2 ++ u64Bytes w3 := by
  have e16 : ∀ x : UInt64, x + UInt64.ofNat 8 + UInt64.ofNat 8 = x + 16 := fun x => by
    rw [UInt64.add_assoc]; rfl
  have e24 : ∀ x : UInt64, x + 16 + UInt64.ofNat 8 = x + 24 := fun x => by
    rw [UInt64.add_assoc]; rfl
  rw [UInt64.add_zero] at h0
  show s.readBytes p (8 + (8 + (8 + 8))) = _
  rw [readBytes_append, readBytes_append, readBytes_append, e16, e24, readBytes_of_readU64 h0,
    readBytes_of_readU64 (a := p + UInt64.ofNat 8) h1, readBytes_of_readU64 h2,
    readBytes_of_readU64 h3]
  simp only [List.append_assoc]

/-- An address the program found to be Metaplex Core's is `coreAddress`. -/
theorem isCore_bytes {s : SvmState} {p : UInt64} (h : IsCore s p) : s.readBytes p 32 = coreAddress := by
  obtain ⟨c0, c1, c2, c3⟩ := h
  rw [readBytes_of_words c0 c1 c2 c3]
  exact coreAddress_eq

/-- An address the program found to be the System program's is `systemAddress`. -/
theorem isSystem_bytes {s : SvmState} {p : UInt64} (h : IsSystem s p) :
    s.readBytes p 32 = systemAddress := by
  obtain ⟨c0, c1, c2, c3⟩ := h
  rw [readBytes_of_words c0 c1 c2 c3]
  decide

/-! ## Reading a call back -/

/-- What `MetaAt` says of a `SolAccountMeta` is all a called program is given of it. -/
theorem _root_.LeanDrop.VerifyCore.MetaAt.sent {t : SvmState} {p A : UInt64} {w sg : UInt8} {n : Nat}
    (h : MetaAt t p n A w sg) : metaAt t.mem p = (t.readBytes (A + 8) 32, w != 0, sg != 0) := by
  have e : memReadU64 t.mem p = A + 8 := h.key
  unfold metaAt
  rw [e, bytesAt_eq, h.writable, h.signer]

/-- A call decoded from a `SolInstruction` whose five words are known asks this. -/
theorem asked_decode {t : SvmState} {ix infos n sp sl pk mp nm dp dl : UInt64}
    (hk : t.readU64 ix = pk) (hm : t.readU64 (ix + 8) = mp) (hn : t.readU64 (ix + 16) = nm)
    (hd : t.readU64 (ix + 24) = dp) (hl : t.readU64 (ix + 32) = dl) :
    asked t.mem (decodeCpiInvocation t.mem ix infos n sp sl) =
      { program := t.readBytes pk 32, metas := metasAt t.mem mp nm.toNat,
        data := t.readBytes dp dl.toNat, seeds := signersAt t.mem sp sl.toNat } := by
  have e1 : memReadU64 t.mem ix = pk := hk
  have e2 : memReadU64 t.mem (ix + 8) = mp := hm
  have e3 : memReadU64 t.mem (ix + 16) = nm := hn
  have e4 : memReadU64 t.mem (ix + 24) = dp := hd
  have e5 : memReadU64 t.mem (ix + 32) = dl := hl
  simp only [asked, decodeCpiInvocation, e1, e2, e3, e4, e5, bytesAt_eq]

/-- `writeInstruction` writes only the 40 bytes at `p`, and leaves there all five words of a
`SolInstruction`: where the address of the program called is, where the accounts it names are and how
many, and where its data is and how long. -/
theorem writeInstruction_all {p k m nm dp dl : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeInstruction p k m nm dp dl s = .ok u s') (hp : p.toNat = n) (hn : n + 40 ≤ 2 ^ 64) :
    Touch s s' n (n + 40) ∧ s'.readU64 (p + 0) = k ∧ s'.readU64 (p + 8) = m ∧
      s'.readU64 (p + 16) = nm ∧ s'.readU64 (p + 24) = dp ∧ s'.readU64 (p + 32) = dl := by
  obtain ⟨T, rk, rm, rd, rl⟩ := writeInstruction_full h hp hn
  refine ⟨T, rk, rm, ?_, rd, rl⟩
  unfold writeInstruction at h
  obtain ⟨_, s1, w1, h⟩ := bind_ok h
  obtain ⟨_, s2, w2, h⟩ := bind_ok h
  obtain ⟨_, s3, w3, h⟩ := bind_ok h
  obtain ⟨_, s4, w4, h⟩ := bind_ok h
  have T4 : Touch s3 s' (n + 24) (n + 40) :=
    (storeU64_touch w4 (by aw) (by aw) hn).trans (storeU64_touch h (by aw) (by aw) hn)
  exact (T4.readU64 (a := p + 16) (by aw) (by aw)).trans (storeU64_read w3 (by aw))

/-- The ten writes with which the program lays out one signer of three seeds in the 72 bytes at
`sbuf`: a four-byte tag and a bump (at `sbuf` and `sbuf + 4`); three `SolSignerSeedC` at `sbuf + 8`,
for the tag, the 32 bytes at `key` and the bump; and one `SolSignerSeedsC` at `sbuf + 56` for the
three. They write only those 72 bytes, and what a called program's runtime reads back at `sbuf + 56`
is one signer whose seeds are the tag, the 32 bytes at `key` and the bump. -/
theorem signer_seeds {sbuf key : UInt64} {tag : UInt32} {bump : UInt8} {n : Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : SvmState} {u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : Unit}
    (hn : sbuf.toNat = n) (hfit : n + 72 ≤ 2 ^ 64)
    (hkey : key.toNat + 32 ≤ n ∨ n + 72 ≤ key.toNat) (hkw : key.toNat + 32 ≤ 2 ^ 64)
    (w1 : storeU32 sbuf 0 tag v0 = .ok u1 v1)
    (w2 : storeU8 sbuf 4 bump v1 = .ok u2 v2)
    (w3 : storeU64 (sbuf + 8) 0 sbuf v2 = .ok u3 v3)
    (w4 : storeU64 (sbuf + 8) 8 4 v3 = .ok u4 v4)
    (w5 : storeU64 (sbuf + 8) 16 key v4 = .ok u5 v5)
    (w6 : storeU64 (sbuf + 8) 24 32 v5 = .ok u6 v6)
    (w7 : storeU64 (sbuf + 8) 32 (sbuf + 4) v6 = .ok u7 v7)
    (w8 : storeU64 (sbuf + 8) 40 1 v7 = .ok u8 v8)
    (w9 : storeU64 (sbuf + 56) 0 (sbuf + 8) v8 = .ok u9 v9)
    (w10 : storeU64 (sbuf + 56) 8 3 v9 = .ok u10 v10) :
    Touch v0 v10 n (n + 72) ∧
      signersAt v10.mem (sbuf + 56) 1 = [[u32Bytes tag, v0.readBytes key 32, [bump]]] := by
  have T1 : Touch v0 v1 n (n + 4) := storeU32_touch w1 (by aw) (by aw) (by omega)
  have T2 : Touch v1 v2 (n + 4) (n + 5) := storeU8_touch w2 (by aw) (by aw)
  have T3 : Touch v2 v3 (n + 8) (n + 16) := storeU64_touch w3 (by aw) (by aw) (by omega)
  have T4 : Touch v3 v4 (n + 16) (n + 24) := storeU64_touch w4 (by aw) (by aw) (by omega)
  have T5 : Touch v4 v5 (n + 24) (n + 32) := storeU64_touch w5 (by aw) (by aw) (by omega)
  have T6 : Touch v5 v6 (n + 32) (n + 40) := storeU64_touch w6 (by aw) (by aw) (by omega)
  have T7 : Touch v6 v7 (n + 40) (n + 48) := storeU64_touch w7 (by aw) (by aw) (by omega)
  have T8 : Touch v7 v8 (n + 48) (n + 56) := storeU64_touch w8 (by aw) (by aw) (by omega)
  have T9 : Touch v8 v9 (n + 56) (n + 64) := storeU64_touch w9 (by aw) (by aw) (by omega)
  have C9 : Touch v9 v10 (n + 64) (n + 72) := storeU64_touch w10 (by aw) (by aw) (by omega)
  have C8 : Touch v8 v10 (n + 56) (n + 72) :=
    (T9.mono (by omega) (by omega)).trans (C9.mono (by omega) (by omega))
  have C7 : Touch v7 v10 (n + 48) (n + 72) :=
    (T8.mono (by omega) (by omega)).trans (C8.mono (by omega) (by omega))
  have C6 : Touch v6 v10 (n + 40) (n + 72) :=
    (T7.mono (by omega) (by omega)).trans (C7.mono (by omega) (by omega))
  have C5 : Touch v5 v10 (n + 32) (n + 72) :=
    (T6.mono (by omega) (by omega)).trans (C6.mono (by omega) (by omega))
  have C4 : Touch v4 v10 (n + 24) (n + 72) :=
    (T5.mono (by omega) (by omega)).trans (C5.mono (by omega) (by omega))
  have C3 : Touch v3 v10 (n + 16) (n + 72) :=
    (T4.mono (by omega) (by omega)).trans (C4.mono (by omega) (by omega))
  have C2 : Touch v2 v10 (n + 8) (n + 72) :=
    (T3.mono (by omega) (by omega)).trans (C3.mono (by omega) (by omega))
  have C1 : Touch v1 v10 (n + 4) (n + 72) :=
    (T2.mono (by omega) (by omega)).trans (C2.mono (by omega) (by omega))
  have C0 : Touch v0 v10 n (n + 72) :=
    (T1.mono (by omega) (by omega)).trans (C1.mono (by omega) (by omega))
  -- the eight words, read back where the call is made
  have r3 : v10.readU64 (sbuf + 8 + 0) = sbuf :=
    (C3.readU64 (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  have r4 : v10.readU64 (sbuf + 8 + 8) = 4 :=
    (C4.readU64 (by aw) (by aw)).trans (storeU64_read w4 (by aw))
  have r5 : v10.readU64 (sbuf + 8 + 16) = key :=
    (C5.readU64 (by aw) (by aw)).trans (storeU64_read w5 (by aw))
  have r6 : v10.readU64 (sbuf + 8 + 24) = 32 :=
    (C6.readU64 (by aw) (by aw)).trans (storeU64_read w6 (by aw))
  have r7 : v10.readU64 (sbuf + 8 + 32) = sbuf + 4 :=
    (C7.readU64 (by aw) (by aw)).trans (storeU64_read w7 (by aw))
  have r8 : v10.readU64 (sbuf + 8 + 40) = 1 :=
    (C8.readU64 (by aw) (by aw)).trans (storeU64_read w8 (by aw))
  have r9 : v10.readU64 (sbuf + 56 + 0) = sbuf + 8 :=
    (C9.readU64 (by aw) (by aw)).trans (storeU64_read w9 (by aw))
  have r10 : v10.readU64 (sbuf + 56 + 8) = 3 := storeU64_read w10 (by aw)
  -- and the bytes they point to
  have b1 : v10.readBytes sbuf 4 = u32Bytes tag := by
    have W := VerifyNames.storeU32_wrote w1 (by aw)
    rw [UInt64.add_zero] at W
    exact (readBytes_eq_of_mem_eq (by omega) fun x _ _ => C1.frame x (by omega)).trans W.bytes
  have b2 : v10.readBytes (sbuf + 4) 1 = [bump] := by
    show [v10.mem (sbuf + 4)] = [bump]
    rw [C2.frame _ (by aw), VerifyNames.storeU8_ok w2, VerifyNames.mem_writeU8, ite_eq_left rfl]
  have b3 : v10.readBytes key 32 = v0.readBytes key 32 :=
    readBytes_eq_of_mem_eq hkw fun x _ _ => C0.frame x (by omega)
  refine ⟨C0, ?_⟩
  rw [UInt64.add_zero] at r3 r9
  have a2 : sbuf + 8 + 16 + 8 = sbuf + 8 + 24 := by rw [UInt64.add_assoc (sbuf + 8)]; rfl
  have a3 : sbuf + 8 + 16 + 16 = sbuf + 8 + 32 := by rw [UInt64.add_assoc (sbuf + 8)]; rfl
  have a4 : sbuf + 8 + 32 + 8 = sbuf + 8 + 40 := by rw [UInt64.add_assoc (sbuf + 8)]; rfl
  have e3 : memReadU64 v10.mem (sbuf + 8) = sbuf := r3
  have e4 : memReadU64 v10.mem (sbuf + 8 + 8) = 4 := r4
  have e5 : memReadU64 v10.mem (sbuf + 8 + 16) = key := r5
  have e6 : memReadU64 v10.mem (sbuf + 8 + 24) = 32 := r6
  have e7 : memReadU64 v10.mem (sbuf + 8 + 32) = sbuf + 4 := r7
  have e8 : memReadU64 v10.mem (sbuf + 8 + 40) = 1 := r8
  have e9 : memReadU64 v10.mem (sbuf + 56) = sbuf + 8 := r9
  have e10 : memReadU64 v10.mem (sbuf + 56 + 8) = 3 := r10
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  show [seedsAt v10.mem (memReadU64 v10.mem (sbuf + 56)) (memReadU64 v10.mem (sbuf + 56 + 8)).toNat]
    = _
  rw [e9, e10, h3]
  show [[bytesAt v10.mem (memReadU64 v10.mem (sbuf + 8)) (memReadU64 v10.mem (sbuf + 8 + 8)).toNat,
    bytesAt v10.mem (memReadU64 v10.mem (sbuf + 8 + 16))
      (memReadU64 v10.mem (sbuf + 8 + 16 + 8)).toNat,
    bytesAt v10.mem (memReadU64 v10.mem (sbuf + 8 + 16 + 16))
      (memReadU64 v10.mem (sbuf + 8 + 16 + 16 + 8)).toNat]] = _
  rw [a3, a2, a4, e3, e4, e5, e6, e7, e8, h4, h32, h1, bytesAt_eq, bytesAt_eq, bytesAt_eq, b1, b2, b3]

/-! ## The call a handing back makes -/

/-- `coreUpdateCollectionSigned`, up to its call, which answered 0: it took the 496 bytes of stack at
`buf`, wrote only there, and in the state `t` it then was in made one call, which asks Metaplex
Core's `UpdateCollectionV1` as stated. Nothing is assumed of the program called. The five accounts'
addresses, and the drop's, are above the stack. -/
theorem coreUpdateCollectionSigned_sends {b : HandBackAccounts} {accs dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreUpdateCollectionSigned accs dropKey bump s = .ok () s')
    (hsp : 496 ≤ s.stackSp.toNat)
    (habove : ∀ A ∈ [b.collection, b.creator, b.auth, b.sysProg, b.coreProg],
      s.stackSp.toNat ≤ A.toNat ∧ A.toNat + 40 ≤ 2 ^ 64)
    (hkey : s.stackSp.toNat ≤ dropKey.toNat ∧ dropKey.toNat + 32 ≤ 2 ^ 64)
    (r0 : s.readU64 (accs + 0) = b.coreProg) (r1 : s.readU64 (accs + 8) = b.collection)
    (r2 : s.readU64 (accs + 16) = b.creator) (r3 : s.readU64 (accs + 24) = b.auth)
    (r4 : s.readU64 (accs + 32) = b.sysProg) :
    ∃ (t : SvmState) (buf : UInt64),
      buf.toNat + 496 = s.stackSp.toNat ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 496 ≤ x.toNat) → t.mem x = s.mem x) ∧
      sysInvokeSignedC buf (buf + 136) 5 (buf + 424 + 56) 1 t = .ok 0 s' ∧
      asked t.mem (decodeCpiInvocation t.mem buf (buf + 136) 5 (buf + 424 + 56) 1) =
        { program := s.readBytes (AccountView.keyPtr b.coreProg) 32
          metas := [(s.readBytes (AccountView.keyPtr b.collection) 32, true, false),
                    (s.readBytes (AccountView.keyPtr b.creator) 32, true, true),
                    (s.readBytes (AccountView.keyPtr b.auth) 32, false, true),
                    (s.readBytes (AccountView.keyPtr b.creator) 32, false, false),
                    (s.readBytes (AccountView.keyPtr b.sysProg) 32, false, false),
                    (s.readBytes (AccountView.keyPtr b.coreProg) 32, false, false)]
          data := [16, 0, 0]
          seeds := [[authTag, s.readBytes dropKey 32, [bump]]] } := by
  have hC := habove b.collection (by simp)
  have hR := habove b.creator (by simp)
  have hA := habove b.auth (by simp)
  have hS := habove b.sysProg (by simp)
  have hP := habove b.coreProg (by simp)
  clear habove
  unfold coreUpdateCollectionSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨creator, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  rw [r0, r1, r2, r3, r4] at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 496) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 496 ≤ 2 ^ 64 := by omega
  -- the three bytes of data
  obtain ⟨_, d1, wd0, h⟩ := bind_ok h
  obtain ⟨_, d2, wd1, h⟩ := bind_ok h
  obtain ⟨_, d3, wd2, h⟩ := bind_ok h
  have D0 : Touch s1 d1 (buf.toNat + 416) (buf.toNat + 417) := storeU8_touch wd0 (by aw) (by aw)
  have D1 : Touch d1 d2 (buf.toNat + 417) (buf.toNat + 418) := storeU8_touch wd1 (by aw) (by aw)
  have D2 : Touch d2 d3 (buf.toNat + 418) (buf.toNat + 419) := storeU8_touch wd2 (by aw) (by aw)
  have hd0 : d3.mem (buf + 416) = 16 := by
    rw [D2.frame _ (by aw), D1.frame _ (by aw), VerifyNames.storeU8_ok wd0, UInt64.add_zero,
      VerifyNames.mem_writeU8, ite_eq_left rfl]
  have hd1 : d3.mem (buf + 416 + 1) = 0 := by
    rw [D2.frame _ (by aw), VerifyNames.storeU8_ok wd1, VerifyNames.mem_writeU8, ite_eq_left rfl]
  have hd2 : d3.mem (buf + 416 + 2) = 0 := by
    rw [VerifyNames.storeU8_ok wd2, VerifyNames.mem_writeU8, ite_eq_left rfl]
  have D : Touch s1 d3 (buf.toNat + 416) (buf.toNat + 424) :=
    ((D0.mono (by omega) (by omega)).trans (D1.mono (by omega) (by omega))).trans
      (D2.mono (by omega) (by omega))
  clear wd0 wd1 wd2 D0 D1 D2
  -- the six account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨Y0, M0⟩ := writeMeta_run m1 (n := buf.toNat + 40) (by aw) (by omega)
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨Y1, M1⟩ := writeMeta_run m2 (n := buf.toNat + 56) (by aw) (by omega)
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨Y2, M2⟩ := writeMeta_run m3 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨Y3, M3⟩ := writeMeta_run m4 (n := buf.toNat + 88) (by aw) (by omega)
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  obtain ⟨Y4, M4⟩ := writeMeta_run m5 (n := buf.toNat + 104) (by aw) (by omega)
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  obtain ⟨Y5, M5⟩ := writeMeta_run m6 (n := buf.toNat + 120) (by aw) (by omega)
  clear m1 m2 m3 m4 m5 m6
  have YT4 : Touch t5 t6 (buf.toNat + 120) (buf.toNat + 136) := Y5
  have YT3 : Touch t4 t6 (buf.toNat + 104) (buf.toNat + 136) :=
    (Y4.mono (by omega) (by omega)).trans (YT4.mono (by omega) (by omega))
  have YT2 : Touch t3 t6 (buf.toNat + 88) (buf.toNat + 136) :=
    (Y3.mono (by omega) (by omega)).trans (YT3.mono (by omega) (by omega))
  have YT1 : Touch t2 t6 (buf.toNat + 72) (buf.toNat + 136) :=
    (Y2.mono (by omega) (by omega)).trans (YT2.mono (by omega) (by omega))
  have YT0 : Touch t1 t6 (buf.toNat + 56) (buf.toNat + 136) :=
    (Y1.mono (by omega) (by omega)).trans (YT1.mono (by omega) (by omega))
  have M : Touch d3 t6 (buf.toNat + 40) (buf.toNat + 136) :=
    (Y0.mono (by omega) (by omega)).trans (YT0.mono (by omega) (by omega))
  clear Y0 Y1 Y2 Y3 Y4 Y5
  -- the five account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, -⟩ := writeAccountInfo_run i0 (n := buf.toNat + 136) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, -⟩ := writeAccountInfo_run i1 (n := buf.toNat + 192) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, -⟩ := writeAccountInfo_run i2 (n := buf.toNat + 248) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, -⟩ := writeAccountInfo_run i3 (n := buf.toNat + 304) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, -⟩ := writeAccountInfo_run i4 (n := buf.toNat + 360) (by aw) (by omega)
  clear i0 i1 i2 i3 i4
  have XA : Touch t6 u5 (buf.toNat + 136) (buf.toNat + 416) :=
    ((((X0.mono (by omega) (by omega)).trans (X1.mono (by omega) (by omega))).trans
      (X2.mono (by omega) (by omega))).trans (X3.mono (by omega) (by omega))).trans
      (X4.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, rk, rm, rn, rd, rl⟩ := writeInstruction_all wi (n := buf.toNat) rfl (by omega)
  clear wi
  have R1 : Touch s1 v1 buf.toNat (buf.toNat + 496) :=
    (((D.mono (by omega) (by omega)).trans (M.mono (by omega) (by omega))).trans
      (XA.mono (by omega) (by omega))).trans (XI.mono (by omega) (by omega))
  -- the signer seeds
  obtain ⟨_, v2, w1, h⟩ := bind_ok h
  obtain ⟨_, v3, w2, h⟩ := bind_ok h
  obtain ⟨_, v4, w3, h⟩ := bind_ok h
  obtain ⟨_, v5, w4, h⟩ := bind_ok h
  obtain ⟨_, v6, w5, h⟩ := bind_ok h
  obtain ⟨_, v7, w6, h⟩ := bind_ok h
  obtain ⟨_, v8, w7, h⟩ := bind_ok h
  obtain ⟨_, v9, w8, h⟩ := bind_ok h
  obtain ⟨_, v10, w9, h⟩ := bind_ok h
  obtain ⟨_, v11, w10, h⟩ := bind_ok h
  obtain ⟨XS, hseeds⟩ := signer_seeds (n := buf.toNat + 424) (by aw) (by omega) (Or.inr (by omega))
    hkey.2 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have R : Touch s1 v11 buf.toNat (buf.toNat + 496) := R1.trans (XS.mono (by omega) (by omega))
  have hfr : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 496 ≤ x.toNat) → v11.mem x = s.mem x :=
    fun x hx => (R.frame x hx).trans (by rw [hmem])
  -- an address above the stack is, at the call, what it was
  have hk : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 40 ≤ 2 ^ 64 →
      v11.readBytes (A + 8) 32 = s.readBytes (AccountView.keyPtr A) 32 := fun A g1 g2 =>
    readBytes_eq_of_mem_eq (a := A + 8) (by aw) fun x x1 _ => hfr x (by revert x1; aw)
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  refine ⟨v11, buf, hb, R.handler.trans hh1, hfr, hinv, ?_⟩
  rw [asked_decode (pk := AccountView.keyPtr b.coreProg) (mp := buf + 40) (nm := 6)
    (dp := buf + 416) (dl := 3)
    ((XS.readU64 (by omega) (by omega)).trans rk) ((XS.readU64 (by aw) (by aw)).trans rm)
    ((XS.readU64 (by aw) (by aw)).trans rn) ((XS.readU64 (by aw) (by aw)).trans rd)
    ((XS.readU64 (by aw) (by aw)).trans rl)]
  -- the six metas, as they are where the call is made
  replace M0 := (((M0.push YT0 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M1 := (((M1.push YT1 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M2 := (((M2.push YT2 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M3 := (((M3.push YT3 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M4 := (((M4.push YT4 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M5 := ((M5.push XA (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
    (by omega)
  have a2 : buf + 40 + 16 + 16 = buf + 40 + 32 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a3 : buf + 40 + 32 + 16 = buf + 40 + 48 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a4 : buf + 40 + 48 + 16 = buf + 40 + 64 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a5 : buf + 40 + 64 + 16 = buf + 40 + 80 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have hmetas : metasAt v11.mem (buf + 40) (6 : UInt64).toNat =
      [(s.readBytes (AccountView.keyPtr b.collection) 32, true, false),
       (s.readBytes (AccountView.keyPtr b.creator) 32, true, true),
       (s.readBytes (AccountView.keyPtr b.auth) 32, false, true),
       (s.readBytes (AccountView.keyPtr b.creator) 32, false, false),
       (s.readBytes (AccountView.keyPtr b.sysProg) 32, false, false),
       (s.readBytes (AccountView.keyPtr b.coreProg) 32, false, false)] := by
    show [metaAt v11.mem (buf + 40), metaAt v11.mem (buf + 40 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16), metaAt v11.mem (buf + 40 + 16 + 16 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16 + 16 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16 + 16 + 16 + 16)] = _
    rw [a2, a3, a4, a5, M0.sent, M1.sent, M2.sent, M3.sent, M4.sent, M5.sent,
      hk _ hC.1 hC.2, hk _ hR.1 hR.2, hk _ hA.1 hA.2, hk _ hS.1 hS.2, hk _ hP.1 hP.2]
    rfl
  -- the three bytes of data
  have hdata : v11.readBytes (buf + 416) (3 : UInt64).toNat = [16, 0, 0] := by
    have a : buf + 416 + 1 + 1 = buf + 416 + 2 := by rw [UInt64.add_assoc (buf + 416)]; rfl
    show [v11.mem (buf + 416), v11.mem (buf + 416 + 1), v11.mem (buf + 416 + 1 + 1)] = _
    rw [a, XS.frame _ (by aw), XS.frame _ (by aw), XS.frame _ (by aw), XI.frame _ (by aw),
      XI.frame _ (by aw), XI.frame _ (by aw), XA.frame _ (by aw), XA.frame _ (by aw),
      XA.frame _ (by aw), M.frame _ (by aw), M.frame _ (by aw), M.frame _ (by aw), hd0, hd1, hd2]
  have hprog : v11.readBytes (AccountView.keyPtr b.coreProg) 32
      = s.readBytes (AccountView.keyPtr b.coreProg) 32 := hk _ hP.1 hP.2
  have hdk : v1.readBytes dropKey 32 = s.readBytes dropKey 32 :=
    readBytes_eq_of_mem_eq hkey.2 fun x x1 _ => (R1.frame x (by omega)).trans (by rw [hmem])
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [hmetas, hdata, hprog, h1, hseeds, hdk, VerifyCollection.u32Bytes_auth]

/-! ## The call an opening makes -/

/-- `coreCreateCollectionSigned`, up to its call, which answered 0: it took the 456 bytes of stack at
`buf`, wrote only there, and in the state `t` it then was in made one call, which asks Metaplex
Core's `CreateCollectionV1` as stated, with the `dataLen` bytes at `data` as the instruction's data.
Nothing is assumed of the program called. The five accounts' addresses, the drop's and the data are
above the stack. -/
theorem coreCreateCollectionSigned_sends {o : OpenArgs} {accs data dataLen dropKey : UInt64}
    {bump : UInt8} {s s' : SvmState}
    (h : coreCreateCollectionSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 456 ≤ s.stackSp.toNat)
    (habove : ∀ A ∈ [o.collection, o.authority, o.payer, o.sysProg, o.coreProg],
      s.stackSp.toNat ≤ A.toNat ∧ A.toNat + 40 ≤ 2 ^ 64)
    (hkey : s.stackSp.toNat ≤ dropKey.toNat ∧ dropKey.toNat + 32 ≤ 2 ^ 64)
    (hdata : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + dataLen.toNat ≤ 2 ^ 64)
    (r0 : s.readU64 (accs + 0) = o.coreProg) (r1 : s.readU64 (accs + 8) = o.collection)
    (r2 : s.readU64 (accs + 16) = o.authority) (r3 : s.readU64 (accs + 24) = o.payer)
    (r4 : s.readU64 (accs + 32) = o.sysProg) :
    ∃ (t : SvmState) (buf : UInt64),
      buf.toNat + 456 = s.stackSp.toNat ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 456 ≤ x.toNat) → t.mem x = s.mem x) ∧
      sysInvokeSignedC buf (buf + 104) 5 (buf + 384 + 56) 1 t = .ok 0 s' ∧
      asked t.mem (decodeCpiInvocation t.mem buf (buf + 104) 5 (buf + 384 + 56) 1) =
        { program := s.readBytes (AccountView.keyPtr o.coreProg) 32
          metas := [(s.readBytes (AccountView.keyPtr o.collection) 32, true, true),
                    (s.readBytes (AccountView.keyPtr o.authority) 32, false, false),
                    (s.readBytes (AccountView.keyPtr o.payer) 32, true, true),
                    (s.readBytes (AccountView.keyPtr o.sysProg) 32, false, false)]
          data := s.readBytes data dataLen.toNat
          seeds := [[collTag, s.readBytes dropKey 32, [bump]]] } := by
  have hC := habove o.collection (by simp)
  have hA := habove o.authority (by simp)
  have hP := habove o.payer (by simp)
  have hS := habove o.sysProg (by simp)
  have hK := habove o.coreProg (by simp)
  clear habove
  unfold coreCreateCollectionSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨authority, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨payer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  rw [r0, r1, r2, r3, r4] at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 456) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 456 ≤ 2 ^ 64 := by omega
  -- the four account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨Y0, M0⟩ := writeMeta_run m1 (n := buf.toNat + 40) (by aw) (by omega)
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨Y1, M1⟩ := writeMeta_run m2 (n := buf.toNat + 56) (by aw) (by omega)
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨Y2, M2⟩ := writeMeta_run m3 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨Y3, M3⟩ := writeMeta_run m4 (n := buf.toNat + 88) (by aw) (by omega)
  clear m1 m2 m3 m4
  have YT2 : Touch t3 t4 (buf.toNat + 88) (buf.toNat + 104) := Y3
  have YT1 : Touch t2 t4 (buf.toNat + 72) (buf.toNat + 104) :=
    (Y2.mono (by omega) (by omega)).trans (YT2.mono (by omega) (by omega))
  have YT0 : Touch t1 t4 (buf.toNat + 56) (buf.toNat + 104) :=
    (Y1.mono (by omega) (by omega)).trans (YT1.mono (by omega) (by omega))
  have M : Touch s1 t4 (buf.toNat + 40) (buf.toNat + 104) :=
    (Y0.mono (by omega) (by omega)).trans (YT0.mono (by omega) (by omega))
  clear Y0 Y1 Y2 Y3
  -- the five account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, -⟩ := writeAccountInfo_run i0 (n := buf.toNat + 104) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, -⟩ := writeAccountInfo_run i1 (n := buf.toNat + 160) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, -⟩ := writeAccountInfo_run i2 (n := buf.toNat + 216) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, -⟩ := writeAccountInfo_run i3 (n := buf.toNat + 272) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, -⟩ := writeAccountInfo_run i4 (n := buf.toNat + 328) (by aw) (by omega)
  clear i0 i1 i2 i3 i4
  have XA : Touch t4 u5 (buf.toNat + 104) (buf.toNat + 384) :=
    ((((X0.mono (by omega) (by omega)).trans (X1.mono (by omega) (by omega))).trans
      (X2.mono (by omega) (by omega))).trans (X3.mono (by omega) (by omega))).trans
      (X4.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, rk, rm, rn, rd, rl⟩ := writeInstruction_all wi (n := buf.toNat) rfl (by omega)
  clear wi
  have R1 : Touch s1 v1 buf.toNat (buf.toNat + 456) :=
    ((M.mono (by omega) (by omega)).trans (XA.mono (by omega) (by omega))).trans
      (XI.mono (by omega) (by omega))
  -- the signer seeds
  obtain ⟨_, v2, w1, h⟩ := bind_ok h
  obtain ⟨_, v3, w2, h⟩ := bind_ok h
  obtain ⟨_, v4, w3, h⟩ := bind_ok h
  obtain ⟨_, v5, w4, h⟩ := bind_ok h
  obtain ⟨_, v6, w5, h⟩ := bind_ok h
  obtain ⟨_, v7, w6, h⟩ := bind_ok h
  obtain ⟨_, v8, w7, h⟩ := bind_ok h
  obtain ⟨_, v9, w8, h⟩ := bind_ok h
  obtain ⟨_, v10, w9, h⟩ := bind_ok h
  obtain ⟨_, v11, w10, h⟩ := bind_ok h
  obtain ⟨XS, hseeds⟩ := signer_seeds (n := buf.toNat + 384) (by aw) (by omega) (Or.inr (by omega))
    hkey.2 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have R : Touch s1 v11 buf.toNat (buf.toNat + 456) := R1.trans (XS.mono (by omega) (by omega))
  have hfr : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 456 ≤ x.toNat) → v11.mem x = s.mem x :=
    fun x hx => (R.frame x hx).trans (by rw [hmem])
  -- an address above the stack is, at the call, what it was
  have hk : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 40 ≤ 2 ^ 64 →
      v11.readBytes (A + 8) 32 = s.readBytes (AccountView.keyPtr A) 32 := fun A g1 g2 =>
    readBytes_eq_of_mem_eq (a := A + 8) (by aw) fun x x1 _ => hfr x (by revert x1; aw)
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  refine ⟨v11, buf, hb, R.handler.trans hh1, hfr, hinv, ?_⟩
  rw [asked_decode (pk := AccountView.keyPtr o.coreProg) (mp := buf + 40) (nm := 4)
    (dp := data) (dl := dataLen)
    ((XS.readU64 (by omega) (by omega)).trans rk) ((XS.readU64 (by aw) (by aw)).trans rm)
    ((XS.readU64 (by aw) (by aw)).trans rn) ((XS.readU64 (by aw) (by aw)).trans rd)
    ((XS.readU64 (by aw) (by aw)).trans rl)]
  -- the four metas, as they are where the call is made
  replace M0 := (((M0.push YT0 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M1 := (((M1.push YT1 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M2 := (((M2.push YT2 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M3 := ((M3.push XA (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
    (by omega)
  have a2 : buf + 40 + 16 + 16 = buf + 40 + 32 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a3 : buf + 40 + 32 + 16 = buf + 40 + 48 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have hmetas : metasAt v11.mem (buf + 40) (4 : UInt64).toNat =
      [(s.readBytes (AccountView.keyPtr o.collection) 32, true, true),
       (s.readBytes (AccountView.keyPtr o.authority) 32, false, false),
       (s.readBytes (AccountView.keyPtr o.payer) 32, true, true),
       (s.readBytes (AccountView.keyPtr o.sysProg) 32, false, false)] := by
    show [metaAt v11.mem (buf + 40), metaAt v11.mem (buf + 40 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16), metaAt v11.mem (buf + 40 + 16 + 16 + 16)] = _
    rw [a2, a3, M0.sent, M1.sent, M2.sent, M3.sent,
      hk _ hC.1 hC.2, hk _ hA.1 hA.2, hk _ hP.1 hP.2, hk _ hS.1 hS.2]
    rfl
  have hdat : v11.readBytes data dataLen.toNat = s.readBytes data dataLen.toNat :=
    readBytes_eq_of_mem_eq hdata.2 fun x x1 _ => hfr x (by omega)
  have hprog : v11.readBytes (AccountView.keyPtr o.coreProg) 32
      = s.readBytes (AccountView.keyPtr o.coreProg) 32 := hk _ hK.1 hK.2
  have hdk : v1.readBytes dropKey 32 = s.readBytes dropKey 32 :=
    readBytes_eq_of_mem_eq hkey.2 fun x x1 _ => (R1.frame x (by omega)).trans (by rw [hmem])
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [hmetas, hdat, hprog, h1, hseeds, hdk, u32Bytes_coll]

/-! ## A handing back, end to end -/

/-- **What a handing back asks of Metaplex Core.** On the machine a handing back runs on
(`HandBackSetting`), and with nothing assumed of Core or of any other program, a handing back that
goes through at a state `s` passed its checks and made one call (`Called`): the machine's model of
the other programs, `s.cpiHandler`, was applied to a memory `mem` and a call `inv`, it answered 0, and
the memory the handing back ends with, `s'.mem`, is what that leaves. In `mem` every byte from the
stack pointer up, which is all six accounts, is as it was in `s`: before its call a handing back
writes only its stack. And what the call asks (`asked`) is exactly:

* of the program at Metaplex Core's address;
* naming six accounts: the collection, writable; the creator, writable and signing, who pays; the
  account given as the drop's authority, signing; the creator again, who is to be the collection's
  new update authority; the System program; and Metaplex Core itself, which Core reads as no log
  wrapper given;
* with the three bytes `[16, 0, 0]` as data: `UpdateCollectionV1`, no new name, no new URI;
* signing for one address, with three seeds: "auth", the drop's address, and the bump at `offBump`
  of the drop's data.

The addresses are the accounts' own as they were in `s`, and the bump is the drop's as it was in `s`.
`handBack_asks_for_the_recorded_creator` says whose the first two are. -/
theorem handBack_sends (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b →
        ∃ (mem : UInt64 → UInt8) (inv : CpiInvocation),
          (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x) ∧
          Called s.cpiHandler mem inv s'.mem ∧
          asked mem inv =
            { program := coreAddress
              metas := [(s.readBytes (AccountView.keyPtr b.collection) 32, true, false),
                        (s.readBytes (AccountView.keyPtr b.creator) 32, true, true),
                        (s.readBytes (AccountView.keyPtr b.auth) 32, false, true),
                        (s.readBytes (AccountView.keyPtr b.creator) 32, false, false),
                        (systemAddress, false, false),
                        (coreAddress, false, false)]
              data := [16, 0, 0]
              seeds := [[authTag, s.readBytes (AccountView.keyPtr b.drop) 32,
                         [s.readU8 (AccountView.dataPtr b.drop + offBump)]]] }) := by
  obtain ⟨b, s1, t0, accs, hc, hrule, hcall, -, -, hkey⟩ := handBack_run a0 progId s s' h
  refine ⟨b, hc, fun hs => ?_⟩
  have L := handBack_layout hc hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.collection
  have l4 := L.sysProg
  have l5 := L.coreProg
  have l6 := L.top
  have hroom := hs.room
  have hstack := hs.stack
  obtain ⟨hh, hsp80, hacc, hup, r0, r1, r2, r3, r4⟩ := hkey hroom
  -- the bump is the one in the drop's account when the handing back began: the check that the drop
  -- is over wrote only the clock, to the stack
  obtain ⟨-, -, -, W⟩ := handBackRule_ok hrule (by omega)
  have hbump : s1.readU8 (AccountView.dataPtr b.drop + offBump)
      = s.readU8 (AccountView.dataPtr b.drop + offBump) :=
    W.frame _ (Or.inr (by show s.stackSp.toNat ≤ (b.drop + 88 + 8).toNat; aw))
  rw [hbump] at hcall
  -- the call
  obtain ⟨u, buf, hb, hhu, hfu, hinv, hasked⟩ := coreUpdateCollectionSigned_sends (b := b) hcall
    (by omega)
    (fun A hA => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    ⟨by show _ ≤ (b.drop + 8).toNat; aw, by show (b.drop + 8).toNat + 32 ≤ _; aw⟩ r0 r1 r2 r3 r4
  -- an address above the stack was, when the call's wrapper began, what it was at the start
  have hk : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 40 ≤ 2 ^ 64 →
      t0.readBytes (AccountView.keyPtr A) 32 = s.readBytes (AccountView.keyPtr A) 32 :=
    fun A g1 g2 =>
      readBytes_eq_of_mem_eq (a := A + 8) (by aw) fun x x1 _ => hup x (by revert x1; aw)
  have hcalled := called_of_sysInvoke hinv
  rw [hhu.trans hh] at hcalled
  refine ⟨u.mem, _, fun x hx => (hfu x (by omega)).trans (hup x hx), hcalled, ?_⟩
  rw [hasked, hk b.coreProg (by omega) (by omega), hk b.collection (by omega) (by omega),
    hk b.creator (by omega) (by omega), hk b.auth (by omega) (by omega),
    hk b.sysProg (by omega) (by omega), hk b.drop (by omega) (by omega),
    isCore_bytes hc.core, isSystem_bytes hc.system]

/-! ## An opening, up to its call -/

/-- **The transfer the program signs for changes no byte that is outside its own 272 bytes of stack
and clear of the two accounts it passes**, whatever the program called does: this is for any model of
the programs called. It takes those 272 bytes of stack and leaves the model as it was. -/
theorem systemTransferSigned_keeps {sysProg src dst lamports key : UInt64} {tag : UInt32}
    {bump : UInt8} {s s' : SvmState}
    (h : systemTransferSigned sysProg src dst lamports tag key bump s = .ok () s')
    (hsp : 272 ≤ s.stackSp.toNat) :
    s'.stackSp.toNat + 272 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 272 ∨ s.stackSp.toNat ≤ x.toNat) →
      Clear s (s.stackSp.toNat - 272) s.stackSp.toNat src x →
      Clear s (s.stackSp.toNat - 272) s.stackSp.toNat dst x → s'.mem x = s.mem x := by
  unfold systemTransferSigned at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 272) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 272 ≤ 2 ^ 64 := by omega
  obtain ⟨_, t1, w1, h⟩ := bind_ok h
  obtain ⟨_, t2, w2, h⟩ := bind_ok h
  obtain ⟨_, t3, m1, h⟩ := bind_ok h
  obtain ⟨_, t4, m2, h⟩ := bind_ok h
  obtain ⟨_, t5, i0, h⟩ := bind_ok h
  obtain ⟨_, t6, i1, h⟩ := bind_ok h
  obtain ⟨_, t7, wi, h⟩ := bind_ok h
  -- the signer seeds
  obtain ⟨_, v1, g1, h⟩ := bind_ok h
  obtain ⟨_, v2, g2, h⟩ := bind_ok h
  obtain ⟨_, v3, g3, h⟩ := bind_ok h
  obtain ⟨_, v4, g4, h⟩ := bind_ok h
  obtain ⟨_, v5, g5, h⟩ := bind_ok h
  obtain ⟨_, v6, g6, h⟩ := bind_ok h
  obtain ⟨_, v7, g7, h⟩ := bind_ok h
  obtain ⟨_, v8, g8, h⟩ := bind_ok h
  obtain ⟨_, v9, g9, h⟩ := bind_ok h
  obtain ⟨_, v10, g10, h⟩ := bind_ok h
  obtain ⟨rc, t8, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  -- what each step writes
  have X1 : Touch s1 t1 (buf.toNat + 184) (buf.toNat + 188) :=
    storeU32_touch w1 (by aw) (by aw) (by omega)
  have X2 : Touch t1 t2 (buf.toNat + 188) (buf.toNat + 196) :=
    storeU64_touch w2 (by aw) (by aw) (by omega)
  have X3 : Touch t2 t4 (buf.toNat + 40) (buf.toNat + 72) :=
    (writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) (by omega)).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) (by omega))
  obtain ⟨X4, I0⟩ := writeAccountInfo_run i0 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨X5, I1⟩ := writeAccountInfo_run i1 (n := buf.toNat + 128) (by aw) (by omega)
  obtain ⟨X6, -, -⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
  have XS : Touch t7 v10 (buf.toNat + 200) (buf.toNat + 272) :=
    (((((((((storeU32_touch g1 (by aw) (by aw) hB3).trans
      (storeU8_touch g2 (by aw) (by aw))).trans
      (storeU64_touch g3 (by aw) (by aw) hB3)).trans
      (storeU64_touch g4 (by aw) (by aw) hB3)).trans
      (storeU64_touch g5 (by aw) (by aw) hB3)).trans
      (storeU64_touch g6 (by aw) (by aw) hB3)).trans
      (storeU64_touch g7 (by aw) (by aw) hB3)).trans
      (storeU64_touch g8 (by aw) (by aw) hB3)).trans
      (storeU64_touch g9 (by aw) (by aw) hB3)).trans
      (storeU64_touch g10 (by aw) (by aw) hB3)
  clear m1 m2 i0 i1 wi g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 w1 w2
  replace I0 := ((I0.push X5 (by omega) (by omega)).push X6 (by omega) (by omega)).push XS
    (by omega) (by omega)
  replace I1 := (I1.push X6 (by omega) (by omega)).push XS (by omega) (by omega)
  have R4 : Touch s1 t4 buf.toNat (buf.toNat + 272) :=
    ((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))
  have R5 : Touch s1 t5 buf.toNat (buf.toNat + 272) := R4.trans (X4.mono (by omega) (by omega))
  have R : Touch s1 v10 buf.toNat (buf.toNat + 272) :=
    (((R5.trans (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega)))).trans
      (XS.mono (by omega) (by omega))
  clear X1 X2 X3 X4 X5 X6 XS
  obtain ⟨hsp8, hh8, -⟩ := sysInvoke_zero hinv
  have hB1 : s.stackSp.toNat - 272 = buf.toNat := by omega
  have hB2 : s.stackSp.toNat = buf.toNat + 272 := by omega
  refine ⟨by rw [hsp8, R.sp, hsp1]; exact hb, hh8.trans (R.handler.trans hh1), fun x hx c0 c1 => ?_⟩
  rw [hB1, hB2] at c0 c1 hx
  have hpre : v10.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  refine Eq.trans ?_ hpre
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hinv).2 x ?_
  show cpiAddrWritable _ (infoOf v10.mem (buf + 72) :: infoOf v10.mem (buf + 72 + 56) :: []) x = false
  simp only [cpiAddrWritable_cons, info_clear_in I0 hmem R4 c0 (by omega) hx _,
    info_clear_in I1 hmem R5 c1 (by omega) hx _, Bool.false_or]
  rfl

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- The memory an opening calls Metaplex Core with, against the state `s` the opening began in, with
the System program as lean-svm models it: no lamports at the collection's address, the payer holding
what it held and what was there (the sweep, `LeanDrop.VerifyPayment.openDrop_sweeps_the_collection`),
and every other byte from the stack pointer up, which is all six accounts and the instruction's data,
as it was. -/
structure Swept (s : SvmState) (o : OpenArgs) (mem : UInt64 → UInt8) : Prop where
  collection : memReadU64 mem (o.collection + ABI.accLamportsOffset) = 0
  payer : (memReadU64 mem (o.payer + ABI.accLamportsOffset)).toNat
    = (s.readU64 (o.payer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat
  rest : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    (x.toNat < o.collection.toNat + 72 ∨ o.collection.toNat + 80 ≤ x.toNat) →
    (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) → mem x = s.mem x

/-- The memory an opening calls Metaplex Core with, against the state `s` the opening began in,
whatever the System program is. Before that call an opening writes its stack and, if there are
lamports at the collection's address, calls the System program with the collection and the payer; and
the runtime lets a program called with an account write, of it, only its owner, its lamports, the
length of its data and its data with the 10240 bytes it may grow by: the bytes from 40 of its entry
on. So every other byte from the stack pointer up is as it was. And with the System program as
lean-svm models it, the memory is `Swept`. -/
structure BeforeCore (s : SvmState) (o : OpenArgs) (mem : UInt64 → UInt8) : Prop where
  kept : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    (x.toNat < o.collection.toNat + 40 ∨
      o.collection.toNat + 88 + lenOf s o.collection + 10240 ≤ x.toNat) →
    (x.toNat < o.payer.toNat + 40 ∨ o.payer.toNat + 88 + lenOf s o.payer + 10240 ≤ x.toNat) →
    mem x = s.mem x
  swept : SystemModelled s → Swept s o mem

set_option maxHeartbeats 4000000 in
/-- **An opening, up to its call to Metaplex Core and after it**, with nothing assumed of any program:
`LeanDrop.VerifyCore.openDrop_around_its_call` without its model of the System program. On the machine
an opening runs on (`OpenSetting`), with the instruction's data after the whole of the payer's entry
(Solana puts it after all the accounts): an opening that goes through passed its checks, and made its
call to Core (`coreCreateCollectionSigned`, from `t` to `t'`) with

* the model of the other programs as it was, and at most 952 bytes of stack taken, of which the
  lowest 40, at `accs`, hold the five accounts, and the 352 above them, at `data`, the instruction's
  data;
* that data being `createCollectionV1` of the name, the URI and the creators the opening was given
  and of its royalty, as they were in `s`;
* the memory `BeforeCore`.

And from `t'` to the end it wrote only the 560 bytes of the drop's data. -/
theorem openDrop_to_its_call (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → o.payer.toNat + 88 + lenOf s o.payer + 10240 ≤ ixPtr.toNat →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
            (s.readU8 (ixPtr + ixCollBump)) t = .ok () t' ∧
          t.cpiHandler = s.cpiHandler ∧
          (s.stackSp.toNat ≤ t.stackSp.toNat + 1040 ∧ t.stackSp.toNat + 40 = data.toNat ∧
            data.toNat + 352 ≤ s.stackSp.toNat) ∧
          (t.readU64 (accs + 0) = o.coreProg ∧ t.readU64 (accs + 8) = o.collection ∧
            t.readU64 (accs + 16) = o.authority ∧ t.readU64 (accs + 24) = o.payer ∧
            t.readU64 (accs + 32) = o.sysProg) ∧
          t.readBytes data dataLen.toNat = createCollectionV1 (collName s o ixPtr)
            (collUri s o ixPtr) (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr) ∧
          dataLen.toNat ≤ 349 ∧
          BeforeCore s o t.mem ∧
          (∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) →
            (o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
              (x.toNat < (AccountView.dataPtr o.pics).toNat ∨
                (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat))) → s'.mem x = t'.mem x)) := by
  unfold openDrop at h
  obtain ⟨o, s0, hch, h⟩ := bind_ok h
  obtain ⟨-, ho⟩ := openChecks_ok _ _ _ _ _ _ _ _ hch
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨collBump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨royalty, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  -- the check of the authority's address, and of the collection's
  obtain ⟨yes, sA, hauth, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h2
  obtain ⟨yesc, s1, hcoll, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h2
  -- the sweep
  obtain ⟨stray, s2, hstray, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := lamports_ok hstray
  obtain ⟨s2, hsweep, h⟩ := when_ok h
  -- the instruction's data and the five accounts
  obtain ⟨data, s3, ha, h⟩ := bind_ok h
  obtain ⟨dataLen, s4, hcd, h⟩ := bind_ok h
  obtain ⟨accs, s5, ha2, h⟩ := bind_ok h
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, t0, w4, h⟩ := bind_ok h
  -- the call to Metaplex Core
  obtain ⟨_, t, hcall, h⟩ := bind_ok h
  -- what it made: these only read
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := isCoreKey_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h1
  obtain ⟨clen, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h1
  obtain ⟨k, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := readDataU8_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h1
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := pubkeyEq_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h1
  obtain ⟨t1, hplain, h⟩ := when_ok h
  have ht1 : t = t1 := by
    rcases hplain with ⟨-, e⟩ | ⟨-, hp⟩
    · exact e
    · exact (checkPlain_ok hp).1
  subst ht1
  clear hplain h1
  -- the writes to the drop's account
  obtain ⟨_, c1, hc1, h⟩ := bind_ok h
  obtain ⟨_, cs, hcs, h⟩ := bind_ok h
  obtain ⟨_, cp, hcp, h⟩ := bind_ok h
  obtain ⟨_, c2, hc2, h⟩ := bind_ok h
  obtain ⟨_, cr, hcr, h⟩ := bind_ok h
  obtain ⟨_, c3, hc3, h⟩ := bind_ok h
  obtain ⟨_, c4, hm1, h⟩ := bind_ok h
  obtain ⟨_, c5, hm2, h⟩ := bind_ok h
  obtain ⟨_, c6, hb1, h⟩ := bind_ok h
  obtain ⟨_, c7, hb2, h⟩ := bind_ok h
  obtain ⟨_, c8, hb3, h⟩ := bind_ok h
  obtain ⟨_, d1, hL, h⟩ := bind_ok h
  obtain ⟨_, d2, hA, h⟩ := bind_ok h
  obtain ⟨_, d3, hB, h⟩ := bind_ok h
  obtain ⟨_, sp8, hP8, h⟩ := bind_ok h
  obtain ⟨sbx, hpics, h⟩ := VerifyWrites.when6_ok h
  obtain ⟨kb, sk, hk1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk1
  obtain ⟨_, sb, hk2, h⟩ := bind_ok h
  obtain ⟨_, d4, h3, h⟩ := bind_ok h
  obtain ⟨_, d5, h4, h⟩ := bind_ok h
  obtain ⟨_, d6, h5, h⟩ := bind_ok h
  obtain ⟨_, d7, h6, h⟩ := bind_ok h
  refine ⟨o, ho, fun hs hix => ?_⟩
  have hlow := hs.low
  have hnl := ho.name_fits
  have hul := ho.uri_fits
  -- from the call to the end, only the drop's 560 bytes are written
  have hafter : ∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
      (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) →
      (o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
        (x.toNat < (AccountView.dataPtr o.pics).toNat ∨
          (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat))) → s'.mem x = t.mem x := by
    have hdn := dataPtr_toNat (A := o.drop) (by omega)
    clear hcall hauth hcoll hsweep ha hcd ha2 w0 w1 w2 w3 w4
    generalize AccountView.dataPtr o.drop = d at *
    have hd352 : d.toNat + 560 ≤ 2 ^ 64 := by omega
    have e48 : (d + offTreasury).toNat = d.toNat + 48 := by show (d + 48).toNat = _; aw
    have e288 : (d + offCreator).toNat = d.toNat + 288 := by show (d + 288).toNat = _; aw
    have e320 : (d + offRoot).toNat = d.toNat + 320 := by show (d + 320).toNat = _; aw
    have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
    have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
    have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
    have e352 : (d + offTreasury2).toNat = d.toNat + 352 := by show (d + 352).toNat = _; aw
    have e101 : (101 : UInt64).toNat = 101 := rfl
    have CS := memcpy_touch hcs (by rw [e352, e101]; omega)
    rw [e352, e101] at CS
    have e456 : (d + offPhase2).toNat = d.toNat + 456 := by show (d + 456).toNat = _; aw
    have e97 : (97 : UInt64).toNat = 97 := rfl
    have CP := memcpy_touch hcp (by rw [e456, e97]; omega)
    rw [e456, e97] at CP
    obtain ⟨C1, -⟩ := VerifyAllowlist.pubkeyCopy_run hc1 (by omega)
    obtain ⟨C2, -⟩ := VerifyAllowlist.pubkeyCopy_run hc2 (by omega)
    obtain ⟨CR, -⟩ := VerifyAllowlist.pubkeyCopy_run hcr (by omega)
    obtain ⟨C3, -⟩ := VerifyAllowlist.pubkeyCopy_run hc3 (by omega)
    have M1 := memcpy_touch hm1 (by omega)
    have M2 := memcpy_touch hm2 (by omega)
    rw [e48] at C1
    rw [e288] at C2
    rw [e320] at CR
    rw [e80] at C3
    rw [e112] at M1
    rw [e144] at M2
    have W : Touch t c5 d.toNat (d.toNat + 560) :=
      ((((((C1.mono (by omega) (by omega)).trans
        ((CS.mono (by omega) (by omega)).trans (CP.mono (by omega) (by omega)))).trans
        (C2.mono (by omega) (by omega))).trans
        (CR.mono (by omega) (by omega))).trans (C3.mono (by omega) (by omega))).trans
        (M1.mono (by omega) (by omega))).trans (M2.mono (by omega) (by omega))
    have S1 : Touch c5 d3 d.toNat (d.toNat + 560) :=
      (((((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
        (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
        (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
          (by show (d + 10).toNat + 1 ≤ _; aw))).trans
        (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
          (by omega))
    have S8 : Touch d3 sp8 d.toNat (d.toNat + 560) :=
      storeU8_touch hP8 (by show _ ≤ (d + 553).toNat; aw) (by show (d + 553).toNat + 1 ≤ _; aw)
    have S2 : Touch sb s' d.toNat (d.toNat + 560) :=
      ((((storeU64_touch h3 (by show _ ≤ (d + 0).toNat; aw) (by show (d + 0).toNat + 8 ≤ _; aw)
          (by omega)).trans
        (storeU64_touch h4 (by show _ ≤ (d + 16).toNat; aw) (by show (d + 16).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h5 (by show _ ≤ (d + 24).toNat; aw) (by show (d + 24).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h6 (by show _ ≤ (d + 32).toNat; aw) (by show (d + 32).toNat + 8 ≤ _; aw)
          (by omega))).trans
        (storeU64_touch h (by show _ ≤ (d + 40).toNat; aw) (by show (d + 40).toNat + 8 ≤ _; aw)
          (by omega))
    intro x hx hpx
    have hP : sb.mem x = sp8.mem x := by
      rw [VerifyWrites.cardsStore_frame hk2 x (by omega) hd352]
      by_cases hc : (o.count != 0) = true
      · rw [if_pos hc] at hpics
        rcases hpx with h0 | ⟨hp64, hpx⟩
        · exact absurd h0 (by simpa using hc)
        · exact (VerifyWrites.picsHeader_touch hpics hp64).frame x hpx
      · rw [if_neg hc] at hpics
        obtain ⟨-, rfl⟩ := pure_ok' hpics
        rfl
    exact (S2.frame x hx).trans <| hP.trans <| (S8.frame x hx).trans <| (S1.frame x hx).trans
      (W.frame x hx)
  clear hc1 hc2 hcr hc3 hm1 hm2 hb1 hb2 hb3 hL hA hB h3 h4 h5 h6 h
  -- where the accounts are: one after another, each ending before the next begins
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hroom := hs.room
  have hstack := hs.stack
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  -- the checks of the authority's address and of the collection's write only to the stack
  have TC0 := (VerifyPictures.openChecks_took hch (by omega)).1.took
  have T0sp := TC0.sp_le
  have T0sp' := TC0.sp_ge
  obtain ⟨asp, ah, afr⟩ := VerifyCollection.isDropAddress_twice_frame hauth hcoll (by omega)
  replace ah := ah.trans TC0.handler
  replace afr : ∀ x : UInt64, (x.toNat < s0.stackSp.toNat - 288 ∨ s.stackSp.toNat ≤ x.toNat) →
      s1.mem x = s.mem x := fun x hx => (afr x (by omega)).trans (TC0.frame x (by omega))
  have hlam1 : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      s1.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => afr y (by omega)
  have hlen1 : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      s1.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    fun A h1 h2 => readU64_congr (a := A + 80) (by aw) fun y hy _ => afr y (by revert hy; aw)
  -- the sweep, if there is anything to sweep
  have P : s2.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s2.stackSp.toNat + 648 ∧
      s2.cpiHandler = s.cpiHandler ∧ BeforeCore s o s2.mem := by
    have ec := hlam1 o.collection (by omega) (by omega)
    have ep := hlam1 o.payer (by omega) (by omega)
    rcases hsweep with ⟨hz, rfl⟩ | ⟨-, hsw⟩
    · have hz0 : s1.readU64 (o.collection + ABI.accLamportsOffset) = 0 := by simpa using hz
      have hz' : (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat = 0 := by
        rw [← ec, hz0]; rfl
      exact ⟨by omega, by omega, ah, fun x hx _ _ => afr x (by omega), fun _ =>
        ⟨hz0, by show (s1.readU64 _).toNat = _; rw [ep]; omega, fun x hx _ _ => afr x (by omega)⟩⟩
    · obtain ⟨ksp, kh, kfr⟩ := systemTransferSigned_keeps hsw (by omega)
      have lc := hlen1 o.collection (by omega) (by omega)
      have lp := hlen1 o.payer (by omega) (by omega)
      refine ⟨by omega, by omega, kh.trans ah, fun x hx g1 g2 => ?_, fun hmodel => ?_⟩
      · exact (kfr x (Or.inr (by omega)) ⟨by rw [lc]; omega, Or.inl (by omega), by rw [lc]; exact g1⟩
          ⟨by rw [lp]; omega, Or.inl (by omega), by rw [lp]; exact g2⟩).trans (afr x (by omega))
      · obtain ⟨-, -, hc2, hp2, -, -, hfr2⟩ := systemTransferSigned_moves hsw
          (hmodel.of_handler ah)
          (isSystem_of_frame ho.system (by omega) fun x h1 _ => afr x (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [ec] at hc2 hp2
        rw [ep] at hp2
        exact ⟨show s2.readU64 (o.collection + ABI.accLamportsOffset) = 0 from
            UInt64.toNat_inj.mp (by rw [hc2]; show _ = 0; omega), hp2,
          fun x hx h1 h2 => (hfr2 x (by omega) h1 h2).trans (afr x (by omega))⟩
  obtain ⟨p1, p2, hh2, hbefore⟩ := P
  -- the instruction's data, which is written on the stack
  have hlt := s2.stackSp.toNat_lt
  obtain ⟨hdata, hsp3, hmem3, hh3⟩ := stackAlloc_ok (k := 352) ha (by decide) rfl (by omega)
  have hdl := hs.data_low
  have hda := hs.data_above
  have hsrc : (ixPtr + ixHeader + o.nameLen + o.uriLen).toNat
      = ixPtr.toNat + 352 + o.nameLen.toNat + o.uriLen.toNat := by
    show (ixPtr + 352 + o.nameLen + o.uriLen).toNat = _
    aw
  have hcl := ho.coll_name_fits
  have hcu := ho.coll_uri_fits
  have hcr := ho.creators_fit
  obtain ⟨hbytes, -, hlen349, hsp4, hfr4⟩ := VerifyCollection.collectionData_run data
    (ixPtr + ixHeader + o.nameLen + o.uriLen) o.collNameLen o.collUriLen o.creators dataLen _ s3 s4
    hcl hcu hcr (by omega) (by rw [hsrc]; omega) (Or.inr (by rw [hsrc]; omega)) hcd
  have hh4 := collectionData_handler hcd
  -- the five accounts
  obtain ⟨haccs, hsp5, hmem5, hh5⟩ := stackAlloc_ok (k := 40) ha2 (by decide) rfl
    (by rw [hsp4, hsp3]; omega)
  rw [hsp4, hsp3] at haccs
  have hA2 : accs.toNat + 40 ≤ 2 ^ 64 := by omega
  have T4 : Touch u4 t0 (accs.toNat + 32) (accs.toNat + 40) := storeU64_touch w4 (by aw) (by aw) hA2
  have T3 : Touch u3 t0 (accs.toNat + 24) (accs.toNat + 40) :=
    (storeU64_touch w3 (by aw) (by aw) hA2).trans (T4.mono (by omega) (by omega))
  have T2 : Touch u2 t0 (accs.toNat + 16) (accs.toNat + 40) :=
    (storeU64_touch w2 (by aw) (by aw) hA2).trans (T3.mono (by omega) (by omega))
  have T1 : Touch u1 t0 (accs.toNat + 8) (accs.toNat + 40) :=
    (storeU64_touch w1 (by aw) (by aw) hA2).trans (T2.mono (by omega) (by omega))
  have T0 : Touch s5 t0 accs.toNat (accs.toNat + 40) :=
    (storeU64_touch w0 (by aw) (by aw) hA2).trans (T1.mono (by omega) (by omega))
  have r0 : t0.readU64 (accs + 0) = o.coreProg :=
    (T1.readU64 (a := accs + 0) (by aw) (by aw)).trans (storeU64_read w0 (by aw))
  have r1 : t0.readU64 (accs + 8) = o.collection :=
    (T2.readU64 (a := accs + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  have r2 : t0.readU64 (accs + 16) = o.authority :=
    (T3.readU64 (a := accs + 16) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  have r3 : t0.readU64 (accs + 24) = o.payer :=
    (T4.readU64 (a := accs + 24) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  have r4 : t0.readU64 (accs + 32) = o.sysProg := storeU64_read w4 (by aw)
  -- all of that is below the stack pointer the sweep left
  have hup : ∀ y : UInt64, s2.stackSp.toNat ≤ y.toNat → t0.mem y = s2.mem y := by
    intro y hy
    rw [T0.frame y (by omega), hmem5, hfr4 y (by omega), hmem3]
  -- what the data was made of is as it was in `s`: it is in the instruction's data, which is after
  -- the two accounts the sweep was given
  have hin : ∀ (a : UInt64) (n : Nat), ixPtr.toNat ≤ a.toNat → a.toNat + n ≤ 2 ^ 64 →
      s3.readBytes a n = s.readBytes a n := fun a n h1 h2 =>
    readBytes_eq_of_mem_eq h2 fun x g1 _ => by
      rw [hmem3]
      exact hbefore.kept x (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  rw [hin _ _ (by rw [hsrc]; omega) (by rw [hsrc]; omega),
    hin (ixPtr + ixHeader + o.nameLen + o.uriLen + o.collNameLen) _
      (by rw [UInt64.toNat_add, hsrc]; omega) (by rw [UInt64.toNat_add, hsrc]; omega),
    hin (ixPtr + ixHeader + o.nameLen + o.uriLen + o.collNameLen + o.collUriLen) _
      (by rw [UInt64.toNat_add, UInt64.toNat_add, hsrc]; omega)
      (by rw [UInt64.toNat_add, UInt64.toNat_add, hsrc]; omega)] at hbytes
  have hbt : t0.readBytes data dataLen.toNat = s4.readBytes data dataLen.toNat :=
    readBytes_eq_of_mem_eq (by omega) fun x g1 _ => by
      rw [T0.frame x (by omega), hmem5]
  have hlamT : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t0.readU64 (A + ABI.accLamportsOffset) = s2.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  have eb : s0.readU8 (ixPtr + ixCollBump) = s.readU8 (ixPtr + ixCollBump) :=
    TC0.readU8 (n := 88) ⟨by show (ixPtr + 40).toNat + 1 ≤ _; aw,
      Or.inr (by show _ ≤ (ixPtr + 40).toNat; aw)⟩ (Nat.le_refl _)
  rw [eb] at hcall
  have er : s0.readU16 (ixPtr + ixRoyalty) = s.readU16 (ixPtr + ixRoyalty) := by
    have e44 : (ixPtr + ixRoyalty).toNat = ixPtr.toNat + 44 := by show (ixPtr + 44).toNat = _; aw
    have e45 : (ixPtr + ixRoyalty + 1).toNat = ixPtr.toNat + 45 := by
      show (ixPtr + 44 + 1).toNat = _; aw
    unfold SvmState.readU16
    rw [TC0.frame (ixPtr + ixRoyalty) (by omega), TC0.frame (ixPtr + ixRoyalty + 1) (by omega)]
  rw [er] at hbytes
  refine ⟨t0, t, accs, data, dataLen, hcall, ?_, ⟨?_, ?_, by omega⟩, ⟨r0, r1, r2, r3, r4⟩,
    hbt.trans hbytes, hlen349, ⟨fun x hx g1 g2 => ?_, fun hmodel => ?_⟩, hafter⟩
  · rw [T0.handler, hh5, hh4, hh3, hh2]
  · rw [T0.sp, hsp5]; omega
  · rw [T0.sp, hsp5]; omega
  · exact (hup x (by omega)).trans (hbefore.kept x hx g1 g2)
  · obtain ⟨q1, q2, q3⟩ := hbefore.swept hmodel
    refine ⟨?_, ?_, fun x hx g1 g2 => (hup x (by omega)).trans (q3 x hx g1 g2)⟩
    · show t0.readU64 (o.collection + ABI.accLamportsOffset) = 0
      rw [hlamT o.collection (by omega) (by omega)]; exact q1
    · show (t0.readU64 (o.payer + ABI.accLamportsOffset)).toNat = _
      rw [hlamT o.payer (by omega) (by omega)]; exact q2


/-! ## An opening, end to end -/

/-- **What an opening asks of Metaplex Core.** On the machine an opening runs on (`OpenSetting`,
`OpenCallSetting`), and with nothing assumed of Core or of any other program, an opening that goes
through at a state `s` passed its checks and made one call to Core (`Called`): the machine's model of
the other programs, `s.cpiHandler`, was applied to a memory `mem` and a call `inv`, it answered 0, and
that left the memory `mem'`. `mem` is `BeforeCore`: from the stack pointer up, as it was in `s`
outside what the sweep of the collection's address could change, and, with the System program as
lean-svm models it, `Swept`. The memory the opening ends with, `s'.mem`, is `mem'` outside the 560
bytes of the drop's data, which is all an opening writes after its call
(`LeanDrop.VerifyWrites.openDrop_ok` and the theorems after it say what it writes there). And what the
call asks (`asked`) is exactly:

* of the program at Metaplex Core's address;
* naming four accounts: the collection, writable and signing; the account given as the drop's
  authority, neither, which Core makes the collection's update authority; the payer, writable and
  signing; and the System program;
* with, as data, `LeanDrop.VerifyCollection.createCollectionV1` of the collection's name, its URI, the
  royalty and the royalty creators: the bytes of the opening's own data after its two prefixes
  (`collName`, `collUri`, `collCreators`), and the 16 bits at `ixRoyalty` of it;
* signing for one address, with three seeds: "coll", the drop's address, and the byte at `ixCollBump`
  of the opening's data.

The addresses are the accounts' own, and the opening's data is its own, as they were in `s`.
`openDrop_asks_for_its_authority` says what address the second account's is, and
`openDrop_asks_for_its_collection` what address the first's is. -/
theorem openDrop_sends (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr →
        ∃ (mem mem' : UInt64 → UInt8) (inv : CpiInvocation),
          BeforeCore s o mem ∧
          Called s.cpiHandler mem inv mem' ∧
          (∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) →
            (o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
              (x.toNat < (AccountView.dataPtr o.pics).toNat ∨
                (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat))) → s'.mem x = mem' x) ∧
          asked mem inv =
            { program := coreAddress
              metas := [(s.readBytes (AccountView.keyPtr o.collection) 32, true, true),
                        (s.readBytes (AccountView.keyPtr o.authority) 32, false, false),
                        (s.readBytes (AccountView.keyPtr o.payer) 32, true, true),
                        (systemAddress, false, false)]
              data := createCollectionV1 (collName s o ixPtr) (collUri s o ixPtr)
                (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr)
              seeds := [[collTag, s.readBytes (AccountView.keyPtr o.drop) 32,
                         [s.readU8 (ixPtr + ixCollBump)]]] }) := by
  obtain ⟨o, ho, hrun⟩ := openDrop_to_its_call a0 n progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hs hcs => ?_⟩
  -- where the accounts are: one after another, each ending before the next begins
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z4 := hcs.sys_size
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hstack := hs.stack
  have hroom := hcs.room
  have hixa := hcs.data_after
  have hlt := s.stackSp.toNat_lt
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have b2 := follows_bounds ho.authority.1 ho.collection.2 (by omega)
  have b3 := follows_bounds ho.payer.1 ho.authority.2 (by omega)
  have b4 := follows_bounds ho.sysProg.1 ho.payer.2 (by omega)
  have b5 := follows_bounds ho.coreProg.1 ho.sysProg.2 (by omega)
  obtain ⟨t, t', accs, data, dataLen, hcall, hh, ⟨sp1, sp2, sp3⟩, ⟨r0, r1, r2, r3, r4⟩, hbytes, hdl,
    hbefore, hafter⟩ := hrun hs (by omega)
  -- the call
  obtain ⟨u, buf, hb, hhu, hfu, hinv, hasked⟩ := coreCreateCollectionSigned_sends (o := o) hcall
    (by omega)
    (fun A hA => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    ⟨by show _ ≤ (o.drop + 8).toNat; aw, by show (o.drop + 8).toNat + 32 ≤ _; aw⟩
    ⟨by omega, by omega⟩ r0 r1 r2 r3 r4
  -- an address that is none of the bytes the sweep's callee may write was, when the call's wrapper
  -- began, what it was at the start
  have hk : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 40 ≤ 2 ^ 64 →
      (A.toNat + 40 ≤ o.collection.toNat + 40 ∨
        o.collection.toNat + 88 + lenOf s o.collection + 10240 ≤ A.toNat + 8) →
      (A.toNat + 40 ≤ o.payer.toNat + 40 ∨
        o.payer.toNat + 88 + lenOf s o.payer + 10240 ≤ A.toNat + 8) →
      t.readBytes (AccountView.keyPtr A) 32 = s.readBytes (AccountView.keyPtr A) 32 :=
    fun A g1 g2 g3 g4 =>
      readBytes_eq_of_mem_eq (a := A + 8) (by aw) fun x x1 x2 =>
        hbefore.kept x (by revert x1; aw) (by revert x1 x2; aw) (by revert x1 x2; aw)
  have hcalled := called_of_sysInvoke hinv
  rw [hhu.trans hh] at hcalled
  refine ⟨u.mem, t'.mem, _, ⟨fun x hx g1 g2 => (hfu x (by omega)).trans (hbefore.kept x hx g1 g2),
    fun hmodel => ?_⟩, hcalled, hafter, ?_⟩
  · obtain ⟨q1, q2, q3⟩ := hbefore.swept hmodel
    refine ⟨?_, ?_, fun x hx g1 g2 => (hfu x (by omega)).trans (q3 x hx g1 g2)⟩
    · show u.readU64 (o.collection + ABI.accLamportsOffset) = 0
      exact (lamports_congr (by omega) fun x x1 _ => hfu x (by omega)).trans q1
    · show (u.readU64 (o.payer + ABI.accLamportsOffset)).toNat = _
      rw [lamports_congr (s := u) (t := t) (by omega) fun x x1 _ => hfu x (by omega)]
      exact q2
  · rw [hasked, hk o.coreProg (by omega) (by omega) (by omega) (by omega),
      hk o.collection (by omega) (by omega) (by omega) (by omega),
      hk o.authority (by omega) (by omega) (by omega) (by omega),
      hk o.payer (by omega) (by omega) (by omega) (by omega),
      hk o.sysProg (by omega) (by omega) (by omega) (by omega),
      hk o.drop (by omega) (by omega) (by omega) (by omega),
      isCore_bytes ho.core, isSystem_bytes ho.system, hbytes]

/-! ## The data of an opening's call, spelled out -/

/-- With no royalty creators, the data an opening sends is `1` (CreateCollectionV1), the collection's
name and its URI, each as a 32-bit length and its bytes, and `0`: no plugins. -/
theorem createCollectionV1_no_creators (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) (royalty : Nat)
    (h : o.creators = 0) :
    createCollectionV1 (collName s o ixPtr) (collUri s o ixPtr) royalty (collCreators s o ixPtr)
      = [1] ++ le32 o.collNameLen.toNat ++ collName s o ixPtr
        ++ le32 o.collUriLen.toNat ++ collUri s o ixPtr ++ [0] := by
  have hcr : collCreators s o ixPtr = [] := by
    unfold collCreators
    rw [h]
    rfl
  have hn : (collName s o ixPtr).length = o.collNameLen.toNat := readBytes_length ..
  have hu : (collUri s o ixPtr).length = o.collUriLen.toNat := readBytes_length ..
  rw [hcr, ← hn, ← hu]
  simp [createCollectionV1]

/-- With royalty creators, it ends instead with one plugin: `[1, 1 as 32 bits]`, `0` (Royalties), the
royalty in hundredths of a percent as 16 bits, the creators as a 32-bit count and their bytes (33
each: an address and a share), `0` for no rule set, and `[1, 0]` for an authority that is no one. -/
theorem createCollectionV1_creators (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) (royalty : Nat)
    (h : o.creators ≠ 0) :
    createCollectionV1 (collName s o ixPtr) (collUri s o ixPtr) royalty (collCreators s o ixPtr)
      = [1] ++ le32 o.collNameLen.toNat ++ collName s o ixPtr
        ++ le32 o.collUriLen.toNat ++ collUri s o ixPtr
        ++ [1, 1, 0, 0, 0, 0] ++ le16 royalty ++ le32 o.creators.toNat ++ collCreators s o ixPtr
        ++ [0, 1, 0] := by
  have hlen : (collCreators s o ixPtr).length = o.creators.toNat * 33 := readBytes_length ..
  have hpos : 0 < o.creators.toNat := by
    have : o.creators.toNat ≠ 0 := fun h0 => h ((toNat_eq_zero_iff o.creators).mp h0)
    omega
  have hne : collCreators s o ixPtr ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hdiv : (collCreators s o ixPtr).length / 33 = o.creators.toNat := by rw [hlen]; omega
  have hn : (collName s o ixPtr).length = o.collNameLen.toNat := readBytes_length ..
  have hu : (collUri s o ixPtr).length = o.collUriLen.toNat := readBytes_length ..
  simp [createCollectionV1, hne, hdiv, hn, hu]

/-! ## Whose addresses these are -/

/-- **The update authority an opening asks for is the drop's own.** `openDrop_sends`, with the address
of the second account the call names, which Core makes the new collection's update authority, as
the opening checked it to be (`LeanDrop.VerifyCollection.openDrop_checks_what_it_made`): the SHA-256
of "auth", the drop's address, the bump in the instruction's data, the program's address and
"ProgramDerivedAddress", which is the address Solana derives for the program from the seeds "auth",
the drop's address and that bump. `AuthoritySetting` is what that check assumes of where things are. -/
theorem openDrop_asks_for_its_authority (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → AuthoritySetting s o progId ixPtr →
        ∃ (mem mem' : UInt64 → UInt8) (inv : CpiInvocation),
          BeforeCore s o mem ∧
          Called s.cpiHandler mem inv mem' ∧
          (∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) →
            (o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
              (x.toNat < (AccountView.dataPtr o.pics).toNat ∨
                (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat))) → s'.mem x = mem' x) ∧
          asked mem inv =
            { program := coreAddress
              metas := [(s.readBytes (AccountView.keyPtr o.collection) 32, true, true),
                        (Sha256.hash (authTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
                          ++ [s.readU8 (ixPtr + 1)] ++ s.readBytes progId 32 ++ pdaMarker),
                          false, false),
                        (s.readBytes (AccountView.keyPtr o.payer) 32, true, true),
                        (systemAddress, false, false)]
              data := createCollectionV1 (collName s o ixPtr) (collUri s o ixPtr)
                (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr)
              seeds := [[collTag, s.readBytes (AccountView.keyPtr o.drop) 32,
                         [s.readU8 (ixPtr + ixCollBump)]]] }) := by
  obtain ⟨o, ho, k⟩ := openDrop_sends a0 n progId ixPtr ixLen s s' h
  obtain ⟨o', ho', hauth, -⟩ :=
    VerifyCollection.openDrop_checks_what_it_made a0 n progId ixPtr ixLen s s' h
  cases VerifyChecks.openChecked_unique ho ho'
  refine ⟨o, ho, fun hs hcs ha => ?_⟩
  obtain ⟨mem, mem', inv, hsw, hc, hafter, hask⟩ := k hs hcs
  rw [hauth ha] at hask
  exact ⟨mem, mem', inv, hsw, hc, hafter, hask⟩

/-- **The collection an opening asks for is the drop's own, at the address its seeds derive.**
`openDrop_sends`, with the address of the first account the call names, where Core makes the
collection, as the opening checked it to be
(`LeanDrop.VerifyCollection.openDrop_checks_its_collection`): the SHA-256 of "coll", the drop's
address, the byte at `ixCollBump` of the instruction's data, the program's address and
"ProgramDerivedAddress". That is the address Solana derives for the program from the seeds "coll",
the drop's address and that bump, and those three are the seeds the call is signed with: what is
hashed in `metas` is what is in `seeds`, in the same order, then the program's address and the
marker. `CollectionSetting` is what that check assumes of where things are.

So the account named as the collection is not at some keypair's address, signed for in the
transaction and passed on by the program: it is at the address Solana derives for this program from
the seeds it signs with. (That the program, and no key, can sign for such an address is Solana's rule
for addresses off its curve. lean-svm models neither the curve nor the runtime's check of who
signed; what is proven is which address it is.) -/
theorem openDrop_asks_for_its_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → OpenCallSetting s o ixPtr → CollectionSetting s o progId ixPtr →
        ∃ (mem mem' : UInt64 → UInt8) (inv : CpiInvocation),
          BeforeCore s o mem ∧
          Called s.cpiHandler mem inv mem' ∧
          (∀ x : UInt64, (x.toNat < (AccountView.dataPtr o.drop).toNat ∨
            (AccountView.dataPtr o.drop).toNat + 560 ≤ x.toNat) →
            (o.count = 0 ∨ ((AccountView.dataPtr o.pics).toNat + 64 ≤ 2 ^ 64 ∧
              (x.toNat < (AccountView.dataPtr o.pics).toNat ∨
                (AccountView.dataPtr o.pics).toNat + 64 ≤ x.toNat))) → s'.mem x = mem' x) ∧
          asked mem inv =
            { program := coreAddress
              metas := [(Sha256.hash (collTag ++ s.readBytes (AccountView.keyPtr o.drop) 32
                          ++ [s.readU8 (ixPtr + ixCollBump)] ++ s.readBytes progId 32 ++ pdaMarker),
                          true, true),
                        (s.readBytes (AccountView.keyPtr o.authority) 32, false, false),
                        (s.readBytes (AccountView.keyPtr o.payer) 32, true, true),
                        (systemAddress, false, false)]
              data := createCollectionV1 (collName s o ixPtr) (collUri s o ixPtr)
                (s.readU16 (ixPtr + ixRoyalty)).toNat (collCreators s o ixPtr)
              seeds := [[collTag, s.readBytes (AccountView.keyPtr o.drop) 32,
                         [s.readU8 (ixPtr + ixCollBump)]]] }) := by
  obtain ⟨o, ho, k⟩ := openDrop_sends a0 n progId ixPtr ixLen s s' h
  obtain ⟨o', ho', hcoll⟩ :=
    VerifyCollection.openDrop_checks_its_collection a0 n progId ixPtr ixLen s s' h
  cases VerifyChecks.openChecked_unique ho ho'
  refine ⟨o, ho, fun hs hcs hc => ?_⟩
  obtain ⟨mem, mem', inv, hsw, hcalled, hafter, hask⟩ := k hs hcs
  rw [hcoll hc] at hask
  exact ⟨mem, mem', inv, hsw, hcalled, hafter, hask⟩

/-- **A handing back asks for the collection and the creator the drop recorded.** `handBack_sends`,
with the two addresses as the drop's account has them when the handing back begins, at
`offCollection` and at `offCreator` of its data, which is what a handing back checks the two accounts
it is given against: Core is asked to make the creator the drop recorded at its opening the update
authority of the collection it recorded then, the same creator paying and signing. -/
theorem handBack_asks_for_the_recorded_creator (a0 : AccountView) (progId : Ptr) (s s' : SvmState)
    (h : handBack a0 progId s = .ok () s') :
    ∃ b : HandBackAccounts, HandBackChecked s a0 progId b ∧
      (HandBackSetting s b →
        ∃ (mem : UInt64 → UInt8) (inv : CpiInvocation),
          (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → mem x = s.mem x) ∧
          Called s.cpiHandler mem inv s'.mem ∧
          asked mem inv =
            { program := coreAddress
              metas :=
                [(s.readBytes (AccountView.dataPtr b.drop + offCollection) 32, true, false),
                 (s.readBytes (AccountView.dataPtr b.drop + offCreator) 32, true, true),
                 (s.readBytes (AccountView.keyPtr b.auth) 32, false, true),
                 (s.readBytes (AccountView.dataPtr b.drop + offCreator) 32, false, false),
                 (systemAddress, false, false),
                 (coreAddress, false, false)]
              data := [16, 0, 0]
              seeds := [[authTag, s.readBytes (AccountView.keyPtr b.drop) 32,
                         [s.readU8 (AccountView.dataPtr b.drop + offBump)]]] }) := by
  obtain ⟨b, hc, k⟩ := handBack_sends a0 progId s s' h
  refine ⟨b, hc, fun hs => ?_⟩
  obtain ⟨mem, inv, hfr, hcall, hask⟩ := k hs
  rw [← sameKey_bytes hc.creator_recorded, ← sameKey_bytes hc.collection_recorded] at hask
  exact ⟨mem, inv, hfr, hcall, hask⟩

/-! ## That a call was made

The theorems above are of the form "there are a memory and a call such that". What keeps that from
being true of a program that calls nobody is `Called`, which holds only if the machine's model of the
other programs answered this very call with 0, and that the theorems are about every machine: one
whose model refuses every call to Metaplex Core has no such memory and call, and so, by these
theorems, no opening and no handing back that goes through. -/

/-- A handing back's checks find one set of accounts: each is the entry that follows the one before,
from the instruction's first. -/
theorem handBackChecked_unique {s : SvmState} {a0 : AccountView} {progId : Ptr}
    {b b' : HandBackAccounts} (h : HandBackChecked s a0 progId b)
    (h' : HandBackChecked s a0 progId b') : b = b' := by
  obtain ⟨c, d, a, k, y, z⟩ := b
  obtain ⟨c', d', a', k', y', z'⟩ := b'
  have next : ∀ {p q q' : AccountView}, Follows s p q → Follows s p q' → q = q' := by
    intro p q q' f f'
    unfold Follows at f f'
    rw [f] at f'
    injection f'
  have ec : c = c' := h.creator.1.trans h'.creator.1.symm
  subst ec
  have ed : d = d' := next h.drop.1 h'.drop.1
  subst ed
  have ea : a = a' := next h.auth.1 h'.auth.1
  subst ea
  have ek : k = k' := next h.collection.1 h'.collection.1
  subst ek
  have ey : y = y' := next h.sysProg.1 h'.sysProg.1
  subst ey
  have ez : z = z' := next h.coreProg.1 h'.coreProg.1
  subst ez
  rfl

/-- **No opening goes through unless Metaplex Core answers.** On the machine an opening runs on, if
the model of the other programs answers no call to the program at Core's address with 0, an opening
does not go through. -/
theorem openDrop_needs_core {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64} {s : SvmState}
    {o : OpenArgs} (ho : OpenChecked s a0 progId ixPtr ixLen o) (hs : OpenSetting s o ixPtr)
    (hcs : OpenCallSetting s o ixPtr)
    (hno : ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation),
      (asked mem inv).program = coreAddress → (s.cpiHandler mem inv).1 ≠ 0) (s' : SvmState) :
    openDrop a0 n progId ixPtr ixLen s ≠ .ok () s' := by
  intro h
  obtain ⟨o', ho', k⟩ := openDrop_sends a0 n progId ixPtr ixLen s s' h
  cases VerifyChecks.openChecked_unique ho ho'
  obtain ⟨mem, mem', inv, -, hc, -, hask⟩ := k hs hcs
  exact hno mem inv (by rw [hask]) hc.answered

/-- **No handing back goes through unless Metaplex Core answers.** On the machine a handing back runs
on, if the model of the other programs answers no call to the program at Core's address with 0, a
handing back does not go through. -/
theorem handBack_needs_core {a0 : AccountView} {progId : Ptr} {s : SvmState} {b : HandBackAccounts}
    (hc : HandBackChecked s a0 progId b) (hs : HandBackSetting s b)
    (hno : ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation),
      (asked mem inv).program = coreAddress → (s.cpiHandler mem inv).1 ≠ 0) (s' : SvmState) :
    handBack a0 progId s ≠ .ok () s' := by
  intro h
  obtain ⟨b', hc', k⟩ := handBack_sends a0 progId s s' h
  cases handBackChecked_unique hc hc'
  obtain ⟨mem, inv, -, hcall, hask⟩ := k hs
  exact hno mem inv (by rw [hask]) hcall.answered

end LeanDrop.VerifySends
