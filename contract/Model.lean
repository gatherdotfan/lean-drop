import LeanDrop.Program
import LeanDrop.CoreModel
import LeanDrop.Ready

/-!
# The program, run as Lean

`LeanDrop.Program` is a Lean definition before it is a Solana program: lean-svm's `SolanaM` has a
meaning in Lean itself, the one the proofs are about, and Lean can run it. This is that: it reads the
input a Solana validator would hand the program (the serialized accounts and instruction data), runs
`LeanDrop.entrypoint` on it as Lean, and prints what the program returned and what it left in memory.

`make diff` runs the compiled `build/lean_drop.so` in LiteSVM on the same inputs and compares the two,
which is a test of what no theorem here covers: that the compiled program does what the Lean says.

One line in, one line out:

    <the input, in hex> <the time, in seconds since 1970> <lamports of rent for a byte> <offset> <cap> …
    <the return code> <1 if the instruction is a claim `LeanDrop.Ready.claimReady` says will go through, or an opening of a pack `LeanDrop.Ready.openReady` does, else 0> <1 if a call to another program went through, else 0> <of the account at each offset: its owner, lamports, length and data up to cap, in hex>

Calls to the system program go to lean-svm's model of it, and calls to Metaplex Core to the model of it
in `LeanDrop.CoreModel`, to be compared with what the real Core did.
-/

open LeanSVM

namespace Model

/-- Where a validator maps a program's input. -/
def inputBase : UInt64 := 0x400000000

/-- `n` bytes of `mem` from `base`, read once. lean-svm's memory is a function, each write a layer over
the last, so a byte that will be asked for again and again is better read once and kept. -/
def snapshot (mem : UInt64 → UInt8) (base : UInt64) (n : Nat) : ByteArray :=
  (List.range n).foldl (init := ByteArray.empty) fun out i => out.push (mem (base + i.toUInt64))

/-- `mem`, with `bytes` over it from `base`. -/
def over (bytes : ByteArray) (base : UInt64) (mem : UInt64 → UInt8) : UInt64 → UInt8 := fun a =>
  let off := a - base
  if off < bytes.size.toUInt64 then bytes.get! off.toNat else mem a

/-- `mem`, with each of `pieces` over it from its base: the first that holds an address answers for it. -/
def overAll (pieces : Array (UInt64 × ByteArray)) (mem : UInt64 → UInt8) : UInt64 → UInt8 := fun a =>
  match pieces.find? fun (base, bytes) => a - base < bytes.size.toUInt64 with
  | some (base, bytes) => bytes.get! (a - base).toNat
  | none => mem a

/-- The models' answer to a call, read once and kept: a model's answer is a function over the memory it
was given, and a byte of it asked for again and again is better read once.

Core's model says what it writes as a list of writes, which are kept as they are. Of the System
program's, what is kept is, of each account the call was handed, its owner, its lamports, its length and
its data (an account lies in the program's input in that order, in one piece), and before them the
call's own descriptions of the accounts, which every later read of memory asks for first. The memory is
the same, byte for byte, wherever a call can leave anything: the runtime keeps no other write of a
called program's. -/
def quickHandler (rentPerByte : UInt64) (mem : UInt64 → UInt8) (inv : CpiInvocation) :
    UInt64 × (UInt64 → UInt8) :=
  if LeanDrop.CoreModel.isCore mem inv.progKeyPtr then
    let (rc, patches) := LeanDrop.CoreModel.core rentPerByte mem inv
    -- later writes are over earlier ones
    (rc, overAll (patches.reverse.map fun (base, bs) => (base, ByteArray.mk bs.toArray)).toArray mem)
  else
    let (rc, proposed) := defaultCpiHandler mem inv
    let accounts : List (UInt64 × ByteArray) := inv.infos.map fun a =>
      let len := memReadU64 proposed (a.lamportsPtr + 8)
      let n := if len < 4096 then len.toNat else 4096
      (a.ownerPtr, snapshot proposed a.ownerPtr (48 + n))
    let pieces : Array (UInt64 × ByteArray) := match inv.infos with
      | first :: _ => ((first.infoPtr, snapshot proposed first.infoPtr (56 * inv.infos.length)) :: accounts).toArray
      | [] => #[]
    (rc, overAll pieces mem)

/-- Runs the program on `input` at time `now`, which is what Solana's clock would tell it, on a cluster
that asks `rentPerByte` lamports for a byte of an account; returns its return code and, of the account
whose entry is at each `offset` of the input, its owner (32 bytes), lamports (8), data length (8) and
data, as much of it as there is up to `cap` bytes. -/
def run (input : ByteArray) (now rentPerByte : Nat) (regions : Array (Nat × Nat)) : UInt64 × Bool × Bool × ByteArray :=
  let size := input.size.toUInt64
  let mem : UInt64 → UInt8 := fun a =>
    let off := a - inputBase
    if off < size then input.get! off.toNat else 0
  let s : SvmState := { mem := mem, cpiHandler := quickHandler rentPerByte.toUInt64, unixTimestamp := now.toUInt64 }
  -- before it runs: is this a claim that `claimReady` says goes through? (`VerifyReady` proves that
  -- such a claim goes through under the two models; the test asks the real chain)
  let ready := match Input.parseIxOnly inputBase s with
    | .ok (n, a0, ix, progId) _ =>
      (ix.len >= 1 && s.readU8 ix.ptr == 1 && n >= 8 && n <= 19 &&
        LeanDrop.Ready.claimReady rentPerByte.toUInt64 s a0 n progId ix.ptr ix.len) ||
      -- and an opening of a pack that `openReady` says goes through (tested, not proven)
      (ix.len >= 1 && s.readU8 ix.ptr == 4 && n >= 11 && n <= 15 &&
        LeanDrop.Ready.openReady rentPerByte.toUInt64 s a0 n progId)
    | .err _ _ => false
  let (rc, s') := SolanaM.runEntry (LeanDrop.entrypoint inputBase) s
  -- whether a call to another program went through: every call this program makes that goes through
  -- moves lamports (the System program's transfers, and what Core makes or burns), but for the handing
  -- back, which is its last
  let called := regions.any fun (off, _) =>
    memReadU64 s'.mem (inputBase + off.toUInt64 + 72) != memReadU64 s.mem (inputBase + off.toUInt64 + 72)
  -- of each account: its owner, its lamports, its length, and that many bytes of data, up to `cap`
  let out := regions.foldl (init := ByteArray.empty) fun out (off, cap) =>
    let acc := inputBase + off.toUInt64
    let len := (memReadU64 s'.mem (acc + 80)).toNat
    let head := (List.range 48).foldl (init := out) fun out i => out.push (s'.mem (acc + 40 + i.toUInt64))
    (List.range (min len cap)).foldl (init := head) fun out i => out.push (s'.mem (acc + 88 + i.toUInt64))
  (rc, ready, called, out)

def hexDigit (b : UInt8) : UInt8 :=
  if b >= 48 && b <= 57 then b - 48 else if b >= 97 && b <= 102 then b - 87 else 0

def unhex (t : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut i := 0
  while i + 1 < t.size do
    out := out.push (hexDigit (t.get! i) * 16 + hexDigit (t.get! (i + 1)))
    i := i + 2
  return out

def hexChar (n : UInt8) : UInt8 := if n < 10 then n + 48 else n + 87

def hex (bs : ByteArray) : ByteArray :=
  bs.foldl (init := ByteArray.empty) fun out b => (out.push (hexChar (b >>> 4))).push (hexChar (b &&& 15))

def tokens (line : ByteArray) : Array ByteArray := Id.run do
  let mut out := #[]
  let mut cur := ByteArray.empty
  for b in line do
    if b == 32 || b == 10 || b == 13 then
      if cur.size > 0 then
        out := out.push cur
        cur := ByteArray.empty
    else
      cur := cur.push b
  if cur.size > 0 then
    out := out.push cur
  return out

def number (t : ByteArray) : Nat := t.foldl (init := 0) fun n b => n * 10 + (b.toNat - 48)

end Model

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return
  let ts := Model.tokens line.toUTF8
  if ts.size > 0 then
    let input := Model.unhex ts[0]!
    let now := if ts.size > 1 then Model.number ts[1]! else 0
    let rentPerByte := if ts.size > 2 then Model.number ts[2]! else 0
    let mut regions := #[]
    let mut i := 3
    while i + 1 < ts.size do
      regions := regions.push (Model.number ts[i]!, Model.number ts[i + 1]!)
      i := i + 2
    let (rc, ready, called, out) := Model.run input now rentPerByte regions
    stdout.putStr (toString rc.toNat)
    stdout.putStr (if ready then " 1" else " 0")
    stdout.putStr (if called then " 1 " else " 0 ")
    stdout.write (Model.hex out)
    stdout.putStr "\n"
    stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
