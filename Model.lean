import LeanDrop.Program

/-!
# The program, run as Lean

`LeanDrop.Program` is a Lean definition before it is a Solana program: lean-svm's `SolanaM` has a
meaning in Lean itself, the one the proofs are about, and Lean can run it. This is that: it reads the
input a Solana validator would hand the program (the serialized accounts and instruction data), runs
`LeanDrop.entrypoint` on it as Lean, and prints what the program returned and what it left in memory.

`make diff` runs the compiled `build/lean_drop.so` in LiteSVM on the same inputs and compares the two,
which is a test of what no theorem here covers: that the compiled program does what the Lean says.

One line in, one line out:

    <the input, in hex> <the time, in seconds since 1970> <offset> <length> <offset> <length> …
    <the return code> <the bytes at those offsets after the run, in hex>

Calls to other programs go to lean-svm's model of the system program. Of Metaplex Core there is no
model: a call to it is answered with success and a stand-in for what Core would have done (`handler`),
to be compared with what the real Core did.
-/

open LeanSVM

namespace Model

/-- Where a validator maps a program's input. -/
def inputBase : UInt64 := 0x400000000

def isCore (mem : UInt64 → UInt8) (p : UInt64) : Bool :=
  memReadU64 mem p == LeanDrop.CORE_W0 && memReadU64 mem (p + 8) == LeanDrop.CORE_W1 &&
  memReadU64 mem (p + 16) == LeanDrop.CORE_W2 && memReadU64 mem (p + 24) == LeanDrop.CORE_W3

/-- `n` bytes of `mem` from `base`, read once. lean-svm's memory is a function, each write a layer over
the last, so a byte that will be asked for again and again is better read once and kept. -/
def snapshot (mem : UInt64 → UInt8) (base : UInt64) (n : Nat) : ByteArray :=
  (List.range n).foldl (init := ByteArray.empty) fun out i => out.push (mem (base + i.toUInt64))

/-- `mem`, with `bytes` over it from `base`. -/
def over (bytes : ByteArray) (base : UInt64) (mem : UInt64 → UInt8) : UInt64 → UInt8 := fun a =>
  let off := a - base
  if off < bytes.size.toUInt64 then bytes.get! off.toNat else mem a

/-- lean-svm's model of the system program, and for Metaplex Core, of which there is no model, three
stand-ins.

For CreateV1, a recorder: the instruction's data is written to the first account's data (the new
asset's), and that account's length set to match, to be compared with the NFT the real Core makes.

For CreateCollectionV1, which the program looks at the result of, the least that a collection with no
plugins is: the first account becomes Core's, and its data the discriminator 5, the second account's
address as update authority, the name and the URI as the instruction gives them, and two counts of
zero. It answers 1, as lean-svm's own models do, if it was not given the collection writable.

For UpdateCollectionV1, which the program also looks at the result of: the address the instruction
names fourth, as the new update authority, is written over the collection's update authority. Whether
the one who signed was the collection's authority, which Core checks, it does not ask. -/
def handler (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  if isCore mem inv.progKeyPtr then
    if mem inv.dataPtr == 1 then
      match inv.infos with
      | collection :: authority :: _ =>
        if !collection.isWritable then (1, mem)
        else
          let n := (memReadU32 mem (inv.dataPtr + 1)).toUInt64
          let u := (memReadU32 mem (inv.dataPtr + 5 + n)).toUInt64
          let made := (ByteArray.empty.push 5) ++ snapshot mem authority.keyPtr 32
            ++ snapshot mem (inv.dataPtr + 1) (8 + n + u).toNat
            ++ (List.range 8).foldl (init := ByteArray.empty) fun z _ => z.push 0
          let len := 49 + n + u
          let m1 := over made collection.dataPtr mem
          let m2 := over (snapshot mem inv.progKeyPtr 32) collection.ownerPtr m1
          let m3 := memWriteU64 m2 (collection.lamportsPtr + 8) len
          (0, memWriteU64 m3 (collection.infoPtr + 16) len)
      | _ => (1, mem)
    else if mem inv.dataPtr == 16 then
      match inv.infos with
      | collection :: _ =>
        if !collection.isWritable then (1, mem)
        else (0, over (snapshot mem (memReadU64 mem (inv.metasPtr + 48)) 32) (collection.dataPtr + 1) mem)
      | [] => (1, mem)
    else
      match inv.infos with
      | asset :: _ =>
        let sent := snapshot mem inv.dataPtr inv.dataLen.toNat
        let m1 := over sent asset.dataPtr mem
        let m2 := memWriteU64 m1 (asset.lamportsPtr + 8) inv.dataLen
        (0, memWriteU64 m2 (asset.infoPtr + 16) inv.dataLen)
      | [] => (1, mem)
  else
    defaultCpiHandler mem inv

/-- `handler`, with the call's account infos read once and kept: after a call, every read asks again
which bytes the call could write, which reads those infos. The memory is the same, byte for byte. -/
def quickHandler (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 × (UInt64 → UInt8) :=
  let (rc, proposed) := handler mem inv
  match inv.infos with
  | first :: _ =>
    let infos := snapshot proposed first.infoPtr (56 * inv.infos.length)
    (rc, over infos first.infoPtr proposed)
  | [] => (rc, proposed)

/-- Runs the program on `input` at time `now`, which is what Solana's clock would tell it; returns its
return code and the bytes of each `(offset, length)`. -/
def run (input : ByteArray) (now : Nat) (regions : Array (Nat × Nat)) : UInt64 × ByteArray :=
  let size := input.size.toUInt64
  let mem : UInt64 → UInt8 := fun a =>
    let off := a - inputBase
    if off < size then input.get! off.toNat else 0
  let s : SvmState := { mem := mem, cpiHandler := quickHandler, unixTimestamp := now.toUInt64 }
  let (rc, s') := SolanaM.runEntry (LeanDrop.entrypoint inputBase) s
  let out := regions.foldl (init := ByteArray.empty) fun out (off, len) =>
    (List.range len).foldl (init := out) fun out i => out.push (s'.mem (inputBase + (off + i).toUInt64))
  (rc, out)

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
    let mut regions := #[]
    let mut i := 2
    while i + 1 < ts.size do
      regions := regions.push (Model.number ts[i]!, Model.number ts[i + 1]!)
      i := i + 2
    let (rc, out) := Model.run input now regions
    stdout.putStr (toString rc.toNat)
    stdout.putStr " "
    stdout.write (Model.hex out)
    stdout.putStr "\n"
    stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
