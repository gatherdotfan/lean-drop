import LeanDrop.VerifyWrites
import LeanDrop.VerifyNames
import LeanDrop.VerifyMinted

/-!
# The rest of the drop's account, verified

`LeanDrop.VerifyWrites` proves what a claim leaves in the drop account's `minted` and `collected`.
This file proves that a claim leaves the rest of the account's data as it was: the limit per wallet,
the cap, the price, the treasuries and their shares, the collection, the two prefixes and their
lengths, the bump, the start and the stop.

`claim` itself writes to the drop's account only at those two counts. But between reading them and
writing them it calls two other programs (`payAndMint`): the System program, at most five times, to
pay each of the drop's up to four treasuries its part of the price, unless that part is 0 or the
treasury is the buyer, and to send the buyer whatever lamports are at the new asset's address (the
sweep: Metaplex Core will not make an asset at an address that holds any); and then Metaplex Core, to
create the NFT. After that call it reads the new asset's account back
(`checkMinted`, verified in `LeanDrop.VerifyMinted`), which calls nothing and writes only its answer,
to 8 bytes of stack it takes.
In lean-svm's machine a call may change memory, within the bound the runtime enforces
(`cpiAddrWritable`): only bytes of the accounts the call was given, and of each only its lamports, its
owner, the length of its data, and its data with the 10240 bytes it may grow by. The drop's account is
given to none of these calls. The accounts of an instruction lie one after another in its input, each
with those 10240 spare bytes after its data, so the bound keeps a callee inside the accounts it was
given and out of the drop's. (One account of a claim may be named twice, the treasury as the buyer.
It is then in the input once, as the buyer's entry, and the second naming is 8 bytes in the treasury's
place: `Layout` is of both cases, and so is every theorem here. The drop's other treasuries are named
after the eight accounts, and after the receipt on a drop with a limit per wallet, each a full entry
or a reference back to the buyer.)

Before the calls a claim checks the time, on a drop with a start or a stop (`windowRule`), which
writes only the clock to the stack (`LeanDrop.VerifyWindow.windowRule_ok`); and then, on a drop with
an allowlist, the proof it was given (`allowRule`), which writes only its hashing to the stack
(`LeanDrop.VerifyAllowlist.allowRule_frame`). On a drop with a limit per wallet it does two things
more. Before the calls, and after those two, it checks the buyer's receipt (`walletRule`), which also
writes only to the stack (`LeanDrop.VerifyReceipts.walletRule_frame`). After them it writes the
buyer's new count to the receipt, which is the entry after the eight accounts in the input, and so
past the drop's. And after the checks of the receipt it finds the drop's other treasuries
(`splitAccounts`), which reads only.

* `coreCreateSigned_keeps`: the call to Metaplex Core changes no byte that is outside its own 576
  bytes of stack and clear of the six accounts it passes. Nothing is assumed of what Core does: the
  theorem is about every `cpiHandler`.
* `coreCreateSigned_took`: and it leaves the stack pointer 576 lower, so the check that follows it
  writes below those 576 bytes.
* `payAndMint_steps`: `payAndMint` is the four payments of the split price (`PayStep`), each made if
  its amount is not 0 and its treasury is not the buyer; the sweep, if there is anything at the asset's
  address; and the minting (`mint`), which ends
  with the check of what Core made. `mint_run`: the minting is the call to Core (`coreCreateSigned`)
  and then that check (`checkMinted`), of the asset, the buyer and the collection against the very
  data the call was made with.
* `mint_keeps`, `payAndMint_free_keeps_drop`: so a free claim with no lamports at the asset's address,
  which pays nothing, sweeps nothing and makes that one call, keeps all 560 bytes of the drop's data.
* `systemTransfer_run`: a transfer changes only its own 200 bytes of stack and the lamports of the
  payer and the payee. `systemTransfer_all`: and a transfer of all the payer's lamports leaves it
  none. These are about lean-svm's model of the System program (`SystemModelled`).
* `payAndMint_keeps_drop`: the calls together, up to six of them, keep all 560 bytes of the drop's
  data.
* `payAndMint_sweeps_the_asset`, `claim_sweeps_the_asset`: what the sweep is for. Metaplex Core is
  called in a state where the asset's lamports, as the program's memory has them, are 0.
* `payAndMint_nothing_to_sweep`: with no lamports at the asset's address, `payAndMint` is the payments
  and the minting, which is all it was before it swept. `payAndMint_own_eq_mint`: and when every
  treasury is the buyer it is the minting alone, whatever the price; `payAndMint_unpaid_eq_mint`, when
  the buyer pays no one anything (`paidAll` is 0).
* `own_iff_repeats`: the treasury is the buyer exactly when the fourth entry of the input is a
  reference back to the first.
* `receipt_above`: the receipt, when a claim has one, comes after the eight accounts in the input, so
  writing the buyer's count to it changes nothing of the drop's.
* `claim_keeps_the_rest`: a claim that goes through changes no byte of the drop's data outside
  `minted` and `collected`. `claim_keeps_cap_and_price`: so not its cap, its price, its limit per
  wallet, its start or its stop.
* `claim_keeps_lengths`: nor the lengths it records for its two prefixes. If they were no more than
  the 32 and 128 bytes a drop opens with (`LeanDrop.VerifyNames.Lengths`) before a claim, they are
  after it. An opening leaves them so (`LeanDrop.VerifyWrites.openDrop_lengths`) and a handing back
  keeps them so too (`LeanDrop.VerifyHandBack.handBack_keeps_lengths`), so this is an invariant of a
  drop, which the theorems here take as `Lengths` and not as something assumed of the machine.
* `claim_names_the_nft`: `LeanDrop.VerifyNames.createData_spec` at a claim itself. The instruction's
  data a claim calls Metaplex Core with is Core's `CreateV1` for the name `prefix ++ number` and the
  URI `prefix ++ number ++ ".json"`, the prefixes as the drop records them and the number one more
  than the drop had minted.
* `claim_adds_one_to_the_receipt`: `LeanDrop.VerifyWrites.claim_counts_the_wallet` with what it assumes
  of where things are derived from `Setting`: on a drop with a limit, a claim that goes through was
  given the buyer's receipt for that drop, with a count below the limit, and left in it one more.
* `claim_carried_a_proof`: `LeanDrop.VerifyWrites.claim_was_allowed` likewise: on a drop with an
  allowlist, a claim that goes through carried a proof by which its buyer's leaf climbs to the drop's
  root.

## What is assumed

`ClaimChecked`, which every claim that goes through has passed (`claimAccounts_ok`), and `Setting`:
no account's data is longer than Solana's 10 MiB; the input is below `2^48` and the stack below the
input, with 10440 bytes to take. That is all `Setting` says: it is about the machine, and nothing in it
is about what the drop's account holds.

Of the drop, the theorems about a claim's calls take `LeanDrop.VerifyNames.Lengths` of the state the
claim begins in: the drop's two prefixes are no longer than a drop opens with (`createData` is given
224 bytes for the instruction's data, which those lengths fit). That is not an assumption about a
drop. An opening that goes through leaves it so (`LeanDrop.VerifyWrites.openDrop_lengths`), and a claim
or a handing back that goes through, begun where it is so, ends where it is so (`claim_keeps_lengths`,
`LeanDrop.VerifyHandBack.handBack_keeps_lengths`). Those are the program's three instructions.

`claim_adds_one_to_the_receipt` assumes one thing more: that the program's own address, which the
receipt's is derived from and which is in the input too, is not in the 272 bytes of stack that the
clock, the check of the proof and the check of the receipt take between them
(`LeanDrop.VerifyWindow.OffStackOf`). And `claim_carried_a_proof` this: that the instruction's data,
which is in the input too, is not in the 160 bytes that the first two of those take.

`SystemModelled`, for a claim that pays or sweeps: a call to the System program does what lean-svm's
`defaultCpiHandler` says. It covers both transfers. It is needed because the bound above lets a
callee rewrite the length of an account it was given, and the buyer is given to every call: a System
program that made the buyer's data out to be huge would move the bound on what Core may write.
lean-svm's transfer changes two balances; and that the sweep leaves the asset with no lamports is a
statement about that transfer and nothing else. Of Metaplex Core, and of any program but the System
program, nothing is assumed. A claim that neither pays nor sweeps (a free drop, and no lamports at the
asset's address) calls only Core, and for it `SystemModelled` is not needed. A claim by the drop's own
treasury does not pay either, at any price (`payAndMint_own_eq_mint`); the theorems here do not single
it out, and ask `SystemModelled` of it unless the drop is free, which is more than they need.
`LeanDrop.VerifyOwn.claim_moves_nothing` is about that claim with nothing assumed of the System
program.

## What these do not say

They are about lean-svm's model of the runtime's bound on a callee, not about the runtime. They say
nothing of what the calls do to the other seven accounts, but that the sweep leaves the asset no
lamports in the program's memory: not that the buyer has them after, nor what Core finds at the
asset's address on a real validator. (How many lamports the two transfers move, and to whom, is
`LeanDrop.VerifyPayment`. What the asset's account holds when the claim ends, which a claim checks
after its call, is `LeanDrop.VerifyNft.claim_leaves_the_nft`.)

The theorems about the drop's lengths are each about one instruction that goes through, in lean-svm's
machine: `Lengths` at its end, given, for a claim or a handing back, `Lengths` at its beginning. They
are not about an instruction that fails, which on Solana changes nothing. And they are not put
together here as one theorem about a drop's whole life, because what joins them is not in the machine:
that an instruction begins with the drop's account holding the bytes the last one that went through
left in it is the runtime's, as is that no other program can change them in between.
(`LeanDrop.VerifyHistory` puts them together, with exactly that as what it takes a history to be.)

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyFrame

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson packJson)
open LeanDrop.VerifyMinted (checkMinted_frame)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## The structures a call is given -/

theorem writeMeta_touch {p A : UInt64} {w sg : UInt8} {s s' : SvmState} {u : Unit}
    (h : writeMeta p A w sg s = .ok u s') {n lo hi : Nat} (hp : p.toNat = n) (h1 : lo ≤ n)
    (h2 : n + 16 ≤ hi) (h3 : hi ≤ 2 ^ 64) : Touch s s' lo hi := by
  unfold writeMeta at h
  obtain ⟨_, s1, w1, h⟩ := bind_ok h
  obtain ⟨_, s2, w2, h⟩ := bind_ok h
  exact ((storeU64_touch w1 (by aw) (by aw) h3).trans (storeU8_touch w2 (by aw) (by aw))).trans
    (storeU8_touch h (by aw) (by aw))

/-- The `SolAccountInfo` at `q` (whose address is `n`) says of account `A` what the runtime's bound
on a callee's writes goes by: where its lamports, its data and its owner are, and that its data is
`L` bytes long. -/
structure InfoAt (t : SvmState) (q : UInt64) (n : Nat) (A L : UInt64) : Prop where
  pos : q.toNat = n
  lamports : t.readU64 (q + 8) = A + 72
  len : t.readU64 (q + 16) = L
  data : t.readU64 (q + 24) = A + 88
  owner : t.readU64 (q + 32) = A + 40

/-- It still does after writes elsewhere. -/
theorem InfoAt.push {t t' : SvmState} {q A L : UInt64} {n lo hi : Nat} (h : InfoAt t q n A L)
    (T : Touch t t' lo hi) (hn : n + 56 ≤ 2 ^ 64) (hd : hi ≤ n ∨ n + 56 ≤ lo) :
    InfoAt t' q n A L := by
  have hp := h.pos
  exact ⟨hp, (T.readU64 (a := q + 8) (by aw) (by aw)).trans h.lamports,
    (T.readU64 (a := q + 16) (by aw) (by aw)).trans h.len,
    (T.readU64 (a := q + 24) (by aw) (by aw)).trans h.data,
    (T.readU64 (a := q + 32) (by aw) (by aw)).trans h.owner⟩

/-- `writeAccountInfo` writes only the 56 bytes at `q`, and leaves there the account's addresses and
the length of its data as the account's entry has it. -/
theorem writeAccountInfo_run {q A : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeAccountInfo q A s = .ok u s') (hq : q.toNat = n) (hn : n + 56 ≤ 2 ^ 64) :
    Touch s s' n (n + 56) ∧ InfoAt s' q n A (s.readU64 (A + ABI.accDataLenOffset)) := by
  unfold writeAccountInfo at h
  obtain ⟨dlen, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨isSig, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨isWrt, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨isExe, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := rawLoadU8_ok h1
  obtain ⟨_, s2, w1, h⟩ := bind_ok h
  obtain ⟨_, s3, w2, h⟩ := bind_ok h
  obtain ⟨_, s4, w3, h⟩ := bind_ok h
  obtain ⟨_, s5, w4, h⟩ := bind_ok h
  obtain ⟨_, s6, w5, h⟩ := bind_ok h
  obtain ⟨_, s7, w6, h⟩ := bind_ok h
  obtain ⟨_, s8, w7, h⟩ := bind_ok h
  obtain ⟨_, s9, w8, h⟩ := bind_ok h
  have T6 : Touch s6 s' (n + 40) (n + 56) :=
    (((storeU64_touch w6 (by aw) (by aw) hn).trans (storeU8_touch w7 (by aw) (by aw))).trans
      (storeU8_touch w8 (by aw) (by aw))).trans (storeU8_touch h (by aw) (by aw))
  have T5 : Touch s5 s' (n + 32) (n + 56) :=
    (storeU64_touch w5 (by aw) (by aw) hn).trans (T6.mono (by omega) (by omega))
  have T4 : Touch s4 s' (n + 24) (n + 56) :=
    (storeU64_touch w4 (by aw) (by aw) hn).trans (T5.mono (by omega) (by omega))
  have T3 : Touch s3 s' (n + 16) (n + 56) :=
    (storeU64_touch w3 (by aw) (by aw) hn).trans (T4.mono (by omega) (by omega))
  have T2 : Touch s2 s' (n + 8) (n + 56) :=
    (storeU64_touch w2 (by aw) (by aw) hn).trans (T3.mono (by omega) (by omega))
  have T1 : Touch s s' n (n + 56) :=
    (storeU64_touch w1 (by aw) (by aw) hn).trans (T2.mono (by omega) (by omega))
  refine ⟨T1, hq, ?_, ?_, ?_, ?_⟩
  · exact (T3.readU64 (a := q + 8) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  · exact (T4.readU64 (a := q + 16) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  · exact (T5.readU64 (a := q + 24) (by aw) (by aw)).trans (storeU64_read w4 (by aw))
  · exact (T6.readU64 (a := q + 32) (by aw) (by aw)).trans (storeU64_read w5 (by aw))

/-- `writeInstruction` writes only the 40 bytes at `p`, and leaves there the address of the program
called and of the instruction's data. -/
theorem writeInstruction_run {p k m nm dp dl : UInt64} {s s' : SvmState} {u : Unit} {n : Nat}
    (h : writeInstruction p k m nm dp dl s = .ok u s') (hp : p.toNat = n) (hn : n + 40 ≤ 2 ^ 64) :
    Touch s s' n (n + 40) ∧ s'.readU64 (p + 0) = k ∧ s'.readU64 (p + 24) = dp := by
  unfold writeInstruction at h
  obtain ⟨_, s1, w1, h⟩ := bind_ok h
  obtain ⟨_, s2, w2, h⟩ := bind_ok h
  obtain ⟨_, s3, w3, h⟩ := bind_ok h
  obtain ⟨_, s4, w4, h⟩ := bind_ok h
  have T5 : Touch s4 s' (n + 32) (n + 40) := storeU64_touch h (by aw) (by aw) hn
  have T2 : Touch s1 s' (n + 8) (n + 40) :=
    (((storeU64_touch w2 (by aw) (by aw) hn).trans (storeU64_touch w3 (by aw) (by aw) hn)).trans
      (storeU64_touch w4 (by aw) (by aw) hn)).trans (T5.mono (by omega) (by omega))
  refine ⟨(storeU64_touch w1 (by aw) (by aw) hn).trans (T2.mono (by omega) (by omega)), ?_, ?_⟩
  · exact (T2.readU64 (a := p + 0) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  · exact (T5.readU64 (a := p + 24) (by aw) (by aw)).trans (storeU64_read w4 (by aw))

/-! ## What a call may write -/

/-- `a - p < n` on 64-bit addresses, when `[p, p + n)` does not wrap: `a` is in that range. -/
theorem sub_lt_range {a p n : UInt64} (h : a - p < n) (hw : p.toNat + n.toNat ≤ 2 ^ 64) :
    p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + n.toNat := by
  have h' := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub] at h'
  have := a.toNat_lt
  have := p.toNat_lt
  omega

/-- However long a callee says an account's data has become, the runtime lets it write at most
10240 bytes past the length the account had. -/
theorem maxLen_le (newLen L : UInt64) (hL : L.toNat + 10240 < 2 ^ 64) :
    (if newLen > L then (if newLen ≤ L + 10240 then newLen else L + 10240) else L).toNat
      ≤ L.toNat + 10240 := by
  have e : (L + 10240).toNat = L.toNat + 10240 := by aw
  split
  · split
    · next h => have := UInt64.le_iff_toNat_le.mp h; omega
    · omega
  · omega

/-- One `SolAccountInfo`, as the runtime decodes it. -/
def infoOf (mem : UInt64 → UInt8) (q : UInt64) : CpiAccountInfo :=
  { infoPtr     := q
    keyPtr      := memReadU64 mem q
    lamportsPtr := memReadU64 mem (q + 8)
    dataLen     := memReadU64 mem (q + 16)
    dataPtr     := memReadU64 mem (q + 24)
    ownerPtr    := memReadU64 mem (q + 32)
    isSigner    := mem (q + 48) != 0
    isWritable  := mem (q + 49) != 0 }

/-- The bytes a callee may write of an account it was given are within the account's own: its
lamports, owner, length and data, `[A + 40, A + 88 + len + 10240)`, and 8 bytes of the
`SolAccountInfo` itself. A byte in neither is not writable, whatever the account's flags and whatever
the callee proposes. -/
theorem cpiAccountWritable_false (pm : UInt64 → UInt8) (info : CpiAccountInfo) (A x : UInt64)
    (hl : info.lamportsPtr = A + 72) (hd : info.dataPtr = A + 88) (ho : info.ownerPtr = A + 40)
    (hi : info.infoPtr.toNat + 56 ≤ 2 ^ 64)
    (hix : x.toNat < info.infoPtr.toNat ∨ info.infoPtr.toNat + 56 ≤ x.toNat)
    (hA : A.toNat + 88 + info.dataLen.toNat + 10240 ≤ 2 ^ 64)
    (hx : x.toNat < A.toNat + 40 ∨ A.toNat + 88 + info.dataLen.toNat + 10240 ≤ x.toNat) :
    cpiAccountWritable pm info x = false := by
  have hm := maxLen_le (memReadU64 pm (info.infoPtr + 16)) info.dataLen (by omega)
  unfold cpiAccountWritable
  split
  · rfl
  · simp only [hl, hd, ho, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by aw)
      revert this; aw
    · intro hlt
      have := sub_lt_range hlt (by revert hm; aw)
      revert this hm; aw

theorem cpiAddrWritable_cons (pm : UInt64 → UInt8) (info : CpiAccountInfo)
    (rest : List CpiAccountInfo) (x : UInt64) :
    cpiAddrWritable pm (info :: rest) x
      = (cpiAccountWritable pm info x || cpiAddrWritable pm rest x) := rfl

/-- A byte that none of six accounts makes writable is not writable. -/
theorem six_not_writable (pm mem : UInt64 → UInt8) (q x : UInt64)
    (h0 : cpiAccountWritable pm (infoOf mem q) x = false)
    (h1 : cpiAccountWritable pm (infoOf mem (q + 56)) x = false)
    (h2 : cpiAccountWritable pm (infoOf mem (q + 56 + 56)) x = false)
    (h3 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56)) x = false)
    (h4 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56 + 56)) x = false)
    (h5 : cpiAccountWritable pm (infoOf mem (q + 56 + 56 + 56 + 56 + 56)) x = false) :
    cpiAddrWritable pm (decodeCpiInfos mem q 6) x = false := by
  show cpiAddrWritable pm (infoOf mem q :: infoOf mem (q + 56) :: infoOf mem (q + 56 + 56) ::
    infoOf mem (q + 56 + 56 + 56) :: infoOf mem (q + 56 + 56 + 56 + 56) ::
    infoOf mem (q + 56 + 56 + 56 + 56 + 56) :: []) x = false
  simp only [cpiAddrWritable_cons, h0, h1, h2, h3, h4, h5, Bool.false_or]
  rfl

/-- What `InfoAt` says of an account is enough: a byte outside the `SolAccountInfo` and outside
`[A + 40, A + 88 + L + 10240)` is not writable through it. -/
theorem InfoAt.not_writable {t : SvmState} {q A L : UInt64} {n : Nat} (hI : InfoAt t q n A L)
    (pm : UInt64 → UInt8) (x : UInt64) (hn : n + 56 ≤ 2 ^ 64)
    (hqx : x.toNat < n ∨ n + 56 ≤ x.toNat)
    (hA : A.toNat + 88 + L.toNat + 10240 ≤ 2 ^ 64)
    (hx : x.toNat < A.toNat + 40 ∨ A.toNat + 88 + L.toNat + 10240 ≤ x.toNat) :
    cpiAccountWritable pm (infoOf t.mem q) x = false := by
  have hp := hI.pos
  have hlen : (infoOf t.mem q).dataLen = L := hI.len
  exact cpiAccountWritable_false pm (infoOf t.mem q) A x hI.lamports hI.data hI.owner
    (by show q.toNat + 56 ≤ 2 ^ 64; omega) (by show x.toNat < q.toNat ∨ q.toNat + 56 ≤ x.toNat; omega)
    (by rw [hlen]; exact hA) (by rw [hlen]; exact hx)

theorem readU64_of_mem_eq {s t : SvmState} (h : s.mem = t.mem) (a : UInt64) :
    s.readU64 a = t.readU64 a := by
  simp only [SvmState.readU64, SvmState.readU32, h]

/-! ## The call to Metaplex Core -/

/-- Byte `x` is none of those a callee given account `A` may write: `A`'s lamports, owner, the length
of its data and its data with the 10240 bytes it may grow by, which are `[A + 40, A + 88 + len +
10240)`, `len` being the length `A`'s entry gives. That range does not wrap around `2^64`, and the
length is not kept in the stack range `[lo, hi)`. -/
structure Clear (s : SvmState) (lo hi : Nat) (A x : UInt64) : Prop where
  nowrap : A.toNat + 88 + (s.readU64 (A + ABI.accDataLenOffset)).toNat + 10240 ≤ 2 ^ 64
  entry : hi ≤ A.toNat + 80 ∨ A.toNat + 88 ≤ lo
  out : x.toNat < A.toNat + 40 ∨
    A.toNat + 88 + (s.readU64 (A + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat

/-- The `SolAccountInfo` written in the buffer `[b, b + 576)` for an account clear of `x` does not
make `x` writable. -/
theorem info_clear {s s1 t t' : SvmState} {q A x : UInt64} {n b : Nat}
    (hI : InfoAt t' q n A (t.readU64 (A + ABI.accDataLenOffset)))
    (hmem : s1.mem = s.mem) (R : Touch s1 t b (b + 576))
    (hc : Clear s b (b + 576) A x) (hn : b ≤ n ∧ n + 56 ≤ b + 576 ∧ b + 576 ≤ 2 ^ 64)
    (hx : x.toNat < b ∨ b + 576 ≤ x.toNat) (pm : UInt64 → UInt8) :
    cpiAccountWritable pm (infoOf t'.mem q) x = false := by
  have hnw := hc.nowrap
  have hen := hc.entry
  have hout := hc.out
  have hlen : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    (R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _)
  rw [hlen] at hI
  exact hI.not_writable pm x (by omega) (by omega) hnw hout

/-- **The call to Metaplex Core changes no byte that is outside its own 576 bytes of stack and clear
of the six accounts it passes**, whatever Core does: this is for any model of the programs called.
The six accounts are the ones whose addresses are at `accs`. -/
theorem coreCreateSigned_keeps {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreCreateSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 576 ≤ s.stackSp.toNat) (x : UInt64)
    (hx : x.toNat < s.stackSp.toNat - 576 ∨ s.stackSp.toNat ≤ x.toNat)
    (hclear : ∀ k ∈ [0, 8, 16, 24, 32, 40],
      Clear s (s.stackSp.toNat - 576) s.stackSp.toNat (s.readU64 (accs + k)) x) :
    s'.mem x = s.mem x := by
  have c0 := hclear 0 (by simp)
  have c8 := hclear 8 (by simp)
  have c16 := hclear 16 (by simp)
  have c24 := hclear 24 (by simp)
  have c32 := hclear 32 (by simp)
  have c40 := hclear 40 (by simp)
  clear hclear
  unfold coreCreateSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨asset, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨buyer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, -, hmem, -⟩ := stackAlloc_ok (k := 576) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : s.stackSp.toNat - 576 = buf.toNat ∧ s.stackSp.toNat = buf.toNat + 576 ∧
      buf.toNat + 576 ≤ 2 ^ 64 := by omega
  obtain ⟨hB1, hB2, hB3⟩ := hB
  rw [hB1, hB2] at c0 c8 c16 c24 c32 c40 hx
  clear hB1 hB2 hb hlt hsp
  -- the eight account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  obtain ⟨_, t7, m7, h⟩ := bind_ok h
  obtain ⟨_, t8, m8, h⟩ := bind_ok h
  have M : Touch s1 t8 buf.toNat (buf.toNat + 576) :=
    (((((((writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) hB3).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m3 (n := buf.toNat + 72) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m5 (n := buf.toNat + 104) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m6 (n := buf.toNat + 120) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m7 (n := buf.toNat + 136) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m8 (n := buf.toNat + 152) (by aw) (by omega) (by omega) hB3)
  clear m1 m2 m3 m4 m5 m6 m7 m8
  -- the six account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, I0⟩ := writeAccountInfo_run i0 (n := buf.toNat + 168) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, I1⟩ := writeAccountInfo_run i1 (n := buf.toNat + 224) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, I2⟩ := writeAccountInfo_run i2 (n := buf.toNat + 280) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, I3⟩ := writeAccountInfo_run i3 (n := buf.toNat + 336) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, I4⟩ := writeAccountInfo_run i4 (n := buf.toNat + 392) (by aw) (by omega)
  obtain ⟨_, u6, i5, h⟩ := bind_ok h
  obtain ⟨X5, I5⟩ := writeAccountInfo_run i5 (n := buf.toNat + 448) (by aw) (by omega)
  clear i0 i1 i2 i3 i4 i5
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, -, -⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
  clear wi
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
  have XS : Touch v1 v11 (buf.toNat + 504) (buf.toNat + 576) :=
    (((((((((storeU32_touch w1 (by aw) (by aw) hB3).trans
      (storeU8_touch w2 (by aw) (by aw))).trans
      (storeU64_touch w3 (by aw) (by aw) hB3)).trans
      (storeU64_touch w4 (by aw) (by aw) hB3)).trans
      (storeU64_touch w5 (by aw) (by aw) hB3)).trans
      (storeU64_touch w6 (by aw) (by aw) hB3)).trans
      (storeU64_touch w7 (by aw) (by aw) hB3)).trans
      (storeU64_touch w8 (by aw) (by aw) hB3)).trans
      (storeU64_touch w9 (by aw) (by aw) hB3)).trans
      (storeU64_touch w10 (by aw) (by aw) hB3)
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- every byte outside the buffer is as it was, up to the call
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 576) := M.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 576) := R1.trans (X1.mono (by omega) (by omega))
  have R3 : Touch s1 u3 buf.toNat (buf.toNat + 576) := R2.trans (X2.mono (by omega) (by omega))
  have R4 : Touch s1 u4 buf.toNat (buf.toNat + 576) := R3.trans (X3.mono (by omega) (by omega))
  have R5 : Touch s1 u5 buf.toNat (buf.toNat + 576) := R4.trans (X4.mono (by omega) (by omega))
  have R6 : Touch s1 u6 buf.toNat (buf.toNat + 576) := R5.trans (X5.mono (by omega) (by omega))
  have R : Touch s1 v11 buf.toNat (buf.toNat + 576) :=
    (R6.trans (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  -- each info is still there at the call
  replace I0 := ((((((I0.push X1 (by omega) (by omega)).push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I1 := (((((I1.push X2 (by omega) (by omega)).push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I2 := ((((I2.push X3
    (by omega) (by omega)).push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I3 := (((I3.push X4 (by omega) (by omega)).push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I4 := ((I4.push X5 (by omega) (by omega)).push XI
    (by omega) (by omega)).push XS (by omega) (by omega)
  replace I5 := (I5.push XI (by omega) (by omega)).push XS (by omega) (by omega)
  clear X0 X1 X2 X3 X4 X5 XI XS
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h
  have hpre : v11.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  refine Eq.trans ?_ hpre
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hinv).2 x ?_
  have e2 : buf + 168 + 56 + 56 = buf + 168 + 112 := by rw [UInt64.add_assoc (buf + 168)]; rfl
  have e3 : buf + 168 + 56 + 56 + 56 = buf + 168 + 168 := by
    rw [e2, UInt64.add_assoc (buf + 168)]; rfl
  have e4 : buf + 168 + 56 + 56 + 56 + 56 = buf + 168 + 224 := by
    rw [e3, UInt64.add_assoc (buf + 168)]; rfl
  have e5 : buf + 168 + 56 + 56 + 56 + 56 + 56 = buf + 168 + 280 := by
    rw [e4, UInt64.add_assoc (buf + 168)]; rfl
  apply six_not_writable
  · exact info_clear I0 hmem M c8 (by omega) hx _
  · exact info_clear I1 hmem R1 c16 (by omega) hx _
  · rw [e2]; exact info_clear I2 hmem R2 c24 (by omega) hx _
  · rw [e3]; exact info_clear I3 hmem R3 c32 (by omega) hx _
  · rw [e4]; exact info_clear I4 hmem R4 c40 (by omega) hx _
  · rw [e5]; exact info_clear I5 hmem R5 c0 (by omega) hx _

/-- A call leaves the stack pointer and the model of the other programs as they were, whatever it
answers. -/
theorem sysInvoke_sp {ix infos n sp sl rc : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ix infos n sp sl s = .ok rc s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · dsimp only at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl⟩

/-- The call to Metaplex Core takes 576 bytes of stack and does not give them back, and leaves the
model of the other programs as it was, whatever Core does. So what a claim does after that call, it
does with the stack pointer 576 below where the call began. -/
theorem coreCreateSigned_took {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {s s' : SvmState} (h : coreCreateSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 576 ≤ s.stackSp.toNat) :
    s'.stackSp.toNat + 576 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler := by
  unfold coreCreateSigned at h
  obtain ⟨coreProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨asset, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collection, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨auth, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨buyer, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨sysProg, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, -, hh1⟩ := stackAlloc_ok (k := 576) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 576 ≤ 2 ^ 64 := by omega
  -- the eight account metas
  obtain ⟨_, t1, m1, h⟩ := bind_ok h
  obtain ⟨_, t2, m2, h⟩ := bind_ok h
  obtain ⟨_, t3, m3, h⟩ := bind_ok h
  obtain ⟨_, t4, m4, h⟩ := bind_ok h
  obtain ⟨_, t5, m5, h⟩ := bind_ok h
  obtain ⟨_, t6, m6, h⟩ := bind_ok h
  obtain ⟨_, t7, m7, h⟩ := bind_ok h
  obtain ⟨_, t8, m8, h⟩ := bind_ok h
  have M : Touch s1 t8 buf.toNat (buf.toNat + 576) :=
    (((((((writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) hB3).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m3 (n := buf.toNat + 72) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m4 (n := buf.toNat + 88) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m5 (n := buf.toNat + 104) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m6 (n := buf.toNat + 120) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m7 (n := buf.toNat + 136) (by aw) (by omega) (by omega) hB3)).trans
      (writeMeta_touch m8 (n := buf.toNat + 152) (by aw) (by omega) (by omega) hB3)
  clear m1 m2 m3 m4 m5 m6 m7 m8
  -- the six account infos
  obtain ⟨_, u1, i0, h⟩ := bind_ok h
  obtain ⟨X0, -⟩ := writeAccountInfo_run i0 (n := buf.toNat + 168) (by aw) (by omega)
  obtain ⟨_, u2, i1, h⟩ := bind_ok h
  obtain ⟨X1, -⟩ := writeAccountInfo_run i1 (n := buf.toNat + 224) (by aw) (by omega)
  obtain ⟨_, u3, i2, h⟩ := bind_ok h
  obtain ⟨X2, -⟩ := writeAccountInfo_run i2 (n := buf.toNat + 280) (by aw) (by omega)
  obtain ⟨_, u4, i3, h⟩ := bind_ok h
  obtain ⟨X3, -⟩ := writeAccountInfo_run i3 (n := buf.toNat + 336) (by aw) (by omega)
  obtain ⟨_, u5, i4, h⟩ := bind_ok h
  obtain ⟨X4, -⟩ := writeAccountInfo_run i4 (n := buf.toNat + 392) (by aw) (by omega)
  obtain ⟨_, u6, i5, h⟩ := bind_ok h
  obtain ⟨X5, -⟩ := writeAccountInfo_run i5 (n := buf.toNat + 448) (by aw) (by omega)
  clear i0 i1 i2 i3 i4 i5
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, -, -⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
  clear wi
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
  have XS : Touch v1 v11 (buf.toNat + 504) (buf.toNat + 576) :=
    (((((((((storeU32_touch w1 (by aw) (by aw) hB3).trans
      (storeU8_touch w2 (by aw) (by aw))).trans
      (storeU64_touch w3 (by aw) (by aw) hB3)).trans
      (storeU64_touch w4 (by aw) (by aw) hB3)).trans
      (storeU64_touch w5 (by aw) (by aw) hB3)).trans
      (storeU64_touch w6 (by aw) (by aw) hB3)).trans
      (storeU64_touch w7 (by aw) (by aw) hB3)).trans
      (storeU64_touch w8 (by aw) (by aw) hB3)).trans
      (storeU64_touch w9 (by aw) (by aw) hB3)).trans
      (storeU64_touch w10 (by aw) (by aw) hB3)
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  have R : Touch s1 v11 buf.toNat (buf.toNat + 576) :=
    ((((((((M.trans (X0.mono (by omega) (by omega))).trans (X1.mono (by omega) (by omega))).trans
      (X2.mono (by omega) (by omega))).trans (X3.mono (by omega) (by omega))).trans
      (X4.mono (by omega) (by omega))).trans (X5.mono (by omega) (by omega))).trans
      (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega)))
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := require_ok' h
  obtain ⟨hsp12, hh12⟩ := sysInvoke_sp hinv
  exact ⟨by rw [hsp12, R.sp, hsp1]; exact hb, hh12.trans (R.handler.trans hh1)⟩

/-! ## Minting: the instruction's data, the six accounts, the call, the check -/

theorem Clear.of_len {t t' : SvmState} {lo hi lo' hi' : Nat} {A x : UInt64} (h : Clear t lo hi A x)
    (hlen : t'.readU64 (A + ABI.accDataLenOffset) = t.readU64 (A + ABI.accDataLenOffset))
    (he : hi' ≤ A.toNat + 80 ∨ A.toNat + 88 ≤ lo') : Clear t' lo' hi' A x :=
  ⟨by rw [hlen]; exact h.nowrap, he, by rw [hlen]; exact h.out⟩

/-! `createData` leaves the model of the other programs as it was: it only writes to memory. -/

theorem writeDigits_handler (buf : UInt64) :
    ∀ (k : Nat) (pos n fuel : UInt64) (s s' : SvmState) (first : UInt64), fuel.toNat = k →
      writeDigits buf pos n fuel s = .ok first s' → s'.cpiHandler = s.cpiHandler := by
  intro k
  induction k with
  | zero =>
    intro pos n fuel s s' first hk h
    have hf : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [writeDigits] at h
    simp only [hf, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    rfl
  | succ k ih =>
    intro pos n fuel s s' first hk h
    have hf : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    rw [writeDigits] at h
    simp only [hf, ↓reduceDIte] at h
    obtain ⟨u, s1, h1, h2⟩ := bind_ok h
    have hs1 := VerifyNames.storeU8_ok h1
    subst hs1
    by_cases hr : (n / 10 == 0) = true
    · simp only [hr, ite_true] at h2
      obtain ⟨-, rfl⟩ := pure_ok h2
      rfl
    · simp only [hr, Bool.false_eq_true, ite_false] at h2
      have hfuel1 : (fuel - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
        omega
      have e := ih _ _ _ _ _ _ hfuel1 h2
      exact e

theorem memcpyLoop_handler (dst src len : UInt64) :
    ∀ (i : Nat) (st : SvmState), (sysMemcpy.loop dst src len i st).cpiHandler = st.cpiHandler := by
  intro i
  induction i with
  | zero => intro st; rfl
  | succ n ih => intro st; simp only [sysMemcpy.loop]; rw [ih]; rfl

theorem memcpy_handler {dst src len : UInt64} {s s' : SvmState} {u : Unit}
    (h : memcpy dst src len s = .ok u s') : s'.cpiHandler = s.cpiHandler := by
  simp only [memcpy, sysMemcpy] at h
  cases h
  exact memcpyLoop_handler ..

theorem storeU8_handler {p o : UInt64} {v : UInt8} {s s' : SvmState} {u : Unit}
    (h : storeU8 p o v s = .ok u s') : s'.cpiHandler = s.cpiHandler := by
  rw [VerifyNames.storeU8_ok h]; rfl

theorem storeU32_handler {p o : UInt64} {v : UInt32} {s s' : SvmState} {u : Unit}
    (h : storeU32 p o v s = .ok u s') : s'.cpiHandler = s.cpiHandler := by
  rw [VerifyNames.storeU32_ok h]; rfl

theorem storeU64_handler {p o : UInt64} {v : UInt64} {s s' : SvmState} {u : Unit}
    (h : storeU64 p o v s = .ok u s') : s'.cpiHandler = s.cpiHandler := by
  simp only [storeU64, rawStoreU64] at h; cases h; rfl

/-- `packData` leaves the model of the other programs as it was. -/
theorem packData_handler {data d number len : UInt64} {s s' : SvmState}
    (h : packData data d number s = .ok len s') : s'.cpiHandler = s.cpiHandler := by
  unfold packData at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  obtain ⟨scratch, s1, h1, h⟩ := bind_ok h
  have e1 : s1.cpiHandler = s.cpiHandler := by
    simp only [stackAlloc, rawStackAlloc] at h1
    cases h1
    rfl
  obtain ⟨first, s2, hwd, h⟩ := bind_ok h
  have e2 := writeDigits_handler _ _ _ _ _ _ _ _ rfl hwd
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  obtain ⟨_, s8, h8, h⟩ := bind_ok h
  obtain ⟨_, s9, h9, h⟩ := bind_ok h
  obtain ⟨_, s10, h10, h⟩ := bind_ok h
  obtain ⟨_, s11, h11, h⟩ := bind_ok h
  obtain ⟨_, s12, h12, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := pure_ok h
  rw [storeU8_handler h12, storeU8_handler h11, storeU64_handler h10, memcpy_handler h9,
    storeU32_handler h8, memcpy_handler h7, memcpy_handler h6,
    storeU32_handler h5, storeU8_handler h4, storeU8_handler h3, e2, e1]

/-- `createData` leaves the model of the other programs as it was. -/
theorem createData_handler {data d number len : UInt64} {s s' : SvmState}
    (h : createData data d number s = .ok len s') : s'.cpiHandler = s.cpiHandler := by
  unfold createData at h
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  obtain ⟨_, _, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := VerifyNames.loadU8_ok h1
  obtain ⟨scratch, s1, h1, h⟩ := bind_ok h
  have e1 : s1.cpiHandler = s.cpiHandler := by
    simp only [stackAlloc, rawStackAlloc] at h1
    cases h1
    rfl
  obtain ⟨first, s2, hwd, h⟩ := bind_ok h
  have e2 := writeDigits_handler _ _ _ _ _ _ _ _ rfl hwd
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  obtain ⟨_, s7, h7, h⟩ := bind_ok h
  obtain ⟨_, s8, h8, h⟩ := bind_ok h
  obtain ⟨_, s9, h9, h⟩ := bind_ok h
  obtain ⟨_, s10, h10, h⟩ := bind_ok h
  obtain ⟨_, s11, h11, h⟩ := bind_ok h
  obtain ⟨_, s12, h12, h⟩ := bind_ok h
  obtain ⟨_, s13, h13, h⟩ := bind_ok h
  obtain ⟨-, rfl⟩ := pure_ok h
  rw [storeU8_handler h13, storeU8_handler h12, storeU32_handler h11, memcpy_handler h10,
    memcpy_handler h9, storeU32_handler h8, memcpy_handler h7, memcpy_handler h6,
    storeU32_handler h5, storeU8_handler h4, storeU8_handler h3, e2, e1]

/-- The last of `payAndMint`, once the price is paid and the asset's address swept: the instruction's
data (`createData`), the six accounts, the call to Metaplex Core, and the check that the asset's
account is now the NFT that was asked for (`checkMinted`). `payAndMint_eq` is that `payAndMint` ends
so. -/
def mint (c : ClaimAccounts) (pp : Pictures) (number : UInt64) : SolanaM Unit := do
  let d := AccountView.dataPtr c.drop
  let bump ← loadU8 d offBump
  let data ← stackAlloc 224
  let cards := (← loadU8 d offCards).toUInt64
  let dataLen ← if pp.count == 0 then (if cards == 0 then createData data d number else packData data d number)
    else pictureCreateData data d (AccountView.keyPtr c.drop) pp number
  let accs ← stackAlloc 48
  storeU64 accs 0  c.coreProg
  storeU64 accs 8  c.asset
  storeU64 accs 16 c.collection
  storeU64 accs 24 c.auth
  storeU64 accs 32 c.buyer
  storeU64 accs 40 c.sysProg
  coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop) bump
  checkMinted c.asset c.buyer c.collection data dataLen

/-- `payAndMint` is, one after another: the four payments of the price, split, each made only if it is
of something and to someone other than the buyer; the sweep, if there is anything at the asset's
address once they are made; and `mint`. -/
theorem payAndMint_eq (c : ClaimAccounts) (sp : Splits) (pp : Pictures) (number price : UInt64) :
    payAndMint c sp pp number price = (do
      let a2 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 1)).toUInt64
      let a3 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 2)).toUInt64
      let a4 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 3)).toUInt64
      let a1 := price - a2 - a3 - a4
      if a1 != 0 && c.treasury != c.buyer then
        systemTransfer c.sysProg c.buyer c.treasury a1
      if a2 != 0 && sp.t2 != c.buyer then
        systemTransfer c.sysProg c.buyer sp.t2 a2
      if a3 != 0 && sp.t3 != c.buyer then
        systemTransfer c.sysProg c.buyer sp.t3 a3
      if a4 != 0 && sp.t4 != c.buyer then
        systemTransfer c.sysProg c.buyer sp.t4 a4
      let stray ← AccountView.lamports c.asset
      if stray != 0 then
        systemTransfer c.sysProg c.asset c.buyer stray
      mint c pp number) := rfl

theorem lamports_ok {acc : AccountView} {v : UInt64} {s s' : SvmState}
    (h : AccountView.lamports acc s = .ok v s') :
    v = s.readU64 (acc + ABI.accLamportsOffset) ∧ s = s' := by
  unfold AccountView.lamports rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

/-- One of a claim's payments, from `t` to `t'`: the buyer paid `A` the amount `a`, by the System
program's transfer; or `a` is 0, or `A` is the buyer, who would be paying itself, and nothing was
done. -/
def PayStep (c : ClaimAccounts) (A : AccountView) (a : UInt64) (t t' : SvmState) : Prop :=
  ((a = 0 ∨ A = c.buyer) ∧ t = t') ∨
    (a ≠ 0 ∧ A ≠ c.buyer ∧ systemTransfer c.sysProg c.buyer A a t = .ok () t')

theorem payStep_of_when {c : ClaimAccounts} {A : AccountView} {a : UInt64} {t t' : SvmState}
    (h : ((a != 0 && A != c.buyer) = false ∧ t = t') ∨
      ((a != 0 && A != c.buyer) = true ∧ systemTransfer c.sysProg c.buyer A a t = .ok () t')) :
    PayStep c A a t t' := by
  rcases h with ⟨hp, e⟩ | ⟨hp, hpay⟩
  · refine Or.inl ⟨?_, e⟩
    by_cases h0 : a = 0
    · exact Or.inl h0
    · by_cases hb : A = c.buyer
      · exact Or.inr hb
      · simp [h0, hb] at hp
  · have hp' : a ≠ 0 ∧ A ≠ c.buyer := by simpa using hp
    exact Or.inr ⟨hp'.1, hp'.2, hpay⟩

/-- A `payAndMint` that goes through, step by step. From `s` to `s4` it paid the drop's four
treasuries their amounts, as the shares the drop records in `s` make them (`PayStep`, `restIn`,
`cutIn`): the first, then the second, the third and the fourth. From `s4` to `s5` it sent the buyer
what was at the asset's address, or there was nothing there and it did nothing; and from `s5` it
minted, and checked what was minted (`mint`). So it calls the System program at most five times, and
then Metaplex Core once. -/
theorem payAndMint_steps {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') :
    ∃ s1 s2 s3 s4 s5 : SvmState,
      PayStep c c.treasury (restIn s (AccountView.dataPtr c.drop) price) s s1 ∧
      PayStep c sp.t2 (cutIn s (AccountView.dataPtr c.drop) price 1) s1 s2 ∧
      PayStep c sp.t3 (cutIn s (AccountView.dataPtr c.drop) price 2) s2 s3 ∧
      PayStep c sp.t4 (cutIn s (AccountView.dataPtr c.drop) price 3) s3 s4 ∧
      ((s4.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧ s4 = s5) ∨
        (s4.readU64 (c.asset + ABI.accLamportsOffset) ≠ 0 ∧
          systemTransfer c.sysProg c.asset c.buyer (s4.readU64 (c.asset + ABI.accLamportsOffset)) s4
            = .ok () s5)) ∧
      mint c pp number s5 = .ok () s' := by
  rw [payAndMint_eq] at h
  obtain ⟨b2, s0, h0, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  obtain ⟨b3, s0, h0, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  obtain ⟨b4, s0, h0, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  obtain ⟨s1, hp1, h⟩ := when_ok h
  obtain ⟨s2, hp2, h⟩ := when_ok h
  obtain ⟨s3, hp3, h⟩ := when_ok h
  obtain ⟨s4, hp4, h⟩ := when_ok h
  obtain ⟨stray, s4', h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := lamports_ok h1
  obtain ⟨s5, hsweep, h⟩ := when_ok h
  refine ⟨s1, s2, s3, s4, s5, payStep_of_when hp1, payStep_of_when hp2, payStep_of_when hp3,
    payStep_of_when hp4, ?_, h⟩
  rcases hsweep with ⟨hz, e⟩ | ⟨hz, hsw⟩
  · exact Or.inl ⟨by simpa using hz, e⟩
  · exact Or.inr ⟨by simpa using hz, hsw⟩

/-- A payment that pays no one is no step at all. -/
theorem PayStep.none {c : ClaimAccounts} {A : AccountView} {a : UInt64} {t t' : SvmState}
    (h : PayStep c A a t t') (h0 : paidTo c A a = 0) : t = t' := by
  rcases h with ⟨-, e⟩ | ⟨ha, hA, -⟩
  · exact e
  · unfold paidTo at h0
    rw [if_neg hA] at h0
    exact absurd (UInt64.toNat_inj.mp (by rw [h0]; rfl)) ha

/-- With nothing at the asset's address, a `payAndMint` that has no one to pay, because each of the
drop's treasuries is the buyer or is owed nothing (`paidAll` is 0), is the minting alone: it makes no
call to the System program, whether it goes through or not. -/
theorem payAndMint_unpaid_eq_mint {c : ClaimAccounts} {sp : Splits} {pp : Pictures}
    {number price : UInt64}
    {s : SvmState} (hpaid : paidAll s c sp price = 0)
    (hnone : s.readU64 (c.asset + ABI.accLamportsOffset) = 0) :
    payAndMint c sp pp number price s = mint c pp number s := by
  have z : ∀ (A : AccountView) (a : UInt64), paidTo c A a = 0 → (a != 0 && A != c.buyer) = false := by
    intro A a h0
    unfold paidTo at h0
    by_cases hA : A = c.buyer
    · simp [hA]
    · rw [if_neg hA] at h0
      have : a = 0 := UInt64.toNat_inj.mp (by rw [h0]; rfl)
      simp [this]
  unfold paidAll at hpaid
  have c1 := z _ _ (show paidTo c c.treasury (restIn s (AccountView.dataPtr c.drop) price) = 0 by omega)
  have c2 := z _ _ (show paidTo c sp.t2 (cutIn s (AccountView.dataPtr c.drop) price 1) = 0 by omega)
  have c3 := z _ _ (show paidTo c sp.t3 (cutIn s (AccountView.dataPtr c.drop) price 2) = 0 by omega)
  have c4 := z _ _ (show paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop) price 3) = 0 by omega)
  simp only [restIn, cutIn, shareIn] at c1 c2 c3 c4
  rw [payAndMint_eq]
  simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, c1, c2, c3, c4, Bool.false_eq_true,
    ite_false, AccountView.lamports, rawLoadU64, hnone]
  rfl

/-- At no price there is nothing to pay: each of the four amounts is 0. -/
theorem paidAll_free (s : SvmState) (c : ClaimAccounts) (sp : Splits) : paidAll s c sp 0 = 0 := by
  have h0 : ∀ k : UInt64, cutIn s (AccountView.dataPtr c.drop) 0 k = 0 := fun k => by
    unfold cutIn shareOf; simp
  have hr : restIn s (AccountView.dataPtr c.drop) 0 = 0 := by
    unfold restIn; rw [h0, h0, h0]; rfl
  unfold paidAll paidTo
  rw [hr, h0, h0, h0]
  simp

/-- **With nothing at the asset's address, a free `payAndMint` is the minting alone**: it makes no
call to the System program, whether it goes through or not. -/
theorem payAndMint_free_eq_mint {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number : UInt64}
    {s : SvmState} (hnone : s.readU64 (c.asset + ABI.accLamportsOffset) = 0) :
    payAndMint c sp pp number 0 s = mint c pp number s :=
  payAndMint_unpaid_eq_mint (paidAll_free s c sp) hnone

/-- **With nothing at the asset's address, the `payAndMint` of a buyer who is each of the drop's
treasuries is the minting alone**, whatever the price: it makes no call to the System program,
whether it goes through or not. There is no one to pay, and nothing to sweep. (A drop with one
treasury has the buyer in the other three places, `LeanDrop.VerifyChecks.SplitChecked`; on a drop
with more, a buyer who is one of them still pays the others.) -/
theorem payAndMint_own_eq_mint {c : ClaimAccounts} {sp : Splits} {pp : Pictures}
    {number price : UInt64} {s : SvmState}
    (hown : c.treasury = c.buyer ∧ sp.t2 = c.buyer ∧ sp.t3 = c.buyer ∧ sp.t4 = c.buyer)
    (hnone : s.readU64 (c.asset + ABI.accLamportsOffset) = 0) :
    payAndMint c sp pp number price s = mint c pp number s := by
  refine payAndMint_unpaid_eq_mint ?_ hnone
  obtain ⟨h1, h2, h3, h4⟩ := hown
  unfold paidAll paidTo
  simp [h1, h2, h3, h4]

/-- The URI of what a claim mints, of NFT `number` of the drop whose data is at `d`, in `s`: the URI
prefix, the number in decimal and ".json"; or, on a drop of packs, the URI prefix and "pack.json". -/
def mintUri (s : SvmState) (d number : UInt64) : List UInt8 :=
  if (s.readU8 (d + offCards)).toUInt64 = 0 then
    s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal number.toNat ++ dotJson
  else s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ packJson

/-- On a drop that is not of packs, the URI of what a claim mints is that of NFT `number`. -/
theorem mintUri_of_cards {s : SvmState} {d number : UInt64}
    (hc : (s.readU8 (d + offCards)).toUInt64 = 0) :
    mintUri s d number =
      s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal number.toNat ++ dotJson := by
  unfold mintUri; rw [if_pos hc]

/-- The URI of what a claim mints is read from the drop's 560 bytes of data. -/
theorem mintUri_congr {s t : SvmState} {d number : UInt64} (hd : d.toNat + 560 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 560 → s.mem x = t.mem x) :
    mintUri s d number = mintUri t d number := by
  have e554 : (d + offCards).toNat = d.toNat + 554 := by show (d + 554).toNat = _; aw
  have e10 : (d + offUriLen).toNat = d.toNat + 10 := by show (d + 10).toNat = _; aw
  have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
  have r1 : s.readU8 (d + offCards) = t.readU8 (d + offCards) := h _ (by omega) (by omega)
  have r2 : s.readU8 (d + offUriLen) = t.readU8 (d + offUriLen) := h _ (by omega) (by omega)
  have hlt := (t.readU8 (d + offUriLen)).toNat_lt
  have r3 : s.readBytes (d + offUri) (t.readU8 (d + offUriLen)).toNat
      = t.readBytes (d + offUri) (t.readU8 (d + offUriLen)).toNat :=
    VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => h x (by omega) (by omega)
  unfold mintUri; rw [r1, r2, r3]

/-- The instruction's data a claim's minting writes, on a drop that is not of pictures: `createData`,
or on a drop of packs `packData`. It always goes through. -/
theorem mintData_ok (data d number : UInt64) (s : SvmState) :
    ∃ len s', (if ((s.readU8 (d + offCards)).toUInt64 == 0) = true then createData data d number
      else packData data d number) s = .ok len s' := by
  split
  · exact VerifyNames.createData_ok _ _ _ _
  · exact VerifyNames.packData_ok _ _ _ _

/-- And what it writes: `CreateV1` of the NFT's name and its URI (`mintUri`), in no more than 216
bytes, at `data`; the stack 24 bytes lower; nothing else but those and the 24 bytes of scratch; and the
model of the other programs as it was. -/
theorem mintData_run {data d number len : UInt64} {s s' : SvmState}
    (hl : Lengths s d)
    (hdata : data.toNat + 224 ≤ 2 ^ 64)
    (hd : d.toNat + 352 ≤ 2 ^ 64)
    (hsp : 24 ≤ s.stackSp.toNat)
    (hdd : data.toNat + 224 ≤ d.toNat ∨ d.toNat + 352 ≤ data.toNat)
    (hsd : s.stackSp.toNat ≤ data.toNat ∨ data.toNat + 224 ≤ s.stackSp.toNat - 24)
    (hsdr : s.stackSp.toNat ≤ d.toNat ∨ d.toNat + 352 ≤ s.stackSp.toNat - 24)
    (h : (if ((s.readU8 (d + offCards)).toUInt64 == 0) = true then createData data d number
      else packData data d number) s = .ok len s') :
    s'.readBytes data len.toNat = createV1
        (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat ++ decimal number.toNat)
        (mintUri s d number) ∧
      len.toNat ≤ 216 ∧ s'.stackSp = s.stackSp - 24 ∧
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) →
        (x.toNat < s.stackSp.toNat - 24 ∨ s.stackSp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
      s'.cpiHandler = s.cpiHandler := by
  unfold mintUri
  by_cases hc : (s.readU8 (d + offCards)).toUInt64 = 0
  · rw [if_pos (by simp [hc])] at h
    obtain ⟨hb, -, hl', hs, hm⟩ := VerifyNames.createData_run data d number len s s' hl
      hdata hd hsp hdd hsd hsdr h
    exact ⟨by rw [if_pos hc]; exact hb, hl', hs, hm, createData_handler h⟩
  · rw [if_neg (by simp [hc])] at h
    obtain ⟨hb, hl', hs, hm⟩ := VerifyNames.packData_run data d number len s s' hl
      hdata hd hsp hdd hsd hsdr h
    exact ⟨by rw [if_neg hc]; exact hb, by omega, hs, hm, packData_handler h⟩

/-- Minting, up to the call to Metaplex Core, and what follows the call. It takes 296 bytes of stack
and writes only there: the instruction's data and the addresses of the six accounts, of which the
second is the asset's. The call is made in `u`, where everything above the stack is as it was, and
where the instruction's data is Core's `CreateV1` for the name and the URI of NFT `number` of the drop
as it is in `t` (`LeanDrop.VerifyNames.createData_spec`). The model of the other programs is as it
was; the data is the 72 bytes above the six addresses, and no more than 216 bytes of it. The call
leaves `v`, and from `v` the check of what Core made (`checkMinted`, of the asset, the buyer and the
collection, against that same data) goes through and leaves `s'`. The stack is the 872 bytes below the
stack pointer; the drop's data is above it and its two prefixes are no longer than a drop opens with
(`Lengths`). -/
theorem mint_run {c : ClaimAccounts} {pp : Pictures} {number : UInt64} {t s' : SvmState}
    (h : mint c pp number t = .ok () s') (hpp : pp.count = 0)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hsp : 872 ≤ t.stackSp.toNat)
    (hd : t.stackSp.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ 2 ^ 64) :
    ∃ (u v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (t.readU8 (AccountView.dataPtr c.drop + offBump)) u = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      u.stackSp.toNat + 296 = t.stackSp.toNat ∧ accs.toNat = u.stackSp.toNat ∧
      (∀ y : UInt64, t.stackSp.toNat ≤ y.toNat → u.mem y = t.mem y) ∧
      u.readU64 (accs + 0) = c.coreProg ∧ u.readU64 (accs + 8) = c.asset ∧
      u.readU64 (accs + 16) = c.collection ∧ u.readU64 (accs + 24) = c.auth ∧
      u.readU64 (accs + 32) = c.buyer ∧ u.readU64 (accs + 40) = c.sysProg ∧
      u.readBytes data dataLen.toNat = createV1
        (t.readBytes (AccountView.dataPtr c.drop + offName)
          (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
        (mintUri t (AccountView.dataPtr c.drop) number) ∧
      u.cpiHandler = t.cpiHandler ∧ accs.toNat + 72 = data.toNat ∧ dataLen.toNat ≤ 216 := by
  unfold mint at h
  obtain ⟨bump, t0, h0, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  clear h0
  have hlt := t.stackSp.toNat_lt
  have e24 : (24 : UInt64).toNat = 24 := rfl
  -- the 224 bytes of the instruction's data
  obtain ⟨data, t1, ha, h⟩ := bind_ok h
  obtain ⟨hdata, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 224) ha (by decide) rfl (by omega)
  clear ha
  obtain ⟨kb, t1', hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk
  clear hk
  dsimp only at h
  rw [if_pos (by simp [hpp])] at h
  obtain ⟨dataLen, t2, hcd, h⟩ := bind_ok h
  have hl1 : Lengths t1 (AccountView.dataPtr c.drop) := hl.of_frame (by rw [hmem1]) (by rw [hmem1])
  obtain ⟨hbytes, hlen, hsp2, hmem2, hh2⟩ : t2.readBytes data dataLen.toNat = createV1
        (t1.readBytes (AccountView.dataPtr c.drop + offName)
          (t1.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
        (mintUri t1 (AccountView.dataPtr c.drop) number) ∧
      dataLen.toNat ≤ 216 ∧ t2.stackSp = t1.stackSp - 24 ∧
      (∀ x : UInt64, (x.toNat < data.toNat ∨ data.toNat + 224 ≤ x.toNat) →
        (x.toNat < t1.stackSp.toNat - 24 ∨ t1.stackSp.toNat ≤ x.toNat) → t2.mem x = t1.mem x) ∧
      t2.cpiHandler = t1.cpiHandler := by
    unfold mintUri
    by_cases hc : (t1.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0
    · rw [if_pos (by simp [hc])] at hcd
      obtain ⟨hb, -, hl', hs, hm⟩ := VerifyNames.createData_run data (AccountView.dataPtr c.drop)
        number dataLen t1 t2 hl1
        (by omega) (by have := hd.2; omega) (by rw [hsp1]; omega) (by omega) (by rw [hsp1]; omega)
        (by rw [hsp1]; omega) hcd
      exact ⟨by rw [if_pos hc]; exact hb, hl', hs, hm, createData_handler hcd⟩
    · rw [if_neg (by simp [hc])] at hcd
      obtain ⟨hb, hl', hs, hm⟩ := VerifyNames.packData_run data (AccountView.dataPtr c.drop)
        number dataLen t1 t2 hl1
        (by omega) (by have := hd.2; omega) (by rw [hsp1]; omega) (by omega) (by rw [hsp1]; omega)
        (by rw [hsp1]; omega) hcd
      exact ⟨by rw [if_neg hc]; exact hb, by omega, hs, hm, packData_handler hcd⟩
  clear hcd
  rw [hsp1] at hsp2 hmem2
  have hsp2' : t2.stackSp.toNat + 24 = data.toNat := by
    rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e24]; omega)), e24]
    omega
  -- the six accounts
  obtain ⟨accs, t3, ha3, h⟩ := bind_ok h
  obtain ⟨haccs, hsp3, hmem3, hh3⟩ := stackAlloc_ok (k := 48) ha3 (by decide) rfl (by omega)
  clear ha3
  obtain ⟨_, u1, w0, h⟩ := bind_ok h
  obtain ⟨_, u2, w1, h⟩ := bind_ok h
  obtain ⟨_, u3, w2, h⟩ := bind_ok h
  obtain ⟨_, u4, w3, h⟩ := bind_ok h
  obtain ⟨_, u5, w4, h⟩ := bind_ok h
  obtain ⟨_, u6, w5, h⟩ := bind_ok h
  have hA : accs.toNat + 296 = t.stackSp.toNat := by omega
  have hA2 : accs.toNat + 48 ≤ 2 ^ 64 := by omega
  have T5 : Touch u5 u6 (accs.toNat + 40) (accs.toNat + 48) := storeU64_touch w5 (by aw) (by aw) hA2
  have T4 : Touch u4 u6 (accs.toNat + 32) (accs.toNat + 48) :=
    (storeU64_touch w4 (by aw) (by aw) hA2).trans (T5.mono (by omega) (by omega))
  have T3 : Touch u3 u6 (accs.toNat + 24) (accs.toNat + 48) :=
    (storeU64_touch w3 (by aw) (by aw) hA2).trans (T4.mono (by omega) (by omega))
  have T2 : Touch u2 u6 (accs.toNat + 16) (accs.toNat + 48) :=
    (storeU64_touch w2 (by aw) (by aw) hA2).trans (T3.mono (by omega) (by omega))
  have T1 : Touch u1 u6 (accs.toNat + 8) (accs.toNat + 48) :=
    (storeU64_touch w1 (by aw) (by aw) hA2).trans (T2.mono (by omega) (by omega))
  have T0 : Touch t3 u6 accs.toNat (accs.toNat + 48) :=
    (storeU64_touch w0 (by aw) (by aw) hA2).trans (T1.mono (by omega) (by omega))
  have r0 : u6.readU64 (accs + 0) = c.coreProg :=
    (T1.readU64 (a := accs + 0) (by aw) (by aw)).trans (storeU64_read w0 (by aw))
  have r1 : u6.readU64 (accs + 8) = c.asset :=
    (T2.readU64 (a := accs + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  have r2 : u6.readU64 (accs + 16) = c.collection :=
    (T3.readU64 (a := accs + 16) (by aw) (by aw)).trans (storeU64_read w2 (by aw))
  have r3 : u6.readU64 (accs + 24) = c.auth :=
    (T4.readU64 (a := accs + 24) (by aw) (by aw)).trans (storeU64_read w3 (by aw))
  have r4 : u6.readU64 (accs + 32) = c.buyer :=
    (T5.readU64 (a := accs + 32) (by aw) (by aw)).trans (storeU64_read w4 (by aw))
  have r5 : u6.readU64 (accs + 40) = c.sysProg := storeU64_read w5 (by aw)
  clear w0 w1 w2 w3 w4 w5 T1 T2 T3 T4 T5
  -- everything above the stack is as it was
  have hup : ∀ y : UInt64, t.stackSp.toNat ≤ y.toNat → u6.mem y = t.mem y := by
    intro y hy
    rw [T0.frame y (by omega), hmem3, hmem2 y (by omega) (by omega), hmem1]
  have hsp6 : u6.stackSp.toNat = accs.toNat := by rw [T0.sp, hsp3]
  -- the instruction's data is as `createData` left it: the six addresses are written below it
  have hbytes' : u6.readBytes data dataLen.toNat = createV1
      (t.readBytes (AccountView.dataPtr c.drop + offName)
        (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
      (mintUri t (AccountView.dataPtr c.drop) number) := by
    have e1 : ∀ (a : UInt64) (k : Nat), t1.readBytes a k = t.readBytes a k :=
      fun a k => VerifyNames.readBytes_congr fun i _ => by rw [hmem1]
    have e2 : ∀ a : UInt64, t1.readU8 a = t.readU8 a :=
      fun a => by show t1.mem a = t.mem a; rw [hmem1]
    simp only [mintUri, e1, e2] at hbytes
    unfold mintUri
    rw [← hbytes]
    exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
      (T0.frame x (by omega)).trans (by rw [hmem3])
  obtain ⟨_, v, hcall, hchk⟩ := bind_ok h
  exact ⟨u6, v, accs, data, dataLen, hcall, hchk, by omega, hsp6.symm, hup, r0, r1, r2, r3, r4, r5,
    hbytes', T0.handler.trans (hh3.trans (hh2.trans hh1)), by omega, hlen⟩

/-- **Minting keeps every byte above the stack that is clear of the six accounts Core is given.**
This is all of `payAndMint` but the payment and the sweep: the instruction's data (`createData`), the
six accounts, the call to Metaplex Core, for any model of Core, and the check of what Core made, which
writes only to the stack. The stack is the 880 bytes below the stack pointer; the drop's data is above
it and its two prefixes are no longer than a drop opens with. -/
theorem mint_keeps {c : ClaimAccounts} {pp : Pictures} {number : UInt64} {t s' : SvmState}
    (h : mint c pp number t = .ok () s') (hpp : pp.count = 0)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hsp : 880 ≤ t.stackSp.toNat)
    (hd : t.stackSp.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ 2 ^ 64)
    (x : UInt64) (hx : t.stackSp.toNat ≤ x.toNat)
    (hclear : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      Clear t 0 t.stackSp.toNat A x) :
    s'.mem x = t.mem x := by
  have k0 := hclear c.coreProg (by simp)
  have k1 := hclear c.asset (by simp)
  have k2 := hclear c.collection (by simp)
  have k3 := hclear c.auth (by simp)
  have k4 := hclear c.buyer (by simp)
  have k5 := hclear c.sysProg (by simp)
  clear hclear
  obtain ⟨u6, v, accs, data, dataLen, h, hchk, hsp6', hsp6, hup, r0, r1, r2, r3, r4, r5, -⟩ :=
    mint_run h hpp hl (by omega) hd
  replace hsp6 := hsp6.symm
  -- the check after the call writes only below where the call's stack ends
  obtain ⟨hspv, -⟩ := coreCreateSigned_took h (by rw [hsp6]; omega)
  obtain ⟨hsps, -, hfrs⟩ := checkMinted_frame hchk (by omega)
  refine (hfrs x (by omega)).trans ?_
  have hlen : ∀ A : UInt64, t.stackSp.toNat ≤ A.toNat + 80 → A.toNat + 88 ≤ 2 ^ 64 →
      u6.readU64 (A + ABI.accDataLenOffset) = t.readU64 (A + ABI.accDataLenOffset) := by
    intro A h1 h2
    exact readU64_congr (by aw) fun y hy1 _ => hup y (by revert hy1; aw)
  have hA : accs.toNat + 296 = t.stackSp.toNat := by omega
  -- the call
  refine (coreCreateSigned_keeps h (by rw [hsp6]; omega) x (by rw [hsp6]; omega) ?_).trans (hup x hx)
  intro k hk
  rw [hsp6]
  have key : ∀ A : UInt64, Clear t 0 t.stackSp.toNat A x →
      Clear u6 (accs.toNat - 576) accs.toNat A x := by
    intro A hA'
    have h1 := hA'.entry
    have h2 := hA'.nowrap
    exact hA'.of_len (hlen A (by omega) (by omega)) (by omega)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [r0]; exact key _ k0
  · rw [r1]; exact key _ k1
  · rw [r2]; exact key _ k2
  · rw [r3]; exact key _ k3
  · rw [r4]; exact key _ k4
  · rw [r5]; exact key _ k5

/-! ## Where the accounts are -/

/-- Rounding down to a multiple of 8, as the stride from one account's entry to the next does. -/
theorem and_mask (y : Nat) (hy : y < 2 ^ 64) : y &&& 18446744073709551608 = y / 8 * 8 := by
  have h1 : (y &&& 18446744073709551608) / 2 ^ 3 = y / 2 ^ 3 &&& 18446744073709551608 / 2 ^ 3 :=
    Nat.and_div_two_pow
  have h2 : (y &&& 18446744073709551608) % 2 ^ 3 = (y % 2 ^ 3) &&& (18446744073709551608 % 2 ^ 3) :=
    Nat.and_mod_two_pow
  have e1 : 18446744073709551608 / 2 ^ 3 = 2 ^ 61 - 1 := by decide
  have e2 : 18446744073709551608 % 2 ^ 3 = 0 := by decide
  rw [e1, Nat.and_two_pow_sub_one_eq_mod] at h1
  rw [e2, Nat.and_zero] at h2
  omega

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- The entry after a full one begins past all of it: its 88 bytes of header, its data, and the
10240 bytes the data may grow by. (And no more than 7 bytes of padding past the 8 that follow.) -/
theorem follows_bounds {s : SvmState} {A N : AccountView} (hf : Follows s A N) (hfull : Full s A)
    (hA : A.toNat + lenOf s A + 10343 < 2 ^ 64) :
    A.toNat + lenOf s A + 10336 ≤ N.toNat ∧ N.toNat ≤ A.toNat + lenOf s A + 10343 := by
  unfold Follows at hf
  have hfull' : s.mem A = ABI.nonDupMarker := hfull
  rw [AccountView.nextCursor_exact, ite_eq_left hfull'] at hf
  injection hf with hN _
  subst hN
  have hmask : (ABI.align8Mask).toNat = 18446744073709551608 := rfl
  have hadd : (s.readU64 (A + ABI.accDataLenOffset) + ABI.accStrideRoundAdd).toNat
      = lenOf s A + 10343 := by
    show (s.readU64 (A + ABI.accDataLenOffset) + 10343).toNat = _
    aw
  have hst : ((s.readU64 (A + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
      ABI.align8Mask).toNat = (lenOf s A + 10343) / 8 * 8 := by
    rw [UInt64.toNat_and, hmask, hadd, and_mask _ (by omega)]
  rw [UInt64.toNat_add, hst]
  omega

/-- What is assumed of the machine a claim runs on, beyond what the claim's checks establish: how
long the accounts' data may be, and where the input and the stack are. It says nothing of what is in
the drop's account. What the theorems below need of that is `LeanDrop.VerifyNames.Lengths`, which they
take beside this, and which is not an assumption about the machine but something an opening leaves so
and a claim keeps (`claim_keeps_lengths`).

It is the same for every kind of claim. Nothing in it is about which entries of the input are full
ones: where the accounts are comes from the claim's checks (`layout`). When the treasury is the buyer,
`c.treasury` is `c.buyer`, and `sizes` says of it only what it says of the buyer; so too of the drop's
other treasuries (`sp`), each of which is the buyer when the drop has fewer than four or the buyer is
that treasury. -/
structure Setting (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop where
  /-- no account's data is longer than 10 MiB, which is Solana's limit (the drop's own is 560
  bytes, and the receipt's 8, which a claim checks) -/
  sizes : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg,
      sp.t2, sp.t3, sp.t4],
    (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760
  /-- the instruction's input is low in the address space (Solana puts it at `0x400000000`) -/
  low : c.buyer.toNat ≤ 2 ^ 48
  /-- the stack is below the input (Solana puts it at `0x200000000`), with room for the 10440 bytes
  a claim takes of it at the most (9672 on a drop with no pictures, and on a drop of pictures 88 for
  the check of its pictures account's address and for each NFT 136 for its draw and its name, beside
  the 24 for its number): 40 for the clock, 120 for the check of a proof against the
  allowlist, 112 for the check of a receipt's address, and for each of up to five NFTs 1880: 200 for
  each of the four payments of the price, split among the drop's treasuries, 200 for the sweep of the
  asset's address (lean-svm's `systemTransfer` does not give back the stack it takes, so the five
  transfers take 1000 between them), 224 and 24 for the instruction's data, 48 and 576 for the call to
  Metaplex Core, and 8 for the check of what Core made -/
  room : 10440 ≤ s.stackSp.toNat
  stack : s.stackSp.toNat ≤ c.buyer.toNat
  /-- and the new assets of a claim of more than one NFT, which are named after all its other
  accounts, are no longer than 10 MiB either: the full, signed entries, up to four, after the last of
  the drop's treasuries' (`LeanDrop.VerifyWrites.ExtrasFrom`) -/
  extras : ∀ xs : List AccountView, xs.length ≤ 4 → ExtrasFrom s c xs →
    ∀ A ∈ xs, (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760
  /-- and on a drop of pictures, nor are the three accounts after Core's program: the pictures
  account, SlotHashes and Instructions -/
  pic_sizes : (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 ≠ 0 →
    ∀ A ∈ [nextOf s c.coreProg, nextOf s (nextOf s c.coreProg),
      nextOf s (nextOf s (nextOf s c.coreProg))],
    (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760

/-- The accounts of a claim one after another, each entry (its 88 bytes of header, its data and the
10240 bytes the data may grow by) ending before the next begins, and none wrapping around `2^64`.

The treasury is either the buyer, and then has no entry of its own, or the fourth of eight full
entries, between the authority's and the collection's. Either way the collection's entry begins
past the authority's and the 8 bytes that the fourth entry is at the least. (`treasury` says "the
buyer" of the two addresses as numbers, which is the same thing, so that arithmetic can use it.)

The drop's other treasuries (`sp`) are each the buyer too, or have an entry of their own after all
eight, the second's before the third's and the third's before the fourth's. -/
structure Layout (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop where
  drop : c.buyer.toNat + lenOf s c.buyer + 10336 ≤ c.drop.toNat
  auth : c.drop.toNat + 560 + 10336 ≤ c.auth.toNat
  treasury : c.treasury.toNat = c.buyer.toNat ∨
    (c.auth.toNat + lenOf s c.auth + 10336 ≤ c.treasury.toNat ∧
      c.treasury.toNat + lenOf s c.treasury + 10336 ≤ c.collection.toNat)
  collection : c.auth.toNat + lenOf s c.auth + 10336 + 8 ≤ c.collection.toNat
  asset : c.collection.toNat + lenOf s c.collection + 10336 ≤ c.asset.toNat
  /-- The System program's entry follows the asset's, the sixth of eight. Or, for each NFT of a claim
  past its first, the asset is one named after all the claim's other accounts: the System program's
  entry then follows the collection's, and the asset's entry comes after Core's and after each of the
  drop's other treasuries' (each of which has an entry of its own, or is the buyer, whose entry is
  first). -/
  sysProg : c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat ∨
    (c.collection.toNat + lenOf s c.collection + 10336 ≤ c.sysProg.toNat ∧
      c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ c.asset.toNat ∧
      c.asset.toNat + lenOf s c.asset + 10336 ≤ 2 ^ 64 ∧
      sp.t2.toNat + lenOf s sp.t2 + 10336 ≤ c.asset.toNat ∧
      sp.t3.toNat + lenOf s sp.t3 + 10336 ≤ c.asset.toNat ∧
      sp.t4.toNat + lenOf s sp.t4 + 10336 ≤ c.asset.toNat)
  coreProg : c.sysProg.toNat + lenOf s c.sysProg + 10336 ≤ c.coreProg.toNat
  top : c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ 2 ^ 64
  t2 : sp.t2.toNat = c.buyer.toNat ∨
    (c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ sp.t2.toNat ∧
      sp.t2.toNat + lenOf s sp.t2 + 10336 ≤ 2 ^ 64)
  t3 : sp.t3.toNat = c.buyer.toNat ∨
    (c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ sp.t3.toNat ∧
      sp.t3.toNat + lenOf s sp.t3 + 10336 ≤ 2 ^ 64)
  t4 : sp.t4.toNat = c.buyer.toNat ∨
    (c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ sp.t4.toNat ∧
      sp.t4.toNat + lenOf s sp.t4 + 10336 ≤ 2 ^ 64)
  t23 : sp.t2.toNat ≠ c.buyer.toNat → sp.t3.toNat ≠ c.buyer.toNat →
    sp.t2.toNat + lenOf s sp.t2 + 10336 ≤ sp.t3.toNat
  t24 : sp.t2.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
    sp.t2.toNat + lenOf s sp.t2 + 10336 ≤ sp.t4.toNat
  t34 : sp.t3.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
    sp.t3.toNat + lenOf s sp.t3 + 10336 ≤ sp.t4.toNat
  /-- whichever the asset is, the System program's entry follows the collection's -/
  sysAfter : c.collection.toNat + lenOf s c.collection + 10336 ≤ c.sysProg.toNat

/-- Whichever the asset is, its entry ends before `2^64`. -/
theorem Layout.asset_fits {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) :
    c.asset.toNat + lenOf s c.asset + 10336 ≤ 2 ^ 64 := by
  have l7 := L.coreProg
  have l8 := L.top
  rcases L.sysProg with h | ⟨-, -, h, -⟩ <;> omega

/-- The entry after one that names a treasury: past all of it when it is the treasury's own, and 8
bytes on when it is a reference back to the buyer. Either way, between 8 bytes and 10 MiB and 10343
bytes on. -/
theorem names_next {s : SvmState} {c : ClaimAccounts} {e t n : AccountView} (hn : Names s c e t)
    (hf : Follows s e n) (hlen : lenOf s t ≤ 10485760) (he : e.toNat + 10485760 + 10343 < 2 ^ 64) :
    ((t = e ∧ e.toNat + lenOf s e + 10336 ≤ n.toNat ∧ n.toNat ≤ e.toNat + lenOf s e + 10343) ∨
      (t = c.buyer ∧ n.toNat = e.toNat + 8)) ∧
    e.toNat + 8 ≤ n.toNat ∧ n.toNat ≤ e.toNat + 10485760 + 10343 := by
  rcases hn with ⟨hfull, rfl⟩ | ⟨hrep, rfl⟩
  · have := follows_bounds hf hfull (by omega)
    exact ⟨Or.inl ⟨rfl, this⟩, by omega, by omega⟩
  · have e8 : n.toNat = e.toNat + 8 := by
      rw [hf.unique (follows_repeat hrep)]
      have := e.toNat_lt
      aw
    exact ⟨Or.inr ⟨rfl, e8⟩, by omega, by omega⟩

/-- **Where the entry the receipt or the other treasuries follow is** (`fixedEntry`): Core's, or on a
drop of pictures the third full entry after it, each of no more than 10 MiB; so it is a full entry,
past Core's, and ends low in the address space. -/
theorem fixedEntry_bounds {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (hcore : Full s c.coreProg) (hpe : PicEntries s c) (hs : Setting s c sp)
    (hlo : c.coreProg.toNat + lenOf s c.coreProg + 10343 < 2 ^ 49) :
    Full s (fixedEntry s c) ∧ c.coreProg.toNat ≤ (fixedEntry s c).toNat ∧
    c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤
      (fixedEntry s c).toNat + lenOf s (fixedEntry s c) + 10336 ∧
    (fixedEntry s c).toNat + lenOf s (fixedEntry s c) + 10343 < 2 ^ 50 ∧
    ((fixedEntry s c) = c.coreProg ∨
      c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ (fixedEntry s c).toNat) ∧
    lenOf s (fixedEntry s c) ≤ 10485760 := by
  unfold fixedEntry
  by_cases h0 : (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0
  · rw [if_pos h0]
    exact ⟨hcore, Nat.le_refl _, Nat.le_refl _, by omega, Or.inl rfl, hs.sizes c.coreProg (by simp)⟩
  · rw [if_neg h0]
    have z1 := hs.pic_sizes h0 (nextOf s c.coreProg) (by simp)
    have z2 := hs.pic_sizes h0 (nextOf s (nextOf s c.coreProg)) (by simp)
    have z3 := hs.pic_sizes h0 (nextOf s (nextOf s (nextOf s c.coreProg))) (by simp)
    have b1 := follows_bounds (follows_nextOf s c.coreProg) hcore (by omega)
    rcases hpe with hz | ⟨hk, f1, f2, f3⟩ | ⟨hk, f1⟩
    · exact absurd hz h0
    · rw [if_pos hk]
      have b2 := follows_bounds (follows_nextOf s (nextOf s c.coreProg)) f1 (by omega)
      have b3 := follows_bounds (follows_nextOf s (nextOf s (nextOf s c.coreProg))) f2 (by omega)
      exact ⟨f3, by omega, by omega, by omega, Or.inr (by omega), z3⟩
    · rw [if_neg hk]
      exact ⟨f1, by omega, by omega, by omega, Or.inr (by omega), z1⟩

/-- A claim's checks walk the accounts in order, so they are laid out so; and the last of the eight
ends low in the address space. -/
theorem layout_low {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) :
    Layout s c sp ∧ c.coreProg.toNat + lenOf s c.coreProg + 10343 < 2 ^ 49 ∧
      c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat := by
  have z1 := hs.sizes c.buyer (by simp)
  have z3 := hs.sizes c.auth (by simp)
  have z4 := hs.sizes c.treasury (by simp)
  have z5 := hs.sizes c.collection (by simp)
  have z6 := hs.sizes c.asset (by simp)
  have z7 := hs.sizes c.sysProg (by simp)
  have z8 := hs.sizes c.coreProg (by simp)
  have y2 := hs.sizes sp.t2 (by simp)
  have y3 := hs.sizes sp.t3 (by simp)
  have y4 := hs.sizes sp.t4 (by simp)
  have z2 : lenOf s c.drop = 560 := by rw [hc.open_drop.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds hc.drop.1 hc.buyer.2 (by omega)
  have b2 := follows_bounds hc.auth.1 hc.drop.2 (by omega)
  -- the eight
  have L8 : Layout s c ⟨c.buyer, c.buyer, c.buyer⟩ ∧
      c.coreProg.toNat + lenOf s c.coreProg + 10343 < 2 ^ 49 ∧
      c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat := by
    rcases hc.treasury with ⟨f3, full3, f4⟩ | ⟨hown, fourth, f3, -, hcoll⟩
    · -- the treasury's own entry is the fourth
      have b3 := follows_bounds f3 hc.auth.2 (by omega)
      have b4 := follows_bounds f4 full3 (by omega)
      have b5 := follows_bounds hc.asset.1 hc.collection (by omega)
      have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
      have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
      exact ⟨⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega, Or.inl (by omega),
        by omega, by omega, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h,
        fun h => absurd rfl h, fun h => absurd rfl h, by omega⟩, by omega, by omega⟩
    · -- the fourth entry is 8 bytes, and the treasury is the buyer
      have b3 := follows_bounds f3 hc.auth.2 (by omega)
      have b4 : c.collection.toNat = fourth.toNat + 8 := by rw [hcoll]; aw
      have b5 := follows_bounds hc.asset.1 hc.collection (by omega)
      have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
      have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
      exact ⟨⟨by omega, by omega, Or.inl (by rw [hown]), by omega, by omega, Or.inl (by omega),
        by omega, by omega, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h,
        fun h => absurd rfl h, fun h => absurd rfl h, by omega⟩, by omega, by omega⟩
  obtain ⟨⟨l1, l2, l3, l4, l5, -, l7, l8, -, -, -, -, -, -, l9⟩, hlo, l6⟩ := L8
  refine ⟨⟨l1, l2, l3, l4, l5, Or.inl l6, l7, l8, ?_, ?_, ?_, ?_, ?_, ?_, l9⟩, hlo, l6⟩
  all_goals
    obtain ⟨last, hlast, ⟨hwalk, u2, u3, u4⟩⟩ := hsp.after
    -- the entry the others follow: `fixedEntry` (Core's, or on a drop of pictures the third after it),
    -- or the receipt's, of 8 bytes, which follows that one
    obtain ⟨fF, fC, fL, fH, -, -⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hlo
    have hL : c.coreProg.toNat ≤ last.toNat ∧ Full s last ∧
        c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ last.toNat + lenOf s last + 10336 ∧
        last.toNat + lenOf s last + 10343 < 2 ^ 50 + 10485760 + 10343 := by
      rcases hlast with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
      · exact ⟨fC, fF, fL, by omega⟩
      · have b := follows_bounds hf fF (by omega)
        have : lenOf s last = 8 := by rw [hsize]; rfl
        exact ⟨by omega, hfull, by omega, by omega⟩
    obtain ⟨hL1, hLfull, hL2, hL3⟩ := hL
    unfold others at hwalk
    have ge : ∀ {a b : UInt64}, b ≥ a → ∀ {k : UInt64}, k ≤ a → b ≥ k := fun h1 _ h2 =>
      UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp h2)
        (UInt64.le_iff_toNat_le.mp h1))
    by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2
    · rw [if_pos c2] at hwalk
      obtain ⟨e2, f2, n2, -, hwalk⟩ := hwalk
      have b2' := follows_bounds f2 hLfull (by omega)
      have z2 : lenOf s e2 ≤ 10485760 ∨ sp.t2 = c.buyer := by
        rcases n2 with ⟨-, h⟩ | ⟨-, h⟩
        · rw [← h]; exact Or.inl y2
        · exact Or.inr h
      by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3
      · rw [if_pos c3] at hwalk
        obtain ⟨e3, f3, n3, -, hwalk⟩ := hwalk
        obtain ⟨k2, g2a, g2b⟩ := names_next n2 f3 y2 (by omega)
        by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4
        · rw [if_pos c4] at hwalk
          obtain ⟨e4, f4, n4, -, -⟩ := hwalk
          obtain ⟨k3, g3a, g3b⟩ := names_next n3 f4 y3 (by omega)
          have k4 : sp.t4 = e4 ∨ sp.t4 = c.buyer := by
            rcases n4 with ⟨-, h⟩ | ⟨-, h⟩
            · exact Or.inl h
            · exact Or.inr h
          rcases k2 with ⟨r2, k2a, k2b⟩ | ⟨r2, k2a⟩ <;>
          rcases k3 with ⟨r3, k3a, k3b⟩ | ⟨r3, k3a⟩ <;>
          rcases k4 with r4 | r4 <;>
          simp only [r2, r3, r4, true_or, ne_eq, not_true_eq_false, false_imp_iff, implies_true] at y2 y3 y4 ⊢ <;> omega
        · rw [if_neg c4] at hwalk
          have k3 : sp.t3 = e3 ∨ sp.t3 = c.buyer := by
            rcases n3 with ⟨-, h⟩ | ⟨-, h⟩
            · exact Or.inl h
            · exact Or.inr h
          have r4 := u4 c4
          rcases k2 with ⟨r2, k2a, k2b⟩ | ⟨r2, k2a⟩ <;>
          rcases k3 with r3 | r3 <;>
          simp only [r2, r3, r4, true_or, ne_eq, not_true_eq_false, false_imp_iff, implies_true] at y2 y3 y4 ⊢ <;> omega
      · rw [if_neg c3] at hwalk
        have k2 : sp.t2 = e2 ∨ sp.t2 = c.buyer := by
          rcases n2 with ⟨-, h⟩ | ⟨-, h⟩
          · exact Or.inl h
          · exact Or.inr h
        have r3 := u3 c3
        have r4 := u4 (fun h => c3 (ge h (by decide)))
        rcases k2 with r2 | r2 <;> simp only [r2, r3, r4, true_or, ne_eq, not_true_eq_false, false_imp_iff, implies_true] at y2 y3 y4 ⊢ <;> omega
    · have r2 := u2 c2
      have r3 := u3 (fun h => c2 (ge h (by decide)))
      have r4 := u4 (fun h => c2 (ge h (by decide)))
      simp only [r2, r3, r4, true_or, ne_eq, not_true_eq_false, false_imp_iff, implies_true] at y2 y3 y4 ⊢ <;> omega

/-- A claim's checks walk the accounts in order, so they are laid out so. -/
theorem layout {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts} {sp : Splits}
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp) :
    Layout s c sp :=
  (layout_low hc hsp hs).1

/-- And the asset a claim's checks find, its sixth account, comes before the System program's. -/
theorem layout_first {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) : c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat :=
  (layout_low hc hsp hs).2.2

/-- **The other treasuries come after the entry they follow**: Core's, or the receipt's on a drop with
a limit per wallet. Each that is not the buyer has its entry past all of that one. -/
theorem others_above {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) :
    ∃ last : AccountView,
      (((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧ last = fixedEntry s c) ∨
        ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
          Follows s (fixedEntry s c) last ∧ Full s last ∧
          s.readU64 (last + ABI.accDataLenOffset) = receiptSize)) ∧
      (sp.t2.toNat ≠ c.buyer.toNat → last.toNat + lenOf s last + 10336 ≤ sp.t2.toNat) ∧
      (sp.t3.toNat ≠ c.buyer.toNat → last.toNat + lenOf s last + 10336 ≤ sp.t3.toNat) ∧
      (sp.t4.toNat ≠ c.buyer.toNat → last.toNat + lenOf s last + 10336 ≤ sp.t4.toNat) := by
  have hlo := (layout_low hc hsp hs).2.1
  have z8 := hs.sizes c.coreProg (by simp)
  have y2 := hs.sizes sp.t2 (by simp)
  have y3 := hs.sizes sp.t3 (by simp)
  have y4 := hs.sizes sp.t4 (by simp)
  obtain ⟨last, hlast, ⟨hwalk, u2, u3, u4⟩⟩ := hsp.after
  refine ⟨last, hlast, ?_⟩
  obtain ⟨fF, -, -, fH, -, -⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hlo
  have hL : Full s last ∧ last.toNat + lenOf s last + 10343 < 2 ^ 50 + 10485760 + 10343 := by
    rcases hlast with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · exact ⟨fF, by omega⟩
    · have b := follows_bounds hf fF (by omega)
      have : lenOf s last = 8 := by rw [hsize]; rfl
      exact ⟨hfull, by omega⟩
  obtain ⟨hLfull, hL3⟩ := hL
  have ge : ∀ {a b : UInt64}, b ≥ a → ∀ {k : UInt64}, k ≤ a → b ≥ k := fun h1 _ h2 =>
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp h2)
      (UInt64.le_iff_toNat_le.mp h1))
  unfold others at hwalk
  by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2
  · rw [if_pos c2] at hwalk
    obtain ⟨e2, f2, n2, -, hwalk⟩ := hwalk
    have b2' := follows_bounds f2 hLfull (by omega)
    by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3
    · rw [if_pos c3] at hwalk
      obtain ⟨e3, f3, n3, -, hwalk⟩ := hwalk
      obtain ⟨k2, g2a, g2b⟩ := names_next n2 f3 y2 (by omega)
      by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4
      · rw [if_pos c4] at hwalk
        obtain ⟨e4, f4, n4, -, -⟩ := hwalk
        obtain ⟨k3, g3a, g3b⟩ := names_next n3 f4 y3 (by omega)
        have k4 : sp.t4 = e4 ∨ sp.t4 = c.buyer := by
          rcases n4 with ⟨-, h⟩ | ⟨-, h⟩
          · exact Or.inl h
          · exact Or.inr h
        rcases k2 with ⟨r2, -⟩ | ⟨r2, -⟩ <;> rcases k3 with ⟨r3, -⟩ | ⟨r3, -⟩ <;>
          rcases k4 with r4 | r4 <;>
          simp only [r2, r3, r4, ne_eq, not_true_eq_false, false_imp_iff, true_and, and_true] <;> omega
      · rw [if_neg c4] at hwalk
        have k3 : sp.t3 = e3 ∨ sp.t3 = c.buyer := by
          rcases n3 with ⟨-, h⟩ | ⟨-, h⟩
          · exact Or.inl h
          · exact Or.inr h
        have r4 := u4 c4
        rcases k2 with ⟨r2, -⟩ | ⟨r2, -⟩ <;> rcases k3 with r3 | r3 <;>
          simp only [r2, r3, r4, ne_eq, not_true_eq_false, false_imp_iff, true_and, and_true] <;> omega
    · rw [if_neg c3] at hwalk
      have k2 : sp.t2 = e2 ∨ sp.t2 = c.buyer := by
        rcases n2 with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
      have r3 := u3 c3
      have r4 := u4 (fun h => c3 (ge h (by decide)))
      rcases k2 with r2 | r2 <;>
        simp only [r2, r3, r4, ne_eq, not_true_eq_false, false_imp_iff, true_and, and_true] <;> omega
  · have r2 := u2 c2
    have r3 := u3 (fun h => c2 (ge h (by decide)))
    have r4 := u4 (fun h => c2 (ge h (by decide)))
    simp only [r2, r3, r4, ne_eq, not_true_eq_false, false_imp_iff, true_and]

/-- The entry after one whose 88 bytes of header are the same in two states is the same in both. -/
theorem follows_of_frame {s t : SvmState} {A N : AccountView} {lo : Nat}
    (hfr : ∀ y : UInt64, lo ≤ y.toNat → t.mem y = s.mem y) (hA : lo ≤ A.toNat)
    (hnw : A.toNat + 88 ≤ 2 ^ 64) : Follows t A N ↔ Follows s A N := by
  have e0 : t.mem A = s.mem A := hfr A hA
  have e1 : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    readU64_congr (by aw) fun y hy _ => hfr y (by revert hy; aw)
  unfold Follows
  rw [AccountView.nextCursor_exact, AccountView.nextCursor_exact, e0, e1]
  constructor
  · intro h
    injection h with h1 _
    rw [h1]
  · intro h
    injection h with h1 _
    rw [h1]

/-- **Two walks of the other treasuries from the same entry, in states the same above the buyer's
entry, are the same walk**, when the one in `s` is of entries whose data is no longer than 10 MiB and
stays clear of `2^64`: each step reads only entries above the buyer's, so each finds the same entry
and the same account. -/
theorem walk_agree {s t : SvmState} {c : ClaimAccounts}
    (hfr : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y) :
    ∀ (l l0 : List (UInt64 × AccountView)) (prev : AccountView),
      l.map Prod.fst = l0.map Prod.fst →
      (∀ p ∈ l, lenOf s p.2 ≤ 10485760) →
      c.buyer.toNat ≤ prev.toNat → prev.toNat + (l.length + 1) * 10496103 < 2 ^ 64 →
      (Full s prev → lenOf s prev ≤ 10485760) →
      Walk s c prev l → Walk t c prev l0 → l = l0 := by
  intro l
  induction l with
  | nil =>
    intro l0 prev hmap _ _ _ _ _ _
    cases l0 with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons p rest ih =>
    intro l0 prev hmap hsz hb hnw hfull hw hw0
    cases l0 with
    | nil => simp at hmap
    | cons p0 rest0 =>
      obtain ⟨off, tt⟩ := p
      obtain ⟨off0, tt0⟩ := p0
      simp only [List.map_cons, List.cons.injEq] at hmap
      obtain ⟨rfl, hmap⟩ := hmap
      obtain ⟨e, hf, hn, -, hw⟩ := hw
      obtain ⟨e0, hf0, hn0, -, hw0⟩ := hw0
      simp only [List.length_cons] at hnw
      have hpf : Follows s prev e0 := (follows_of_frame hfr hb (by omega)).mp hf0
      obtain rfl := hf.unique hpf
      have htt := hsz (off, tt) (by simp)
      simp only at htt
      -- where `e` is: past `prev`, within 10 MiB and a little of it
      have hpos : prev.toNat + 8 ≤ e.toNat ∧ e.toNat ≤ prev.toNat + 10496103 := by
        by_cases hpfull : Full s prev
        · have := follows_bounds hf hpfull (by have := hfull hpfull; omega)
          have := hfull hpfull
          omega
        · have hm : s.mem prev ≠ ABI.nonDupMarker := hpfull
          unfold Follows at hf
          rw [AccountView.nextCursor_exact, ite_eq_right hm] at hf
          injection hf with he _
          rw [← he]
          have := prev.toNat_lt
          constructor <;> aw
      have hme : t.mem e = s.mem e := hfr e (by omega)
      -- the same account, named the same way
      have htt0 : tt0 = tt ∧ (Full s e → lenOf s e ≤ 10485760) := by
        rcases hn with ⟨hfe, rfl⟩ | ⟨hre, rfl⟩ <;> rcases hn0 with ⟨hfe0, rfl⟩ | ⟨hre0, rfl⟩
        · exact ⟨rfl, fun _ => htt⟩
        · exact absurd (hfe.symm.trans (hme.symm.trans hre0.1)) (by decide)
        · exact absurd (hre.1.symm.trans (hme.symm.trans hfe0)) (by decide)
        · exact ⟨rfl, fun hfe => absurd (hfe.symm.trans hre.1) (by decide)⟩
      obtain ⟨rfl, hfe⟩ := htt0
      rw [ih rest0 e hmap (fun q hq => hsz q (List.mem_cons_of_mem _ hq)) (by omega) (by omega) hfe
        hw hw0]

/-- The other treasuries' places, as a claim's walk has them, are the same whatever they hold. -/
theorem others_offsets (count : UInt64) (sp sp0 : Splits) :
    (others count sp).map Prod.fst = (others count sp0).map Prod.fst := by
  unfold others
  by_cases c2 : count ≥ 2 <;> by_cases c3 : count ≥ 3 <;> by_cases c4 : count ≥ 4 <;>
    simp [c2, c3, c4]

/-- **The other treasuries a claim's run finds are those its checks describe.** A claim checks its
other treasuries (`splitAccounts`) after it has asked the time, checked its allowlist and its
receipt, which write to the stack; so its run finds them in a state `t` that is the state `s` it began
in above the buyer's entry, not `s` itself. In two such states, from the same entry, walks that find
treasuries recorded at the same offsets find the same accounts, when the one in `s` is of entries of no
more than 10 MiB of data, low in the address space (`walk_agree`): here, a drop's count says how many,
and those that are not walked are the buyer in both. -/
theorem SplitFrom.agree {s t : SvmState} {c : ClaimAccounts} {last : AccountView} {count : UInt64}
    {sp sp0 : Splits} (h : SplitFrom s c last count sp) (h0 : SplitFrom t c last count sp0)
    (hfr : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y)
    (hsz : lenOf s sp.t2 ≤ 10485760 ∧ lenOf s sp.t3 ≤ 10485760 ∧ lenOf s sp.t4 ≤ 10485760)
    (hb : c.buyer.toNat ≤ last.toNat) (hnw : last.toNat + 4 * 10496103 < 2 ^ 64)
    (hfull : Full s last → lenOf s last ≤ 10485760) : sp0 = sp := by
  have hsz' : ∀ p ∈ others count sp, lenOf s p.2 ≤ 10485760 := by
    intro p hp
    have hp' : p = (offTreasury2, sp.t2) ∨ p = (offTreasury3, sp.t3) ∨ p = (offTreasury4, sp.t4) := by
      unfold others at hp
      by_cases c2 : count ≥ 2 <;> by_cases c3 : count ≥ 3 <;> by_cases c4 : count ≥ 4 <;>
        simp [c2, c3, c4] at hp <;> (rcases hp with h | h | h <;> simp [h])
    rcases hp' with rfl | rfl | rfl
    · exact hsz.1
    · exact hsz.2.1
    · exact hsz.2.2
  have hlen : (others count sp).length ≤ 3 := by
    unfold others
    by_cases c2 : count ≥ 2 <;> by_cases c3 : count ≥ 3 <;> by_cases c4 : count ≥ 4 <;>
      simp [c2, c3, c4]
  have hb' : last.toNat + ((others count sp).length + 1) * 10496103 < 2 ^ 64 := by
    generalize (others count sp).length = L at hlen ⊢
    have h4 : (L + 1) * 10496103 ≤ 4 * 10496103 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h4 _) hnw
  have e := walk_agree hfr (others count sp) (others count sp0) last (others_offsets count sp sp0)
    hsz' hb hb' hfull h.walk h0.walk
  obtain ⟨t2, t3, t4⟩ := sp
  obtain ⟨u2, u3, u4⟩ := sp0
  have g2 := h.t2
  have g3 := h.t3
  have g4 := h.t4
  have k2 := h0.t2
  have k3 := h0.t3
  have k4 := h0.t4
  simp only at g2 g3 g4 k2 k3 k4
  unfold others at e
  by_cases c2 : count ≥ 2
  · by_cases c3 : count ≥ 3
    · by_cases c4 : count ≥ 4
      · simp only [c2, c3, c4, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        rfl
      · simp only [c2, c3, c4, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [g4 c4, k4 c4]
    · simp only [c2, c3, ↓reduceIte, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at e
      obtain rfl := e
      have c4 : ¬ count ≥ 4 := fun h4 => c3 (UInt64.le_iff_toNat_le.mpr
        (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h4)))
      rw [g3 c3, k3 c3, g4 c4, k4 c4]
  · have c3 : ¬ count ≥ 3 := fun h3 => c2 (UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h3)))
    have c4 : ¬ count ≥ 4 := fun h4 => c2 (UInt64.le_iff_toNat_le.mpr
      (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h4)))
    rw [g2 c2, k2 c2, g3 c3, k3 c3, g4 c4, k4 c4]

/-- **The treasury is the buyer exactly when the fourth entry is a reference back to the first.** On
the machine a claim runs on (`Setting`), of the accounts a claim's checks found: `c.treasury` and
`c.buyer` are the same account if and only if the entry after the authority's is not a full entry
but the 8 bytes Solana writes for an account named a second time, marked 0, the place of the buyer
(`Repeats`), with the collection's entry beginning 8 bytes after it. Otherwise the treasury's is a
full entry of its own (`ClaimChecked.paid`).

`ClaimChecked` alone says this but for one thing: that the treasury's own entry, when it has one, is
not at the buyer's address. That is where `Setting` comes in. Entries follow one another upwards in
the input, and on that machine the addresses do not wrap around `2^64`. -/
theorem own_iff_repeats {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hs : Setting s c sp) :
    c.treasury = c.buyer ↔ ∃ fourth : AccountView,
      Follows s c.auth fourth ∧ Repeats s fourth 0 ∧ c.collection = fourth + 8 := by
  constructor
  · intro hown
    rcases hc.treasury with ⟨f3, -, -⟩ | ⟨-, h⟩
    · exfalso
      have z1 := hs.sizes c.buyer (by simp)
      have z3 := hs.sizes c.auth (by simp)
      have z2 : lenOf s c.drop = 560 := by rw [hc.open_drop.size]; rfl
      have hlow := hs.low
      have b1 := follows_bounds hc.drop.1 hc.buyer.2 (by omega)
      have b2 := follows_bounds hc.auth.1 hc.drop.2 (by omega)
      have b3 := follows_bounds f3 hc.auth.2 (by omega)
      rw [hown] at b3
      omega
    · exact h
  · rintro ⟨fourth, f3, hrep, -⟩
    rcases hc.treasury with ⟨f3', hfull, -⟩ | ⟨h, -⟩
    · have e : c.treasury = fourth := f3'.unique f3
      rw [e] at hfull
      exact absurd (hfull.symm.trans hrep.1) (by decide)
    · exact h

/-- The entry that follows Metaplex Core's in the input, which is the buyer's receipt when a claim has
one, begins past all eight accounts, and low in the address space. -/
theorem receipt_above {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) {receipt : AccountView}
    (hf : Follows s (fixedEntry s c) receipt) :
    c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ receipt.toNat ∧ receipt.toNat < 2 ^ 50 + 10485760 := by
  have hl := (layout_low hc hsp hs).2.1
  obtain ⟨fF, fC, fL, fH, -, -⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hl
  have b := follows_bounds hf fF (by omega)
  omega

/-- The layout is the same in a state that differs only below the accounts. -/
theorem Layout.of_frame {s t : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp)
    (hfr : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → t.mem x = s.mem x) : Layout t c sp := by
  have l9 := L.sysAfter
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, m2, m3, m4, m23, m24, m34, -⟩ := L
  have hlen : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A h1 h2
    exact readU64_congr (by aw) fun y hy1 _ => hfr y (by revert hy1; aw)
  have e1 := hlen c.buyer (by omega) (by omega)
  have e3 := hlen c.auth (by omega) (by omega)
  have e4 := hlen c.treasury (by omega) (by omega)
  have e5 := hlen c.collection (by omega) (by omega)
  have e6 := hlen c.asset (by omega) (by omega)
  have e7 := hlen c.sysProg (by omega) (by omega)
  have e8 := hlen c.coreProg (by omega) (by omega)
  have q2 : sp.t2.toNat ≠ c.buyer.toNat →
      t.readU64 (sp.t2 + ABI.accDataLenOffset) = s.readU64 (sp.t2 + ABI.accDataLenOffset) :=
    fun h => hlen sp.t2 (by omega) (by omega)
  have q3 : sp.t3.toNat ≠ c.buyer.toNat →
      t.readU64 (sp.t3 + ABI.accDataLenOffset) = s.readU64 (sp.t3 + ABI.accDataLenOffset) :=
    fun h => hlen sp.t3 (by omega) (by omega)
  have q4 : sp.t4.toNat ≠ c.buyer.toNat →
      t.readU64 (sp.t4 + ABI.accDataLenOffset) = s.readU64 (sp.t4 + ABI.accDataLenOffset) :=
    fun h => hlen sp.t4 (by omega) (by omega)
  have z : ∀ A ∈ [sp.t2, sp.t3, sp.t4], (A.toNat ≠ c.buyer.toNat →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset)) →
      (t.readU64 (A + ABI.accDataLenOffset)).toNat = (s.readU64 (A + ABI.accDataLenOffset)).toNat := by
    intro A _ hq
    by_cases hb : A.toNat = c.buyer.toNat
    · have : A = c.buyer := UInt64.toNat_inj.mp hb
      rw [this, e1]
    · rw [hq hb]
  have z2 := z sp.t2 (by simp) q2
  have z3 := z sp.t3 (by simp) q3
  have z4 := z sp.t4 (by simp) q4
  have l6' : c.asset.toNat + lenOf t c.asset + 10336 ≤ c.sysProg.toNat ∨
      (c.collection.toNat + lenOf t c.collection + 10336 ≤ c.sysProg.toNat ∧
        c.coreProg.toNat + lenOf t c.coreProg + 10336 ≤ c.asset.toNat ∧
        c.asset.toNat + lenOf t c.asset + 10336 ≤ 2 ^ 64 ∧
        sp.t2.toNat + lenOf t sp.t2 + 10336 ≤ c.asset.toNat ∧
        sp.t3.toNat + lenOf t sp.t3 + 10336 ≤ c.asset.toNat ∧
        sp.t4.toNat + lenOf t sp.t4 + 10336 ≤ c.asset.toNat) := by
    rw [e5, e6, e8, z2, z3, z4]; exact l6
  refine ⟨by rw [e1]; exact l1, l2, by rw [e3, e4]; exact l3, by rw [e3]; exact l4,
    by rw [e5]; exact l5, l6', by rw [e7]; exact l7, by rw [e8]; exact l8,
    ?_, ?_, ?_, fun h2 h3 => by rw [q2 h2]; exact m23 h2 h3, fun h2 h4 => by rw [q2 h2]; exact m24 h2 h4,
    fun h3 h4 => by rw [q3 h3]; exact m34 h3 h4, by rw [e5]; exact l9⟩
  · rcases m2 with h | h
    · exact Or.inl h
    · by_cases hb : sp.t2.toNat = c.buyer.toNat
      · exact Or.inl hb
      · rw [e8, q2 hb]; exact Or.inr h
  · rcases m3 with h | h
    · exact Or.inl h
    · by_cases hb : sp.t3.toNat = c.buyer.toNat
      · exact Or.inl hb
      · rw [e8, q3 hb]; exact Or.inr h
  · rcases m4 with h | h
    · exact Or.inl h
    · by_cases hb : sp.t4.toNat = c.buyer.toNat
      · exact Or.inl hb
      · rw [e8, q4 hb]; exact Or.inr h

/-- So a byte of the drop's data is clear of each of the six accounts Core is given. -/
theorem Layout.clear {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) {n : Nat}
    (hstack : n ≤ c.buyer.toNat) {x : UInt64} (hx1 : c.drop.toNat + 88 ≤ x.toNat)
    (hx2 : x.toNat < c.drop.toNat + 648) :
    ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], Clear s 0 n A x := by
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, -⟩ := L
  intro A hA
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩

/-- And so is a byte of one of the drop's other treasuries' lamports, when that treasury is not the
buyer: they come after all eight accounts. -/
theorem Layout.clear_other {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp)
    {n : Nat} (hstack : n ≤ c.buyer.toNat) {A x : UInt64} (hA : A ∈ [sp.t2, sp.t3, sp.t4])
    (hne : A.toNat ≠ c.buyer.toNat) (hx1 : A.toNat + 72 ≤ x.toNat) (hx2 : x.toNat < A.toNat + 80) :
    ∀ B ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], Clear s 0 n B x := by
  have l6 := L.sysAfter
  have la := L.asset_fits
  have l6x := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  have hA' : c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ A.toNat ∧
      A.toNat + lenOf s A + 10336 ≤ 2 ^ 64 ∧
      (A.toNat + lenOf s A + 10336 ≤ c.asset.toNat ∨
        c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl
    · rcases m2 with h | h
      · exact absurd h hne
      · rcases l6x with h6 | ⟨-, -, -, h6, -⟩
        · exact ⟨h.1, h.2, Or.inr h6⟩
        · exact ⟨h.1, h.2, Or.inl h6⟩
    · rcases m3 with h | h
      · exact absurd h hne
      · rcases l6x with h6 | ⟨-, -, -, -, h6, -⟩
        · exact ⟨h.1, h.2, Or.inr h6⟩
        · exact ⟨h.1, h.2, Or.inl h6⟩
    · rcases m4 with h | h
      · exact absurd h hne
      · rcases l6x with h6 | ⟨-, -, -, -, -, h6⟩
        · exact ⟨h.1, h.2, Or.inr h6⟩
        · exact ⟨h.1, h.2, Or.inl h6⟩
  clear l6x
  intro B hB
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩

theorem dataPtr_toNat {A : AccountView} (h : A.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr A).toNat = A.toNat + 88 := by
  show (A + 88).toNat = _
  aw

/-- Minting keeps the drop, in any state where the accounts are laid out as a claim's are and the
stack is below them with room. -/
theorem mint_keeps_drop_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number : UInt64}
    {s s' : SvmState}
    (h : mint c pp number s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop)) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 → s'.mem x = s.mem x := by
  intro x hx1 hx2
  have l1 := L.drop
  have l2 := L.auth
  have h3 := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  rw [hd] at hx1 hx2
  exact mint_keeps h hpp hl (by omega) (by omega) x (by omega)
    (L.clear hstack (by omega) (by omega))

/-- A free `payAndMint` with nothing at the asset's address keeps the drop, in any state where the
accounts are laid out as a claim's are and the stack is below them with room. -/
theorem payAndMint_free_keeps_drop_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number 0 s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hnone : s.readU64 (c.asset + ABI.accLamportsOffset) = 0) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 → s'.mem x = s.mem x := by
  rw [payAndMint_free_eq_mint hnone] at h
  exact mint_keeps_drop_of_layout h hpp L hroom hstack hl

/-- **A free claim with nothing at the asset's address keeps the drop.** At a price of 0, and with no
lamports at the new asset's address, a claim pays nothing, sweeps nothing and makes one call, to
Metaplex Core. Whatever Core does, every byte of the drop's data is after it as it was before. (With
lamports at the asset's address a free claim calls the System program too, to send them to the buyer:
that is `payAndMint_keeps_drop`, which goes by lean-svm's model of the System program.) -/
theorem payAndMint_free_keeps_drop {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {pp : Pictures} {number : UInt64} {s s' : SvmState} (h : payAndMint c sp pp number 0 s = .ok () s') (hpp : pp.count = 0)
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hnone : s.readU64 (c.asset + ABI.accLamportsOffset) = 0) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 → s'.mem x = s.mem x := by
  have h1 := hs.room
  exact payAndMint_free_keeps_drop_of_layout h hpp (layout hc hsp hs) (by omega) hs.stack hl hnone

/-! ## The payment -/

/-- The System program is modelled as lean-svm models it: a call to the program whose address is
all zeros does what `defaultCpiHandler` says. Nothing is assumed of any other program. -/
def SystemModelled (s : SvmState) : Prop :=
  ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation),
    memReadU64 mem inv.progKeyPtr = 0 → memReadU64 mem (inv.progKeyPtr + 8) = 0 →
    memReadU64 mem (inv.progKeyPtr + 16) = 0 → memReadU64 mem (inv.progKeyPtr + 24) = 0 →
    s.cpiHandler mem inv = defaultCpiHandler mem inv

/-- A machine can meet that whatever its other programs do: here they do `other`, anything at all.
(lean-svm's own `defaultCpiHandler` refuses every call to a program it does not know, Metaplex Core
among them, so on a machine with exactly that handler no claim would go through.) -/
theorem systemModelled_with (s : SvmState)
    (other : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)) :
    SystemModelled { s with cpiHandler := fun mem inv =>
      if (memReadU64 mem inv.progKeyPtr = 0 ∧ memReadU64 mem (inv.progKeyPtr + 8) = 0 ∧
          memReadU64 mem (inv.progKeyPtr + 16) = 0 ∧ memReadU64 mem (inv.progKeyPtr + 24) = 0)
      then defaultCpiHandler mem inv else other mem inv } := by
  intro mem inv k0 k1 k2 k3
  simp only [k0, k1, k2, k3, and_self, ite_true]

theorem memWriteU64_frame (mem : UInt64 → UInt8) (p v a : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (ha : a.toNat < p.toNat ∨ p.toNat + 8 ≤ a.toNat) : memWriteU64 mem p v a = mem a := by
  have n0 : (a == p) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; omega
  have n1 : (a == p + 1) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n2 : (a == p + 2) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n3 : (a == p + 3) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n4 : (a == p + 4) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n5 : (a == p + 5) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n6 : (a == p + 6) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  have n7 : (a == p + 7) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; revert ha; aw
  simp only [memWriteU64, memWriteU8, n0, n1, n2, n3, n4, n5, n6, n7, Bool.false_eq_true, ite_false]

/-- A call that succeeds leaves each byte either as it was or as the callee proposed. -/
theorem sysInvoke_zero {ix infos n sp sl : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ix infos n sp sl s = .ok 0 s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ a : UInt64, s'.mem a = s.mem a ∨
      s'.mem a = (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).2 a := by
  unfold sysInvokeSignedC at h
  split at h
  · injection h with h1 h2
    exact absurd h1 (by decide)
  · dsimp only at h
    split at h
    · next hne =>
      injection h with h1 h2
      rw [h1] at hne
      exact absurd hne (by decide)
    · cases h
      refine ⟨rfl, rfl, fun a => ?_⟩
      dsimp only
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- What lean-svm's System program does on a transfer (instruction 2): it fails, or it changes the
lamports of the first two accounts it was given and nothing else. -/
theorem defaultCpiHandler_transfer (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (k0 : memReadU64 mem inv.progKeyPtr = 0) (k1 : memReadU64 mem (inv.progKeyPtr + 8) = 0)
    (k2 : memReadU64 mem (inv.progKeyPtr + 16) = 0) (k3 : memReadU64 mem (inv.progKeyPtr + 24) = 0)
    (hop : memReadU32 mem inv.dataPtr = 2) (hinfos : inv.infos = src :: dst :: rest)
    (hs : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64) (hd : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (a : UInt64) (ha1 : a.toNat < src.lamportsPtr.toNat ∨ src.lamportsPtr.toNat + 8 ≤ a.toNat)
    (ha2 : a.toNat < dst.lamportsPtr.toNat ∨ dst.lamportsPtr.toNat + 8 ≤ a.toNat) :
    (defaultCpiHandler mem inv).2 a = mem a := by
  have z : ((0 : UInt64) ||| 0 ||| 0 ||| 0 == 0) = true := by decide
  unfold defaultCpiHandler
  simp only [k0, k1, k2, k3, hop, hinfos, z, beq_self_eq_true, ite_true]
  repeat' split
  all_goals first
    | rfl
    | (show memWriteU64 _ _ _ a = mem a
       rw [memWriteU64_frame _ _ _ _ hd ha2, memWriteU64_frame _ _ _ _ hs ha1])

/-- What lean-svm's System program does on a transfer (instruction 2) that it lets through: the payer
was given as writable, and the lamports of the payer are made less by the amount, then those of the
payee are written. -/
theorem defaultCpiHandler_transfer_ok (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (k0 : memReadU64 mem inv.progKeyPtr = 0) (k1 : memReadU64 mem (inv.progKeyPtr + 8) = 0)
    (k2 : memReadU64 mem (inv.progKeyPtr + 16) = 0) (k3 : memReadU64 mem (inv.progKeyPtr + 24) = 0)
    (hop : memReadU32 mem inv.dataPtr = 2) (hinfos : inv.infos = src :: dst :: rest)
    (hrc : (defaultCpiHandler mem inv).1 = 0) :
    src.isWritable = true ∧ ∃ v : UInt64, (defaultCpiHandler mem inv).2 =
      memWriteU64 (memWriteU64 mem src.lamportsPtr
        (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr v := by
  have z : ((0 : UInt64) ||| 0 ||| 0 ||| 0 == 0) = true := by decide
  unfold defaultCpiHandler at hrc ⊢
  simp only [k0, k1, k2, k3, hop, hinfos, z, beq_self_eq_true, ite_true] at hrc ⊢
  revert hrc
  repeat' split
  all_goals first
    | (intro hrc; exact absurd (show (1 : UInt64) = 0 from hrc) (by decide))
    | (intro _
       refine ⟨?_, _, rfl⟩
       rename_i hw _ _ _
       cases hs : src.isWritable
       · simp [hs] at hw
       · rfl)

/-- A call that succeeds leaves each byte the callee may write as the callee proposed, and the callee
answered 0. -/
theorem sysInvoke_commit {ix infos n sp sl : UInt64} {s s' : SvmState}
    (h : sysInvokeSignedC ix infos n sp sl s = .ok 0 s') :
    (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).1 = 0 ∧
    ∀ a : UInt64, s'.mem a =
      if cpiAddrWritable (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).2
          (decodeCpiInvocation s.mem ix infos n sp sl).infos a
      then (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).2 a else s.mem a := by
  unfold sysInvokeSignedC at h
  split at h
  · injection h with h1 h2
    exact absurd h1 (by decide)
  · dsimp only at h
    split at h
    · next hne =>
      injection h with h1 h2
      rw [h1] at hne
      exact absurd hne (by decide)
    · next hne =>
      cases h
      exact ⟨by simpa using hne, fun a => rfl⟩

/-- A callee given an account as writable may write the account's lamports. -/
theorem cpiAccountWritable_lamports (pm : UInt64 → UInt8) (info : CpiAccountInfo) (x : UInt64)
    (hw : info.isWritable = true) (h1 : info.lamportsPtr.toNat ≤ x.toNat)
    (h2 : x.toNat < info.lamportsPtr.toNat + 8) : cpiAccountWritable pm info x = true := by
  have hlt : x - info.lamportsPtr < 8 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]
    show _ < 8
    omega
  unfold cpiAccountWritable
  simp only [hw, hlt, Bool.not_true, Bool.false_eq_true, ite_false, decide_true, Bool.true_or]

/-- The eight bytes a zero is written to are zeros. -/
theorem memWriteU64_zero (mem : UInt64 → UInt8) (p a : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat < p.toNat + 8) : memWriteU64 mem p 0 a = 0 := by
  simp only [memWriteU64, memWriteU8]
  repeat' split
  all_goals first
    | rfl
    | (exfalso
       simp only [beq_iff_eq] at *
       have hc : a.toNat = p.toNat ∨ a.toNat = p.toNat + 1 ∨ a.toNat = p.toNat + 2 ∨
           a.toNat = p.toNat + 3 ∨ a.toNat = p.toNat + 4 ∨ a.toNat = p.toNat + 5 ∨
           a.toNat = p.toNat + 6 ∨ a.toNat = p.toNat + 7 := by omega
       rcases hc with h | h | h | h | h | h | h | h
       · exact absurd (UInt64.toNat_inj.mp h : a = p) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 1) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 2) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 3) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 4) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 5) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 6) ‹_›
       · exact absurd (UInt64.toNat_inj.mp (by rw [h]; aw) : a = p + 7) ‹_›)

/-- A 64-bit word whose eight bytes are zeros is zero. -/
theorem readU64_zero {s : SvmState} {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → s.mem x = 0) : s.readU64 a = 0 := by
  rw [readU64_congr (t := { s with mem := fun _ => 0 }) ha h]
  simp only [SvmState.readU64, SvmState.readU32]
  decide

/-- What `systemTransfer` from `src` to `dst` has done in `t`, where it makes its call: taken the 200
bytes of stack at `buf`, and written only there. What it wrote is a call to the program whose account
is `sysProg`, with instruction 2 (a transfer) of `lamports`, and the two accounts, each with where its
lamports are. -/
structure TransferCall (s t : SvmState) (buf sysProg src dst lamports : UInt64) : Prop where
  took : buf.toNat + 200 = s.stackSp.toNat
  sp : t.stackSp = buf
  handler : t.cpiHandler = s.cpiHandler
  frame : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 200 ≤ x.toNat) → t.mem x = s.mem x
  prog : t.readU64 buf = AccountView.keyPtr sysProg
  data : t.readU64 (buf + 24) = buf + 184
  op : t.readU32 (buf + 184) = 2
  amount : t.readU64 (buf + 184 + 4) = lamports
  payer : t.readU64 (buf + 72 + 8) = src + 72
  payee : t.readU64 (buf + 72 + 56 + 8) = dst + 72

/-- `systemTransfer`, up to its call, which answered 0. Nothing is assumed of the program called. -/
theorem systemTransfer_call {sysProg src dst lamports : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst lamports s = .ok () s') (hsp : 200 ≤ s.stackSp.toNat) :
    ∃ (t : SvmState) (buf : UInt64), TransferCall s t buf sysProg src dst lamports ∧
      sysInvokeSignedC buf (buf + 72) 2 0 0 t = .ok 0 s' := by
  unfold systemTransfer at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 200) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 200 ≤ 2 ^ 64 := by omega
  obtain ⟨_, t1, w1, h⟩ := bind_ok h
  obtain ⟨_, t2, w2, h⟩ := bind_ok h
  obtain ⟨_, t3, m1, h⟩ := bind_ok h
  obtain ⟨_, t4, m2, h⟩ := bind_ok h
  obtain ⟨_, t5, i0, h⟩ := bind_ok h
  obtain ⟨_, t6, i1, h⟩ := bind_ok h
  obtain ⟨_, t7, wi, h⟩ := bind_ok h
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
  obtain ⟨X6, rk, rd⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
  clear m1 m2 i0 i1 wi
  -- what the call is given
  replace I0 := (I0.push X5 (by omega) (by omega)).push X6 (by omega) (by omega)
  replace I1 := I1.push X6 (by omega) (by omega)
  have hop : t7.readU32 (buf + 184 + 0) = 2 :=
    (X6.readU32 (by aw) (by aw)).trans <| (X5.readU32 (by aw) (by aw)).trans <|
      (X4.readU32 (by aw) (by aw)).trans <| (X3.readU32 (by aw) (by aw)).trans <|
      (X2.readU32 (by aw) (by aw)).trans (storeU32_read w1 (by aw))
  have hamt : t7.readU64 (buf + 184 + 4) = lamports :=
    (X6.readU64 (by aw) (by aw)).trans <| (X5.readU64 (by aw) (by aw)).trans <|
      (X4.readU64 (by aw) (by aw)).trans <| (X3.readU64 (by aw) (by aw)).trans
      (storeU64_read w2 (by aw))
  have R : Touch s1 t7 buf.toNat (buf.toNat + 200) :=
    (((((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))).trans (X4.mono (by omega) (by omega))).trans
      (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))
  clear X1 X2 X3 X4 X5 X6 w1 w2
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  have e184 : buf + 184 + 0 = buf + 184 := UInt64.add_zero _
  rw [e0] at rk
  rw [e184] at hop
  exact ⟨t7, buf, ⟨hb, R.sp.trans hsp1, R.handler.trans hh1,
    fun x hx => (R.frame x hx).trans (by rw [hmem]), rk, rd, hop, hamt, I0.lamports, I1.lamports⟩,
    hinv⟩

/-- With the System program as lean-svm models it, the call `systemTransfer` makes is answered as
`defaultCpiHandler` says a call to the program whose address is all zeros is. -/
theorem TransferCall.modelled {s t : SvmState} {buf sysProg src dst lamports : UInt64}
    (C : TransferCall s t buf sysProg src dst lamports)
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64) :
    memReadU64 t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr = 0 ∧
    memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr + 8) = 0 ∧
    memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr + 16) = 0 ∧
    memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr + 24) = 0 ∧
    t.cpiHandler t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0)
      = defaultCpiHandler t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0) := by
  obtain ⟨z0, z1, z2, z3⟩ : s.readU64 (sysProg + 8 + 0) = 0 ∧ s.readU64 (sysProg + 8 + 8) = 0 ∧
    s.readU64 (sysProg + 8 + 16) = 0 ∧ s.readU64 (sysProg + 8 + 24) = 0 := hsys
  have hb := C.took
  have hkw : ∀ j : UInt64, j.toNat ≤ 24 → s.readU64 (sysProg + 8 + j) = 0 →
      t.readU64 (sysProg + 8 + j) = 0 := by
    intro j hj hz
    rw [← hz]
    exact readU64_congr (by aw) fun x h1 _ => C.frame x (by right; revert h1; aw)
  have hpk : (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr = sysProg + 8 := C.prog
  have k0 : memReadU64 t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr = 0 := by
    rw [hpk, ← UInt64.add_zero (sysProg + 8)]; exact hkw 0 (by decide) z0
  have k1 : memReadU64 t.mem
      ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr + 8) = 0 := by
    rw [hpk]; exact hkw 8 (by decide) z1
  have k2 : memReadU64 t.mem
      ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr + 16) = 0 := by
    rw [hpk]; exact hkw 16 (by decide) z2
  have k3 : memReadU64 t.mem
      ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).progKeyPtr + 24) = 0 := by
    rw [hpk]; exact hkw 24 (by decide) z3
  refine ⟨k0, k1, k2, k3, ?_⟩
  rw [C.handler]
  exact hmodel _ _ k0 k1 k2 k3

/-- **A transfer changes two balances and its own stack.** With the System program as lean-svm
models it, a transfer that goes through (the payment, or the sweep) leaves every byte as it was but
the 200 bytes of stack it takes and the lamports of the two accounts, payer and payee. It does not
give those 200 bytes back: the stack pointer is 200 lower after it. -/
theorem systemTransfer_run {sysProg src dst lamports : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst lamports s = .ok () s')
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hsp : 200 ≤ s.stackSp.toNat)
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64)
    (hsrc : src.toNat + 80 ≤ 2 ^ 64) (hdst : dst.toNat + 80 ≤ 2 ^ 64) :
    s'.stackSp.toNat + 200 = s.stackSp.toNat ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 200 ∨ s.stackSp.toNat ≤ x.toNat) →
      (x.toNat < src.toNat + 72 ∨ src.toNat + 80 ≤ x.toNat) →
      (x.toNat < dst.toNat + 72 ∨ dst.toNat + 80 ≤ x.toNat) → s'.mem x = s.mem x := by
  obtain ⟨t, buf, C, hinv⟩ := systemTransfer_call h hsp
  obtain ⟨k0, k1, k2, k3, hdef⟩ := C.modelled hmodel hsys hkey
  have hb := C.took
  obtain ⟨hsp8, -, hmem8⟩ := sysInvoke_zero hinv
  refine ⟨by rw [hsp8, C.sp]; exact hb, fun x hx hx1 hx2 => ?_⟩
  have hpre : t.mem x = s.mem x := C.frame x (by omega)
  rcases hmem8 x with hm | hm
  · exact hm.trans hpre
  · rw [hm, hdef]
    have hdp : (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).dataPtr = buf + 184 := C.data
    have hl0 : (infoOf t.mem (buf + 72)).lamportsPtr = src + 72 := C.payer
    have hl1 : (infoOf t.mem (buf + 72 + 56)).lamportsPtr = dst + 72 := C.payee
    refine (defaultCpiHandler_transfer t.mem _ (infoOf t.mem (buf + 72))
      (infoOf t.mem (buf + 72 + 56)) [] k0 k1 k2 k3 (by rw [hdp]; exact C.op) rfl
      (by rw [hl0]; aw) (by rw [hl1]; aw) x (by rw [hl0]; revert hx1; aw)
      (by rw [hl1]; revert hx2; aw)).trans hpre

/-- A transfer leaves the model of the other programs as it was. -/
theorem systemTransfer_handler {sysProg src dst lamports : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst lamports s = .ok () s') (hsp : 200 ≤ s.stackSp.toNat) :
    s'.cpiHandler = s.cpiHandler := by
  obtain ⟨t, buf, C, hinv⟩ := systemTransfer_call h hsp
  exact (sysInvoke_zero hinv).2.1.trans C.handler

/-- **A transfer of all an account holds leaves it with no lamports.** With the System program as
lean-svm models it: when the amount is what `src`'s lamports read as the transfer begins, and the
transfer goes through, they read 0 after it. The account's lamports are above the stack, and are not
the payee's. -/
theorem systemTransfer_all {sysProg src dst : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst (s.readU64 (src + ABI.accLamportsOffset)) s = .ok () s')
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hsp : 200 ≤ s.stackSp.toNat)
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64)
    (hsrc : s.stackSp.toNat ≤ src.toNat + 72 ∧ src.toNat + 80 ≤ 2 ^ 64)
    (hdst : dst.toNat + 80 ≤ 2 ^ 64)
    (hdis : src.toNat + 80 ≤ dst.toNat + 72 ∨ dst.toNat + 80 ≤ src.toNat + 72) :
    s'.readU64 (src + ABI.accLamportsOffset) = 0 := by
  obtain ⟨t, buf, C, hinv⟩ := systemTransfer_call h hsp
  obtain ⟨k0, k1, k2, k3, hdef⟩ := C.modelled hmodel hsys hkey
  have hb := C.took
  obtain ⟨hrc, hmem⟩ := sysInvoke_commit hinv
  rw [hdef] at hrc hmem
  have hdp : (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).dataPtr = buf + 184 := C.data
  have hl0 : (infoOf t.mem (buf + 72)).lamportsPtr = src + 72 := C.payer
  have hl1 : (infoOf t.mem (buf + 72 + 56)).lamportsPtr = dst + 72 := C.payee
  obtain ⟨hw, v, hprop⟩ := defaultCpiHandler_transfer_ok t.mem _ (infoOf t.mem (buf + 72))
    (infoOf t.mem (buf + 72 + 56)) [] k0 k1 k2 k3 (by rw [hdp]; exact C.op) rfl hrc
  -- the amount asked for is what the payer has as the call is made
  have hamt : memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).dataPtr + 4)
      = s.readU64 (src + 72) := by rw [hdp]; exact C.amount
  have hhas : memReadU64 t.mem (src + 72) = s.readU64 (src + 72) :=
    readU64_congr (s := t) (t := s) (by aw) fun x h1 _ => C.frame x (by right; revert h1; aw)
  rw [hl0, hl1, hamt, hhas, UInt64.sub_self] at hprop
  -- so each of the eight bytes of its lamports is written a zero
  refine readU64_zero (by show (src + 72).toNat + 8 ≤ _; aw) fun x h1 h2 => ?_
  replace h1 : src.toNat + 72 ≤ x.toNat := by revert h1; show (src + 72).toNat ≤ _ → _; aw
  replace h2 : x.toNat < src.toNat + 80 := by revert h2; show _ < (src + 72).toNat + 8 → _; aw
  have hwr : cpiAddrWritable (defaultCpiHandler t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0)).2
      (decodeCpiInvocation t.mem buf (buf + 72) 2 0 0).infos x = true := by
    show cpiAddrWritable _ (infoOf t.mem (buf + 72) :: infoOf t.mem (buf + 72 + 56) :: []) x = true
    rw [cpiAddrWritable_cons, cpiAccountWritable_lamports _ _ _ hw (by rw [hl0]; aw) (by rw [hl0]; aw)]
    rfl
  rw [hmem x, ite_eq_left hwr, hprop, memWriteU64_frame _ _ _ _ (by aw) (by aw)]
  exact memWriteU64_zero _ _ _ (by aw) (by aw) (by aw)

/-- The System program stays modelled in a state with the same model of the other programs. -/
theorem SystemModelled.of_handler {s t : SvmState} (h : SystemModelled s)
    (hh : t.cpiHandler = s.cpiHandler) : SystemModelled t :=
  fun mem inv k0 k1 k2 k3 => by rw [hh]; exact h mem inv k0 k1 k2 k3

/-- The System program's account is still the System program's in a state where the 32 bytes of its
address are as they were. -/
theorem isSystem_of_frame {s t : SvmState} {sysProg : AccountView}
    (h : IsSystem s (AccountView.keyPtr sysProg)) (hk : sysProg.toNat + 40 ≤ 2 ^ 64)
    (hfr : ∀ x : UInt64, sysProg.toNat + 8 ≤ x.toNat → x.toNat < sysProg.toNat + 40 →
      t.mem x = s.mem x) : IsSystem t (AccountView.keyPtr sysProg) := by
  obtain ⟨z0, z1, z2, z3⟩ : s.readU64 (sysProg + 8 + 0) = 0 ∧ s.readU64 (sysProg + 8 + 8) = 0 ∧
    s.readU64 (sysProg + 8 + 16) = 0 ∧ s.readU64 (sysProg + 8 + 24) = 0 := h
  have hrd : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (sysProg + 8 + j) = s.readU64 (sysProg + 8 + j) :=
    fun j hj => readU64_congr (by aw) fun x h1 h2 => hfr x (by revert h1; aw) (by revert h2; aw)
  exact ⟨(hrd 0 (by decide)).trans z0, (hrd 8 (by decide)).trans z1, (hrd 16 (by decide)).trans z2,
    (hrd 24 (by decide)).trans z3⟩

/-! ## A claim's calls keep the drop -/

/-- **One payment changes two balances and its own stack.** With the System program as lean-svm
models it, a payment (`PayStep`) leaves every byte above the stack as it was but the lamports of the
buyer and of the treasury paid; it takes at most 200 bytes of stack; and the model of the other
programs, and the System program's account, are as they were. -/
theorem PayStep.run {c : ClaimAccounts} {A : AccountView} {a : UInt64} {t t' : SvmState}
    (h : PayStep c A a t t') (hmodel : SystemModelled t)
    (hsys : IsSystem t (AccountView.keyPtr c.sysProg)) (hsp : 200 ≤ t.stackSp.toNat)
    (hkey : t.stackSp.toNat ≤ c.sysProg.toNat + 8 ∧ c.sysProg.toNat + 40 ≤ 2 ^ 64)
    (hb : c.buyer.toNat + 80 ≤ c.sysProg.toNat + 8) (hA : A.toNat + 80 ≤ 2 ^ 64)
    (hka : A.toNat + 80 ≤ c.sysProg.toNat + 8 ∨ c.sysProg.toNat + 40 ≤ A.toNat + 72) :
    t'.stackSp.toNat ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ t'.stackSp.toNat + 200 ∧
    SystemModelled t' ∧ IsSystem t' (AccountView.keyPtr c.sysProg) ∧ t'.cpiHandler = t.cpiHandler ∧
    ∀ x : UInt64, t.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) → t'.mem x = t.mem x := by
  rcases h with ⟨-, rfl⟩ | ⟨-, -, hpay⟩
  · exact ⟨Nat.le_refl _, by omega, hmodel, hsys, rfl, fun _ _ _ _ => rfl⟩
  · obtain ⟨hsp1, hfr⟩ := systemTransfer_run hpay hmodel hsys hsp hkey (by omega) hA
    exact ⟨by omega, by omega, hmodel.of_handler (systemTransfer_handler hpay hsp),
      isSystem_of_frame hsys hkey.2 fun x h1 h2 => hfr x (by omega) (by omega) (by omega),
      systemTransfer_handler hpay hsp, fun x hx h1 h2 => hfr x (by omega) h1 h2⟩

/-- The numbers about where a claim's payees are that the payments go by: each of the four treasuries
is the buyer, or its lamports are neither the buyer's nor the asset's nor in the System program's
address, and none of them wraps around `2^64`. -/
theorem Layout.payees {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) :
    c.buyer.toNat + 80 ≤ c.sysProg.toNat + 8 ∧ c.sysProg.toNat + 40 ≤ 2 ^ 64 ∧
    (c.asset.toNat + 80 ≤ c.sysProg.toNat + 8 ∨ c.sysProg.toNat + 40 ≤ c.asset.toNat + 72) ∧
    ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4],
      A.toNat + 80 ≤ 2 ^ 64 ∧ c.buyer.toNat ≤ A.toNat ∧
      (A.toNat + 80 ≤ c.sysProg.toNat + 8 ∨ c.sysProg.toNat + 40 ≤ A.toNat + 72) ∧
      (A.toNat = c.buyer.toNat ∨ (c.buyer.toNat + 80 ≤ A.toNat + 72 ∧
        (A.toNat + 80 ≤ c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ A.toNat + 72))) := by
  have l6 := L.sysAfter
  have la := L.asset_fits
  have l6x := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  refine ⟨by omega, by omega, by omega, fun A hA => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl <;> omega

/-- The six accounts Metaplex Core is given are past the stack and clear of the lamports of the buyer,
of the drop's four treasuries and of the asset, all but their own: what a payment or the sweep writes
is not their lengths. -/
theorem Layout.six {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) :
    ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      c.buyer.toNat ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64 ∧
      (A.toNat + 88 ≤ c.buyer.toNat + 72 ∨ c.buyer.toNat ≤ A.toNat) ∧
      (A.toNat + 88 ≤ c.treasury.toNat + 72 ∨ c.treasury.toNat ≤ A.toNat) ∧
      (A.toNat + 88 ≤ sp.t2.toNat + 72 ∨ sp.t2.toNat ≤ A.toNat) ∧
      (A.toNat + 88 ≤ sp.t3.toNat + 72 ∨ sp.t3.toNat ≤ A.toNat) ∧
      (A.toNat + 88 ≤ sp.t4.toNat + 72 ∨ sp.t4.toNat ≤ A.toNat) ∧
      (A.toNat + 88 ≤ c.asset.toNat + 72 ∨ c.asset.toNat ≤ A.toNat) ∧
      A.toNat + 88 + lenOf s A + 10240 ≤ 2 ^ 64 := by
  have l6 := L.sysAfter
  have la := L.asset_fits
  have l6x := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  intro A hA
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **The four payments, one after another**, in any state where the accounts are laid out as a
claim's are, the stack is below them with room, and the System program's account is the System
program's: with the System program as lean-svm models it, they take at most 800 bytes of stack, and
above the stack they change only the lamports of the buyer and of the drop's four treasuries. -/
theorem pays_run {c : ClaimAccounts} {sp : Splits} {a1 a2 a3 a4 : UInt64}
    {s s1 s2 s3 s4 : SvmState}
    (p1 : PayStep c c.treasury a1 s s1) (p2 : PayStep c sp.t2 a2 s1 s2)
    (p3 : PayStep c sp.t3 a3 s2 s3) (p4 : PayStep c sp.t4 a4 s3 s4) (L : Layout s c sp)
    (hroom : 800 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    s4.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s4.stackSp.toNat + 800 ∧
    SystemModelled s4 ∧ IsSystem s4 (AccountView.keyPtr c.sysProg) ∧ s4.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) → s4.mem x = s.mem x := by
  obtain ⟨hb, hk, -, hP⟩ := L.payees
  have l6 := L.sysProg
  have l5 := L.asset
  have hb1 := hP c.treasury (by simp)
  have hb2 := hP sp.t2 (by simp)
  have hb3 := hP sp.t3 (by simp)
  have hb4 := hP sp.t4 (by simp)
  obtain ⟨a1s, a1l, h1s, h1h, h1m, h1f⟩ :=
    p1.run hmodel hsys (by omega) ⟨by omega, hk⟩ hb hb1.1 hb1.2.2.1
  obtain ⟨a2s, a2l, h2s, h2h, h2m, h2f⟩ :=
    p2.run h1s h1h (by omega) ⟨by omega, hk⟩ hb hb2.1 hb2.2.2.1
  obtain ⟨a3s, a3l, h3s, h3h, h3m, h3f⟩ :=
    p3.run h2s h2h (by omega) ⟨by omega, hk⟩ hb hb3.1 hb3.2.2.1
  obtain ⟨a4s, a4l, h4s, h4h, h4m, h4f⟩ :=
    p4.run h3s h3h (by omega) ⟨by omega, hk⟩ hb hb4.1 hb4.2.2.1
  refine ⟨by omega, by omega, h4s, h4h, h4m.trans (h3m.trans (h2m.trans h1m)),
    fun x hx g1 g2 g3 g4 g5 => ?_⟩
  exact (h4f x (by omega) g1 g5).trans <| (h3f x (by omega) g1 g4).trans <|
    (h2f x (by omega) g1 g3).trans (h1f x hx g1 g2)

/-- `payAndMint`, up to the minting, in any state where the accounts are laid out as a claim's are,
the stack is below them with room, and the System program's account is the System program's. With the
System program as lean-svm models it, `payAndMint` reaches the minting in a state `t` where the asset
has no lamports: there were none, or the sweep took them all. The payments and the sweep have taken at
most 1000 bytes of stack, and above the stack they have changed only the lamports of the buyer, of the
drop's four treasuries and of the asset. (A treasury that is the buyer is not paid, and is the buyer's
lamports.) -/
theorem payAndMint_to_mint {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (L : Layout s c sp)
    (hroom : 1000 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    ∃ t : SvmState, mint c pp number t = .ok () s' ∧
      t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 1000 ∧
      t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      t.cpiHandler = s.cpiHandler ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x := by
  obtain ⟨s1, s2, s3, s4, s5, p1, p2, p3, p4, hsweep, hmint⟩ := payAndMint_steps h
  obtain ⟨q1, q2, hmodel4, hsys4, hh4, hfr4⟩ := pays_run p1 p2 p3 p4 L (by omega) hstack hsys hmodel
  obtain ⟨hb, hk, ha, -⟩ := L.payees
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, -⟩ := L
  -- the sweep, if there is anything to sweep
  rcases hsweep with ⟨hz, rfl⟩ | ⟨-, hsw⟩
  · exact ⟨s4, hmint, q1, by omega, hz, hh4, fun x hx g1 g2 g3 g4 g5 _ => hfr4 x hx g1 g2 g3 g4 g5⟩
  · obtain ⟨hsp5, hfr5⟩ := systemTransfer_run hsw hmodel4 hsys4 (by omega) ⟨by omega, hk⟩ (by omega)
      (by omega)
    have hz := systemTransfer_all hsw hmodel4 hsys4 (by omega) ⟨by omega, hk⟩ (by omega)
      (by omega) (by omega)
    exact ⟨s5, hmint, by omega, by omega, hz, (systemTransfer_handler hsw (by omega)).trans hh4,
      fun x hx g1 g2 g3 g4 g5 g6 => (hfr5 x (by omega) g6 g1).trans (hfr4 x hx g1 g2 g3 g4 g5)⟩

/-- The calls keep the drop, in any state where the accounts are laid out as a claim's are, the
stack is below them with room, and the System program's account is the System program's. -/
theorem payAndMint_keeps_drop_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 → s'.mem x = s.mem x := by
  intro x hx1 hx2
  obtain ⟨t, hmint, hsp1, hsp2, -, -, hfr⟩ := payAndMint_to_mint h L (by omega) hstack hsys hmodel
  have L' := L
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  have h1 := hroom
  have h2 := hstack
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  rw [hd] at hx1 hx2
  -- the payments and the sweep changed no account's length
  have hlen : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      (A.toNat + 88 ≤ c.buyer.toNat + 72 ∨ c.buyer.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ c.treasury.toNat + 72 ∨ c.treasury.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t2.toNat + 72 ∨ sp.t2.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t3.toNat + 72 ∨ sp.t3.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t4.toNat + 72 ∨ sp.t4.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ c.asset.toNat + 72 ∨ c.asset.toNat ≤ A.toNat) →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A g1 g2 g3 g4 g5 g6 g7 g8
    exact readU64_congr (by aw) fun y hy1 hy2 =>
      hfr y (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw)
  have hx' : t.mem x = s.mem x := hfr x (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  refine (mint_keeps hmint hpp ?lengths (by omega) (by omega) x (by omega) ?clear).trans hx'
  case lengths =>
    exact hl.of_frame (hfr (c.drop + 88 + 9) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw))
      (hfr (c.drop + 88 + 10) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw))
  case clear =>
    intro A hA
    have hcl := Layout.clear L' h2 (x := x) (by omega) (by omega) A hA
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := L'.six A hA
    exact hcl.of_len (hlen A (by omega) g2 g3 g4 g5 g6 g7 g8) (Or.inl (by omega))

/-- **`payAndMint` keeps the drop.** The payments to the treasuries, the sweep of the asset's address
and the call to Metaplex Core, with the stack writes around them, leave all 560 bytes of the drop's
data as they were: for any model of Metaplex Core, and with the System program as lean-svm models
it. -/
theorem payAndMint_keeps_drop {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts} {sp : Splits} {pp : Pictures}
    {number price : UInt64} {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0)
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hmodel : SystemModelled s) :
    ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 → s'.mem x = s.mem x := by
  have h1 := hs.room
  exact payAndMint_keeps_drop_of_layout h hpp (layout hc hsp hs) (by omega) hs.stack hl hc.system hmodel

/-! ## What the sweep is for -/

/-- Metaplex Core is called with no lamports at the asset's address, in any state where the accounts
are laid out as a claim's are, the stack is below them with room, and the System program's account is
the System program's. -/
theorem payAndMint_sweeps_the_asset_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures}
    {number price : UInt64}
    {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    ∃ (t v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      t.readU64 (accs + 8) = c.asset ∧
      t.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
  obtain ⟨t0, hmint, hsp1, hsp2, hz, -, hfr⟩ := payAndMint_to_mint h L (by omega) hstack hsys hmodel
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the drop's data is as it was
  have hdrop : ∀ k : UInt64, k.toNat < 560 →
      t0.mem (c.drop + 88 + k) = s.mem (c.drop + 88 + k) :=
    fun k hk => hfr _ (by aw) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw)
  obtain ⟨u, v, accs, data, dataLen, hcall, hchk, -, -, hup, -, r1, -, -, -, -, -⟩ := mint_run hmint hpp
    (hl.of_frame (hdrop 9 (by decide)) (hdrop 10 (by decide))) (by omega) (by omega)
  have hbump : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hdrop 8 (by decide)
  rw [hbump] at hcall
  refine ⟨u, v, accs, data, dataLen, hcall, hchk, r1, ?_⟩
  rw [← hz]
  exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy _ =>
    hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw)

/-- **Metaplex Core is called with no lamports at the asset's address.** Core will not make an asset
at an address that holds lamports, and anyone can send lamports to an address; so `payAndMint` first
sends whatever is there to the buyer. With the System program as lean-svm models it, a `payAndMint`
that goes through made its call to Metaplex Core (`coreCreateSigned`) in a state `t` where the second
of the six accounts it passes is the asset, and the asset's lamports, as the program's memory has
them, are 0: whatever was at that address when the claim began.

This is about the state `coreCreateSigned` begins in. Before its call it writes only to its own 576
bytes of stack (`coreCreateSigned_keeps`), which the asset's account is not in. And it is about the
program's memory in lean-svm's machine, where the System program's transfer writes the payer's new
lamports back; what Core then does with the account is Core's. (`v` is the state the call left, and
`payAndMint` ends, in `s'`, with its check of what Core made, from `v`: `checkMinted`.) -/
theorem payAndMint_sweeps_the_asset {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {pp : Pictures}
    {number price : UInt64} {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0)
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hmodel : SystemModelled s) :
    ∃ (t v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      t.readU64 (accs + 8) = c.asset ∧
      t.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
  have h1 := hs.room
  exact payAndMint_sweeps_the_asset_of_layout h hpp (layout hc hsp hs) (by omega) hs.stack hl
    hc.system hmodel

/-- A conditional step and what follows it run the same as one with something else following it,
when what follows runs the same wherever the step can leave the machine. -/
theorem when_congr {β : Type} {b : Bool} {m : SolanaM Unit} {k k' : SolanaM β} {t : SvmState}
    (hk : b = false → k t = k' t) (hm : b = true → ∀ t', m t = .ok () t' → k t' = k' t') :
    (if b = true then (m >>= fun _ => k) else k) t = (if b = true then (m >>= fun _ => k') else k') t := by
  cases b
  · simpa using hk rfl
  · simp only [ite_true, Bind.bind, SolanaM.bind]
    cases hm' : m t with
    | ok u t' => cases u; exact hm rfl t' hm'
    | err e t' => rfl

/-- The four payments of a claim, and then `k`. -/
def paysThen (c : ClaimAccounts) (sp : Splits) (a1 a2 a3 a4 : UInt64) (k : SolanaM Unit) :
    SolanaM Unit := do
  if a1 != 0 && c.treasury != c.buyer then
    systemTransfer c.sysProg c.buyer c.treasury a1
  if a2 != 0 && sp.t2 != c.buyer then
    systemTransfer c.sysProg c.buyer sp.t2 a2
  if a3 != 0 && sp.t3 != c.buyer then
    systemTransfer c.sysProg c.buyer sp.t3 a3
  if a4 != 0 && sp.t4 != c.buyer then
    systemTransfer c.sysProg c.buyer sp.t4 a4
  k

/-- The four payments and then one thing run as the four payments and then another, when the two run
the same wherever the payments can leave the machine. -/
theorem paysThen_congr {c : ClaimAccounts} {sp : Splits} {a1 a2 a3 a4 : UInt64}
    {k k' : SolanaM Unit} {s : SvmState}
    (hk : ∀ s1 s2 s3 s4 : SvmState, PayStep c c.treasury a1 s s1 → PayStep c sp.t2 a2 s1 s2 →
      PayStep c sp.t3 a3 s2 s3 → PayStep c sp.t4 a4 s3 s4 → k s4 = k' s4) :
    paysThen c sp a1 a2 a3 a4 k s = paysThen c sp a1 a2 a3 a4 k' s := by
  have W : ∀ {A : AccountView} {a : UInt64} {k k' : SolanaM Unit} {t : SvmState},
      (∀ t', PayStep c A a t t' → k t' = k' t') →
      (if (a != 0 && A != c.buyer) = true then (systemTransfer c.sysProg c.buyer A a >>= fun _ => k)
        else k) t =
      (if (a != 0 && A != c.buyer) = true then (systemTransfer c.sysProg c.buyer A a >>= fun _ => k')
        else k') t := fun hk =>
    when_congr (fun h => hk _ (payStep_of_when (Or.inl ⟨h, rfl⟩)))
      (fun h t' ht => hk t' (payStep_of_when (Or.inr ⟨h, ht⟩)))
  unfold paysThen
  dsimp only
  exact W fun s1 p1 => W fun s2 p2 => W fun s3 p3 => W fun s4 p4 => hk _ _ _ _ p1 p2 p3 p4

/-- `payAndMint` is its four payments, and then the sweep and the minting. -/
theorem payAndMint_eq_pays (c : ClaimAccounts) (sp : Splits) (pp : Pictures) (number price : UInt64) :
    payAndMint c sp pp number price = (do
      let a2 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 1)).toUInt64
      let a3 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 2)).toUInt64
      let a4 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 3)).toUInt64
      paysThen c sp (price - a2 - a3 - a4) a2 a3 a4 (do
        let stray ← AccountView.lamports c.asset
        if stray != 0 then
          systemTransfer c.sysProg c.asset c.buyer stray
        mint c pp number)) := rfl

/-- **With nothing at the asset's address, `payAndMint` is the payments and the minting**, which is all
it was before it swept: on such a state it makes the same calls, with the same result, whether it goes
through or not. Each payment is made if it is of something and to a treasury that is not the buyer, as
in `payAndMint` itself. With the System program as lean-svm models it, which is what says the payments
leave the asset's lamports alone; a `payAndMint` that pays no one needs no model
(`payAndMint_free_eq_mint`, `payAndMint_own_eq_mint`, `payAndMint_unpaid_eq_mint`). -/
theorem payAndMint_nothing_to_sweep {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {pp : Pictures} {number price : UInt64} {s : SvmState}
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hmodel : SystemModelled s)
    (hnone : s.readU64 (c.asset + ABI.accLamportsOffset) = 0) :
    payAndMint c sp pp number price s = (do
      let a2 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 1)).toUInt64
      let a3 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 2)).toUInt64
      let a4 := shareOf price (← loadU8 (AccountView.dataPtr c.drop) (offShares + 3)).toUInt64
      let a1 := price - a2 - a3 - a4
      if a1 != 0 && c.treasury != c.buyer then
        systemTransfer c.sysProg c.buyer c.treasury a1
      if a2 != 0 && sp.t2 != c.buyer then
        systemTransfer c.sysProg c.buyer sp.t2 a2
      if a3 != 0 && sp.t3 != c.buyer then
        systemTransfer c.sysProg c.buyer sp.t3 a3
      if a4 != 0 && sp.t4 != c.buyer then
        systemTransfer c.sysProg c.buyer sp.t4 a4
      mint c pp number) s := by
  have L := layout hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  have L' := L
  have l6 := L'.sysAfter
  have la := L'.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, -⟩ := L'
  have hr : ∀ (a1 a2 a3 a4 : UInt64),
      paysThen c sp a1 a2 a3 a4 (do
        let stray ← AccountView.lamports c.asset
        if stray != 0 then
          systemTransfer c.sysProg c.asset c.buyer stray
        mint c pp number) s = paysThen c sp a1 a2 a3 a4 (mint c pp number) s := by
    intro a1 a2 a3 a4
    refine paysThen_congr fun s1 s2 s3 s4 p1 p2 p3 p4 => ?_
    obtain ⟨-, -, -, -, -, hfr⟩ := pays_run p1 p2 p3 p4 L (by omega) hstack hc.system hmodel
    obtain ⟨-, -, -, hP⟩ := L.payees
    have hb1 := hP c.treasury (by simp)
    have hb2 := hP sp.t2 (by simp)
    have hb3 := hP sp.t3 (by simp)
    have hb4 := hP sp.t4 (by simp)
    -- the payments leave the asset's lamports alone, so there is still nothing to sweep
    have hz : s4.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
      rw [← hnone]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy1 hy2 => by
        have e : (c.asset + 72).toNat = c.asset.toNat + 72 := by aw
        rw [e] at hy1 hy2
        exact hfr y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simp only [Bind.bind, SolanaM.bind, AccountView.lamports, rawLoadU64, hz]
    rfl
  exact hr _ _ _ _

/-! ## What Metaplex Core is asked for -/

/-- The instruction's data Metaplex Core is called with, in any state where the accounts are laid out
as a claim's are, the stack is below them with room, and the drop's lengths are a drop's. Either the
System program's account is the System program's and it is as lean-svm models it, or the claim is free
and there is nothing at the asset's address, which is when `payAndMint` does not call it. The call
leaves `v`, and `payAndMint` ends with its check of what Core made, from `v` to `s'`, against that
same data. -/
theorem payAndMint_names_the_nft_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hm : (IsSystem s (AccountView.keyPtr c.sysProg) ∧ SystemModelled s) ∨
      (price = 0 ∧ s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) :
    ∃ (t v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      t.readBytes data dataLen.toNat = createV1
        (s.readBytes (AccountView.dataPtr c.drop + offName)
          (s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
        (mintUri s (AccountView.dataPtr c.drop) number) := by
  have L' := L
  have l6 := L'.sysAfter
  have la := L'.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L'
  have hlt := c.auth.toNat_lt
  -- the payments and the sweep, if there are any, leave the drop's data as it was
  obtain ⟨t0, hmint, hsp1, hsp2, hdrop⟩ : ∃ t0 : SvmState, mint c pp number t0 = .ok () s' ∧
      t0.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t0.stackSp.toNat + 1000 ∧
      ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
        t0.mem x = s.mem x := by
    rcases hm with ⟨hsys, hmodel⟩ | ⟨rfl, hnone⟩
    · obtain ⟨t0, hmint, hsp1, hsp2, -, -, hfr⟩ :=
        payAndMint_to_mint h L (by omega) hstack hsys hmodel
      exact ⟨t0, hmint, hsp1, hsp2,
        fun x h1 h2 => hfr x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)⟩
    · rw [payAndMint_free_eq_mint hnone] at h
      exact ⟨s, h, Nat.le_refl _, by omega, fun _ _ _ => rfl⟩
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have e8 : (AccountView.dataPtr c.drop + offBump).toNat = c.drop.toNat + 96 := by
    show (c.drop + 88 + 8).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hdrop _ (by omega) (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  have r8 : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hdrop _ (by omega) (by omega)
  obtain ⟨u, v, accs, data, dataLen, hcall, hchk, -, -, -, -, -, -, -, -, -, hbytes, -⟩ :=
    mint_run hmint hpp (hl.of_frame r9 r10) (by omega) (by omega)
  rw [r8] at hcall
  rw [r9] at hbytes
  refine ⟨u, v, accs, data, dataLen, hcall, hchk, ?_⟩
  rw [hbytes,
    VerifyNames.readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega),
    mintUri_congr (s := t0) (t := s) (by omega) fun x h1 h2 => hdrop x (by omega) (by omega)]

/-- An account's lamports read the same in two states where their eight bytes are the same. -/
theorem lamports_congr' {s t : SvmState} {A : UInt64} (hA : A.toNat + 80 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 → s.mem x = t.mem x) :
    s.readU64 (A + ABI.accLamportsOffset) = t.readU64 (A + ABI.accLamportsOffset) :=
  readU64_congr (a := A + 72) (by aw) fun x h1 h2 => h x (by revert h1; aw) (by revert h2; aw)

/-! ## A claim's new assets past its first, where they are -/

/-- The accounts a claim of one NFT has are few: at most 266, whatever the drop's count of
treasuries. -/
theorem fixedOf_small (s : SvmState) (c : ClaimAccounts) : (fixedOf s c).toNat ≤ 266 := by
  unfold fixedOf
  have hT := (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat_lt
  have ecv : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat
      = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat := UInt8.toNat_toUInt64 _
  generalize (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 = T at ecv
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have hX : ∀ X : UInt64, X.toNat ≤ 12 → 1 ≤ X.toNat → (X + (T - 1)).toNat ≤ 266 := by
    intro X hX1 hX2
    by_cases h0 : 1 ≤ T.toNat
    · rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1]; omega)),
        e1]
      omega
    · have hT0 : T.toNat = 0 := by omega
      have : T = 0 := UInt64.toNat_inj.mp (by rw [hT0]; rfl)
      subst this
      have em : ((0 : UInt64) - 1).toNat = 18446744073709551615 := rfl
      rw [UInt64.toNat_add, em]
      omega
  split <;> split <;> (try split) <;> exact hX _ (by decide) (by decide)

/-- Walking `k` entries on from `e`, each full entry met before the last has no more than 10 MiB of
data. -/
def Sized (s : SvmState) : AccountView → Nat → Prop
  | _, 0 => True
  | e, k + 1 => (Full s e → lenOf s e ≤ 10485760) ∧ ∀ e', Follows s e e' → Sized s e' k

/-- The entry after `e`, when `e` is full with no more than 10 MiB of data or is 8 bytes, is no more
than 10496103 bytes on. -/
theorem follows_near {s : SvmState} {e n : AccountView} (hf : Follows s e n)
    (hsz : Full s e → lenOf s e ≤ 10485760) (hnw : e.toNat + 10496103 < 2 ^ 64) :
    e.toNat + 8 ≤ n.toNat ∧ n.toNat ≤ e.toNat + 10496103 := by
  by_cases hfull : Full s e
  · have hl := hsz hfull
    have := follows_bounds hf hfull (by omega)
    omega
  · have hm : s.mem e ≠ ABI.nonDupMarker := hfull
    unfold Follows at hf
    rw [AccountView.nextCursor_exact, ite_eq_right hm] at hf
    injection hf with he _
    rw [← he]
    constructor <;> aw

/-- **Skipping entries reads only the entries**: in two states the same from `lo` on, `k` entries on
from the same entry are the same entry, when the walk in `s` is of entries no longer than 10 MiB and
stays clear of `2^64`. -/
theorem skips_of_frame {s t : SvmState} {lo : Nat}
    (hfr : ∀ y : UInt64, lo ≤ y.toNat → t.mem y = s.mem y) :
    ∀ (k : Nat) (prev r : AccountView), lo ≤ prev.toNat → prev.toNat + (k + 1) * 10496103 < 2 ^ 64 →
      Sized s prev k → Skips t prev k r → Skips s prev k r := by
  intro k
  induction k with
  | zero => intro prev r _ _ _ h; exact h
  | succ k ih =>
    intro prev r hlo hnw hsz h
    obtain ⟨e, hf, hrest⟩ := h
    have hf' : Follows s prev e := (follows_of_frame hfr hlo (by omega)).mp hf
    obtain ⟨hsz0, hsz1⟩ := hsz
    have hb := follows_near hf' hsz0 (by omega)
    exact ⟨e, hf', ih e r (by omega) (by rw [Nat.succ_mul] at hnw; omega) (hsz1 e hf') hrest⟩

/-- **And so does finding the new assets**: in two states the same from `lo` on, the full, signed
entries after the same entry are the same, when in `s` they are no longer than 10 MiB (whichever of
them are found, as far as `xs` goes) and stay clear of `2^64`. -/
theorem assetsFrom_of_frame {s t : SvmState} {lo : Nat}
    (hfr : ∀ y : UInt64, lo ≤ y.toNat → t.mem y = s.mem y) :
    ∀ (xs : List AccountView) (prev : AccountView), lo ≤ prev.toNat →
      prev.toNat + (xs.length + 1) * 10496103 < 2 ^ 64 →
      (Full s prev → lenOf s prev ≤ 10485760) →
      (∀ ys : List AccountView, ys.length ≤ xs.length → AssetsFrom s prev ys →
        ∀ A ∈ ys, lenOf s A ≤ 10485760) →
      AssetsFrom t prev xs → AssetsFrom s prev xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _; trivial
  | cons a rest ih =>
    intro prev hlo hnw hsz hys h
    obtain ⟨hf, hfull, hsg, hrest⟩ := h
    simp only [List.length_cons] at hnw
    have hf' : Follows s prev a := (follows_of_frame hfr hlo (by omega)).mp hf
    have hb := follows_near hf' hsz (by omega)
    have hfull' : Full s a := by
      have e : t.mem a = s.mem a := hfr a (by omega)
      unfold Full at hfull ⊢; rw [← e]; exact hfull
    have hsg' : Signed s a := by
      have e : t.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) :=
        hfr _ (by show lo ≤ (a + 1).toNat; aw)
      unfold Signed at hsg ⊢; rw [SvmState.readU8] at hsg ⊢; rw [← e]; exact hsg
    have hone : AssetsFrom s prev [a] := ⟨hf', hfull', hsg', trivial⟩
    have hsza : lenOf s a ≤ 10485760 :=
      hys [a] (by simp) hone a (by simp)
    refine ⟨hf', hfull', hsg', ih a (by omega) (by rw [Nat.succ_mul] at hnw; omega) (fun _ => hsza)
      (fun ys hl hy A hA => hys (a :: ys) (by simp; omega) ⟨hf', hfull', hsg', hy⟩ A
        (List.mem_cons_of_mem _ hA)) hrest⟩

/-- The walk of a claim's other treasuries, from the entry `last`, is of entries no longer than
10 MiB, when the treasuries are. -/
theorem sized_of_walk {s : SvmState} {c : ClaimAccounts} :
    ∀ (L : List (UInt64 × AccountView)) (last : AccountView), Walk s c last L →
      (Full s last → lenOf s last ≤ 10485760) → (∀ p ∈ L, lenOf s p.2 ≤ 10485760) →
      Sized s last (L.length + 1) := by
  intro L
  induction L with
  | nil => intro _ _ hlast _; exact ⟨hlast, fun _ _ => trivial⟩
  | cons p rest ih =>
    intro last hw hlast hsz
    obtain ⟨off, tt⟩ := p
    obtain ⟨e, hf, hn, -, hw⟩ := hw
    refine ⟨hlast, fun e' hf' => ?_⟩
    rw [← hf.unique hf']
    refine ih e hw (fun hfe => ?_) (fun q hq => hsz q (List.mem_cons_of_mem _ hq))
    rcases hn with ⟨-, he⟩ | ⟨hrep, -⟩
    · rw [← he]; exact hsz (off, tt) (by simp)
    · exact absurd (hfe.symm.trans hrep.1) (by decide)

theorem Sized.mono {s : SvmState} : ∀ (k : Nat) (e : AccountView), Sized s e (k + 1) → Sized s e k := by
  intro k
  induction k with
  | zero => intro _ _; trivial
  | succ k ih => intro e h; exact ⟨h.1, fun e' hf => ih e' (h.2 e' hf)⟩

/-- Where `k` entries on is, along a walk of entries no longer than 10 MiB: no more than `k` steps of
10496103 bytes, and itself no longer than 10 MiB if it is a full entry. -/
theorem Skips.near {s : SvmState} : ∀ (k : Nat) (prev r : AccountView), Skips s prev k r →
    Sized s prev (k + 1) → prev.toNat + (k + 1) * 10496103 < 2 ^ 64 →
    prev.toNat ≤ r.toNat ∧ r.toNat ≤ prev.toNat + k * 10496103 ∧
      (Full s r → lenOf s r ≤ 10485760) := by
  intro k
  induction k with
  | zero =>
    intro prev r h hsz _
    obtain rfl := h
    exact ⟨Nat.le_refl _, by omega, hsz.1⟩
  | succ k ih =>
    intro prev r h hsz hnw
    obtain ⟨e, hf, hrest⟩ := h
    have hb := follows_near hf hsz.1 (by omega)
    obtain ⟨i1, i2, i3⟩ := ih e r hrest (hsz.2 e hf) (by rw [Nat.succ_mul] at hnw; omega)
    refine ⟨by omega, ?_, i3⟩
    rw [Nat.succ_mul]; omega

theorem near_bound {a k : Nat} (hk : k ≤ 3) (ha : a + 94464927 < 2 ^ 64) :
    a + (k + 1) * 10496103 < 2 ^ 64 := by
  omega

theorem near_bound2 {a b k : Nat} (hk : k ≤ 3) (ha : a + 94464927 < 2 ^ 64)
    (hb : b ≤ a + k * 10496103) : b + 62976618 < 2 ^ 64 := by
  omega

theorem others_mem {count : UInt64} {sp : Splits} {p : UInt64 × AccountView}
    (hp : p ∈ others count sp) :
    p = (offTreasury2, sp.t2) ∨ p = (offTreasury3, sp.t3) ∨ p = (offTreasury4, sp.t4) := by
  unfold others at hp
  by_cases c2 : count ≥ 2
  · rw [if_pos c2] at hp
    by_cases c3 : count ≥ 3
    · rw [if_pos c3] at hp
      by_cases c4 : count ≥ 4
      · rw [if_pos c4] at hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp
      · rw [if_neg c4] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp
    · rw [if_neg c3] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl <;> simp
  · rw [if_neg c2] at hp
    exact absurd hp List.not_mem_nil

/-- How many other treasuries a claim walks, for a drop with one to four. -/
theorem others_length {count : UInt64} (sp : Splits) (h1 : 1 ≤ count.toNat) (h4 : count.toNat ≤ 4) :
    (others count sp).length = (count - 1).toNat := by
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e1]; omega)), e1]
  unfold others
  have g : ∀ k : UInt64, (count ≥ k ↔ k.toNat ≤ count.toNat) := fun k => by
    rw [ge_iff_le, UInt64.le_iff_toNat_le]
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  rw [e2] at g2; rw [e3] at g3; rw [e4] at g4
  by_cases c2 : count ≥ 2
  · have := g2.mp c2
    by_cases c3 : count ≥ 3
    · have := g3.mp c3
      by_cases c4 : count ≥ 4
      · have := g4.mp c4
        simp only [c2, c3, c4, ↓reduceIte, List.length_cons, List.length_nil]; omega
      · have := mt g4.mpr c4
        simp only [c2, c3, c4, ↓reduceIte, List.length_cons, List.length_nil]; omega
    · have := mt g3.mpr c3
      simp only [c2, c3, ↓reduceIte, List.length_cons, List.length_nil]; omega
  · have := mt g2.mpr c2
    simp only [c2, ↓reduceIte, List.length_nil]; omega

/-! ## A claim -/

/-- What a claim's rule on pictures found, `pp`, in the state `s` the claim began in, on a claim given
`n` accounts (`LeanDrop.claimPictures`, on the drop's cards per pack: `LeanDrop.pictureRule` or
`LeanDrop.packRule` on its count of pictures). -/
def PicturesFound (s : SvmState) (c : ClaimAccounts) (n : UInt64) (progId : Ptr) (pp : Pictures) :
    Prop :=
  ∃ s1 : SvmState, claimPictures c n (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64
    progId s = .ok pp s1

/-- On a drop with no pictures, it found none. -/
theorem PicturesFound.none {s : SvmState} {c : ClaimAccounts} {n : UInt64} {progId : Ptr}
    {pp : Pictures} (h : PicturesFound s c n progId pp) :
    (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0 → pp.count = 0 := fun h0 => by
  obtain ⟨s1, hpr⟩ := h
  rw [(VerifyPictures.claimPictures_none hpr h0).2.2]

/-- A drop with no pictures is not of packs: a claim from a drop of packs needs its pictures. -/
theorem PicturesFound.cards {s : SvmState} {c : ClaimAccounts} {n : UInt64} {progId : Ptr}
    {pp : Pictures} (h : PicturesFound s c n progId pp) :
    (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0 →
      (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 := fun h0 => by
  obtain ⟨s1, hpr⟩ := h
  exact (VerifyPictures.claimPictures_none hpr h0).1

/-- A claim that goes through, around its calls: it passed its checks; and, of the other treasuries
its checks found (`SplitChecked`), on the machine a claim runs on (`Setting`) and on a drop whose
lengths are a drop's (`Lengths`): it reached `payAndMint` in a state `t` with those treasuries and left
it in `s3`, with the number of the NFT one more than the drop had minted; `t` is as `payAndMint` needs
it and differs from `s` only below the accounts; and from `s3` to `s7`, where it is done with its first
NFT, no byte of the drop's data changes but `minted` and `collected` (bytes 32 to 48), nor does any
other byte up to the end of the eight accounts (the last part but one, which says it of every byte
below where the entry after Metaplex Core's would begin), nor the lamports of the drop's other
treasuries; in `s7` the drop's counts are the first NFT's.

And from `s7` to the end it mints one NFT more at each of its other new assets, `xs`, in order
(`LeanDrop.VerifyWrites.Mints`): as many as its accounts are past a claim of one NFT's, up to four,
which on a drop with one to four treasuries are the ones its checks describe of `s`
(`LeanDrop.VerifyWrites.ExtrasChecked`). Those `mintOneMore`s are given the cap, the price and the
limit the drop had when the claim began, and on a drop with a limit, the place of the buyer's count:
its receipt's data. (`claim_keeps_the_rest` and those after it take them one at a time.)

The check of the time, the check of the proof and the check of the buyer's receipt write only to the
stack, the buyer's new count is written to the receipt, which comes after all eight accounts in the
input and before the other treasuries, and the other treasuries and the new assets are found after
those writes to the stack, in the entries they leave as they were: so they are the ones the checks
describe of `s` (`SplitFrom.agree`, `skips_of_frame`, `assetsFrom_of_frame`). -/
theorem claim_around_its_calls (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
      ∃ (pp : Pictures) (t s3 s7 : SvmState) (number : UInt64),
        PicturesFound s c n progId pp ∧
        payAndMint c sp pp number (priceNow s (AccountView.dataPtr c.drop)) t = .ok () s3 ∧
        number.toNat = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
        Layout t c sp ∧ 1880 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ c.buyer.toNat ∧
        Lengths t (AccountView.dataPtr c.drop) ∧
        t.cpiHandler = s.cpiHandler ∧
        (∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y) ∧
        (∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          s7.mem x = s3.mem x) ∧
        (∀ x : UInt64, x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          s7.mem x = s3.mem x) ∧
        (∀ A ∈ [sp.t2, sp.t3, sp.t4], A.toNat ≠ c.buyer.toNat →
          s7.readU64 (A + ABI.accLamportsOffset) = s3.readU64 (A + ABI.accLamportsOffset)) ∧
        (t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 360 ∧
          ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t.mem y = s.mem y) ∧
        (∀ x : UInt64,
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨
            ∀ receipt : AccountView, Follows s (fixedEntry s c) receipt →
              (x.toNat < (AccountView.dataPtr receipt).toNat ∨
                (AccountView.dataPtr receipt).toNat + 8 ≤ x.toNat)) →
          s7.mem x = s3.mem x) ∧
        -- the first NFT's counts
        (∃ newCollected : UInt64,
          claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
            (s.readU64 (AccountView.dataPtr c.drop + offCap))
            (priceNow s (AccountView.dataPtr c.drop))
            (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
          s7.readU64 (AccountView.dataPtr c.drop + offMinted) = number ∧
          s7.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected) ∧
        s7.stackSp = s3.stackSp ∧ s7.cpiHandler = s3.cpiHandler ∧
        -- and the NFTs after it
        ∃ (xs : List AccountView) (receiptData : Ptr),
          xs.length = (n - fixedOf s c).toNat ∧ xs.length ≤ 4 ∧
          (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
            (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4 →
            ExtrasChecked s c n xs) ∧
          Mints c sp pp receiptData (priceNow s (AccountView.dataPtr c.drop))
            (s.readU64 (AccountView.dataPtr c.drop + offCap))
            (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 xs s7 s' ∧
          (((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧ receiptData = 0) ∨
            ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
              ∃ receipt : AccountView, Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
                s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize ∧
                receiptData = AccountView.dataPtr receipt ∧
                (s.readU64 receiptData).toNat <
                  (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64.toNat ∧
                (s7.readU64 receiptData).toNat = (s.readU64 receiptData).toNat + 1)) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, h1, hwin, h⟩ :=
    claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  obtain ⟨hprev, hext⟩ := pictureRule_prev hpr
  have hPF : PicturesFound s c n progId pp := ⟨_, hpr⟩
  have hpp0 := hPF.none
  unfold claimRest at h
  obtain ⟨_, sa, hallow, h⟩ := bind_ok h
  obtain ⟨limit, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h2
  obtain ⟨cnt, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h2
  obtain ⟨⟨receiptData, newCount, last⟩, t, hrule, h⟩ := bind_ok h
  simp only at h
  obtain ⟨sp0, tA, hsplit, kA⟩ := bind_ok h
  obtain ⟨htA, hsf⟩ := splitAccounts_ok hsplit
  subst htA
  obtain ⟨lastT, tB, hskip, kB⟩ := bind_ok kA
  obtain ⟨htB, hsk⟩ := skipEntries_ok _ _ _ _ _ _ rfl hskip
  have htB' := htB.symm
  subst htB'
  obtain ⟨ex, tC, hextra, kC⟩ := bind_ok kB
  obtain ⟨htC, hex⟩ := extraAssets_ok hextra
  subst htC
  obtain ⟨_, s3, hpm, kD⟩ := bind_ok kC
  obtain ⟨s4, hrec, kE⟩ := when_ok kD
  obtain ⟨_, s5, h5, kF⟩ := bind_ok kE
  obtain ⟨_, s6, h6, htail⟩ := bind_ok kF
  have hmints := claimTail_mints htail
  rw [hprev, hext] at hrule
  rw [hext] at hmints hex
  refine ⟨c, hc, fun sp hsp hs hl => ?_⟩
  obtain ⟨L, hlo, hfirst⟩ := layout_low hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := hfirst
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the rule on pictures, the check of the time, the check of the proof and the wallet's rule write
  -- only to the stack, which is below the accounts
  obtain ⟨P, r64, -, -, ep, -, -⟩ := pictureRule_reads hpr (by omega) ⟨by omega, Or.inr (by omega)⟩
  have hsp1 := P.took.sp_ge
  have hsp1' := P.took.sp_le
  rw [r64 offMinted (by decide), r64 offCap (by decide), r64 offCollected (by decide)] at h1
  replace h1 := claimStep_at s h1
  rw [r64 offCap (by decide)] at hmints
  obtain ⟨W0, -, hpr2⟩ := priceRule_timeRule_ok hF hwin (by omega)
  obtain ⟨rfl, -⟩ := hpr2 ⟨by omega, Or.inr (by omega)⟩
  rw [ep] at hpm hmints h1
  have W0sp := W0.sp_ge
  have W : Took s sa 248 :=
    (P.took.trans (took_of_clock W0)).trans (allowRule_frame hallow (by omega))
  clear W0 W0sp
  have csp1 := W.sp_le
  have csp2 := W.sp_ge
  have hupa : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → sa.mem y = s.mem y :=
    fun y hy => W.frame y (by omega)
  obtain ⟨wh, wsp1, wsp2, wfr⟩ := walletRule_frame hrule (by omega)
  replace wh := wh.trans W.handler
  have hup : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y :=
    fun y hy => (wfr y (by omega)).trans (W.frame y (by omega))
  have hlt' : Lengths t (AccountView.dataPtr c.drop) :=
    hl.of_frame (hup _ (by show _ ≤ (c.drop + 88 + 9).toNat; aw))
      (hup _ (by show _ ≤ (c.drop + 88 + 10).toNat; aw))
  -- the limit and the count of treasuries the claim read are the drop's as it began
  have elim : sa.readU32 (AccountView.dataPtr c.drop + offLimit)
      = s.readU32 (AccountView.dataPtr c.drop + offLimit) :=
    readU32_congr (by show (c.drop + 88 + 12).toNat + 4 ≤ _; aw) fun y hy _ =>
      hupa y (by revert hy; show (c.drop + 88 + 12).toNat ≤ _ → _; aw)
  have ecnt : sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)
      = s.readU8 (AccountView.dataPtr c.drop + offTreasuries) :=
    hupa _ (by show _ ≤ (c.drop + 88 + 452).toNat; aw)
  rw [elim, ecnt] at hrule hmints hex
  rw [ecnt] at hsk
  rw [ecnt] at hsf
  obtain ⟨fF, fC, fL, fH, -, fZ⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hlo
  have hfolS : ∀ N : AccountView, Follows sa (fixedEntry s c) N ↔ Follows s (fixedEntry s c) N :=
    fun N => follows_of_frame hupa (by omega) (by omega)
  -- the entry the others follow is the one its checks describe
  obtain ⟨last', hlast', hfrom⟩ := hsp.after
  have hlast : last = last' := by
    rcases walletRule_run hrule with ⟨hl0, -, hr, -⟩ |
      ⟨receipt, count, hl0, -, hfol, -, -, -, hr, -⟩
    · simp only [Prod.mk.injEq] at hr
      rw [hr.2.2]
      rcases hlast' with ⟨-, e⟩ | ⟨hne, -⟩
      · exact e.symm
      · exact absurd hl0 hne
    · simp only [Prod.mk.injEq] at hr
      rw [hr.2.2]
      rcases hlast' with ⟨he, -⟩ | ⟨-, hf', -, -⟩
      · exact absurd he hl0
      · exact ((hfolS receipt).mp hfol).unique hf'
  subst hlast
  have hb : Full s last ∧ lenOf s last ≤ 10485760 ∧ c.buyer.toNat ≤ last.toNat ∧
      last.toNat + 94464927 < 2 ^ 64 := by
    rcases hlast' with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · exact ⟨fF, fZ, by omega, by omega⟩
    · have b := follows_bounds hf fF (by omega)
      have : lenOf s last = 8 := by rw [hsize]; rfl
      exact ⟨hfull, by omega, by omega, by omega⟩
  -- the other treasuries the claim found are the ones its checks describe
  have hsp0 : sp0 = sp :=
    SplitFrom.agree hfrom hsf hup
      ⟨hs.sizes sp.t2 (by simp), hs.sizes sp.t3 (by simp), hs.sizes sp.t4 (by simp)⟩
      hb.2.2.1 (by omega) (fun _ => hb.2.1)
  subst sp0
  -- how many more NFTs: the accounts past a claim of one's, which the wallet's rule allows up to four
  have hcnt8 := (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat_lt
  have hmore : (n - fixedOf s c).toNat ≤ 4 := by
    have hsmall := fixedOf_small s c
    have h4 : (fixedOf s c + 4).toNat = (fixedOf s c).toNat + 4 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (4 : UInt64).toNat = 4 := rfl; omega)
    have hb : fixedOf s c ≤ n ∧ n ≤ fixedOf s c + 4 := by
      unfold fixedOf
      rcases walletRule_run hrule with ⟨hl0, hn, -, -⟩ | ⟨-, -, hl0, hn, -⟩
      · have hl0' : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = true := by
          simpa using hl0
        rw [hl0', UInt64.add_assoc]; exact hn
      · have hl0' : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = false := by
          simpa using hl0
        rw [hl0', UInt64.add_assoc]; exact hn
    have b1 := UInt64.le_iff_toNat_le.mp hb.1
    have b2 := UInt64.le_iff_toNat_le.mp hb.2
    rw [UInt64.toNat_sub_of_le _ _ hb.1]
    omega
  have hfixed : (if ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = true then
      (8 : UInt64) else 9) +
      (if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
          else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3 else 1) +
      ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1) = fixedOf s c := rfl
  rw [hfixed] at hmints hex
  have hlen := extraList_length ex (n - fixedOf s c)
  refine ⟨pp, t, s3, s6, number, hPF, hpm, (claimStep_ok _ _ _ _ _ _ _ _ h1).2.1, L.of_frame hup, by omega,
    by omega, hlt', wh, hup, ?_⟩
  -- after its calls a claim writes the buyer's count and the drop's two, and nothing else: the
  -- receipt is past all eight accounts and before the other treasuries
  have hrcp : ∀ x : UInt64,
      (∀ receipt : AccountView, (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 →
        Follows s (fixedEntry s c) receipt →
        (x.toNat < receipt.toNat + 88 ∨ receipt.toNat + 96 ≤ x.toNat)) →
      s4.mem x = s3.mem x := by
    intro x hx
    rcases hrec with ⟨-, rfl⟩ | ⟨hcnd, hst⟩
    · rfl
    · rcases walletRule_run hrule with ⟨-, -, hr, -⟩ | ⟨receipt, count, hl0, -, hfol, -, -, -, hr, -⟩
      · simp only [Prod.mk.injEq] at hr
        rw [hr.1] at hcnd
        exact absurd hcnd (by decide)
      · simp only [Prod.mk.injEq] at hr
        replace hfol : Follows s (fixedEntry s c) receipt := (hfolS receipt).mp hfol
        obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hfol
        rw [hr.1] at hst
        have T : Touch s3 s4 (receipt.toNat + 88) (receipt.toNat + 96) :=
          storeU64_touch hst (by show _ ≤ (receipt + 88 + 0).toNat; aw)
            (by show (receipt + 88 + 0).toNat + 8 ≤ _; aw) (by omega)
        exact T.frame x (hx receipt hl0 hfol)
  have T5 : Touch s4 s5 ((AccountView.dataPtr c.drop).toNat + 32)
      ((AccountView.dataPtr c.drop).toNat + 40) :=
    storeU64_touch h5 (by show _ ≤ (AccountView.dataPtr c.drop + 32).toNat; aw)
      (by show (AccountView.dataPtr c.drop + 32).toNat + 8 ≤ _; aw) (by omega)
  have T6 : Touch s5 s6 ((AccountView.dataPtr c.drop).toNat + 40)
      ((AccountView.dataPtr c.drop).toNat + 48) :=
    storeU64_touch h6 (by show _ ≤ (AccountView.dataPtr c.drop + 40).toNat; aw)
      (by show (AccountView.dataPtr c.drop + 40).toNat + 8 ≤ _; aw) (by omega)
  have hall : ∀ x : UInt64,
      (∀ receipt : AccountView, (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 →
        Follows s (fixedEntry s c) receipt →
        (x.toNat < receipt.toNat + 88 ∨ receipt.toNat + 96 ≤ x.toNat)) →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      s6.mem x = s3.mem x := fun x hx hx3 =>
    ((T6.frame x (by omega)).trans (T5.frame x (by omega))).trans (hrcp x hx)
  have hbelow : ∀ x : UInt64, x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      s6.mem x = s3.mem x := fun x hx2 hx3 =>
    hall x (fun receipt _ hf => Or.inl (by have := (receipt_above hc hsp hs hf).1; omega)) hx3
  have hupS : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t.mem y = s.mem y :=
    fun y hy => (wfr y (by omega)).trans (W.frame y (by omega))
  have hafterM : ∀ x : UInt64,
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨
        ∀ receipt : AccountView, Follows s (fixedEntry s c) receipt →
          (x.toNat < (AccountView.dataPtr receipt).toNat ∨
            (AccountView.dataPtr receipt).toNat + 8 ≤ x.toNat)) →
      s6.mem x = s3.mem x := by
    intro x hx3 hlim
    refine hall x (fun receipt hl0 hf => ?_) hx3
    rcases hlim with hz | hout
    · exact absurd hz hl0
    · have hr := (receipt_above hc hsp hs hf).2
      have hr8 := dataPtr_toNat (A := receipt) (by omega)
      have := hout receipt hf
      rw [hr8] at this
      omega
  -- the other treasuries' lamports: past the receipt, which they follow when there is one
  have htreas : ∀ A ∈ [sp.t2, sp.t3, sp.t4], A.toNat ≠ c.buyer.toNat →
      s6.readU64 (A + ABI.accLamportsOffset) = s3.readU64 (A + ABI.accLamportsOffset) := by
    intro A hA hne
    obtain ⟨last2, hlast2, a2, a3, a4⟩ := others_above hc hsp hs
    have hA' : last2.toNat + lenOf s last2 + 10336 ≤ A.toNat ∧ A.toNat + 80 ≤ 2 ^ 64 := by
      have m2 := L.t2
      have m3 := L.t3
      have m4 := L.t4
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl
      · exact ⟨a2 hne, by omega⟩
      · exact ⟨a3 hne, by omega⟩
      · exact ⟨a4 hne, by omega⟩
    have hcore : c.coreProg.toNat ≤ last2.toNat := by
      obtain ⟨-, fC', -, -, -, -⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hlo
      rcases hlast2 with ⟨-, rfl⟩ | ⟨-, hf, -, -⟩
      · exact fC'
      · have := (receipt_above hc hsp hs hf).1; omega
    refine lamports_congr' hA'.2 fun x h1 h2 => hall x (fun receipt hl0 hf => Or.inr ?_)
      (Or.inr (by omega))
    rcases hlast2 with ⟨he, -⟩ | ⟨-, hf', -, hsize⟩
    · exact absurd he hl0
    · obtain rfl := hf.unique hf'
      have : lenOf s receipt = 8 := by rw [hsize]; rfl
      omega
  have hsp7 : s6.stackSp = s3.stackSp := by
    rw [storeU64_ok h6, storeU64_ok h5]
    rcases hrec with ⟨-, rfl⟩ | ⟨-, hst⟩
    · rfl
    · rw [storeU64_ok hst]; rfl
  have hh7 : s6.cpiHandler = s3.cpiHandler := by
    rw [storeU64_ok h6, storeU64_ok h5]
    rcases hrec with ⟨-, rfl⟩ | ⟨-, hst⟩
    · rfl
    · rw [storeU64_ok hst]; rfl
  -- the first NFT's counts
  have hcounts : s6.readU64 (AccountView.dataPtr c.drop + offMinted) = number ∧
      s6.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected := by
    rw [storeU64_ok h6, storeU64_ok h5]
    exact ⟨by rw [read_other_field _ _ _ _ _ (by omega) (by decide) (by decide) (by decide)]
              exact Bytes.readU64_writeU64_same _ _ _,
      Bytes.readU64_writeU64_same _ _ _⟩
  refine ⟨fun x _ hx2 hx3 => hbelow x (by omega) hx3, hbelow, htreas,
    ⟨by omega, by omega, hupS⟩, hafterM, ⟨newCollected, h1, hcounts⟩, hsp7, hh7,
    extraList ex (n - fixedOf s c), receiptData, by omega, by omega, ?_, hmints, ?_⟩
  · -- the new assets past the first are the ones the checks describe of `s`
    intro hc1 hc4
    have hcU1 : 1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat := by
      rw [UInt8.toNat_toUInt64]; exact hc1
    have hcU4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat ≤ 4 := by
      rw [UInt8.toNat_toUInt64]; exact hc4
    have hwalk := hfrom.walk
    have hol := others_length (count := (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64)
      sp hcU1 hcU4
    have hsz : Sized s last ((others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64
        sp).length + 1) := by
      refine sized_of_walk _ last hwalk (fun _ => hb.2.1) (fun p hp => ?_)
      rcases others_mem hp with rfl | rfl | rfl
      · exact hs.sizes sp.t2 (by simp)
      · exact hs.sizes sp.t3 (by simp)
      · exact hs.sizes sp.t4 (by simp)
    rw [hol] at hsz
    have hk3 : ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat ≤ 3 := by
      rw [← hol]
      unfold others
      split
      · split
        · split <;> simp
        · simp
      · simp
    have hsk' : Skips s last ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat
        lastT := by
      refine skips_of_frame hup _ last lastT hb.2.2.1 ?_
        (Sized.mono ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat last hsz)
        hsk
      exact near_bound hk3 hb.2.2.2
    -- where the last treasury's entry is: no more than three entries after `last`
    have hpos : c.buyer.toNat ≤ lastT.toNat ∧ lastT.toNat + 62976618 < 2 ^ 64 ∧
        (Full s lastT → lenOf s lastT ≤ 10485760) := by
      have := hb.2.2.2
      have hb2 := hb.2.2.1
      generalize ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat = k
        at hk3 hsk' hsz
      obtain ⟨p1, p2, p3⟩ := Skips.near k last lastT hsk' hsz (near_bound hk3 this)
      exact ⟨Nat.le_trans hb2 p1, near_bound2 hk3 this p2, p3⟩
    refine ⟨⟨last, lastT, hlast', hsk', ?_⟩, by rw [hlen]; omega, by omega⟩
    refine assetsFrom_of_frame hup _ lastT hpos.1 (by rw [hlen]; omega) hpos.2.2 (fun ys hys hy => ?_) hex
    exact hs.extras ys (by rw [hlen] at hys; omega) ⟨last, lastT, hlast', hsk', hy⟩
  · -- the buyer's count, on a drop with a limit
    rcases walletRule_run hrule with ⟨hl0, -, hr, -⟩ |
      ⟨receipt, count, hl0, -, hfol, hfull, hrc, hlt0, hr, hadd⟩
    · simp only [Prod.mk.injEq] at hr
      exact Or.inl ⟨hl0, hr.1⟩
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, -⟩ := hr
      replace hfol : Follows s (fixedEntry s c) receipt := (hfolS receipt).mp hfol
      obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hfol
      have hsize : s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize := by
        rcases hlast' with ⟨he, -⟩ | ⟨-, hf', -, hsz⟩
        · exact absurd he hl0
        · obtain rfl := hfol.unique hf'
          exact hsz
      have hcount : s.readU64 (AccountView.dataPtr receipt) = count := by
        have := (receiptCount_run hrc).2.2.2.1
        rw [← this]
        exact readU64_congr (by show (receipt + 88).toNat + 8 ≤ _; aw) fun y hy _ =>
          (hupa y (by revert hy; show (receipt + 88).toNat ≤ _ → _; aw)).symm
      have hne : (AccountView.dataPtr receipt != 0) = true := by
        rw [bne_iff_ne]
        intro h0
        have hr8 := dataPtr_toNat (A := receipt) (by omega)
        rw [h0] at hr8
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      have hnw : (AccountView.dataPtr receipt).toNat + 8 ≤ 2 ^ 64 := by
        have hr8 := dataPtr_toNat (A := receipt) (by omega); omega
      have r6 : s6.readU64 (AccountView.dataPtr receipt) = count + 1 := by
        rcases hrec with ⟨hf, -⟩ | ⟨-, hst⟩
        · rw [hne] at hf; cases hf
        · have e0 : AccountView.dataPtr receipt + 0 = AccountView.dataPtr receipt := UInt64.add_zero _
          have r4 : s4.readU64 (AccountView.dataPtr receipt) = count + 1 := by
            have := storeU64_read hst (by rw [e0]; exact hnw)
            rwa [e0] at this
          have hr8 := dataPtr_toNat (A := receipt) (by omega)
          exact ((T6.readU64 hnw (by omega)).trans (T5.readU64 hnw (by omega))).trans r4
      have hfull' : Full s receipt := by
        unfold Full at hfull ⊢; rw [← hupa receipt (by omega)]; exact hfull
      refine Or.inr ⟨hl0, receipt, hfol, hfull', hsize, rfl, by rw [hcount]; exact hlt0, ?_⟩
      rw [r6, hcount, hadd]

/-! ## Where a claim's other new assets are

They come after all the claim's other accounts, one after another, each past all of the one before
(`ExtrasPlaced`). So each is clear of every account a call of the claim may write, but its own, and
`Layout` holds of the claim's accounts with it as the asset (`layout_extra`). -/

/-- Where the entry after `e` begins at the least: past all of `e`, with the 10240 bytes its data may
grow by, if it is a full entry; 8 bytes on if it is a reference back. -/
def endOf (s : SvmState) (e : AccountView) : Nat :=
  if s.mem e = ABI.nonDupMarker then e.toNat + lenOf s e + 10336 else e.toNat + 8

theorem endOf_le {s : SvmState} {e n : AccountView} (hf : Follows s e n)
    (hsz : Full s e → lenOf s e ≤ 10485760) (hnw : e.toNat + 10496103 < 2 ^ 64) :
    endOf s e ≤ n.toNat := by
  unfold endOf
  split
  · next hfull =>
    have := follows_bounds hf hfull (by have := hsz hfull; omega)
    omega
  · next hfull =>
    have hm : s.mem e ≠ ABI.nonDupMarker := hfull
    unfold Follows at hf
    rw [AccountView.nextCursor_exact, ite_eq_right hm] at hf
    injection hf with he _
    rw [← he]
    aw

theorem endOf_full {s : SvmState} {e : AccountView} (h : Full s e) :
    endOf s e = e.toNat + lenOf s e + 10336 := if_pos h

theorem le_endOf (s : SvmState) (e : AccountView) : e.toNat + 8 ≤ endOf s e := by
  unfold endOf; split <;> omega

/-- Along a walk of entries no longer than 10 MiB, each entry is past all of the one before. -/
theorem Skips.past {s : SvmState} : ∀ (k : Nat) (e r a : AccountView), Skips s e k r →
    Follows s r a → Sized s e (k + 1) → e.toNat + (k + 1) * 10496103 + 10496103 < 2 ^ 64 →
    endOf s e ≤ a.toNat ∧ e.toNat + 8 ≤ a.toNat ∧ a.toNat ≤ e.toNat + (k + 1) * 10496103 := by
  intro k
  induction k with
  | zero =>
    intro e r a h hf hsz hnw
    obtain rfl := h
    have h1 := endOf_le hf hsz.1 (by omega)
    have h2 := follows_near hf hsz.1 (by omega)
    exact ⟨h1, by omega, by omega⟩
  | succ k ih =>
    intro e r a h hf hsz hnw
    obtain ⟨e1, hf1, hrest⟩ := h
    have hb := follows_near hf1 hsz.1 (by omega)
    have h0 := endOf_le hf1 hsz.1 (by omega)
    have e2 : (k + 1 + 1) * 10496103 = (k + 1) * 10496103 + 10496103 := Nat.succ_mul _ _
    rw [e2] at hnw ⊢
    obtain ⟨i1, i2, i3⟩ := ih e1 r a hrest hf (hsz.2 e1 hf1) (by omega)
    have := le_endOf s e1
    exact ⟨by omega, by omega, by omega⟩

/-- **The other treasuries' entries are before the first new asset past the first**, and so is the
entry they follow: along the walk of the drop's other treasuries from `e`, every treasury that is not
the buyer has its entry, and all of it, before the entry after the walk's last. -/
theorem walk_before {s : SvmState} {c : ClaimAccounts} :
    ∀ (L : List (UInt64 × AccountView)) (e prev a : AccountView), Walk s c e L →
      Skips s e L.length prev → Follows s prev a → Sized s e (L.length + 1) →
      e.toNat + (L.length + 1) * 10496103 + 10496103 < 2 ^ 64 →
      endOf s e ≤ a.toNat ∧
        ∀ p ∈ L, p.2 ≠ c.buyer → p.2.toNat + lenOf s p.2 + 10336 ≤ a.toNat := by
  intro L
  induction L with
  | nil =>
    intro e prev a _ hsk hf hsz hnw
    obtain rfl := hsk
    exact ⟨endOf_le hf hsz.1 (by omega), fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p rest ih =>
    intro e prev a hw hsk hf hsz hnw
    obtain ⟨off, tt⟩ := p
    obtain ⟨e1, hf1, hn, -, hw⟩ := hw
    obtain ⟨e1', hf1', hsk⟩ := hsk
    have he : e1' = e1 := hf1'.unique hf1
    rw [he] at hsk
    simp only [List.length_cons] at hnw hsz
    have hb := follows_near hf1 hsz.1 (by omega)
    have e2 : (rest.length + 1 + 1) * 10496103 = (rest.length + 1) * 10496103 + 10496103 :=
      Nat.succ_mul _ _
    rw [e2] at hnw
    obtain ⟨i1, i2⟩ := ih e1 prev a hw hsk hf (hsz.2 e1 hf1) (by omega)
    have h0 := endOf_le hf1 hsz.1 (by omega)
    have := le_endOf s e1
    refine ⟨by omega, fun q hq hne => ?_⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · rcases hn with ⟨hfull, ht⟩ | ⟨-, ht⟩
      · simp only at ht ⊢
        have ee : endOf s e1 = e1.toNat + lenOf s e1 + 10336 := by exact endOf_full hfull
        rw [ht]; omega
      · exact absurd ht hne
    · exact i2 q hq hne

/-- Along new assets, each is past all of the one before, and all are past the entry they follow. -/
theorem AssetsFrom.placed {s : SvmState} : ∀ (xs : List AccountView) (prev : AccountView),
    AssetsFrom s prev xs → (∀ A ∈ xs, lenOf s A ≤ 10485760) →
    (Full s prev → lenOf s prev ≤ 10485760) →
    prev.toNat + (xs.length + 1) * 10496103 < 2 ^ 64 →
    (∀ A ∈ xs, endOf s prev ≤ A.toNat ∧ A.toNat + lenOf s A + 10336 ≤
        prev.toNat + (xs.length + 1) * 10496103) ∧
      xs.Pairwise (fun A B => A.toNat + lenOf s A + 10336 ≤ B.toNat) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _; exact ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | cons a rest ih =>
    intro prev h hsz hprev hnw
    obtain ⟨hf, hfull, -, hrest⟩ := h
    simp only [List.length_cons] at hnw
    have hsa := hsz a (by simp)
    have h0 := endOf_le hf hprev (by omega)
    have hb := follows_near hf hprev (by omega)
    obtain ⟨i1, i2⟩ := ih a hrest (fun A hA => hsz A (List.mem_cons_of_mem _ hA)) (fun _ => hsa)
      (by have e2 : (rest.length + 1 + 1) * 10496103 = (rest.length + 1) * 10496103 + 10496103 :=
            Nat.succ_mul _ _
          rw [e2] at hnw; omega)
    have ea : endOf s a = a.toNat + lenOf s a + 10336 := by exact endOf_full hfull
    have := le_endOf s prev
    have := le_endOf s a
    refine ⟨fun A hA => ?_, List.Pairwise.cons (fun B hB => by have := (i1 B hB).1; omega) i2⟩
    simp only [List.mem_cons] at hA
    have e2 : (rest.length + 1 + 1) * 10496103 = (rest.length + 1) * 10496103 + 10496103 :=
      Nat.succ_mul _ _
    simp only [List.length_cons]
    rw [e2]
    rcases hA with rfl | hA
    · refine ⟨h0, ?_⟩
      have : 10496103 ≤ (rest.length + 1) * 10496103 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · obtain ⟨j1, j2⟩ := i1 A hA
      exact ⟨by omega, by omega⟩

theorem AssetsFrom.full {s : SvmState} : ∀ {xs : List AccountView} {prev : AccountView},
    AssetsFrom s prev xs → ∀ A ∈ xs, Full s A ∧ Signed s A := by
  intro xs
  induction xs with
  | nil => intro _ _ A hA; exact absurd hA List.not_mem_nil
  | cons a rest ih =>
    intro prev h A hA
    obtain ⟨-, hfull, hsg, hrest⟩ := h
    simp only [List.mem_cons] at hA
    rcases hA with rfl | hA
    · exact ⟨hfull, hsg⟩
    · exact ih hrest A hA

/-- **Where a claim's other new assets are**, of the state `s` a claim begins in: past all of Core's
entry, of the entry the other treasuries follow (the receipt's, on a drop with a limit per wallet),
and of each of the drop's other treasuries' that is not the buyer; each past all of the one before;
and none running off the end of the address space. -/
structure ExtrasPlaced (s : SvmState) (c : ClaimAccounts) (sp : Splits) (xs : List AccountView) :
    Prop where
  after : ∀ A ∈ xs,
    c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ A.toNat ∧
    sp.t2.toNat + lenOf s sp.t2 + 10336 ≤ A.toNat ∧
    sp.t3.toNat + lenOf s sp.t3 + 10336 ≤ A.toNat ∧
    sp.t4.toNat + lenOf s sp.t4 + 10336 ≤ A.toNat ∧
    A.toNat + lenOf s A + 10336 ≤ 2251799813685248 ∧
    lenOf s A ≤ 10485760 ∧ Full s A
  receipt : ∀ A ∈ xs, ∀ receipt : AccountView,
    (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 →
    Follows s (fixedEntry s c) receipt → receipt.toNat + 96 + 10240 ≤ A.toNat
  apart : xs.Pairwise (fun A B => A.toNat + lenOf s A + 10336 ≤ B.toNat)

/-- **A claim's other new assets are placed so**, on the machine a claim runs on and a drop with one to
four treasuries. -/
theorem extras_placed {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {n : UInt64} {xs : List AccountView} (hc : ClaimChecked s a0 progId c)
    (hsp : SplitChecked s c sp) (hs : Setting s c sp) (hx : ExtrasChecked s c n xs)
    (hc1 : 1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat)
    (hc4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4) :
    ExtrasPlaced s c sp xs := by
  obtain ⟨L, hlo, hfirst⟩ := layout_low hc hsp hs
  have z8 := hs.sizes c.coreProg (by simp)
  have y2 := hs.sizes sp.t2 (by simp)
  have y3 := hs.sizes sp.t3 (by simp)
  have y4 := hs.sizes sp.t4 (by simp)
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l7 := L.coreProg
  have l9 := L.sysAfter
  have hlow := hs.low
  obtain ⟨last, hlast, hfrom⟩ := hsp.after
  obtain ⟨⟨last', prev, hlast', hsk, hxs⟩, hcount, hfew⟩ := hx
  -- the entry the treasuries follow is one thing
  have hll : last' = last := by
    rcases hlast with ⟨hl0, rfl⟩ | ⟨hl0, hf, -, -⟩ <;> rcases hlast' with ⟨hl0', rfl⟩ | ⟨hl0', hf', -, -⟩
    · rfl
    · exact absurd hl0 hl0'
    · exact absurd hl0' hl0
    · exact hf'.unique hf
  subst hll
  have hb : Full s last' ∧ lenOf s last' ≤ 10485760 ∧ c.coreProg.toNat ≤ last'.toNat ∧
      endOf s c.coreProg ≤ endOf s last' ∧ last'.toNat + 94464927 < 2 ^ 64 ∧
      last'.toNat < 2 ^ 50 + 10496103 := by
    have ec : endOf s c.coreProg = c.coreProg.toNat + lenOf s c.coreProg + 10336 := by
      exact endOf_full hc.coreProg.2
    obtain ⟨fF, fC, fL, fH, -, fZ⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hlo
    rcases hlast' with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · have ef : endOf s (fixedEntry s c) = (fixedEntry s c).toNat + lenOf s (fixedEntry s c) + 10336 :=
        endOf_full fF
      exact ⟨fF, fZ, fC, by omega, by omega, by omega⟩
    · have b := follows_bounds hf fF (by omega)
      have : lenOf s last' = 8 := by rw [hsize]; rfl
      have el : endOf s last' = last'.toNat + lenOf s last' + 10336 := by
        exact endOf_full hfull
      exact ⟨hfull, by omega, by omega, by omega, by omega, by omega⟩
  have hcU1 : 1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat := by
    rw [UInt8.toNat_toUInt64]; exact hc1
  have hcU4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat ≤ 4 := by
    rw [UInt8.toNat_toUInt64]; exact hc4
  have hol := others_length (count := (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64)
    sp hcU1 hcU4
  have hszw : ∀ p ∈ others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp,
      lenOf s p.2 ≤ 10485760 := by
    intro p hp
    rcases others_mem hp with rfl | rfl | rfl
    · exact y2
    · exact y3
    · exact y4
  have hsz := sized_of_walk _ last' hfrom.walk (fun _ => hb.2.1) hszw
  have hk3 : (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length ≤ 3 := by
    unfold others
    split
    · split
      · split <;> simp
      · simp
    · simp
  rw [← hol] at hsk
  -- where the walk of the treasuries ends: within three entries of `last'`
  obtain ⟨p1, p2, p3⟩ := Skips.near _ last' prev hsk hsz (by
    have := hb.2.2.2.2.1
    generalize (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length = k
      at hk3 ⊢
    omega)
  -- the new assets' sizes
  have hxsz : ∀ A ∈ xs, lenOf s A ≤ 10485760 :=
    hs.extras xs hfew ⟨last', prev, hlast', by rw [hol] at hsk; exact hsk, hxs⟩
  have hprev : prev.toNat + (xs.length + 1) * 10496103 < 2 ^ 64 := by
    have := hb.2.2.2.2.1
    generalize (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length = k
      at hk3 p2
    have : (xs.length + 1) * 10496103 ≤ 52480515 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (show xs.length + 1 ≤ 5 by omega)) (by decide)
    have : k * 10496103 ≤ 31488309 := Nat.le_trans (Nat.mul_le_mul_right _ hk3) (by decide)
    omega
  obtain ⟨q1, q2⟩ := AssetsFrom.placed xs prev hxs hxsz p3 hprev
  -- each of them is past the walk of the treasuries
  have hfirstA : ∀ A ∈ xs, endOf s last' ≤ A.toNat ∧
      ∀ p ∈ others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp,
        p.2 ≠ c.buyer → p.2.toNat + lenOf s p.2 + 10336 ≤ A.toNat := by
    intro A hA
    cases xs with
    | nil => exact absurd hA List.not_mem_nil
    | cons a1 rest =>
      have hf1 : Follows s prev a1 := hxs.1
      have hb1 := walk_before _ last' prev a1 hfrom.walk hsk hf1 hsz (by
        have := hb.2.2.2.2.1
        generalize (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length = k
          at hk3 ⊢
        have : (k + 1) * 10496103 ≤ 41984412 :=
          Nat.le_trans (Nat.mul_le_mul_right _ (show k + 1 ≤ 4 by omega)) (by decide)
        omega)
      have ha1 : a1.toNat ≤ A.toNat := by
        simp only [List.mem_cons] at hA
        rcases hA with rfl | hA
        · exact Nat.le_refl _
        · have := List.rel_of_pairwise_cons q2 hA; omega
      exact ⟨by have := hb1.1; omega, fun p hp hne => by have := hb1.2 p hp hne; omega⟩
  -- the drop's other treasuries, each the buyer or one of those walked
  have hti : ∀ A ∈ xs, ∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat + lenOf s T + 10336 ≤ A.toNat := by
    intro A hA T hT
    obtain ⟨g1, g2⟩ := hfirstA A hA
    have hcA := hb.2.2.2.1
    have ec : endOf s c.coreProg = c.coreProg.toNat + lenOf s c.coreProg + 10336 := by
      exact endOf_full hc.coreProg.2
    have hlen1 : lenOf s c.buyer ≤ 10485760 := hs.sizes c.buyer (by simp)
    by_cases hTb : T = c.buyer
    · rw [hTb]; omega
    · have hin : ∃ off, (off, T) ∈ others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64
          sp := by
        have u2 := hfrom.t2
        have u3 := hfrom.t3
        have u4 := hfrom.t4
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
        unfold others
        rcases hT with rfl | rfl | rfl
        · by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2
          · exact ⟨offTreasury2, by simp [c2]⟩
          · exact absurd (u2 c2) hTb
        · by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3
          · have c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 :=
              UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp c3))
            exact ⟨offTreasury3, by simp [c2, c3]⟩
          · exact absurd (u3 c3) hTb
        · by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4
          · have c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 :=
              UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp c4))
            have c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3 :=
              UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp c4))
            exact ⟨offTreasury4, by simp [c2, c3, c4]⟩
          · exact absurd (u4 c4) hTb
      obtain ⟨off, hin⟩ := hin
      exact g2 (off, T) hin hTb
  have hlastLow := hb.2.2.2.2.2
  refine ⟨fun A hA => ?_, fun A hA receipt hl0 hf => ?_, q2⟩
  · obtain ⟨g1, -⟩ := hfirstA A hA
    have hcA := hb.2.2.2.1
    have ec : endOf s c.coreProg = c.coreProg.toNat + lenOf s c.coreProg + 10336 := by
      exact endOf_full hc.coreProg.2
    obtain ⟨j1, j2⟩ := q1 A hA
    have hfa : Full s A := (AssetsFrom.full hxs A hA).1
    have : (xs.length + 1) * 10496103 ≤ 52480515 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (show xs.length + 1 ≤ 5 by omega)) (by decide)
    generalize (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length = k
      at hk3 p2
    have : k * 10496103 ≤ 31488309 := Nat.le_trans (Nat.mul_le_mul_right _ hk3) (by decide)
    refine ⟨by omega, hti A hA sp.t2 (by simp), hti A hA sp.t3 (by simp), hti A hA sp.t4 (by simp),
      by omega, hxsz A hA, hfa⟩
  · obtain ⟨g1, -⟩ := hfirstA A hA
    rcases hlast' with ⟨he, -⟩ | ⟨-, hf', hfull, hsize⟩
    · exact absurd he hl0
    · obtain rfl := hf.unique hf'
      have : lenOf s receipt = 8 := by rw [hsize]; rfl
      have el : endOf s receipt = receipt.toNat + lenOf s receipt + 10336 := by
        exact endOf_full hfull
      omega

/-- **The claim's accounts are laid out so with each of its other new assets as the asset.** -/
theorem layout_extra {s : SvmState} {c : ClaimAccounts} {sp : Splits} {xs : List AccountView}
    (L : Layout s c sp) (hx : ExtrasPlaced s c sp xs) {a : AccountView} (ha : a ∈ xs) :
    Layout s { c with asset := a } sp := by
  obtain ⟨g1, g2, g3, g4, g5, -, -⟩ := hx.after a ha
  have l4 := L.collection
  have l7 := L.coreProg
  have l9 := L.sysAfter
  have h5 : c.collection.toNat + lenOf s c.collection + 10336 ≤ a.toNat := by omega
  have h6 : a.toNat + lenOf s a + 10336 ≤ 2 ^ 64 := by omega
  exact ⟨L.drop, L.auth, L.treasury, L.collection, h5, Or.inr ⟨l9, g1, h6, g2, g3, g4⟩, L.coreProg,
    L.top, L.t2, L.t3, L.t4, L.t23, L.t24, L.t34, L.sysAfter⟩

/-- The layout holds in a state where the accounts' data are as long as they were. -/
theorem Layout.of_lens {s t : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp)
    (hlen : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg, sp.t2,
      sp.t3, sp.t4], t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset)) :
    Layout t c sp := by
  have e1 := hlen c.buyer (by simp)
  have e3 := hlen c.auth (by simp)
  have e4 := hlen c.treasury (by simp)
  have e5 := hlen c.collection (by simp)
  have e6 := hlen c.asset (by simp)
  have e7 := hlen c.sysProg (by simp)
  have e8 := hlen c.coreProg (by simp)
  have q2 := hlen sp.t2 (by simp)
  have q3 := hlen sp.t3 (by simp)
  have q4 := hlen sp.t4 (by simp)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, m2, m3, m4, m23, m24, m34, l9⟩ := L
  refine ⟨by rw [e1]; exact l1, l2, by rw [e3, e4]; exact l3, by rw [e3]; exact l4,
    by rw [e5]; exact l5, by rw [e5, e6, e8, q2, q3, q4]; exact l6, by rw [e7]; exact l7,
    by rw [e8]; exact l8, by rw [e8, q2]; exact m2, by rw [e8, q3]; exact m3, by rw [e8, q4]; exact m4,
    by rw [q2]; exact m23, by rw [q2]; exact m24, by rw [q3]; exact m34, by rw [e5]; exact l9⟩

/-! ## Each of a claim's NFTs, whatever Core does -/

/-- Where Core keeps a collection's two counts (moved here from `LeanDrop.VerifyCore`, where it is
used). -/
def _root_.LeanDrop.VerifyCore.collCounts (s : SvmState) (d : UInt64) : UInt64 :=
  d + 41 + (s.readU32 (d + 33)).toUInt64
    + (s.readU32 (d + 37 + (s.readU32 (d + 33)).toUInt64)).toUInt64

/-- The collection's data, as long as its entry says it is, has room for what every Core collection
has: the 49 bytes, its name and its URI, by the lengths it records for them. The two counts are the
last 8 of those. Core's own collections are all so. The model's `createAsset` does not look: it writes
the counts where the two lengths say, and lean-svm's machine commits a write to an account's data only
within the length the account has. -/
def _root_.LeanDrop.VerifyCore.CollectionFits (s : SvmState) (coll : AccountView) : Prop :=
  49 + (s.readU32 (AccountView.dataPtr coll + 33)).toNat
      + (s.readU32 (AccountView.dataPtr coll + 37
          + (s.readU32 (AccountView.dataPtr coll + 33)).toUInt64)).toNat
    ≤ (s.readU64 (coll + ABI.accDataLenOffset)).toNat

/-- **What a claim of more than one NFT asks of Metaplex Core, whatever Core is.** lean-svm's machine
lets a called program write the length of the data of any account it is given as writable, to any
number, and bounds what it may write in a later call by the length the account then has. Solana does
neither: only an account's owner may change its length, and by no more than 10 KiB in an instruction.
A claim of one NFT calls Core once, and nothing is asked of it. A claim of more calls it once for each
NFT, each time with the buyer, the drop's authority, the collection, the System program and Core's own
account; so for it, what is asked is that a call such as the claim makes leaves those five accounts'
lengths as it found them, and leaves the collection with room for its counts if it had it.

The call is described as the claim makes it: from a state with the same other programs as the claim
began with, with the accounts laid out as a claim's are with some new asset `a`, and the six of them
at `accs`; with Core's address where the claim found it, the authority's and the buyer's addresses
the same as they were (so they differ when they did), and `CreateV1` of some name and URI as its
data. Metaplex Core as modelled does this (`LeanDrop.VerifyCore.CoreModelled.keeps_lengths`). -/
def CallsKeepLengths (s : SvmState) (c : ClaimAccounts) : Prop :=
  ∀ (w v : SvmState) (a : AccountView) (sp : Splits) (accs data dataLen key : UInt64) (bump : UInt8)
    (name uri : List UInt8),
    w.cpiHandler = s.cpiHandler →
    Layout w { c with asset := a, treasury := c.buyer } sp →
    576 ≤ w.stackSp.toNat → w.stackSp.toNat ≤ data.toNat → data.toNat + 224 ≤ c.buyer.toNat →
    w.readU64 (accs + 0) = c.coreProg → w.readU64 (accs + 8) = a →
    w.readU64 (accs + 16) = c.collection → w.readU64 (accs + 24) = c.auth →
    w.readU64 (accs + 32) = c.buyer → w.readU64 (accs + 40) = c.sysProg →
    w.readBytes data dataLen.toNat = createV1 name uri → dataLen.toNat ≤ 216 →
    IsCore w (AccountView.keyPtr c.coreProg) →
    (SameKey w (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) →
      SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer)) →
    LeanDrop.VerifyCore.CollectionFits w c.collection →
    coreCreateSigned accs data dataLen key bump w = .ok () v →
    LeanDrop.VerifyCore.CollectionFits v c.collection ∧
      ∀ A ∈ [c.buyer, c.auth, c.collection, c.sysProg, c.coreProg], ∀ x : UInt64,
        A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 → v.mem x = w.mem x

/-- What a claim of more than one NFT assumes beyond what a claim of one does (`Setting`): nothing, for
a claim of one NFT; for one of more, that the drop has one to four treasuries (which every drop this
program opened has: `LeanDrop.VerifyText.openDrop_records_a_split`), that the collection has room for
its counts (which every collection this program made has: `LeanDrop.VerifyCore.Life.room`), and
`CallsKeepLengths`. -/
def ManySetting (s : SvmState) (c : ClaimAccounts) (n : UInt64) : Prop :=
  n = fixedOf s c ∨
    (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
      (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4 ∧
      LeanDrop.VerifyCore.CollectionFits s c.collection ∧ CallsKeepLengths s c)

/-- A claim of one NFT, whose accounts are as many as `fixedOf` says, asks nothing more. -/
theorem ManySetting.one {s : SvmState} {c : ClaimAccounts} {n : UInt64} (h : n = fixedOf s c) :
    ManySetting s c n := Or.inl h

/-- The collection keeps its room for its counts where its bytes, from its length on, are as they
were. -/
theorem collectionFits_of_eq {s t : SvmState} {C : AccountView}
    (h : LeanDrop.VerifyCore.CollectionFits s C) (hnw : C.toNat + 88 + lenOf s C < 2 ^ 64)
    (hfr : ∀ x : UInt64, C.toNat + 80 ≤ x.toNat → x.toNat < C.toNat + 88 + lenOf s C →
      t.mem x = s.mem x) : LeanDrop.VerifyCore.CollectionFits t C := by
  have hdp := dataPtr_toNat (A := C) (by omega)
  unfold LeanDrop.VerifyCore.CollectionFits at h ⊢
  have hn := (s.readU32 (AccountView.dataPtr C + 33)).toNat_lt
  have e33 : t.readU32 (AccountView.dataPtr C + 33) = s.readU32 (AccountView.dataPtr C + 33) :=
    readU32_congr (by aw) fun x h1 h2 => hfr x (by revert h1; aw) (by revert h2; aw)
  have e37 : (AccountView.dataPtr C + 37 + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64).toNat
      = C.toNat + 125 + (s.readU32 (AccountView.dataPtr C + 33)).toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt32.toNat_toUInt64]; omega
  have ecu : t.readU32 (AccountView.dataPtr C + 37
        + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64)
      = s.readU32 (AccountView.dataPtr C + 37 + (s.readU32 (AccountView.dataPtr C + 33)).toUInt64) :=
    readU32_congr (by rw [e37]; omega) fun x h1 h2 => hfr x (by rw [e37] at h1; omega)
      (by rw [e37] at h2; omega)
  have elen : t.readU64 (C + ABI.accDataLenOffset) = s.readU64 (C + ABI.accDataLenOffset) :=
    readU64_congr (by aw) fun x h1 h2 => hfr x (by revert h1; aw) (by revert h2; aw)
  rw [e33, ecu, elen]
  exact h

/-- An address is Core's in a state where its 32 bytes are as they were in one where it is. -/
theorem isCore_of_frame {s t : SvmState} {A : AccountView}
    (h : IsCore s (AccountView.keyPtr A)) (hk : A.toNat + 40 ≤ 2 ^ 64)
    (hfr : ∀ x : UInt64, A.toNat + 8 ≤ x.toNat → x.toNat < A.toNat + 40 → t.mem x = s.mem x) :
    IsCore t (AccountView.keyPtr A) := by
  obtain ⟨z0, z1, z2, z3⟩ : s.readU64 (A + 8 + 0) = CORE_W0 ∧ s.readU64 (A + 8 + 8) = CORE_W1 ∧
    s.readU64 (A + 8 + 16) = CORE_W2 ∧ s.readU64 (A + 8 + 24) = CORE_W3 := h
  have hrd : ∀ j : UInt64, j.toNat ≤ 24 → t.readU64 (A + 8 + j) = s.readU64 (A + 8 + j) :=
    fun j hj => readU64_congr (by aw) fun x h1 h2 => hfr x (by revert h1; aw) (by revert h2; aw)
  exact ⟨(hrd 0 (by decide)).trans z0, (hrd 8 (by decide)).trans z1, (hrd 16 (by decide)).trans z2,
    (hrd 24 (by decide)).trans z3⟩

/-- Two accounts' addresses are the same in a state where their bytes are as they were exactly when
they were. -/
theorem sameKey_of_frame {s t : SvmState} {A B : AccountView} (hA : A.toNat + 40 ≤ 2 ^ 64)
    (hB : B.toNat + 40 ≤ 2 ^ 64)
    (hfA : ∀ x : UInt64, A.toNat + 8 ≤ x.toNat → x.toNat < A.toNat + 40 → t.mem x = s.mem x)
    (hfB : ∀ x : UInt64, B.toNat + 8 ≤ x.toNat → x.toNat < B.toNat + 40 → t.mem x = s.mem x) :
    SameKey t (AccountView.keyPtr A) (AccountView.keyPtr B) ↔
      SameKey s (AccountView.keyPtr A) (AccountView.keyPtr B) := by
  have rA : ∀ j : UInt64, j.toNat ≤ 24 →
      t.readU64 (AccountView.keyPtr A + j) = s.readU64 (AccountView.keyPtr A + j) := fun j hj => by
    show t.readU64 (A + 8 + j) = s.readU64 (A + 8 + j)
    exact readU64_congr (by aw) fun x h1 h2 => hfA x (by revert h1; aw) (by revert h2; aw)
  have rB : ∀ j : UInt64, j.toNat ≤ 24 →
      t.readU64 (AccountView.keyPtr B + j) = s.readU64 (AccountView.keyPtr B + j) := fun j hj => by
    show t.readU64 (B + 8 + j) = s.readU64 (B + 8 + j)
    exact readU64_congr (by aw) fun x h1 h2 => hfB x (by revert h1; aw) (by revert h2; aw)
  have a0 := rA 0 (by decide)
  have b0 := rB 0 (by decide)
  rw [UInt64.add_zero] at a0 b0
  unfold SameKey
  rw [a0, b0, rA 8 (by decide), rB 8 (by decide), rA 16 (by decide), rB 16 (by decide),
    rA 24 (by decide), rB 24 (by decide)]

/-- The claim's accounts are laid out so, with the treasury and the others taken as the buyer: what
Core is given, and nothing about the treasuries. -/
theorem Layout.six_only {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) :
    Layout s { c with treasury := c.buyer } ⟨c.buyer, c.buyer, c.buyer⟩ := by
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l7 := L.coreProg
  have l9 := L.sysAfter
  have l6 : c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat ∨
      (c.collection.toNat + lenOf s c.collection + 10336 ≤ c.sysProg.toNat ∧
        c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ c.asset.toNat ∧
        c.asset.toNat + lenOf s c.asset + 10336 ≤ 2 ^ 64 ∧
        c.buyer.toNat + lenOf s c.buyer + 10336 ≤ c.asset.toNat ∧
        c.buyer.toNat + lenOf s c.buyer + 10336 ≤ c.asset.toNat ∧
        c.buyer.toNat + lenOf s c.buyer + 10336 ≤ c.asset.toNat) := by
    rcases L.sysProg with h | ⟨h1, h2, h3, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3, by omega, by omega, by omega⟩
  exact ⟨L.drop, L.auth, Or.inl rfl, L.collection, L.asset, l6, L.coreProg, L.top, Or.inl rfl,
    Or.inl rfl, Or.inl rfl, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
    L.sysAfter⟩

/-- **`payAndMint` keeps every byte that no call it makes may write**, in any state where the accounts
are laid out as a claim's are, the stack is below them with room, and either the System program is as
lean-svm models it or the claim is free with nothing at the asset's address: every byte above the
stack that is neither the lamports of the buyer, of a treasury or of the asset, nor in what Metaplex
Core may write of the six accounts it is given (`Clear`). For any model of Core. -/
theorem payAndMint_keeps_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hm : (IsSystem s (AccountView.keyPtr c.sysProg) ∧ SystemModelled s) ∨
      (price = 0 ∧ s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) :
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) →
      (∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
        Clear s 0 s.stackSp.toNat A x) →
      s'.mem x = s.mem x := by
  intro x hx k1 k2 k3 k4 k5 k6 hcl
  have L' := L
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  rcases hm with ⟨hsys, hmodel⟩ | ⟨rfl, hnone⟩
  · obtain ⟨t, hmint, hsp1, hsp2, -, -, hfr⟩ := payAndMint_to_mint h L' (by omega) hstack hsys hmodel
    -- the payments and the sweep changed no account's length
    have hlen : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
        (A.toNat + 88 ≤ c.buyer.toNat + 72 ∨ c.buyer.toNat ≤ A.toNat) →
        (A.toNat + 88 ≤ c.treasury.toNat + 72 ∨ c.treasury.toNat ≤ A.toNat) →
        (A.toNat + 88 ≤ sp.t2.toNat + 72 ∨ sp.t2.toNat ≤ A.toNat) →
        (A.toNat + 88 ≤ sp.t3.toNat + 72 ∨ sp.t3.toNat ≤ A.toNat) →
        (A.toNat + 88 ≤ sp.t4.toNat + 72 ∨ sp.t4.toNat ≤ A.toNat) →
        (A.toNat + 88 ≤ c.asset.toNat + 72 ∨ c.asset.toNat ≤ A.toNat) →
        t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
      intro A g1 g2 g3 g4 g5 g6 g7 g8
      exact readU64_congr (by aw) fun y hy1 hy2 =>
        hfr y (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
          (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
          (by revert hy1 hy2; aw)
    have hx' : t.mem x = s.mem x := hfr x hx k1 k2 k3 k4 k5 k6
    refine (mint_keeps hmint hpp ?lengths (by omega) (by omega) x (by omega) ?clear).trans hx'
    case lengths =>
      exact hl.of_frame (hfr (c.drop + 88 + 9) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw))
        (hfr (c.drop + 88 + 10) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw) (by aw))
    case clear =>
      intro A hA
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := L'.six A hA
      exact (hcl A hA).of_len (hlen A (by omega) g2 g3 g4 g5 g6 g7 g8) (Or.inl (by omega))
  · rw [payAndMint_free_eq_mint hnone] at h
    exact mint_keeps h hpp hl (by omega) (by omega) x hx hcl

/-- **`payAndMint`, around its call to Core**, in any state where the accounts are laid out as a
claim's are, the stack is below them with room, and either the System program is as lean-svm models it
or the claim is free with nothing at the asset's address: the call is made from `w`, with the six
accounts at `accs` and Core's `CreateV1` of the NFT's name and URI at `data`; `w` differs from `s`
above the stack only in the lamports of the buyer, of the treasuries and of the asset, and has the same
other programs; and `payAndMint` ends with the check of what Core made, from the state `v` the call
left. -/
theorem payAndMint_call_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hm : (IsSystem s (AccountView.keyPtr c.sysProg) ∧ SystemModelled s) ∨
      (price = 0 ∧ s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) :
    ∃ (w v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) w = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      w.cpiHandler = s.cpiHandler ∧ 584 ≤ w.stackSp.toNat ∧ w.stackSp.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ w.stackSp.toNat + 1296 ∧
      w.stackSp.toNat ≤ data.toNat ∧ data.toNat + 224 ≤ c.buyer.toNat ∧ dataLen.toNat ≤ 216 ∧
      w.readU64 (accs + 0) = c.coreProg ∧ w.readU64 (accs + 8) = c.asset ∧
      w.readU64 (accs + 16) = c.collection ∧ w.readU64 (accs + 24) = c.auth ∧
      w.readU64 (accs + 32) = c.buyer ∧ w.readU64 (accs + 40) = c.sysProg ∧
      w.readBytes data dataLen.toNat = createV1
        (s.readBytes (AccountView.dataPtr c.drop + offName)
          (s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
        (mintUri s (AccountView.dataPtr c.drop) number) ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → w.mem x = s.mem x) := by
  have L' := L
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L'
  have hlt := c.auth.toNat_lt
  -- the payments and the sweep, if there are any
  obtain ⟨t0, hmint, hsp1, hsp2, hh0, hfr0⟩ : ∃ t0 : SvmState, mint c pp number t0 = .ok () s' ∧
      t0.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t0.stackSp.toNat + 1000 ∧
      t0.cpiHandler = s.cpiHandler ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t0.mem x = s.mem x := by
    rcases hm with ⟨hsys, hmodel⟩ | ⟨rfl, hnone⟩
    · obtain ⟨t0, hmint, hsp1, hsp2, -, hh, hfr⟩ := payAndMint_to_mint h L (by omega) hstack hsys hmodel
      exact ⟨t0, hmint, hsp1, hsp2, hh, hfr⟩
    · rw [payAndMint_free_eq_mint hnone] at h
      exact ⟨s, h, Nat.le_refl _, by omega, rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have hdrop : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      t0.mem x = s.mem x := fun x h1 h2 =>
    hfr0 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have e8 : (AccountView.dataPtr c.drop + offBump).toNat = c.drop.toNat + 96 := by
    show (c.drop + 88 + 8).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hdrop _ (by omega) (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  have r8 : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hdrop _ (by omega) (by omega)
  obtain ⟨w, v, accs, data, dataLen, hcall, hchk, hsw, hacc, hup, r0, r1, r2, r3, r4, r5, hbytes,
    hhw, hdata, hdl⟩ := mint_run hmint hpp (hl.of_frame r9 r10) (by omega) (by omega)
  rw [r8] at hcall
  rw [r9,
    VerifyNames.readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega),
    mintUri_congr (s := t0) (t := s) (by omega) fun x h1 h2 => hdrop x (by omega) (by omega)] at hbytes
  refine ⟨w, v, accs, data, dataLen, hcall, hchk, hhw.trans hh0, by omega, by omega, by omega,
    by omega, by omega, hdl, r0, r1, r2, r3, r4, r5, hbytes,
    fun x hx g1 g2 g3 g4 g5 g6 => (hup x (by omega)).trans (hfr0 x hx g1 g2 g3 g4 g5 g6)⟩

set_option maxHeartbeats 1000000 in
/-- **The lengths a claim's calls keep.** With `CallsKeepLengths`, a `payAndMint` of the claim, at any
of its new assets, leaves the lengths of the buyer's, the authority's, the collection's, the System
program's and Core's data as it found them, and the collection with room for its counts. -/
theorem payAndMint_keeps_lengths {s0 : SvmState} {c0 : ClaimAccounts} {a : AccountView}
    {sp : Splits} {pp : Pictures} {number price : UInt64} {s s' : SvmState}
    (h : payAndMint { c0 with asset := a } sp pp number price s = .ok () s') (hpp : pp.count = 0)
    (L : Layout s { c0 with asset := a } sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c0.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c0.drop))
    (hm : (IsSystem s (AccountView.keyPtr c0.sysProg) ∧ SystemModelled s) ∨
      (price = 0 ∧ s.readU64 (a + ABI.accLamportsOffset) = 0))
    (hkl : CallsKeepLengths s0 c0) (hh : s.cpiHandler = s0.cpiHandler)
    (hcore : IsCore s (AccountView.keyPtr c0.coreProg))
    (hdist : SameKey s (AccountView.keyPtr c0.auth) (AccountView.keyPtr c0.buyer) →
      SameKey s0 (AccountView.keyPtr c0.auth) (AccountView.keyPtr c0.buyer))
    (hfits : LeanDrop.VerifyCore.CollectionFits s c0.collection) :
    LeanDrop.VerifyCore.CollectionFits s' c0.collection ∧
      ∀ A ∈ [c0.buyer, c0.auth, c0.collection, c0.sysProg, c0.coreProg], ∀ x : UInt64,
        A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 → s'.mem x = s.mem x := by
  obtain ⟨w, v, accs, data, dataLen, hcall, hchk, hhw, hw1, hw2, hw3, hd1, hd2, hdl, r0, r1, r2, r3,
    r4, r5, hbytes, hfr⟩ := payAndMint_call_of_layout h hpp L hroom hstack hl hm
  dsimp only at hfr hchk
  have L' := L
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L'
  obtain ⟨-, -, -, hP⟩ := L.payees
  have hb1 := hP c0.treasury (by simp)
  have hb2 := hP sp.t2 (by simp)
  have hb3 := hP sp.t3 (by simp)
  have hb4 := hP sp.t4 (by simp)
  have hsix := L.six
  have l6x := L.sysProg
  dsimp only at hb1 hb2 hb3 hb4 hsix l1 l2 l3 l4 l5 l7 l8 l6 la m2 m3 m4 l6x
  -- `w` is `s` but for lamports, above the stack
  have hlen6 : ∀ A ∈ [c0.coreProg, a, c0.collection, c0.auth, c0.buyer, c0.sysProg],
      w.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hsix A hA
    exact readU64_congr (by aw) fun y hy1 hy2 =>
      hfr y (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw)
  have Lw : Layout w { c0 with asset := a, treasury := c0.buyer } ⟨c0.buyer, c0.buyer, c0.buyer⟩ :=
    (Layout.six_only L).of_lens fun A hA => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hlen6 _ (by simp)
  -- what Core is called with
  have hkey : ∀ A ∈ [c0.coreProg, c0.auth, c0.buyer], ∀ x : UInt64, A.toNat + 8 ≤ x.toNat →
      x.toNat < A.toNat + 40 → w.mem x = s.mem x := by
    intro A hA x h1 h2
    clear hb1 hb2 hb3 hb4
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl <;>
      exact hfr x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcW : IsCore w (AccountView.keyPtr c0.coreProg) :=
    isCore_of_frame hcore (by omega) (hkey c0.coreProg (by simp))
  have hdW : SameKey w (AccountView.keyPtr c0.auth) (AccountView.keyPtr c0.buyer) →
      SameKey s0 (AccountView.keyPtr c0.auth) (AccountView.keyPtr c0.buyer) := fun hw =>
    hdist ((sameKey_of_frame (by omega) (by omega) (hkey c0.auth (by simp))
      (hkey c0.buyer (by simp))).mp hw)
  have hcollW : ∀ x : UInt64, c0.collection.toNat + 80 ≤ x.toNat →
      x.toNat < c0.collection.toNat + 88 + lenOf s c0.collection → w.mem x = s.mem x := by
    intro x h1 h2
    have hlc := (hsix c0.collection (by simp)).2.2.2.2.2.2.2.2
    clear hb1 hb2 hb3 hb4 l6x hsix hkey hdW hlen6 hcW
    exact hfr x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hfitsW : LeanDrop.VerifyCore.CollectionFits w c0.collection := by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hsix c0.collection (by simp)
    exact collectionFits_of_eq hfits (by omega) hcollW
  obtain ⟨hfitsV, hkept⟩ := hkl w v a ⟨c0.buyer, c0.buyer, c0.buyer⟩ accs data dataLen _ _ _ _
    (hhw.trans hh) Lw (by omega) hd1 hd2 r0 r1 r2 r3 r4 r5 hbytes hdl hcW hdW hfitsW hcall
  -- and the check of what Core made writes only below where the call's stack ends
  obtain ⟨hsw', hcw'⟩ := coreCreateSigned_took hcall (by omega)
  obtain ⟨hsc, -, hfrc⟩ := checkMinted_frame hchk (by omega)
  have hvs : ∀ x : UInt64, w.stackSp.toNat ≤ x.toNat → s'.mem x = v.mem x :=
    fun x hx => hfrc x (by omega)
  refine ⟨?_, fun A hA x h1 h2 => ?_⟩
  · -- the collection: as Core left it, which has room for its counts
    have e := lenOf s c0.collection
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hsix c0.collection (by simp)
    have hlv : v.readU64 (c0.collection + ABI.accDataLenOffset) =
        w.readU64 (c0.collection + ABI.accDataLenOffset) :=
      readU64_congr (by aw) fun y hy1 hy2 => hkept c0.collection (by simp) y (by revert hy1; aw)
        (by revert hy2; aw)
    have hlw := hlen6 c0.collection (by simp)
    refine collectionFits_of_eq hfitsV (by rw [hlv, hlw]; omega) fun x h1 h2 => hvs x (by omega)
  · have hA6 : A ∈ [c0.coreProg, a, c0.collection, c0.auth, c0.buyer, c0.sysProg] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA ⊢
      rcases hA with h | h | h | h | h <;> simp [h]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hsix A hA6
    rw [hvs x (by omega), hkept A hA x h1 h2]
    exact hfr x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **What stays of a claim's accounts while it mints its NFTs past the first**, from the state `s` it
began in to a state `u` with the new assets `rest` still to mint: the same other programs; room on the
stack for the rest; the drop's data but for its two counts; the lengths of the claim's accounts' data
and of the new assets still to mint; the addresses of the buyer, the authority, the System program and
Core; the lamports at the new assets still to mint; and the collection's room for its counts. -/
structure Kept (s u : SvmState) (c : ClaimAccounts) (sp : Splits) (rest : List AccountView) : Prop where
  handler : u.cpiHandler = s.cpiHandler
  room : 1880 * rest.length ≤ u.stackSp.toNat
  stack : u.stackSp.toNat ≤ c.buyer.toNat
  drop : ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
    x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
    (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → u.mem x = s.mem x
  lens : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3, sp.t4]
      ++ rest, u.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset)
  keys : ∀ A ∈ [c.buyer, c.auth, c.sysProg, c.coreProg], ∀ x : UInt64, A.toNat + 8 ≤ x.toNat →
    x.toNat < A.toNat + 40 → u.mem x = s.mem x
  lamports : ∀ A ∈ rest, u.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset)
  fits : LeanDrop.VerifyCore.CollectionFits u c.collection

/-- Where things are, for the NFTs past the first: of the state `s` a claim began in, the claim's
accounts laid out as a claim's are (`Layout`), its other new assets after all of them, one after
another (`ExtrasPlaced`), and the buyer's receipt, on a drop with a limit, where its checks found it,
with its data at `rd`. -/
structure Placed (s : SvmState) (c : ClaimAccounts) (sp : Splits) (rd : Ptr) (limit : UInt64)
    (xs : List AccountView) : Prop where
  layout : Layout s c sp
  first : c.asset.toNat + lenOf s c.asset + 10336 ≤ c.sysProg.toNat
  extras : ExtrasPlaced s c sp xs
  low : c.buyer.toNat ≤ 2 ^ 48
  sizes : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg, sp.t2,
      sp.t3, sp.t4], lenOf s A ≤ 10485760
  receipt : limit = 0 ∨ ∃ receipt : AccountView,
    c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ receipt.toNat ∧
    rd = AccountView.dataPtr receipt ∧ receipt.toNat + 96 ≤ 2 ^ 64 ∧
    (∀ A ∈ xs, receipt.toNat + 96 + 10240 ≤ A.toNat) ∧
    (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → receipt.toNat + 96 ≤ T.toNat) ∧
    Follows s (fixedEntry s c) receipt

/-- What `payAndMint` takes of the stack, and that it leaves the other programs as they were. -/
theorem payAndMint_took_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hm : (IsSystem s (AccountView.keyPtr c.sysProg) ∧ SystemModelled s) ∨
      (price = 0 ∧ s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) :
    s'.cpiHandler = s.cpiHandler ∧ s'.stackSp.toNat ≤ s.stackSp.toNat ∧
      s.stackSp.toNat ≤ s'.stackSp.toNat + 1880 := by
  obtain ⟨w, v, accs, data, dataLen, hcall, hchk, hhw, hw1, hw2, hw3, -⟩ :=
    payAndMint_call_of_layout h hpp L hroom hstack hl hm
  obtain ⟨hsv, hhv⟩ := coreCreateSigned_took hcall (by omega)
  obtain ⟨hsc, hhc, -⟩ := checkMinted_frame hchk (by omega)
  exact ⟨hhc.trans (hhv.trans hhw), by omega, by omega⟩

/-- A byte is clear of an account `B` a call is given when it is before `B`'s owner, or past all
of what may be written of it. -/
theorem clear_of {t : SvmState} {B x : UInt64} {n : Nat}
    (hnw : B.toNat + 88 + lenOf t B + 10240 ≤ 2 ^ 64) (hen : n ≤ B.toNat + 80)
    (hout : x.toNat < B.toNat + 40 ∨ B.toNat + 88 + lenOf t B + 10240 ≤ x.toNat) :
    Clear t 0 n B x :=
  ⟨hnw, Or.inl hen, hout⟩

set_option maxHeartbeats 8000000 in
/-- **One more NFT keeps what `Kept` says**, and counts it: in the drop's two counts, one more minted
and the price more collected, as one step of the model; and on a drop with a limit, one more in the
buyer's receipt. The claim's accounts are where its checks found them (`Placed`), `a` is the next of
its other new assets (`rest` the ones after it), the System program is as lean-svm models it or the
claim is free with nothing at its new assets' addresses, Core keeps lengths (`CallsKeepLengths`), and
the drop's prefixes are a drop's. -/
theorem Kept.step {s u u' : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView} {a : AccountView} {rest : List AccountView}
    (hP : Placed s c sp rd limit xs) (hsuf : (a :: rest) <:+ xs)
    (hK : Kept s u c sp (a :: rest))
    (hm : SystemModelled s ∨ (price = 0 ∧ ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop))
    (h : mintOneMore c sp pp a rd price cap limit u = .ok () u') (hpp : pp.count = 0) :
    Kept s u' c sp rest ∧
      Math.claim (asDrop cap price (u.readU64 (AccountView.dataPtr c.drop + offMinted))
        (u.readU64 (AccountView.dataPtr c.drop + offCollected))) =
        some ((u'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat,
          asDrop cap price (u'.readU64 (AccountView.dataPtr c.drop + offMinted))
            (u'.readU64 (AccountView.dataPtr c.drop + offCollected))) ∧
      (u'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat =
        (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
      (u'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat ≤ cap.toNat ∧
      (u'.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat =
        (u.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat + price.toNat ∧
      (limit ≠ 0 → (u.readU64 rd).toNat < limit.toNat ∧
        (u'.readU64 rd).toNat = (u.readU64 rd).toNat + 1) ∧
      -- and the run, for what the layers after this one say of it
      ∃ (t u1 : SvmState) (number newCollected : UInt64),
        payAndMint { c with asset := a } sp pp number price t = .ok () u1 ∧
        Layout t { c with asset := a } sp ∧ 1880 ≤ t.stackSp.toNat ∧
        t.stackSp.toNat ≤ c.buyer.toNat ∧ Lengths t (AccountView.dataPtr c.drop) ∧
        ((IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
          (price = 0 ∧ t.readU64 (a + ABI.accLamportsOffset) = 0)) ∧
        IsSystem t (AccountView.keyPtr c.sysProg) ∧
        t.cpiHandler = s.cpiHandler ∧ t.stackSp = u.stackSp ∧
        (∀ x : UInt64, (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) →
          t.mem x = u.mem x) ∧
        u' = (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number).writeU64
          (AccountView.dataPtr c.drop + offCollected) newCollected ∧
        number.toNat = (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 := by
  -- where `a` and the rest are
  have hax : a ∈ xs := hsuf.subset (List.mem_cons_self ..)
  have hrx : ∀ A ∈ rest, A ∈ xs := fun A hA => hsuf.subset (List.mem_cons_of_mem _ hA)
  have hpair : ∀ A ∈ rest, a.toNat + lenOf s a + 10336 ≤ A.toNat := by
    have hp := hP.extras.apart.sublist hsuf.sublist
    exact fun A hA => List.rel_of_pairwise_cons hp hA
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := hP.extras.after a hax
  have L1 := hP.layout
  have hlow := hP.low
  have l1 := L1.drop
  have l2 := L1.auth
  have l3 := L1.treasury
  have l4 := L1.collection
  have l5 := L1.asset
  have l6 := hP.first
  have l7 := L1.coreProg
  have l8 := L1.top
  have m2 := L1.t2
  have m3 := L1.t3
  have m4 := L1.t4
  have l9 := L1.sysAfter
  have z1 := hP.sizes c.buyer (by simp)
  have z3 := hP.sizes c.auth (by simp)
  have z4 := hP.sizes c.treasury (by simp)
  have z5 := hP.sizes c.collection (by simp)
  have z7 := hP.sizes c.sysProg (by simp)
  have z8 := hP.sizes c.coreProg (by simp)
  have y2 := hP.sizes sp.t2 (by simp)
  have y3 := hP.sizes sp.t3 (by simp)
  have y4 := hP.sizes sp.t4 (by simp)
  have hrestP : ∀ A ∈ rest, a.toNat + lenOf s a + 10336 ≤ A.toNat ∧
      A.toNat + lenOf s A + 10336 ≤ 2251799813685248 := fun A hA =>
    ⟨hpair A hA, (hP.extras.after A (hrx A hA)).2.2.2.2.1⟩
  -- the receipt, where there is one
  have hR : limit = 0 ∨ ∃ R : AccountView, c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ R.toNat ∧
      rd.toNat = R.toNat + 88 ∧ R.toNat + 96 + 10240 ≤ a.toNat ∧
      (∀ A ∈ rest, R.toNat + 96 + 10240 ≤ A.toNat) ∧
      (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → R.toNat + 96 ≤ T.toNat) := by
    rcases hP.receipt with h0 | ⟨R, r1, rfl, r3, r4, r5, -⟩
    · exact Or.inl h0
    · exact Or.inr ⟨R, r1, dataPtr_toNat (by omega), r4 a hax, fun A hA => r4 A (hrx A hA), r5⟩
  -- the lengths, in `u`, are as they were
  have eU : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4] ++ (a :: rest), lenOf u A = lenOf s A := fun A hA => by rw [hK.lens A hA]
  -- the layout, with `a` as the asset
  have La : Layout s { c with asset := a } sp := layout_extra L1 hP.extras hax
  have Lu : Layout u { c with asset := a } sp := La.of_lens fun A hA => by
    apply hK.lens A
    simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append] at hA ⊢
    rcases hA with h | h | h | h | h | h | h | h | h | h <;> simp [h]
  obtain ⟨number, newCollected, t, u1, hstep, hrec, hpm, rfl⟩ := mintOneMore_run h
  -- the receipt's count, written before the calls, is all that `t` changes
  have hrd : (limit = 0 ∧ t = u) ∨ (limit ≠ 0 ∧ ∃ R : AccountView,
      c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ R.toNat ∧ rd.toNat = R.toNat + 88 ∧
      R.toNat + 96 + 10240 ≤ a.toNat ∧ (∀ A ∈ rest, R.toNat + 96 + 10240 ≤ A.toNat) ∧
      (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → R.toNat + 96 ≤ T.toNat) ∧
      (u.readU64 rd).toNat < limit.toNat ∧
      (u.readU64 rd + 1).toNat = (u.readU64 rd).toNat + 1 ∧ t = u.writeU64 rd (u.readU64 rd + 1)) := by
    rcases hrec with ⟨hl0, rfl⟩ | ⟨hl0, hlt, hadd, rfl⟩
    · exact Or.inl ⟨hl0, rfl⟩
    · rcases hR with h0 | ⟨R, r1, r2, r3, r4, r5⟩
      · exact absurd h0 hl0
      · exact Or.inr ⟨hl0, R, r1, r2, r3, r4, r5, hlt, hadd, rfl⟩
  have htu : ∀ x : UInt64, (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) →
      t.mem x = u.mem x := by
    intro x hx
    rcases hrd with ⟨-, rfl⟩ | ⟨hl0, R, r1, r2, r3, -, -, -, -, rfl⟩
    · rfl
    · rcases hx with h0 | hx
      · exact absurd h0 hl0
      · exact writeU64_frame _ _ _ _ (by omega) hx
  have hsp := hK.room
  simp only [List.length_cons] at hsp
  have hstk := hK.stack
  have htsp : t.stackSp = u.stackSp := by
    rcases hrd with ⟨-, rfl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ <;> rfl
  have hth : t.cpiHandler = u.cpiHandler := by
    rcases hrd with ⟨-, rfl⟩ | ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ <;> rfl
  -- what `t` holds that `payAndMint` goes by
  have hrdpos : limit = 0 ∨ (c.coreProg.toNat + lenOf s c.coreProg + 10336 + 88 ≤ rd.toNat ∧
      rd.toNat + 8 + 10240 ≤ a.toNat ∧ (∀ A ∈ rest, rd.toNat + 8 + 10240 ≤ A.toNat) ∧
      (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → rd.toNat + 8 ≤ T.toNat)) := by
    rcases hR with h0 | ⟨R, r1, r2, r3, r4, r5⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, by omega, fun A hA => by have := r4 A hA; omega,
        fun T hT hne => by have := r5 T hT hne; omega⟩
  have eT : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4] ++ (a :: rest), t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA
    rw [← hK.lens A hA]
    have hbd : A.toNat + 88 ≤ 2 ^ 64 := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | hA)
      all_goals first | omega | (have := (hrestP A hA).2; omega)
    have hA' : A.toNat + 88 ≤ rd.toNat ∨ rd.toNat + 8 ≤ A.toNat + 80 ∨ limit = 0 := by
      rcases hrdpos with h0 | ⟨r1, r2, r3, r4⟩
      · exact Or.inr (Or.inr h0)
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hA
        rcases hA with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | hA)
        · left; omega
        · left; omega
        · left; omega
        · left; omega
        · left; omega
        · left; omega
        · by_cases hb : sp.t2.toNat = c.buyer.toNat
          · left; omega
          · right; left; have := r4 sp.t2 (by simp) hb; omega
        · by_cases hb : sp.t3.toNat = c.buyer.toNat
          · left; omega
          · right; left; have := r4 sp.t3 (by simp) hb; omega
        · by_cases hb : sp.t4.toNat = c.buyer.toNat
          · left; omega
          · right; left; have := r4 sp.t4 (by simp) hb; omega
        · right; left; omega
        · right; left; have := r3 A hA; omega
    exact readU64_congr (by aw) fun y h1 h2 => htu y (by
      have e : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by aw
      rw [e] at h1 h2
      rcases hA' with h | h | h
      · right; left; omega
      · right; right; omega
      · left; exact h)
  have La' := La
  have Lt : Layout t { c with asset := a } sp := La.of_lens fun A hA => by
    apply eT A
    simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append] at hA ⊢
    rcases hA with h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the drop's data in `t`, `u` and `s`
  have hdropT : ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → t.mem x = s.mem x := by
    intro x h1 h2 h3
    refine (htu x ?_).trans (hK.drop x h1 h2 h3)
    rcases hrdpos with h0 | ⟨r1, -⟩
    · exact Or.inl h0
    · right; left; omega
  have hlt : Lengths t (AccountView.dataPtr c.drop) :=
    hl.of_frame (hdropT _ (by show _ ≤ (c.drop + 88 + 9).toNat; aw)
        (by show (c.drop + 88 + 9).toNat < _; aw) (by left; show (c.drop + 88 + 9).toNat < _; aw))
      (hdropT _ (by show _ ≤ (c.drop + 88 + 10).toNat; aw)
        (by show (c.drop + 88 + 10).toNat < _; aw) (by left; show (c.drop + 88 + 10).toNat < _; aw))
  have hkeysT : ∀ A ∈ [c.buyer, c.auth, c.sysProg, c.coreProg], ∀ x : UInt64, A.toNat + 8 ≤ x.toNat →
      x.toNat < A.toNat + 40 → t.mem x = s.mem x := by
    intro A hA x h1 h2
    refine (htu x ?_).trans (hK.keys A hA x h1 h2)
    rcases hrdpos with h0 | ⟨r1, -⟩
    · exact Or.inl h0
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      right; left; rcases hA with rfl | rfl | rfl | rfl <;> omega
  have hth' : t.cpiHandler = s.cpiHandler := hth.trans hK.handler
  have hmt : (IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
      (price = 0 ∧ t.readU64 (a + ABI.accLamportsOffset) = 0) := by
    rcases hm with hm | ⟨hp0, hz⟩
    · exact Or.inl ⟨isSystem_of_frame hsys (by omega) (hkeysT c.sysProg (by simp)),
        hm.of_handler hth'⟩
    · refine Or.inr ⟨hp0, ?_⟩
      rw [← hz a hax, ← hK.lamports a (by simp)]
      exact readU64_congr (by show (a + 72).toNat + 8 ≤ _; aw) fun y h1 h2 => htu y (by
        rcases hrdpos with h0 | ⟨-, r2, -⟩
        · exact Or.inl h0
        · right; right; revert h1; show (a + 72).toNat ≤ _ → _; aw)
  have hroomT : 1880 ≤ t.stackSp.toNat := by rw [htsp]; omega
  have hstkT : t.stackSp.toNat ≤ c.buyer.toNat := by rw [htsp]; exact hstk
  have hk := payAndMint_keeps_of_layout hpm hpp Lt hroomT hstkT hlt hmt
  obtain ⟨hh1, hs1, hs2⟩ := payAndMint_took_of_layout hpm hpp Lt hroomT hstkT hlt hmt
  have hcoreT : IsCore t (AccountView.keyPtr c.coreProg) :=
    isCore_of_frame hcore (by omega) (hkeysT c.coreProg (by simp))
  have hsameT : SameKey t (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) →
      SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) := fun hw =>
    (sameKey_of_frame (by omega) (by omega) (hkeysT c.auth (by simp)) (hkeysT c.buyer (by simp))).mp hw
  have hfitsT : LeanDrop.VerifyCore.CollectionFits t c.collection := by
    have hlc : lenOf u c.collection = lenOf s c.collection := eU c.collection (by simp)
    refine collectionFits_of_eq hK.fits (by rw [hlc]; omega) fun x h1 h2 => htu x ?_
    rcases hrdpos with h0 | ⟨r1, -⟩
    · exact Or.inl h0
    · right; left; omega
  obtain ⟨hfits1, hkl1⟩ := payAndMint_keeps_lengths hpm hpp Lt hroomT hstkT hlt hmt hkl hth' hcoreT
    hsameT hfitsT
  dsimp only at hk hkl1
  have elen : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4] ++ (a :: rest), lenOf t A = lenOf s A := fun A hA => by rw [eT A hA]
  have eB := elen c.buyer (by simp)
  have eAu := elen c.auth (by simp)
  have eC := elen c.collection (by simp)
  have eS := elen c.sysProg (by simp)
  have eK := elen c.coreProg (by simp)
  have eA := elen a (by simp)
  have hw : ∀ x : UInt64, (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
        (AccountView.dataPtr c.drop + offCollected) newCollected).mem x = u1.mem x := by
    intro x hc
    rw [writeU64_frame _ _ _ _ (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)
      (by show x.toNat < (c.drop + 88 + 40).toNat ∨ (c.drop + 88 + 40).toNat + 8 ≤ x.toNat
          have : (c.drop + 88 + 40).toNat = (AccountView.dataPtr c.drop).toNat + 40 := by rw [hd]; aw
          omega),
      writeU64_frame _ _ _ _ (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw)
      (by show x.toNat < (c.drop + 88 + 32).toNat ∨ (c.drop + 88 + 32).toNat + 8 ≤ x.toNat
          have : (c.drop + 88 + 32).toNat = (AccountView.dataPtr c.drop).toNat + 32 := by rw [hd]; aw
          omega)]
  -- every byte that is not one the calls or the program may write, from `u` to `u'`
  have hgen : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < a.toNat + 72 ∨ a.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.coreProg.toNat + 40 ∨
        c.coreProg.toNat + 88 + lenOf s c.coreProg + 10240 ≤ x.toNat) →
      (x.toNat < a.toNat + 40 ∨ a.toNat + 88 + lenOf s a + 10240 ≤ x.toNat) →
      (x.toNat < c.collection.toNat + 40 ∨
        c.collection.toNat + 88 + lenOf s c.collection + 10240 ≤ x.toNat) →
      (x.toNat < c.auth.toNat + 40 ∨ c.auth.toNat + 88 + lenOf s c.auth + 10240 ≤ x.toNat) →
      (x.toNat < c.buyer.toNat + 40 ∨ c.buyer.toNat + 88 + lenOf s c.buyer + 10240 ≤ x.toNat) →
      (x.toNat < c.sysProg.toNat + 40 ∨
        c.sysProg.toNat + 88 + lenOf s c.sysProg + 10240 ≤ x.toNat) →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
        (AccountView.dataPtr c.drop + offCollected) newCollected).mem x = u.mem x := by
    intro x hx k1 k2 k3 k4 k5 k6 q1 q2 q3 q4 q5 q6 hr hc
    have hsix := La'.six
    dsimp only at hsix
    obtain ⟨-, n1, -⟩ := hsix c.coreProg (by simp)
    have n1 := (hsix c.coreProg (by simp)).2.2.2.2.2.2.2.2
    have n2 := (hsix a (by simp)).2.2.2.2.2.2.2.2
    have n3 := (hsix c.collection (by simp)).2.2.2.2.2.2.2.2
    have n4 := (hsix c.auth (by simp)).2.2.2.2.2.2.2.2
    have n5 := (hsix c.buyer (by simp)).2.2.2.2.2.2.2.2
    have n6 := (hsix c.sysProg (by simp)).2.2.2.2.2.2.2.2
    rw [hw x hc, hk x (by rw [htsp]; exact hx) k1 k2 k3 k4 k5 k6 ?_]
    · exact htu x hr
    intro X hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    · exact clear_of (by rw [eK]; omega) (by omega) (by rw [eK]; exact q1)
    · exact clear_of (by rw [eA]; omega) (by omega) (by rw [eA]; exact q2)
    · exact clear_of (by rw [eC]; omega) (by omega) (by rw [eC]; exact q3)
    · exact clear_of (by rw [eAu]; omega) (by omega) (by rw [eAu]; exact q4)
    · exact clear_of (by rw [eB]; omega) (by omega) (by rw [eB]; exact q5)
    · exact clear_of (by rw [eS]; omega) (by omega) (by rw [eS]; exact q6)
  have hdr := hd
  rw [hd] at hgen hw
  -- the lengths that the calls may write, but leave
  have hfive : ∀ A ∈ [c.buyer, c.auth, c.collection, c.sysProg, c.coreProg],
      (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
        (AccountView.dataPtr c.drop + offCollected) newCollected).readU64 (A + ABI.accDataLenOffset)
        = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA
    have hA' : c.buyer.toNat ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64 ∧
        (A.toNat + 88 ≤ c.drop.toNat + 88 + 32 ∨ c.drop.toNat + 88 + 48 ≤ A.toNat + 80) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> omega
    have hfix : A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
        sp.t4] ++ (a :: rest) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← eT A hfix]
    exact readU64_congr (by aw) fun y h1 h2 => by
      have e : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by aw
      rw [e] at h1 h2
      rw [hw y (by omega)]
      exact hkl1 A hA y h1 h2
  have hstkU := hK.stack
  have hR' := hrdpos
  obtain ⟨hmodel, hnum, hcap, hnc, -⟩ := claimStep_ok _ _ _ _ _ _ _ _ hstep
  have rmint : (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
      (AccountView.dataPtr c.drop + offCollected) newCollected).readU64
        (AccountView.dataPtr c.drop + offMinted) = number := by
    rw [read_other_field _ _ _ _ _ (by omega) (by decide) (by decide) (by decide)]
    exact Bytes.readU64_writeU64_same _ _ _
  have rcol : (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
      (AccountView.dataPtr c.drop + offCollected) newCollected).readU64
        (AccountView.dataPtr c.drop + offCollected) = newCollected :=
    Bytes.readU64_writeU64_same _ _ _
  refine ⟨⟨hh1.trans hth', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ⟨t, u1, number, newCollected, hpm, Lt, hroomT, hstkT, hlt, hmt,
      isSystem_of_frame hsys (by omega) (hkeysT c.sysProg (by simp)), hth', htsp, htu, rfl, hnum⟩⟩
  · show 1880 * rest.length ≤ u1.stackSp.toNat
    rw [htsp] at hs2; omega
  · show u1.stackSp.toNat ≤ c.buyer.toNat
    rw [htsp] at hs1; omega
  · -- the drop's data, but for its counts
    intro x h1 h2 h3
    rw [hdr] at h1 h2 h3
    rw [hgen x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases hR' with h | ⟨r1, -⟩
          · exact Or.inl h
          · right; left; omega) (by omega)]
    exact hK.drop x (by rw [hdr]; omega) (by rw [hdr]; omega) (by rw [hdr]; omega)
  · -- the lengths
    intro A hA
    have hbyte : ∀ A' : AccountView, A' ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg,
        c.coreProg, sp.t2, sp.t3, sp.t4] ++ (a :: rest) → A'.toNat + 88 ≤ 2 ^ 64 →
        (∀ y : UInt64, A'.toNat + 80 ≤ y.toNat → y.toNat < A'.toNat + 88 →
          (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
            (AccountView.dataPtr c.drop + offCollected) newCollected).mem y = u.mem y) →
        (u1.writeU64 (AccountView.dataPtr c.drop + offMinted) number |>.writeU64
          (AccountView.dataPtr c.drop + offCollected) newCollected).readU64
            (A' + ABI.accDataLenOffset) = s.readU64 (A' + ABI.accDataLenOffset) := by
      intro A' hA' hnw hy
      rw [← hK.lens A' hA']
      exact readU64_congr (by aw) fun y h1 h2 => by
        have e : (A' + ABI.accDataLenOffset).toNat = A'.toNat + 80 := by aw
        rw [e] at h1 h2
        exact hy y h1 h2
    have hrd2 : limit = 0 ∨ (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat →
        rd.toNat + 8 ≤ T.toNat) ∧ c.coreProg.toNat + lenOf s c.coreProg + 10336 + 88 ≤ rd.toNat ∧
        (∀ A ∈ rest, rd.toNat + 8 + 10240 ≤ A.toNat) := by
      rcases hR' with h | ⟨r1, -, r3, r4⟩
      · exact Or.inl h
      · exact Or.inr ⟨r4, r1, r3⟩
    have hmem : A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
        sp.t4] ++ (a :: rest) := by
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hA ⊢
      rcases hA with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hrdF : ∀ y : UInt64, y.toNat < c.coreProg.toNat + 88 →
        limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
      intro y hy
      rcases hrd2 with h | ⟨-, r1, -⟩
      · exact Or.inl h
      · right; left; omega
    have hrdT2 : ∀ T ∈ [sp.t2, sp.t3, sp.t4], ∀ y : UInt64, T.toNat ≠ c.buyer.toNat →
        T.toNat + 72 ≤ y.toNat → limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
      intro T hT y hne hy
      rcases hrd2 with h | ⟨r4, -, -⟩
      · exact Or.inl h
      · right; right; have := r4 T hT hne; omega
    have hrdA : ∀ A ∈ rest, ∀ y : UInt64, A.toNat ≤ y.toNat →
        limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
      intro A hA y hy
      rcases hrd2 with h | ⟨-, -, r3⟩
      · exact Or.inl h
      · right; right; have := r3 A hA; omega
    have m23 := L1.t23
    have m24 := L1.t24
    have m34 := L1.t34
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hA
    · exact hfive c.buyer (by simp)
    · exact hfive c.auth (by simp)
    · by_cases hb : c.treasury.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ hmem (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdF y (by omega)) (by omega)
    · exact hfive c.collection (by simp)
    · exact hfive c.sysProg (by simp)
    · exact hfive c.coreProg (by simp)
    · by_cases hb : sp.t2.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ hmem (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdT2 sp.t2 (by simp) y hb (by omega)) (by omega)
    · by_cases hb : sp.t3.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ hmem (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdT2 sp.t3 (by simp) y hb (by omega)) (by omega)
    · by_cases hb : sp.t4.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ hmem (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdT2 sp.t4 (by simp) y hb (by omega)) (by omega)
    · obtain ⟨p1, p2⟩ := hrestP A hA
      refine hbyte _ hmem (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (hrdA A hA y (by omega)) (by omega)
  · -- the addresses
    intro A hA x h1 h2
    have hA' : A ∈ [c.buyer, c.auth, c.sysProg, c.coreProg] := hA
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rw [← hK.keys A hA' x h1 h2]
    rcases hA with rfl | rfl | rfl | rfl <;>
    exact hgen x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rcases hR' with h | ⟨r1, -⟩
          · exact Or.inl h
          · right; left; omega) (by omega)
  · -- the lamports at the new assets still to mint
    intro A hA
    obtain ⟨p1, p2⟩ := hrestP A hA
    rw [← hK.lamports A (List.mem_cons_of_mem _ hA)]
    exact readU64_congr (by show (A + 72).toNat + 8 ≤ _; aw) fun y h1 h2 => by
      have e : (A + ABI.accLamportsOffset).toNat = A.toNat + 72 := by aw
      rw [e] at h1 h2
      exact hgen y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rcases hR' with h | ⟨r1, r2, r3, -⟩
            · exact Or.inl h
            · right; right; have := r3 A hA; omega) (by omega)
  · -- the collection's room
    have hlc := hfive c.collection (by simp)
    have hlc1 : lenOf u1 c.collection = lenOf s c.collection := by
      rw [← hlc]
      congr 1
      exact (readU64_congr (by aw) fun y h1 h2 => hw y (by
        have e : (c.collection + ABI.accDataLenOffset).toNat = c.collection.toNat + 80 := by aw
        rw [e] at h1 h2; omega)).symm
    exact collectionFits_of_eq hfits1 (by rw [hlc1]; omega) fun x h1 h2 => hw x (by omega)
  · rw [rmint, rcol]; exact hmodel
  · rw [rmint]; exact hnum
  · rw [rmint]; exact hcap
  · rw [rcol]; exact hnc
  · -- the buyer's count
    intro hl0
    rcases hrd with ⟨h0, -⟩ | ⟨-, R, r1, r2, r3, r4, r5, hlt, hadd, ht⟩
    · exact absurd h0 hl0
    refine ⟨hlt, ?_⟩
    have q2 := r5 sp.t2 (by simp)
    have q3 := r5 sp.t3 (by simp)
    have q4 := r5 sp.t4 (by simp)
    have hrdT : t.readU64 rd = u.readU64 rd + 1 := by
      rw [ht]; exact Bytes.readU64_writeU64_same _ _ _
    rw [← hadd, ← hrdT]
    congr 1
    exact readU64_congr (by omega) fun y h1 h2 => by
      rw [hw y (by omega)]
      exact hk y (by rw [htsp]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (fun X hX => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
          rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
          · exact clear_of (by rw [eK]; omega) (by omega) (by rw [eK]; omega)
          · exact clear_of (by rw [eA]; omega) (by omega) (by rw [eA]; omega)
          · exact clear_of (by rw [eC]; omega) (by omega) (by rw [eC]; omega)
          · exact clear_of (by rw [eAu]; omega) (by omega) (by rw [eAu]; omega)
          · exact clear_of (by rw [eB]; omega) (by omega) (by rw [eB]; omega)
          · exact clear_of (by rw [eS]; omega) (by omega) (by rw [eS]; omega))


/-- **The NFTs past the first, one after another**: from a state where `Kept` holds of the new assets
`rest` still to mint, the `mintOneMore`s at them keep it, count `rest.length` more NFTs, which are the
model's next `rest.length` claims, all going through (`LeanDrop.Math.claims`), and on a drop with a
limit add as many to the buyer's receipt, never passing the limit. -/
theorem Kept.mints {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView}
    (hP : Placed s c sp rd limit xs)
    (hm : SystemModelled s ∨ (price = 0 ∧ ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop)) (hpp : pp.count = 0) :
    ∀ (rest : List AccountView) (u u' : SvmState), rest <:+ xs → Kept s u c sp rest →
      Mints c sp pp rd price cap limit rest u u' →
      Kept s u' c sp [] ∧
      Math.claims (asDrop cap price (u.readU64 (AccountView.dataPtr c.drop + offMinted))
        (u.readU64 (AccountView.dataPtr c.drop + offCollected))) rest.length =
        (List.range' ((u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1) rest.length,
          asDrop cap price (u'.readU64 (AccountView.dataPtr c.drop + offMinted))
            (u'.readU64 (AccountView.dataPtr c.drop + offCollected))) ∧
      (u'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat =
        (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + rest.length ∧
      (u'.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat =
        (u.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat + rest.length * price.toNat ∧
      (rest ≠ [] → (u'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat ≤ cap.toNat) ∧
      (limit ≠ 0 → (u'.readU64 rd).toNat = (u.readU64 rd).toNat + rest.length ∧
        (rest ≠ [] → (u'.readU64 rd).toNat ≤ limit.toNat)) := by
  intro rest
  induction rest with
  | nil =>
    intro u u' _ hK hm'
    cases hm'
    exact ⟨hK, rfl, by simp, by simp, fun h => absurd rfl h, fun _ => ⟨by simp, fun h => absurd rfl h⟩⟩
  | cons a rest ih =>
    intro u u' hsuf hK hm'
    cases hm' with
    | cons hstep hrest =>
      rename_i t
      obtain ⟨hK', hmodel, hnum, hcap, hcol, hrc, -⟩ :=
        Kept.step hP hsuf hK hm hsys hcore hkl hl hstep hpp
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ih t u' (List.IsSuffix.trans (List.suffix_cons a rest) hsuf)
        hK' hrest
      refine ⟨k1, ?_, ?_, ?_, fun _ => ?_, fun hl0 => ?_⟩
      · simp only [List.length_cons]
        rw [Math.claims, hmodel]
        simp only
        rw [k2, hnum, List.range'_succ]
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons, Nat.succ_mul]; omega
      · by_cases hr : rest = []
        · subst hr; cases hrest; exact hcap
        · exact k5 hr
      · obtain ⟨r1, r2⟩ := hrc hl0
        obtain ⟨r3, r4⟩ := k6 hl0
        refine ⟨by simp only [List.length_cons]; omega, fun _ => ?_⟩
        by_cases hr : rest = []
        · subst hr; cases hrest; omega
        · exact r4 hr


set_option maxHeartbeats 8000000 in
/-- **What stays after a claim's first NFT**: `Kept`, of its other new assets, in the state `s7` the
first NFT left, given what `claim_around_its_calls` says of the way there: the first `payAndMint`
from `t` to `s3`, `t` the state `s` but for the stack, and from `s3` to `s7` only the drop's two counts
and the buyer's receipt written. -/
theorem Kept.first {s t s3 s7 : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {number price limit : UInt64} {xs : List AccountView}
    (hP : Placed s c sp rd limit xs) (hxs : xs.length ≤ 4)
    (hpm : payAndMint c sp pp number price t = .ok () s3) (hpp : pp.count = 0)
    (hroom0 : 10440 ≤ s.stackSp.toNat)
    (htsp : t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 360)
    (htstk : t.stackSp.toNat ≤ c.buyer.toNat)
    (hup : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y)
    (hth : t.cpiHandler = s.cpiHandler)
    (hm : SystemModelled s ∨ (price = 0 ∧ s.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop))
    (hfits : LeanDrop.VerifyCore.CollectionFits s c.collection)
    (h7 : ∀ x : UInt64,
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) → s7.mem x = s3.mem x)
    (hsp7 : s7.stackSp = s3.stackSp) (hh7 : s7.cpiHandler = s3.cpiHandler) :
    Kept s s7 c sp xs := by
  have L1 := hP.layout
  have hlow := hP.low
  have l1 := L1.drop
  have l2 := L1.auth
  have l3 := L1.treasury
  have l4 := L1.collection
  have l5 := L1.asset
  have l6 := hP.first
  have l7 := L1.coreProg
  have l8 := L1.top
  have m2 := L1.t2
  have m3 := L1.t3
  have m4 := L1.t4
  have m23 := L1.t23
  have m24 := L1.t24
  have m34 := L1.t34
  have l9 := L1.sysAfter
  have z1 := hP.sizes c.buyer (by simp)
  have z3 := hP.sizes c.auth (by simp)
  have z4 := hP.sizes c.treasury (by simp)
  have z5 := hP.sizes c.collection (by simp)
  have z6 := hP.sizes c.asset (by simp)
  have z7 := hP.sizes c.sysProg (by simp)
  have z8 := hP.sizes c.coreProg (by simp)
  have y2 := hP.sizes sp.t2 (by simp)
  have y3 := hP.sizes sp.t3 (by simp)
  have y4 := hP.sizes sp.t4 (by simp)
  have hx : ∀ A ∈ xs, c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ A.toNat ∧
      sp.t2.toNat + lenOf s sp.t2 + 10336 ≤ A.toNat ∧ sp.t3.toNat + lenOf s sp.t3 + 10336 ≤ A.toNat ∧
      sp.t4.toNat + lenOf s sp.t4 + 10336 ≤ A.toNat ∧ A.toNat + lenOf s A + 10336 ≤ 2251799813685248 :=
    fun A hA => by
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := hP.extras.after A hA
      exact ⟨g1, g2, g3, g4, g5⟩
  have hrd2 : limit = 0 ∨ (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat →
      rd.toNat + 8 ≤ T.toNat) ∧ c.coreProg.toNat + lenOf s c.coreProg + 10336 + 88 ≤ rd.toNat ∧
      (∀ A ∈ xs, rd.toNat + 8 + 10240 ≤ A.toNat) := by
    rcases hP.receipt with h0 | ⟨R, r1, rfl, r3, r4, r5, -⟩
    · exact Or.inl h0
    · have e := dataPtr_toNat (A := R) (by omega)
      exact Or.inr ⟨fun T hT hne => by have := r5 T hT hne; omega, by omega,
        fun A hA => by have := r4 A hA; omega⟩
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- `t` is `s` above the buyer
  have eT : ∀ A : AccountView, c.buyer.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := fun A h1 h2 =>
    readU64_congr (by aw) fun y hy1 _ => hup y (by revert hy1; aw)
  have hlt : Lengths t (AccountView.dataPtr c.drop) :=
    hl.of_frame (hup _ (by show _ ≤ (c.drop + 88 + 9).toNat; aw))
      (hup _ (by show _ ≤ (c.drop + 88 + 10).toNat; aw))
  have Lt : Layout t c sp := L1.of_frame hup
  have hmt : (IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
      (price = 0 ∧ t.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    rcases hm with hm | ⟨hp0, hz, -⟩
    · exact Or.inl ⟨isSystem_of_frame hsys (by omega) fun y h1 _ => hup y (by omega),
        hm.of_handler hth⟩
    · refine Or.inr ⟨hp0, ?_⟩
      rw [← hz]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y h1 _ =>
        hup y (by revert h1; show (c.asset + 72).toNat ≤ _ → _; aw)
  have hroomT : 1880 ≤ t.stackSp.toNat := by omega
  have hk := payAndMint_keeps_of_layout hpm hpp Lt hroomT htstk hlt hmt
  obtain ⟨hh1, hs1, hs2⟩ := payAndMint_took_of_layout hpm hpp Lt hroomT htstk hlt hmt
  have hkeysT : ∀ A ∈ [c.auth, c.buyer, c.coreProg], ∀ x : UInt64, A.toNat + 8 ≤ x.toNat →
      x.toNat < A.toNat + 40 → t.mem x = s.mem x := by
    intro A hA x h1 h2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    exact hup x (by rcases hA with rfl | rfl | rfl <;> omega)
  have hcoreT : IsCore t (AccountView.keyPtr c.coreProg) :=
    isCore_of_frame hcore (by omega) (hkeysT c.coreProg (by simp))
  have hsameT : SameKey t (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) →
      SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) := fun hw =>
    (sameKey_of_frame (by omega) (by omega) (hkeysT c.auth (by simp)) (hkeysT c.buyer (by simp))).mp hw
  have hfitsT : LeanDrop.VerifyCore.CollectionFits t c.collection :=
    collectionFits_of_eq hfits (by omega) fun x h1 h2 => hup x (by omega)
  have hc' : ({ c with asset := c.asset } : ClaimAccounts) = c := rfl
  rw [← hc'] at hpm
  obtain ⟨hfits1, hkl1⟩ := payAndMint_keeps_lengths hpm hpp (by rw [hc']; exact Lt) hroomT htstk hlt
    (by rw [hc'] at hmt; exact hmt) hkl hth hcoreT hsameT hfitsT
  rw [hc'] at hpm
  -- every byte that is not one the calls or the program may write, from `s` to `s7`
  have hgen : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.coreProg.toNat + 40 ∨
        c.coreProg.toNat + 88 + lenOf s c.coreProg + 10240 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 88 + lenOf s c.asset + 10240 ≤ x.toNat) →
      (x.toNat < c.collection.toNat + 40 ∨
        c.collection.toNat + 88 + lenOf s c.collection + 10240 ≤ x.toNat) →
      (x.toNat < c.auth.toNat + 40 ∨ c.auth.toNat + 88 + lenOf s c.auth + 10240 ≤ x.toNat) →
      (x.toNat < c.buyer.toNat + 40 ∨ c.buyer.toNat + 88 + lenOf s c.buyer + 10240 ≤ x.toNat) →
      (x.toNat < c.sysProg.toNat + 40 ∨
        c.sysProg.toNat + 88 + lenOf s c.sysProg + 10240 ≤ x.toNat) →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) →
      (x.toNat < c.drop.toNat + 88 + 32 ∨ c.drop.toNat + 88 + 48 ≤ x.toNat) →
      s7.mem x = s.mem x := by
    intro x hx k1 k2 k3 k4 k5 k6 q1 q2 q3 q4 q5 q6 hr hc
    have eK := eT c.coreProg (by omega) (by omega)
    have eA := eT c.asset (by omega) (by omega)
    have eC := eT c.collection (by omega) (by omega)
    have eAu := eT c.auth (by omega) (by omega)
    have eB := eT c.buyer (by omega) (by omega)
    have eS := eT c.sysProg (by omega) (by omega)
    rw [h7 x (by omega) hr, hk x (by omega) k1 k2 k3 k4 k5 k6 ?_]
    · exact hup x hx
    intro X hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    · exact clear_of (by rw [eK]; omega) (by omega) (by rw [eK]; exact q1)
    · exact clear_of (by rw [eA]; omega) (by omega) (by rw [eA]; exact q2)
    · exact clear_of (by rw [eC]; omega) (by omega) (by rw [eC]; exact q3)
    · exact clear_of (by rw [eAu]; omega) (by omega) (by rw [eAu]; exact q4)
    · exact clear_of (by rw [eB]; omega) (by omega) (by rw [eB]; exact q5)
    · exact clear_of (by rw [eS]; omega) (by omega) (by rw [eS]; exact q6)
  have hrdF : ∀ y : UInt64, y.toNat < c.coreProg.toNat + 88 →
      limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
    intro y hy
    rcases hrd2 with h | ⟨-, r1, -⟩
    · exact Or.inl h
    · right; left; omega
  have hrdT2 : ∀ T ∈ [sp.t2, sp.t3, sp.t4], ∀ y : UInt64, T.toNat ≠ c.buyer.toNat →
      T.toNat + 72 ≤ y.toNat → limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
    intro T hT y hne hy
    rcases hrd2 with h | ⟨r4, -, -⟩
    · exact Or.inl h
    · right; right; have := r4 T hT hne; omega
  have hrdA : ∀ A ∈ xs, ∀ y : UInt64, A.toNat ≤ y.toNat →
      limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
    intro A hA y hy
    rcases hrd2 with h | ⟨-, -, r3⟩
    · exact Or.inl h
    · right; right; have := r3 A hA; omega
  -- the lengths the calls may write, but leave
  have hfive : ∀ A ∈ [c.buyer, c.auth, c.collection, c.sysProg, c.coreProg],
      s7.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A hA
    have hA' : c.buyer.toNat ≤ A.toNat ∧ A.toNat + 88 ≤ c.coreProg.toNat + 88 ∧
        (A.toNat + 88 ≤ c.drop.toNat + 88 + 32 ∨ c.drop.toNat + 88 + 48 ≤ A.toNat + 80) := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [← eT A (by omega) (by omega)]
    exact readU64_congr (by aw) fun y h1 h2 => by
      have e : (A + ABI.accDataLenOffset).toNat = A.toNat + 80 := by aw
      rw [e] at h1 h2
      rw [h7 y (by omega) (hrdF y (by omega))]
      exact hkl1 A hA y h1 h2
  have hbyte : ∀ A' : AccountView, c.buyer.toNat ≤ A'.toNat → A'.toNat + 88 ≤ 2 ^ 64 →
      (∀ y : UInt64, A'.toNat + 80 ≤ y.toNat → y.toNat < A'.toNat + 88 → s7.mem y = s.mem y) →
      s7.readU64 (A' + ABI.accDataLenOffset) = s.readU64 (A' + ABI.accDataLenOffset) := by
    intro A' h0 hnw hy
    exact readU64_congr (by aw) fun y h1 h2 => by
      have e : (A' + ABI.accDataLenOffset).toNat = A'.toNat + 80 := by aw
      rw [e] at h1 h2
      exact hy y h1 h2
  refine ⟨hh7.trans (hh1.trans hth), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp7]
    have : 1880 * xs.length ≤ 7520 := by omega
    omega
  · rw [hsp7]; omega
  · intro x h1 h2 h3
    rw [hd] at h1 h2 h3
    exact hgen x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hrdF x (by omega))
      (by omega)
  · intro A hA
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hA
    · exact hfive c.buyer (by simp)
    · exact hfive c.auth (by simp)
    · by_cases hb : c.treasury.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ (by omega) (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdF y (by omega)) (by omega)
    · exact hfive c.collection (by simp)
    · exact hfive c.sysProg (by simp)
    · exact hfive c.coreProg (by simp)
    · by_cases hb : sp.t2.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ (by omega) (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdT2 sp.t2 (by simp) y hb (by omega)) (by omega)
    · by_cases hb : sp.t3.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ (by omega) (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdT2 sp.t3 (by simp) y hb (by omega)) (by omega)
    · by_cases hb : sp.t4.toNat = c.buyer.toNat
      · rw [UInt64.toNat_inj.mp hb]; exact hfive c.buyer (by simp)
      · refine hbyte _ (by omega) (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (hrdT2 sp.t4 (by simp) y hb (by omega)) (by omega)
    · obtain ⟨p1, p2, p3, p4, p5⟩ := hx A hA
      refine hbyte _ (by omega) (by omega) fun y h1 h2 => hgen y (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (hrdA A hA y (by omega)) (by omega)
  · intro A hA x h1 h2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl <;>
    exact hgen x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (hrdF x (by omega))
      (by omega)
  · intro A hA
    obtain ⟨p1, p2, p3, p4, p5⟩ := hx A hA
    exact readU64_congr (by show (A + 72).toNat + 8 ≤ _; aw) fun y h1 h2 => by
      have e : (A + ABI.accLamportsOffset).toNat = A.toNat + 72 := by aw
      rw [e] at h1 h2
      exact hgen y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hrdA A hA y (by omega)) (by omega)
  · have hlc := hfive c.collection (by simp)
    have hlc1 : lenOf s3 c.collection = lenOf s c.collection := by
      rw [← hlc]
      congr 1
      exact (readU64_congr (by aw) fun y h1 h2 => h7 y (by
        have e : (c.collection + ABI.accDataLenOffset).toNat = c.collection.toNat + 80 := by aw
        rw [e] at h1 h2; omega) (hrdF y (by
        have e : (c.collection + ABI.accDataLenOffset).toNat = c.collection.toNat + 80 := by aw
        rw [e] at h1 h2; omega))).symm
    exact collectionFits_of_eq hfits1 (by rw [hlc1]; omega) fun x h1 h2 =>
      h7 x (by omega) (hrdF x (by omega))


/-- No lamports at any of a claim's new assets' addresses, the first and the others its checks find:
with a price of 0, such a claim makes no call to the System program. -/
def NoSweep (s : SvmState) (c : ClaimAccounts) (n : UInt64) : Prop :=
  s.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
    ∀ xs, ExtrasChecked s c n xs → ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0



/-- **A claim of one NFT, around its calls**: what `claim_around_its_calls` says, for a claim whose
accounts are as many as a claim of one NFT has (`fixedOf`), which mints its one NFT and is done, so
that what it says of the state the first NFT leaves it says of the state the claim ends in. -/
theorem claim_one (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → n = fixedOf s c →
      ∃ (pp : Pictures) (t s3 : SvmState) (number : UInt64),
        (NoPictures s c → pp.count = 0) ∧
        payAndMint c sp pp number (priceNow s (AccountView.dataPtr c.drop)) t = .ok () s3 ∧
        number.toNat = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
        Layout t c sp ∧ 1880 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ c.buyer.toNat ∧
        Lengths t (AccountView.dataPtr c.drop) ∧
        t.cpiHandler = s.cpiHandler ∧
        (∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y) ∧
        (∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          s'.mem x = s3.mem x) ∧
        (∀ x : UInt64, x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          s'.mem x = s3.mem x) ∧
        (∀ A ∈ [sp.t2, sp.t3, sp.t4], A.toNat ≠ c.buyer.toNat →
          s'.readU64 (A + ABI.accLamportsOffset) = s3.readU64 (A + ABI.accLamportsOffset)) ∧
        (t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 360 ∧
          ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t.mem y = s.mem y) ∧
        (∀ x : UInt64,
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨
            ∀ receipt : AccountView, Follows s (fixedEntry s c) receipt →
              (x.toNat < (AccountView.dataPtr receipt).toNat ∨
                (AccountView.dataPtr receipt).toNat + 8 ≤ x.toNat)) →
          s'.mem x = s3.mem x) := by

  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hone => ?_⟩
  obtain ⟨pp, t, s3, s7, number, hpr0, hpm, hnum, Lt, hroom, hstack, hlt, wh, hup, f1, f2, f3, f4, f5,
    -, -, -, xs, rd, hlen, -, -, hmints, -⟩ := hrun sp hsp hs hl
  have hpp0 := hpr0.none
  have hx : xs = [] := by
    rw [hone, UInt64.sub_self] at hlen
    exact List.length_eq_zero_iff.mp (by simpa using hlen)
  subst hx
  cases hmints
  exact ⟨pp, t, s3, number, hpp0, hpm, hnum, Lt, hroom, hstack, hlt, wh, hup, f1, f2, f3, f4, f5⟩

/-- **A claim, in parts**: `claim_around_its_calls`, and for a claim of more than one NFT where things
are (`Placed`) and what stays when its first NFT is made (`Kept`), from which its other NFTs go on
(`Kept.mints`). For the theorems after this one, which say what each NFT does. -/
theorem claim_parts (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
      (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) →
      ∃ (pp : Pictures) (t s3 s7 : SvmState) (number newCollected : UInt64) (xs : List AccountView) (rd : Ptr),
        (NoPictures s c → pp.count = 0) ∧
        payAndMint c sp pp number (priceNow s (AccountView.dataPtr c.drop)) t = .ok () s3 ∧
        Layout t c sp ∧ 1880 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ c.buyer.toNat ∧
        Lengths t (AccountView.dataPtr c.drop) ∧ t.cpiHandler = s.cpiHandler ∧
        (∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y) ∧
        t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 360 ∧
        claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
          (s.readU64 (AccountView.dataPtr c.drop + offCap))
          (priceNow s (AccountView.dataPtr c.drop))
          (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
        s7.readU64 (AccountView.dataPtr c.drop + offMinted) = number ∧
        s7.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected ∧
        (∀ x : UInt64,
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨ x.toNat < rd.toNat ∨
            rd.toNat + 8 ≤ x.toNat) → s7.mem x = s3.mem x) ∧
        s7.stackSp = s3.stackSp ∧ s7.cpiHandler = s3.cpiHandler ∧
        xs.length = (n - fixedOf s c).toNat ∧ xs.length ≤ 4 ∧
        Mints c sp pp rd (priceNow s (AccountView.dataPtr c.drop))
          (s.readU64 (AccountView.dataPtr c.drop + offCap))
          (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 xs s7 s' ∧
        (((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧ rd = 0) ∨
          ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
            ∃ receipt : AccountView, Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
              s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize ∧
              rd = AccountView.dataPtr receipt ∧
              (s.readU64 rd).toNat <
                (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64.toNat ∧
              (s7.readU64 rd).toNat = (s.readU64 rd).toNat + 1)) ∧
        (xs ≠ [] → ExtrasChecked s c n xs ∧
          Placed s c sp rd (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 xs ∧
          Kept s s7 c sp xs ∧ CallsKeepLengths s c ∧
          LeanDrop.VerifyCore.CollectionFits s c.collection ∧
          (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
            ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hmod => ?_⟩
  obtain ⟨pp, t, s3, s7, number, hpr0, hpm, hnum, Lt, hroomT, hstkT, hlt, wh, hup, -, -, -, ⟨hsp1, hsp2, -⟩,
    hafterM, ⟨newCollected, hstep, hm7, hc7⟩, hsp7, hh7, xs, rd, hlen, hfew, hEC, hmints, hrcp⟩ :=
    hrun sp hsp hs hl
  have hpp0 := hpr0.none
  have hpp := hpp0 hnp
  obtain ⟨L, hlo, hfirst⟩ := layout_low hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  have l1 := L.drop
  have l2 := L.auth
  have hlt0 := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨hmodel1, hnum1, hcap1, hnc1, -⟩ := claimStep_ok _ _ _ _ _ _ _ _ hstep
  -- the first NFT keeps the drop's terms
  have hmt : (IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
      (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        t.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    have l4 := L.collection
    have l5 := L.asset
    have l6 := hfirst
    have l7 := L.coreProg
    have l8 := L.top
    rcases hmod with hm | ⟨hp0, hz, -⟩
    · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega),
        hm.of_handler wh⟩
    · refine Or.inr ⟨hp0, ?_⟩
      rw [← hz]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy _ =>
        hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw)
  have hdrop7 : ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → s7.mem x = s.mem x := by
    intro x h1 h2 h3
    have hk := payAndMint_keeps_of_layout hpm hpp Lt hroomT hstkT hlt hmt
    have l3 := L.treasury
    have l4 := L.collection
    have l5 := L.asset
    have l6 := hfirst
    have l7 := L.coreProg
    have l8 := L.top
    have m2 := L.t2
    have m3 := L.t3
    have m4 := L.t4
    rw [hafterM x h3 (by
          rcases hrcp with ⟨hl0, -⟩ | ⟨-, R, hf, -⟩
          · exact Or.inl hl0
          · right; intro receipt hfr
            have := (receipt_above hc hsp hs hfr).1
            have hr8 := dataPtr_toNat (A := receipt) (by have := (receipt_above hc hsp hs hfr).2; omega)
            left; omega),
      hk x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Lt.clear hstkT (by omega) (by omega))]
    exact hup x (by omega)
  have h7 : ∀ x : UInt64,
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨ x.toNat < rd.toNat ∨
        rd.toNat + 8 ≤ x.toNat) → s7.mem x = s3.mem x := by
    intro x hx hr
    refine hafterM x hx ?_
    rcases hr with h0 | hr
    · exact Or.inl h0
    · rcases hrcp with ⟨h0, -⟩ | ⟨-, R, hf, -, -, rfl, -, -⟩
      · exact Or.inl h0
      · right; intro receipt hfr
        rw [hfr.unique hf]; exact hr
  refine ⟨pp, t, s3, s7, number, newCollected, xs, rd, hpp0, hpm, Lt, hroomT, hstkT, hlt, wh, hup, hsp1, hsp2,
    hstep, hm7, hc7, h7, hsp7, hh7, hlen, hfew, hmints, hrcp, fun hx0 => ?_⟩
  have hn : n ≠ fixedOf s c := by
    intro hn
    rw [hn, UInt64.sub_self] at hlen
    exact hx0 (List.length_eq_zero_iff.mp (by simpa using hlen))
  rcases hmany with hone | ⟨hc1, hc4, hfits, hkl⟩
  · exact absurd hone hn
  have hEC' := hEC hc1 hc4
  have hXP := extras_placed hc hsp hs hEC' hc1 hc4
  obtain ⟨last, hlast, a2, a3, a4⟩ := others_above hc hsp hs
  have hP : Placed s c sp rd (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 xs := by
    refine ⟨L, hfirst, hXP, hs.low, fun A hA => hs.sizes A (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA ⊢
      rcases hA with h | h | h | h | h | h | h | h | h | h <;> simp [h]), ?_⟩
    rcases hrcp with ⟨h0, -⟩ | ⟨hl0, R, hf, hfull, hsize, rfl, -, -⟩
    · exact Or.inl h0
    · right
      obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hf
      have hlR : last = R := by
        rcases hlast with ⟨he, -⟩ | ⟨-, hf', -, -⟩
        · exact absurd he hl0
        · exact hf'.unique hf
      subst hlR
      have : lenOf s last = 8 := by rw [hsize]; rfl
      refine ⟨last, ra, rfl, by omega, fun A hA => hXP.receipt A hA last hl0 hf, ?_, hf⟩
      intro T hT hne
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · have := a2 hne; omega
      · have := a3 hne; omega
      · have := a4 hne; omega
  have hm' : SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
      s.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0) := by
    rcases hmod with hm | ⟨hp0, hz, hall⟩
    · exact Or.inl hm
    · exact Or.inr ⟨hp0, hz, hall xs hEC'⟩
  have hm'' : SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
      ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0) := by
    rcases hm' with hm | ⟨hp0, -, hall⟩
    · exact Or.inl hm
    · exact Or.inr ⟨hp0, hall⟩
  have hK := Kept.first hP hfew hpm hpp hroom ⟨hsp1, hsp2⟩ hstkT hup wh hm' hc.system hc.core hkl hl
    hfits h7 hsp7 hh7
  exact ⟨hEC', hP, hK, hkl, hfits, hm''⟩

/-- **A claim, NFT by NFT.** A claim that goes through passed its checks; and on the machine a claim
runs on (`Setting`, and `ManySetting` for a claim of more than one NFT), on a drop whose lengths are a
drop's, with the System program as lean-svm models it or a free claim with nothing at its new assets'
addresses, and whatever Metaplex Core does but for what `ManySetting` asks of it: it minted `k` NFTs,
one more than the accounts it had past those of a claim of one (`fixedOf`), and at most five, at its
sixth account and at the new assets its checks found after all its others (`ExtrasChecked`, on a drop
with one to four treasuries, which a claim of more than one has); the drop's counts after are the
model's after `k` claims from those before, all going through, numbered `minted + 1` to
`minted + k`: `k` more minted, at most the cap, and `k` times the price more collected; no other byte
of the drop changed; and on a drop with a limit per wallet, the claim was given the buyer's receipt,
whose count was below the limit, and left in it `k` more, at most the limit. -/
theorem claim_steps (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
      (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)) →
      let d := AccountView.dataPtr c.drop
      let cap := s.readU64 (d + offCap)
      let price := priceNow s d
      let limit := (s.readU32 (d + offLimit)).toUInt64
      ∃ xs : List AccountView,
        xs.length = (n - fixedOf s c).toNat ∧ xs.length ≤ 4 ∧
        (xs ≠ [] → ExtrasChecked s c n xs) ∧
        Math.claims (asDrop cap price (s.readU64 (d + offMinted)) (s.readU64 (d + offCollected)))
            (xs.length + 1) =
          (List.range' ((s.readU64 (d + offMinted)).toNat + 1) (xs.length + 1),
            asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offMinted)).toNat = (s.readU64 (d + offMinted)).toNat + (xs.length + 1) ∧
        (s'.readU64 (d + offMinted)).toNat ≤ cap.toNat ∧
        (s'.readU64 (d + offCollected)).toNat =
          (s.readU64 (d + offCollected)).toNat + (xs.length + 1) * price.toNat ∧
        (∀ x : UInt64, d.toNat ≤ x.toNat → x.toNat < d.toNat + 560 →
          (x.toNat < d.toNat + 32 ∨ d.toNat + 48 ≤ x.toNat) → s'.mem x = s.mem x) ∧
        (limit ≠ 0 → ∃ receipt : AccountView, Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
          s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize ∧
          (s.readU64 (AccountView.dataPtr receipt)).toNat < limit.toNat ∧
          (s'.readU64 (AccountView.dataPtr receipt)).toNat =
            (s.readU64 (AccountView.dataPtr receipt)).toNat + (xs.length + 1) ∧
          (s'.readU64 (AccountView.dataPtr receipt)).toNat ≤ limit.toNat) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hmod => ?_⟩
  obtain ⟨pp, t, s3, s7, number, hpr0, hpm, hnum, Lt, hroomT, hstkT, hlt, wh, hup, -, -, -, ⟨hsp1, hsp2, -⟩,
    hafterM, ⟨newCollected, hstep, hm7, hc7⟩, hsp7, hh7, xs, rd, hlen, hfew, hEC, hmints, hrcp⟩ :=
    hrun sp hsp hs hl
  have hpp0 := hpr0.none
  have hpp := hpp0 hnp
  obtain ⟨L, hlo, hfirst⟩ := layout_low hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  have l1 := L.drop
  have l2 := L.auth
  have hlt0 := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨hmodel1, hnum1, hcap1, hnc1, -⟩ := claimStep_ok _ _ _ _ _ _ _ _ hstep
  -- the first NFT keeps the drop's terms
  have hmt : (IsSystem t (AccountView.keyPtr c.sysProg) ∧ SystemModelled t) ∨
      (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        t.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    have l4 := L.collection
    have l5 := L.asset
    have l6 := hfirst
    have l7 := L.coreProg
    have l8 := L.top
    rcases hmod with hm | ⟨hp0, hz, -⟩
    · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega),
        hm.of_handler wh⟩
    · refine Or.inr ⟨hp0, ?_⟩
      rw [← hz]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy _ =>
        hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw)
  have hdrop7 : ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
      x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → s7.mem x = s.mem x := by
    intro x h1 h2 h3
    have hk := payAndMint_keeps_of_layout hpm hpp Lt hroomT hstkT hlt hmt
    have l3 := L.treasury
    have l4 := L.collection
    have l5 := L.asset
    have l6 := hfirst
    have l7 := L.coreProg
    have l8 := L.top
    have m2 := L.t2
    have m3 := L.t3
    have m4 := L.t4
    rw [hafterM x h3 (by
          rcases hrcp with ⟨hl0, -⟩ | ⟨-, R, hf, -⟩
          · exact Or.inl hl0
          · right; intro receipt hfr
            have := (receipt_above hc hsp hs hfr).1
            have hr8 := dataPtr_toNat (A := receipt) (by have := (receipt_above hc hsp hs hfr).2; omega)
            left; omega),
      hk x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Lt.clear hstkT (by omega) (by omega))]
    exact hup x (by omega)
  simp only
  have hm7' := hm7
  have hc7' := hc7
  by_cases hx0 : xs = []
  · -- a claim of one NFT
    subst hx0
    cases hmints
    refine ⟨[], by simpa using hlen, by simp, fun h => absurd rfl h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Math.claims, hmodel1]
      simp only [Math.claims, List.length_nil, Nat.zero_add, List.range'_one]
      rw [hm7, hc7, hnum1]
    · rw [hm7, hnum1]; rfl
    · rw [hm7]; exact hcap1
    · rw [hc7, hnc1]; simp
    · exact hdrop7
    · intro hl0
      rcases hrcp with ⟨h0, -⟩ | ⟨-, R, hf, hfull, hsize, rfl, hlt, h7⟩
      · exact absurd h0 hl0
      · exact ⟨R, hf, hfull, hsize, hlt, by simpa using h7, by omega⟩
  · -- a claim of more
    have hn : n ≠ fixedOf s c := by
      intro hn
      rw [hn, UInt64.sub_self] at hlen
      exact hx0 (List.length_eq_zero_iff.mp (by simpa using hlen))
    rcases hmany with hone | ⟨hc1, hc4, hfits, hkl⟩
    · exact absurd hone hn
    have hEC' := hEC hc1 hc4
    have hXP := extras_placed hc hsp hs hEC' hc1 hc4
    obtain ⟨last, hlast, a2, a3, a4⟩ := others_above hc hsp hs
    have hP : Placed s c sp rd (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 xs := by
      refine ⟨L, hfirst, hXP, hs.low, fun A hA => hs.sizes A (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA ⊢
        rcases hA with h | h | h | h | h | h | h | h | h | h <;> simp [h]), ?_⟩
      rcases hrcp with ⟨h0, -⟩ | ⟨hl0, R, hf, hfull, hsize, rfl, -, -⟩
      · exact Or.inl h0
      · right
        obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hf
        have hlR : last = R := by
          rcases hlast with ⟨he, -⟩ | ⟨-, hf', -, -⟩
          · exact absurd he hl0
          · exact hf'.unique hf
        subst hlR
        have : lenOf s last = 8 := by rw [hsize]; rfl
        refine ⟨last, ra, rfl, by omega, fun A hA => hXP.receipt A hA last hl0 hf, ?_, hf⟩
        intro T hT hne
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
        rcases hT with rfl | rfl | rfl
        · have := a2 hne; omega
        · have := a3 hne; omega
        · have := a4 hne; omega
    have hm' : SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        s.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
        ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0) := by
      rcases hmod with hm | ⟨hp0, hz, hall⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hp0, hz, hall xs hEC'⟩
    have hm'' : SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0) := by
      rcases hm' with hm | ⟨hp0, -, hall⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hp0, hall⟩
    have h7 : ∀ x : UInt64,
        (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
          (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
        ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨ x.toNat < rd.toNat ∨
          rd.toNat + 8 ≤ x.toNat) → s7.mem x = s3.mem x := by
      intro x hx hr
      refine hafterM x hx ?_
      rcases hr with h0 | hr
      · exact Or.inl h0
      · rcases hrcp with ⟨h0, -⟩ | ⟨-, R, hf, -, -, rfl, -, -⟩
        · exact Or.inl h0
        · right; intro receipt hfr
          rw [hfr.unique hf]; exact hr
    have hK := Kept.first hP hfew hpm hpp hroom ⟨hsp1, hsp2⟩ hstkT hup wh hm' hc.system hc.core hkl hl
      hfits h7 hsp7 hh7
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := Kept.mints hP hm'' hc.system hc.core hkl hl hpp xs s7 s'
      (List.suffix_refl xs) hK hmints
    refine ⟨xs, hlen, hfew, fun _ => hEC', ?_, ?_, k5 hx0, ?_, fun x h1 h2 h3 =>
      k1.drop x (by omega) (by omega) (by omega), fun hl0 => ?_⟩
    · rw [Math.claims, hmodel1]
      simp only
      rw [← hm7, ← hc7, k2, hm7, hnum1, List.range'_succ]
    · rw [k3, hm7, hnum1]; omega
    · rw [k4, hc7, hnc1, Nat.succ_mul]; omega
    · rcases hrcp with ⟨h0, -⟩ | ⟨-, R, hf, hfull, hsize, rfl, hlt, hr7⟩
      · exact absurd h0 hl0
      · obtain ⟨r1, r2⟩ := k6 hl0
        exact ⟨R, hf, hfull, hsize, hlt, by omega, r2 hx0⟩

/-- **A claim changes nothing of the drop but its two counts.** A claim that goes through passed its
checks, and every byte of the drop's 560 bytes of data outside `minted` and `collected` (bytes 32 to
48) is after it as it was before: the limit per wallet, the cap, the price, the treasuries and their
shares, the collection, the two prefixes and their lengths, the bump, the start and the stop. This is
for any model of Metaplex Core, but for what `ManySetting` asks of it when the claim is of more than
one NFT (nothing, for a claim of one); of the System program it needs lean-svm's model, or nothing at
all when the drop is free and there are no lamports at the new assets' addresses (`NoSweep`), which is
when a claim does not call the System program.

The check of the time, the check of the proof and the check of the buyer's receipt write only to the
stack, and the buyer's new count is written to the receipt, which comes after all eight accounts in
the input. (`claim_steps`.) -/
theorem claim_keeps_the_rest (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          NoSweep s c n)) →
        ∀ x : UInt64, (AccountView.dataPtr c.drop).toNat ≤ x.toNat →
          x.toNat < (AccountView.dataPtr c.drop).toNat + 560 →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  obtain ⟨c, hc, hrun⟩ := claim_steps a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm => ?_⟩
  obtain ⟨xs, -, -, -, -, -, -, -, hkeep, -⟩ := hrun sp hsp hs hl hnp hmany hm
  exact hkeep

/-- **A claim calls Metaplex Core with no lamports at the asset's address.** On the machine a claim
runs on (`Setting`), on a drop whose lengths are a drop's (`Lengths`), with the System program as
lean-svm models it: a claim that goes through passed
its checks, and made its call to Metaplex Core (`coreCreateSigned`) in a state `t` where the second of
the six accounts it passes is the asset, and the asset's lamports, as the program's memory has them,
are 0. Whatever was at the asset's address when the claim began, the buyer was sent it first
(`payAndMint_sweeps_the_asset`). -/
theorem claim_sweeps_the_asset (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → SystemModelled s →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          t.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hm => ?_⟩
  obtain ⟨pp, t0, s3, -, number, hpr0, hpm, -, Lt, hroom, hstack, hlt', wh, hup, -⟩ := hrun sp hsp hs hl
  have hpp0 := hpr0.none
  have hpp := hpp0 hnp
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  obtain ⟨t, v, accs, data, dataLen, hcall, -, hacc, hz⟩ :=
    payAndMint_sweeps_the_asset_of_layout hpm hpp Lt hroom hstack hlt'
      (isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega)) (hm.of_handler wh)
  have hbump : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hup _ (by show _ ≤ (c.drop + 88 + 8).toNat; aw)
  rw [hbump] at hcall
  exact ⟨t, v, accs, data, dataLen, hcall, hacc, hz⟩

/-- In particular the terms of the sale: a claim leaves the drop's cap, its price, its limit per
wallet, its start and its stop as they were. -/
theorem claim_keeps_cap_and_price (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          NoSweep s c n)) →
        s'.readU64 (AccountView.dataPtr c.drop + offCap)
          = s.readU64 (AccountView.dataPtr c.drop + offCap) ∧
        s'.readU64 (AccountView.dataPtr c.drop + offPrice)
          = s.readU64 (AccountView.dataPtr c.drop + offPrice) ∧
        s'.readU32 (AccountView.dataPtr c.drop + offLimit)
          = s.readU32 (AccountView.dataPtr c.drop + offLimit) ∧
        s'.readU64 (AccountView.dataPtr c.drop + offStart)
          = s.readU64 (AccountView.dataPtr c.drop + offStart) ∧
        s'.readU64 (AccountView.dataPtr c.drop + offStop)
          = s.readU64 (AccountView.dataPtr c.drop + offStop)) := by
  obtain ⟨c, hc, hkeep⟩ := claim_keeps_the_rest a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm => ?_⟩
  have L := layout hc hsp hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  replace hkeep := hkeep sp hsp hs hl hnp hmany hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show s'.readU64 (AccountView.dataPtr c.drop + 16) = s.readU64 (AccountView.dataPtr c.drop + 16)
    exact readU64_congr (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)
  · show s'.readU64 (AccountView.dataPtr c.drop + 24) = s.readU64 (AccountView.dataPtr c.drop + 24)
    exact readU64_congr (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)
  · show s'.readU32 (AccountView.dataPtr c.drop + 12) = s.readU32 (AccountView.dataPtr c.drop + 12)
    exact readU32_congr (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by left; revert h2; aw)
  · show s'.readU64 (AccountView.dataPtr c.drop + 272) = s.readU64 (AccountView.dataPtr c.drop + 272)
    exact readU64_congr (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by right; revert h1; aw)
  · show s'.readU64 (AccountView.dataPtr c.drop + 280) = s.readU64 (AccountView.dataPtr c.drop + 280)
    exact readU64_congr (by aw) fun x h1 h2 =>
      hkeep x (by revert h1; aw) (by revert h2; aw) (by right; revert h1; aw)

/-! ## The lengths of the drop's prefixes -/

/-- **A claim keeps the drop's lengths.** If the lengths the drop records are no more than a drop
opens with (`Lengths`) when a claim begins, they are no more when it has gone through: a claim changes
no byte of the drop's data outside `minted` and `collected` (`claim_keeps_the_rest`), and the two
lengths are bytes 9 and 10. With `LeanDrop.VerifyWrites.openDrop_lengths`, which is that an opening
leaves them so, and `LeanDrop.VerifyHandBack.handBack_keeps_lengths`, this makes `Lengths` an
invariant of a drop and not an assumption about one: it is so after the opening, and after every
instruction that goes through on the drop from then on.

It is on the machine a claim runs on (`Setting`), for any model of Metaplex Core; of the System program
it needs lean-svm's model, or nothing when the drop is free and there are no lamports at the new
asset's address, as `claim_keeps_the_rest` does.

This is about a claim that goes through. A claim that fails is not covered, and need not be: Solana
discards what a failed instruction wrote, so the drop's account is then as it was. Nor is what carries
the account from the end of one instruction to the beginning of the next: each theorem is about one
instruction, in lean-svm's machine, and that the next finds the bytes the last one left is the
runtime's. -/
theorem claim_keeps_lengths (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          NoSweep s c n)) →
        Lengths s' (AccountView.dataPtr c.drop)) := by
  obtain ⟨c, hc, hkeep⟩ := claim_keeps_the_rest a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm => ?_⟩
  have L := layout hc hsp hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat
      = (AccountView.dataPtr c.drop).toNat + 9 := by
    show (AccountView.dataPtr c.drop + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat
      = (AccountView.dataPtr c.drop).toNat + 10 := by
    show (AccountView.dataPtr c.drop + 10).toNat = _; aw
  exact hl.of_frame (hkeep sp hsp hs hl hnp hmany hm _ (by omega) (by omega) (by omega))
    (hkeep sp hsp hs hl hnp hmany hm _ (by omega) (by omega) (by omega))

/-- **The name and the URI a claim asks Metaplex Core for.** On the machine a claim runs on
(`Setting`), on a drop whose lengths are a drop's (`Lengths`): a claim that goes through passed its
checks, and made its call to Metaplex Core (`coreCreateSigned`) with, as the instruction's data, the
`dataLen` bytes at `data` that are Core's `CreateV1` (`LeanDrop.VerifyNames.createV1`) for the name
`prefix ++ number` and the URI `prefix ++ number ++ ".json"`: the two prefixes as the drop's account
records them in `s`, the state the claim began in, and the number, in decimal, one more than the drop
had minted then. This is `LeanDrop.VerifyNames.createData_spec` at the claim itself, with where things
are derived from where the accounts are.

Of the drop's two lengths it assumes `Lengths` and nothing else, which is not an assumption about the
drop but an invariant of it: `LeanDrop.VerifyWrites.openDrop_lengths`, `claim_keeps_lengths`,
`LeanDrop.VerifyHandBack.handBack_keeps_lengths`. Of the System program it needs lean-svm's model, or
nothing when the drop is free and there are no lamports at the new asset's address; of Core nothing.

It is about the state `coreCreateSigned` begins in, as `claim_sweeps_the_asset` is: before its call
that function writes only to its own 576 bytes of stack (`coreCreateSigned_keeps`), which are below
the data. -/
theorem claim_names_the_nft (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          s.readU64 (c.asset + ABI.accLamportsOffset) = 0)) →
        let d := AccountView.dataPtr c.drop
        let number := (s.readU64 (d + offMinted)).toNat + 1
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (d + offBump)) t = .ok () t' ∧
          t.readBytes data dataLen.toNat = createV1
            (s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat ++ decimal number)
            (s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat ++ decimal number
              ++ dotJson)) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hm => ?_⟩
  obtain ⟨pp, t0, s3, -, number, hpr0, hpm, hnum, Lt, hroom, hstack, hlt', wh, hup, -⟩ := hrun sp hsp hs hl
  have hpp0 := hpr0.none
  have hpp := hpp0 hnp
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hm' : (IsSystem t0 (AccountView.keyPtr c.sysProg) ∧ SystemModelled t0) ∨
      (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
        t0.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
    rcases hm with hm | ⟨hfree, hnone⟩
    · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega),
        hm.of_handler wh⟩
    · refine Or.inr ⟨hfree, ?_⟩
      rw [← hnone]
      exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy _ =>
        hup y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw)
  obtain ⟨t, v, accs, data, dataLen, hcall, -, hbytes⟩ :=
    payAndMint_names_the_nft_of_layout hpm hpp Lt hroom hstack hlt' hm'
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have e8 : (AccountView.dataPtr c.drop + offBump).toNat = c.drop.toNat + 96 := by
    show (c.drop + 88 + 8).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hup _ (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hup _ (by omega)
  have r8 : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hup _ (by omega)
  rw [r8] at hcall
  have hdd := dataPtr_toNat (A := c.drop) (by omega)
  rw [r9, mintUri_congr (s := t0) (t := s) (by omega) (fun x h1 h2 => hup x (by omega)),
    mintUri_of_cards (hpr0.cards hnp), hnum,
    VerifyNames.readBytes_eq_of_mem_eq (s := t0) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega) fun x h1 h2 => hup x (by omega)]
    at hbytes
  exact ⟨t, v, accs, data, dataLen, hcall, hbytes⟩

/-! ## The receipt, on the machine a claim runs on -/

/-- What a claim's check of the time, of its proof and of a receipt's address assume of where things
are (`WalletSetting`) is so on the machine a claim runs on (`Setting`), given that the program's own
address, which is in the input too, is not in the stack. -/
theorem Setting.wallet {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp) (hprog : OffStackOf s 360 progId 32) :
    WalletSetting s c progId := by
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hroom := hs.room
  have hstack := hs.stack
  have hlow := hs.low
  have hlt := c.auth.toNat_lt
  have hlo := (layout_low hc hsp hs).2.1
  obtain ⟨-, fC, -, fH, -, -⟩ := fixedEntry_bounds hc.coreProg.2 hsp.pictures hs hlo
  refine ⟨by omega, ⟨?_, Or.inr ?_⟩, ⟨?_, Or.inr ?_⟩, ⟨?_, Or.inr ?_⟩, hprog,
    ⟨by omega, Or.inr (by omega)⟩, fun receipt hf => ?_⟩
  · show (c.drop + 88).toNat + 560 ≤ 2 ^ 64; aw
  · show s.stackSp.toNat ≤ (c.drop + 88).toNat; aw
  · show (c.buyer + 8).toNat + 32 ≤ 2 ^ 64; aw
  · show s.stackSp.toNat ≤ (c.buyer + 8).toNat; aw
  · show (c.drop + 8).toNat + 16 ≤ 2 ^ 64; aw
  · show s.stackSp.toNat ≤ (c.drop + 8).toNat; aw
  · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hf
    exact ⟨by omega, by omega⟩

/-- A claim's checks find one set of accounts: each is the entry that follows the one before, from
the instruction's first; and the fourth entry, whose first byte says whether it is the treasury's own
or a reference back to the buyer, says which account the treasury is. -/
theorem _root_.LeanDrop.VerifyPayment.claimChecked_unique {s : SvmState} {a0 : AccountView}
    {progId : Ptr} {c c' : ClaimAccounts}
    (h : ClaimChecked s a0 progId c) (h' : ClaimChecked s a0 progId c') : c = c' := by
  obtain ⟨f, hf1, hf2, hcase⟩ := h.fourth
  obtain ⟨f', hf1', hf2', hcase'⟩ := h'.fourth
  have hbuyer := h.buyer.1
  have hbuyer' := h'.buyer.1
  have hdrop := h.drop.1
  have hdrop' := h'.drop.1
  have hauth := h.auth.1
  have hauth' := h'.auth.1
  have hasset := h.asset.1
  have hasset' := h'.asset.1
  have hsys := h.sysProg.1
  have hsys' := h'.sysProg.1
  have hcore := h.coreProg.1
  have hcore' := h'.coreProg.1
  clear h h'
  obtain ⟨b, d, a, t, k, x, y, z⟩ := c
  obtain ⟨b', d', a', t', k', x', y', z'⟩ := c'
  dsimp only at hf1 hf2 hcase hbuyer hdrop hauth hasset hsys hcore
  dsimp only at hf1' hf2' hcase' hbuyer' hdrop' hauth' hasset' hsys' hcore'
  have eb : b = b' := hbuyer.trans hbuyer'.symm
  subst eb
  have ed : d = d' := hdrop.unique hdrop'
  subst ed
  have ea : a = a' := hauth.unique hauth'
  subst ea
  have ef : f = f' := hf1.unique hf1'
  subst ef
  have et : t = t' := by
    rcases hcase with ⟨hfull, e⟩ | ⟨hrep, e⟩ <;> rcases hcase' with ⟨hfull', e'⟩ | ⟨hrep', e'⟩
    · exact e.trans e'.symm
    · exact absurd (hfull.symm.trans hrep'.1) (by decide)
    · exact absurd (hfull'.symm.trans hrep.1) (by decide)
    · exact e.trans e'.symm
  subst et
  have ek : k = k' := hf2.unique hf2'
  subst ek
  have ex : x = x' := hasset.unique hasset'
  subst ex
  have ey : y = y' := hsys.unique hsys'
  subst ey
  have ez : z = z' := hcore.unique hcore'
  subst ez
  rfl

/-- **A claim of `k` NFTs adds `k` to the buyer's receipt.** On the machine a claim runs on, on a drop
whose lengths are a drop's, with the System program as lean-svm models it or a free claim with nothing
at its new assets' addresses (and `ManySetting` for a claim of more than one NFT): a claim that goes
through on a drop with a limit per wallet was given the buyer's receipt for this drop, a full entry
after Core's of a receipt's 8 bytes, whose count was below the limit; and it left in it `k` more,
`k` being the number of NFTs it minted, and no more than the limit. So a wallet never claims more than
the limit, however many NFTs it asks for in a claim. -/
theorem claim_adds_k_to_the_receipt (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          NoSweep s c n)) →
        let limit := (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        let k := (n - fixedOf s c).toNat + 1
        limit ≠ 0 → ∃ receipt : AccountView, Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
          s.readU64 (receipt + ABI.accDataLenOffset) = receiptSize ∧
          (s.readU64 (AccountView.dataPtr receipt)).toNat < limit.toNat ∧
          (s'.readU64 (AccountView.dataPtr receipt)).toNat =
            (s.readU64 (AccountView.dataPtr receipt)).toNat + k ∧
          (s'.readU64 (AccountView.dataPtr receipt)).toNat ≤ limit.toNat) := by
  obtain ⟨c, hc, hrun⟩ := claim_steps a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm => ?_⟩
  obtain ⟨xs, hlen, -, -, -, -, -, -, -, hrc⟩ := hrun sp hsp hs hl hnp hmany hm
  simp only
  rw [← hlen]
  exact hrc

/-- **A claim adds to the buyer's receipt as many as it mints.** On the machine a claim runs on
(`Setting`, and the program's own address not in the 272 bytes of stack that the clock, the check of
the proof and the check of the receipt take): a claim that goes through on a drop with no limit per
wallet had eight accounts and one for each of the drop's treasuries past the first, and up to four
more, one for each NFT past its first; on a drop with a limit it had nine and those, the ninth was the
buyer's receipt for this drop (`ReceiptChecked`), the count in it was below the limit, and after the
claim it holds `k` more, `k` being the number of NFTs it minted (one more than its accounts past the
nine and the treasuries'), no more than the limit: the model's `k` attempts (`Math.attempts`). Of a
claim of one NFT this is `LeanDrop.VerifyWrites.claim_counts_the_wallet`, with where the receipt is
derived from where the accounts are, and nothing more is assumed; of a claim of more it is
`claim_adds_k_to_the_receipt`, which takes what the calls of a claim of more than one NFT take. -/
theorem claim_adds_one_to_the_receipt (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → OffStackOf s 360 progId 32 →
        let limit := (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        let extra : UInt64 :=
          if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
          else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3 else 1
        let others := extra + ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1)
        (limit = 0 ∧ (8 + others ≤ n ∧ n ≤ 8 + others + 4)) ∨
        (∃ receipt count : UInt64, limit ≠ 0 ∧ (9 + others ≤ n ∧ n ≤ 9 + others + 4) ∧
          Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
          ReceiptChecked s receipt c.buyer c.drop progId count ∧
          count.toNat < limit.toNat ∧
          ((n = 9 + others) ∨ (Lengths s (AccountView.dataPtr c.drop) ∧ NoPictures s c ∧ ManySetting s c n ∧
              (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
                NoSweep s c n))) →
            (s'.readU64 (AccountView.dataPtr receipt)).toNat
              = count.toNat + ((n - (9 + others)).toNat + 1) ∧
            (s'.readU64 (AccountView.dataPtr receipt)).toNat ≤ limit.toNat ∧
            Math.attempts limit.toNat count.toNat ((n - (9 + others)).toNat + 1)
              = (s'.readU64 (AccountView.dataPtr receipt)).toNat))) := by
  obtain ⟨c, hc, hw⟩ := claim_counts_the_wallet_of_one a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hk⟩ := claim_adds_k_to_the_receipt a0 n progId ixPtr ixLen s s' h
  obtain rfl := VerifyPayment.claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hprog => ?_⟩
  rcases hw (hs.wallet hc hsp hprog) with h0 | ⟨receipt, count, hl, hn, hfol, hfull, hchk, hlt, hwr⟩
  · exact Or.inl h0
  · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hfol
    have L := layout hc hsp hs
    have l2 := L.auth
    have l3 := L.treasury
    have l4 := L.collection
    have l5 := L.asset
    have l6 := L.sysAfter
    have l7 := L.coreProg
    have hd := dataPtr_toNat (A := c.drop) (by omega)
    have hr := dataPtr_toNat (A := receipt) (by omega)
    refine Or.inr ⟨receipt, count, hl, hn, hfol, hfull, hchk, hlt, fun hcase => ?_⟩
    rcases hcase with hone | ⟨hlen, hnp, hMS, hmod⟩
    · obtain ⟨e1, e2⟩ := hwr hone (by omega) (by omega)
      have e0 : ∀ x : UInt64, x = n → (n - x).toNat = 0 := fun x hx => by
        rw [hx, UInt64.sub_self]; rfl
      rw [e0 _ hone.symm]
      refine ⟨e1, by omega, ?_⟩
      simp only [Nat.zero_add, Math.attempts, e2]
    · have hk' := hk sp hsp hs hlen hnp hMS hmod
      dsimp only at hk'
      obtain ⟨R, hR, -, -, -, heq, hle⟩ := hk' hl
      obtain rfl := hfol.unique hR
      have hf : fixedOf s c
          = 9 + ((if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
              else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3
              else 1) + ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1)) := by
        unfold fixedOf
        rw [if_neg (by simpa using hl), UInt64.add_assoc]
      rw [hf, hchk.count] at heq
      have hle' := hle
      rw [heq] at hle'
      refine ⟨heq, hle, ?_⟩
      rw [Math.attempts_eq _ _ _ (by omega), heq]
      omega

/-- **A claim counts the wallet.** A claim that goes through, on a drop with no limit per wallet, had
eight accounts and one for each of the drop's treasuries past the first, and up to four more, one for
each NFT past its first. On a drop with a limit it had nine and those: the ninth was a full entry of the
input, the buyer's receipt for this drop (`ReceiptChecked`: writable, this program's, 8 bytes, at the
address derived from the buyer and the drop); the count in it was below the limit; and after the claim
it holds that count and `k` more, `k` the number of NFTs the claim minted, no more than the limit: `k`
steps of `LeanDrop.Math.attempt` (`Math.attempts`). Of a claim of one NFT this needs only that the
receipt's data is above the drop's two counts, as it is in an instruction's input, and does not run off
the end of the address space (`LeanDrop.VerifyWrites.claim_counts_the_wallet_of_one`); a claim of more
calls Metaplex Core between its writes to the receipt, and for it this takes where the accounts are,
as `claim_adds_k_to_the_receipt` does.

`WalletSetting` is what this assumes of where things are: that what a claim reads after it has asked
the time and checked its allowlist is not in the stack that the clock, the proof and the check of the
address take. -/
theorem _root_.LeanDrop.VerifyWrites.claim_counts_the_wallet (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (WalletSetting s c progId →
        let limit := (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        let extra : UInt64 :=
          if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
          else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3 else 1
        let others := extra + ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1)
        (limit = 0 ∧ (8 + others ≤ n ∧ n ≤ 8 + others + 4)) ∨
        (∃ receipt count : UInt64, limit ≠ 0 ∧ (9 + others ≤ n ∧ n ≤ 9 + others + 4) ∧
          Follows s (fixedEntry s c) receipt ∧ Full s receipt ∧
          ReceiptChecked s receipt c.buyer c.drop progId count ∧
          count.toNat < limit.toNat ∧
          ((n = 9 + others ∧
              (AccountView.dataPtr c.drop).toNat + 48 ≤ (AccountView.dataPtr receipt).toNat ∧
              (AccountView.dataPtr receipt).toNat + 8 ≤ 2 ^ 64) ∨
            (∃ sp : Splits, SplitChecked s c sp ∧ Setting s c sp ∧
              Lengths s (AccountView.dataPtr c.drop) ∧ NoPictures s c ∧ ManySetting s c n ∧
              (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
                NoSweep s c n))) →
            (s'.readU64 (AccountView.dataPtr receipt)).toNat
              = count.toNat + ((n - (9 + others)).toNat + 1) ∧
            (s'.readU64 (AccountView.dataPtr receipt)).toNat ≤ limit.toNat ∧
            Math.attempts limit.toNat count.toNat ((n - (9 + others)).toNat + 1)
              = (s'.readU64 (AccountView.dataPtr receipt)).toNat))) := by
  obtain ⟨c, hc, hw⟩ := claim_counts_the_wallet_of_one a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hk⟩ := claim_adds_k_to_the_receipt a0 n progId ixPtr ixLen s s' h
  obtain rfl := VerifyPayment.claimChecked_unique hc hc'
  refine ⟨c, hc, fun hws => ?_⟩
  rcases hw hws with h0 | ⟨receipt, count, hl, hn, hfol, hfull, hchk, hlt, hwr⟩
  · exact Or.inl h0
  · refine Or.inr ⟨receipt, count, hl, hn, hfol, hfull, hchk, hlt, fun hcase => ?_⟩
    rcases hcase with ⟨hone, h1, h2⟩ | ⟨sp, hsp, hs, hlen, hnp, hMS, hmod⟩
    · obtain ⟨e1, e2⟩ := hwr hone h1 h2
      have e0 : ∀ x : UInt64, x = n → (n - x).toNat = 0 := fun x hx => by
        rw [hx, UInt64.sub_self]; rfl
      rw [e0 _ hone.symm]
      refine ⟨e1, by omega, ?_⟩
      simp only [Nat.zero_add, Math.attempts, e2]
    · have hk' := hk sp hsp hs hlen hnp hMS hmod
      dsimp only at hk'
      obtain ⟨R, hR, -, -, -, heq, hle⟩ := hk' hl
      obtain rfl := hfol.unique hR
      have hf : fixedOf s c
          = 9 + ((if ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true then 0
              else if ((s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 == 0) = true then 3
              else 1) + ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1)) := by
        unfold fixedOf
        rw [if_neg (by simpa using hl), UInt64.add_assoc]
      rw [hf, hchk.count] at heq
      refine ⟨heq, hle, ?_⟩
      rw [Math.attempts_eq _ _ _ (by omega), heq]
      omega

/-- **A claim of `k` NFTs is `k` steps of the model.** On the machine a claim runs on, on a drop
whose lengths are a drop's, with the System program as lean-svm models it or a free claim with nothing
at its new assets' addresses (and `ManySetting` for a claim of more than one NFT), whatever Core does:
a claim that goes through minted `k` NFTs, `k` being one more than the accounts it had past those of a
claim of one, and at most five; the drop's counts after it are the model's after `k` claims from those
before, all going through (`LeanDrop.Math.claims`), which is `LeanDrop.Math.claimK`'s one step of `k`
(`LeanDrop.Math.claimK_eq_claims`): the NFTs are numbered `minted + 1` to `minted + k`, the drop
counts `k` more minted, no more than its cap, and `k` times the price more collected. -/
theorem claim_is_k_steps (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        (SystemModelled s ∨ (priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          NoSweep s c n)) →
        let d := AccountView.dataPtr c.drop
        let cap := s.readU64 (d + offCap)
        let price := priceNow s d
        let k := (n - fixedOf s c).toNat + 1
        1 ≤ k ∧ k ≤ 5 ∧
        Math.claimK (asDrop cap price (s.readU64 (d + offMinted)) (s.readU64 (d + offCollected))) k =
          some (List.range' ((s.readU64 (d + offMinted)).toNat + 1) k,
            asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offMinted)).toNat = (s.readU64 (d + offMinted)).toNat + k ∧
        (s'.readU64 (d + offMinted)).toNat ≤ cap.toNat ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + k * price.toNat) := by
  obtain ⟨c, hc, hrun⟩ := claim_steps a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm => ?_⟩
  obtain ⟨xs, hlen, hfew, -, hclaims, hnum, hcap, hcol, -⟩ := hrun sp hsp hs hl hnp hmany hm
  simp only
  rw [← hlen]
  refine ⟨by omega, by omega, ?_, hnum, hcap, hcol⟩
  rw [Math.claimK_eq_claims (by omega) (by omega)
    (by simp only [asDrop]; omega), hclaims]

/-! ## The allowlist, on the machine a claim runs on -/

/-- What a claim's check of the time and of its proof assume of where things are (`AllowSetting`) is
so on the machine a claim runs on (`Setting`), given that the instruction's data, which is in the
input too, is not in the stack. -/
theorem Setting.allow {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {c : ClaimAccounts} {sp : Splits} (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp)
    (hs : Setting s c sp)
    (hdata : OffStackOf s 248 ixPtr ixLen.toNat) : AllowSetting s c ixPtr ixLen := by
  have L := layout hc hsp hs
  have l1 := L.drop
  have l2 := L.auth
  have hroom := hs.room
  have hstack := hs.stack
  have hlow := hs.low
  have hlt := c.auth.toNat_lt
  refine ⟨by omega, ⟨?_, Or.inr ?_⟩, ⟨?_, Or.inr ?_⟩, hdata⟩
  · show (c.drop + 88).toNat + 560 ≤ 2 ^ 64; aw
  · show s.stackSp.toNat ≤ (c.drop + 88).toNat; aw
  · show (c.buyer + 8).toNat + 32 ≤ 2 ^ 64; aw
  · show s.stackSp.toNat ≤ (c.buyer + 8).toNat; aw

/-- **A claim on a drop with an allowlist carried a proof for its buyer.** On the machine a claim runs
on (`Setting`, and the instruction's data not in the 160 bytes of stack that the clock and the check
of the proof take): a claim that goes through passed its checks, so its buyer is the instruction's
first account and signed; and if the drop's root is not zeros, the instruction's data is 5 bytes and
`k` hashes of 32 bytes, `k` at most 32, and going up from the leaf of the buyer's address by them
gives that root. This is `LeanDrop.VerifyWrites.claim_was_allowed`, with where the root and the
buyer's address are derived from where the accounts are. -/
theorem claim_carried_a_proof (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → OffStackOf s 248 ixPtr ixLen.toNat →
        let root := s.readBytes (AccountView.dataPtr c.drop +
          rootNow s (AccountView.dataPtr c.drop)) 32
        root ≠ List.replicate 32 0 →
        ∃ k : Nat, k ≤ 32 ∧ ixLen.toNat = 5 + 32 * k ∧
          climb (leaf (s.readBytes (AccountView.keyPtr c.buyer) 32)) (s.readU32 (ixPtr + 1)).toNat
            (chunks s (ixPtr + 5) k) = root) := by
  obtain ⟨c, hc, hw⟩ := claim_was_allowed a0 n progId ixPtr ixLen s s' h
  exact ⟨c, hc, fun sp hsp hs hdata => hw (hs.allow hc hsp hdata)⟩

end LeanDrop.VerifyFrame
