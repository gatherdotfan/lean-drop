import LeanDrop.Ready
import LeanDrop.VerifyCore
import LeanDrop.VerifyNft

/-!
# A good claim goes through

Every other theorem here about an instruction begins "if it went through". None says an instruction
*will* go through, so none rules out a way of blocking claims: the program once refused any claim
whose new NFT's address a stranger had sent a lamport to, and it was a test that found that, not a
proof. This file is the other direction, for a claim.

* `claim_goes_through`: on a machine whose other programs are the System program as lean-svm models
  it (`SystemModelled`) and Metaplex Core as `LeanDrop.CoreModel` models it (`CoreModelled`), a claim
  of which `LeanDrop.Ready.claimReady` is `true` ends in `.ok`, whether it mints one NFT or up to five.
* `good_claim_mints` (proven in `LeanDrop.VerifyMany`): and a claim so left what `LeanDrop.VerifyCore.claim_mints` says a
  claim that goes through leaves (`LeanDrop.VerifyCore.Minted`): the NFT, the lamports moved, the
  collection's counts. `good_claim_counts`: and a claim of `k` NFTs left the drop's counts `k` of the
  model's claims on, numbered one after another (`LeanDrop.VerifyFrame.claim_is_k_steps`, of whose
  assumptions about Core the model meets the one it has: `callsKeepLengths_of_model`).
* `ready_assumptions`, `ready_distinct`: `claimReady` gives what the other theorems about a claim
  assume of the machine, the drop and the input (`Setting`, `Lengths`, `DistinctAccounts` of the
  claim's eight accounts, `CollectionFits`), and the other treasuries its checks found
  (`SplitChecked`). `ready_distinct_all`, `ready_distinct_every`, `ready_distinct_n`: and
  `DistinctAccounts` of all the accounts the claim reads, the receipt, the other treasuries and the new
  assets past the first among them, which on a drop with one to four treasuries is all `n` it was
  given.
* `claim_finds_its_split`: and of every claim that goes through, not only good ones, there are other
  treasuries its checks describe (`SplitChecked`), so the theorems that hold of each such are not
  vacuous.
* `claim_ready_can_hold`, `a_claim_goes_through`: it is not about nothing. A state is written out of
  which `claimReady` is `true`, as Lean's kernel computes it, on a machine with both models; so there
  is a claim that goes through. `the_good_claim_pays_and_sweeps`: and it is one that makes all three
  of a claim's calls. `the_split_claim_goes_through`: and so is one on a drop that splits its price
  between two treasuries, paying both. `the_triple_claim_goes_through`,
  `the_triple_claim_mints_three`: and one of three NFTs, numbered 1, 2 and 3.

`claimReady` is in `LeanDrop.Ready`, which is the list of what a claim needs: (a) the claim's own
rules, which are the program's own checks run on the state, and (b) the world's conditions, each a
named test.

## Every kind of claim

The theorem is about every claim: with eight accounts or, on a drop with a limit per wallet, nine,
one more for each of the drop's treasuries past the first, and one more for each NFT past the first,
up to five NFTs; with each treasury its own account or the buyer; on a drop with an allowlist or
without one. What differs between them is in (a): the allowlist's proof (`allowRule`), the buyer's
receipt (`walletRule`), the other treasuries (`splitAccounts`) and the new assets past the first
(`skipEntries`, `extraAssets`) are among the checks `claimReady` runs. After its checks a claim does
three things that can fail, and they are the same for all: it pays each treasury its part of the
price, it sends the buyer whatever is at the new NFT's address, and it has Core make the NFT and reads
it back (`payAndMint`). What it does after that is three writes, of the buyer's count to the receipt
when there is one and of the drop's two counts, and a write cannot fail. Then, for each NFT past the
first, the same (`mintOneMore`): the drop's `claimStep` and the wallet's `receiptStep` on the counts
as they are then, and `payAndMint` at the next new asset, from the state the NFT before left. What
that state is, is `payAndMint_made` and `Along`; that the world is still as a claim needs it there is
`along_good`; and the run of them all is `mints_go`.

## What is assumed

The two models, and nothing else. Nothing is assumed of the particular claim beyond `claimReady`, and
nothing of the machine: where the input and the stack are and how long an account can be are tests in
`claimReady` (the four that together are `LeanDrop.VerifyFrame.Setting`). They could have been
hypotheses, being so of every input a validator hands a program. They are tests because they can be:
the theorem then has no hypothesis but the models, and `claimReady` can be run on a real input as it
stands.

## What a reader can conclude

**On a machine with these two models, nobody can stop a claim that passes its own rules except by
making one of the world's conditions false.** Who can do that, of each:

* *The machine's* (`sizesAreSolanas`, `extrasAreSolanas`, `inputIsLow`, `stackHasRoom`,
  `stackIsBelowInput`): no one. A validator lays every input out so.
* *The drop's* (`prefixesFit`, `treasuriesAreADrops`): no one. An opening leaves them so and no
  instruction of the program changes them (`LeanDrop.VerifyWrites.openDrop_lengths`,
  `LeanDrop.VerifyFrame.claim_keeps_lengths`, `LeanDrop.VerifyHandBack.handBack_keeps_lengths`,
  `LeanDrop.VerifyText.openDrop_records_a_split`).
* *The drop's and the wallet's counts* (`dropHasRoom`, `walletHasRoom`): other buyers, by claiming
  first, and the buyer, by claiming before. They are what a claim of several NFTs asks of the counts
  past what its own checks, which are of its first NFT, ask.
* *The buyer's lamports* (`buyerHasThePrice`, `buyerHasTheRent`): the buyer. No one else can take
  lamports from a wallet. (`nothingOverflows` would take more lamports than there are.)
* *The new NFTs' accounts* (`assetIsNew`, `extrasAreNew`): the buyer, who makes a new keypair for
  each. No one else can put data at their addresses or give them to a program. Anyone can send them
  lamports, and that does not matter: there is no condition on them, the claim sends them on to the
  buyer.
* *The collection's account* (`collectionIsCores`, `collectionIsACollection`, `collectionAuthority`,
  `collectionFits`, `countsNotFull`): while the drop runs, only this program's instructions change it.
  `LeanDrop.VerifyLife` is the proof of that, under its own premises (Core as modelled, and nothing
  but the program's instructions changing the two accounts between them): the collection stays as
  the opening made it but for its two counts, which stay the drop's `minted`, below its cap, which
  is at most what 32 bits hold.
* *How the transaction marked its accounts, and that they are different accounts*
  (`buyerIsWritable`, `treasuriesAreWritable`, `assetIsWritable`, `extrasAreWritable`,
  `collectionIsWritable`, `distinctAddresses`): whoever makes the transaction, which the buyer signs. (One of these is not
  wholly theirs: a drop opened with any of its treasuries at an address Solana never lets a
  transaction write, a program's or a sysvar's, can never be paid when that treasury's part is not 0.
  That is the opener's choice, made once.)

So, with the models: not a stranger. Sending lamports to any of a claim's accounts changes none of
these but `nothingOverflows`.

## What this does not say

**It is about the two models.** It says a good claim goes through where the System program is as
lean-svm models it and Core is as `LeanDrop.CoreModel` models it. Whether the real Core and the real
runtime also let every such claim through is another question, and it is answered by test and not
here: `claimReady` can be evaluated on an instruction and compared with what the real program did
beside the real Core. Where the real Core or the runtime refuses and the models do not, a good claim
fails on Solana and this theorem is silent. Four such refusals are known and are tests in
`claimReady` for that comparison (`assetSigned`, `buyerIsAWallet`, `buyerStaysRentExempt`,
`treasuriesStayRentExempt`); the proof does not use them. Others are not in `claimReady` at all,
because nothing of them is in the machine's state: the compute budget, which lean-svm does not
count; the transaction's own fee; and the runtime's check that a program may sign for the address it
names as signing, which here is the drop's authority and which the program can sign for only at the
address its opening checked.

**It is one direction, and not the least condition.** A claim of which `claimReady` is `false` may
still go through under the models: the four tests above are not needed by them, and `buyerHasTheRent`
asks for the rent as a number where the model compares in 64 bits.

**It is about one instruction**, begun in the state `claimReady` was computed on.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does; the witness is computed by
Lean's kernel (`decide +kernel`), not by `native_decide`.
-/

namespace LeanDrop.VerifyReady

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
  LeanDrop.VerifyPayment LeanDrop.VerifyCore
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson ok_bind)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## Running forward

The other files take a run that ended in `.ok` apart, step by step (`LeanDrop.Verify.bind_ok`). Here a
run is built: a step that goes through, then what follows it from the state it left. For a step that
cannot fail (a load, a store, taking stack) that it goes through is `rfl`, and the facts about the
state it leaves are the ones the other files prove of it, from that same equation. So a proof here
reads as the proof of the same function there does, with `step` where that has `bind_ok`. -/

/-- What a claim's rule on pictures finds on a drop with none: Core's program standing for the three
accounts, and no pictures (`LeanDrop.pictureRule`). -/
abbrev noPics (c : ClaimAccounts) : Pictures := ⟨c.coreProg, c.coreProg, c.coreProg, 0⟩

/-- On a drop with none, there are no draws. -/
theorem draws_noPics (s : SvmState) (c : ClaimAccounts) (xs : List AccountView) :
    Ready.draws s c (noPics c) xs = [] := rfl

/-- A step that goes through, and then steps that go through from where it left off. -/
theorem runs_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {b : β}
    (hm : ∃ a s1, m s = .ok a s1)
    (hf : ∀ a s1, m s = .ok a s1 → ∃ s', f a s1 = .ok b s') :
    ∃ s', (m >>= f) s = .ok b s' := by
  obtain ⟨a, s1, h⟩ := hm
  obtain ⟨s', h'⟩ := hf a s1 h
  exact ⟨s', ok_bind h h'⟩

/-- The next step cannot fail: name what it returns, the state it leaves, and the equation that says
so, and go on from there. -/
local macro "step" x:ident s:ident h:ident : tactic =>
  `(tactic| refine runs_step ⟨_, _, rfl⟩ (fun $x $s $h => ?_))

/-- A call goes through, answering 0, when the program called answers 0. (lean-svm's
`sysInvokeSignedC` refuses a call whose instruction or accounts are at address 0, or with more than
255 accounts.) -/
theorem sysInvoke_runs {ix infos n sp sl : UInt64} {s : SvmState} (hix : ix ≠ 0)
    (hinf : infos ≠ 0) (hn : n.toNat ≤ 255)
    (hrc : (s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).1 = 0) :
    ∃ s', sysInvokeSignedC ix infos n sp sl s = .ok 0 s' := by
  have h1 : (ix == 0) = false := by simpa using hix
  have h2 : (infos == 0) = false := by simpa using hinf
  have h3 : decide (n > 255) = false := decide_eq_false fun h => by
    have := UInt64.lt_iff_toNat_lt.mp h
    have e : (255 : UInt64).toNat = 255 := rfl
    omega
  unfold sysInvokeSignedC
  simp only [h1, h2, h3, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false]
  split
  · next h =>
    exact absurd (show ((s.cpiHandler s.mem (decodeCpiInvocation s.mem ix infos n sp sl)).1 != 0)
      = true from h) (by rw [hrc]; decide)
  · exact ⟨_, rfl⟩

/-! ## A transfer -/

/-- lean-svm's System program lets a transfer through when both accounts were given as writable, the
payer has the amount, and the payee's lamports with it do not wrap around `2^64`. -/
theorem defaultCpiHandler_transfer_accepts (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (k0 : memReadU64 mem inv.progKeyPtr = 0) (k1 : memReadU64 mem (inv.progKeyPtr + 8) = 0)
    (k2 : memReadU64 mem (inv.progKeyPtr + 16) = 0) (k3 : memReadU64 mem (inv.progKeyPtr + 24) = 0)
    (hlen : inv.dataLen = 12)
    (hop : memReadU32 mem inv.dataPtr = 2) (hinfos : inv.infos = src :: dst :: rest)
    (hws : src.isWritable = true) (hwd : dst.isWritable = true)
    (hhas : ¬ memReadU64 mem src.lamportsPtr < memReadU64 mem (inv.dataPtr + 4))
    (hfit : ¬ memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr
        + memReadU64 mem (inv.dataPtr + 4)
      < memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr) :
    (defaultCpiHandler mem inv).1 = 0 := by
  have z : ((0 : UInt64) ||| 0 ||| 0 ||| 0 == 0) = true := by decide
  have l4 : ¬ (12 : UInt64) < 4 := by decide
  have l12 : ¬ (12 : UInt64) < 12 := by decide
  unfold defaultCpiHandler
  simp only [k0, k1, k2, k3, hop, hinfos, hlen, z, beq_self_eq_true, ite_true, l4, l12, hws, hwd,
    hhas, hfit, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]

/-- **A transfer goes through**, with the System program as lean-svm models it, when the two accounts
are writable, the payer holds the amount, and the payee's lamports with it fit in 64 bits. The two
accounts are above the stack, and are different accounts. -/
theorem systemTransfer_goes {sysProg src dst amount : UInt64} {s : SvmState}
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hsp : 200 < s.stackSp.toNat)
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64)
    (hsrc : s.stackSp.toNat ≤ src.toNat ∧ src.toNat + 88 ≤ 2 ^ 64)
    (hdst : s.stackSp.toNat ≤ dst.toNat ∧ dst.toNat + 88 ≤ 2 ^ 64)
    (hdis : src.toNat + 80 ≤ dst.toNat + 72 ∨ dst.toNat + 80 ≤ src.toNat + 72)
    (hws : Writable s src) (hwd : Writable s dst)
    (hhas : amount.toNat ≤ (s.readU64 (src + ABI.accLamportsOffset)).toNat)
    (hfit : (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64) :
    ∃ s', systemTransfer sysProg src dst amount s = .ok () s' := by
  unfold systemTransfer
  step buf s1 ha
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 200) ha (by decide) rfl (by omega)
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 200 ≤ 2 ^ 64 := by omega
  step u1 t1 w1
  step u2 t2 w2
  step u3 t3 m1
  step u4 t4 m2
  step u5 t5 i0
  step u6 t6 i1
  step u7 t7 wi
  -- what each step writes
  have X1 : Touch s1 t1 (buf.toNat + 184) (buf.toNat + 188) :=
    storeU32_touch w1 (by aw) (by aw) (by omega)
  have X2 : Touch t1 t2 (buf.toNat + 188) (buf.toNat + 196) :=
    storeU64_touch w2 (by aw) (by aw) (by omega)
  have X3 : Touch t2 t4 (buf.toNat + 40) (buf.toNat + 72) :=
    (writeMeta_touch m1 (n := buf.toNat + 40) (by aw) (by omega) (by omega) (by omega)).trans
      (writeMeta_touch m2 (n := buf.toNat + 56) (by aw) (by omega) (by omega) (by omega))
  obtain ⟨X4, I0⟩ := writeAccountInfo_full i0 (n := buf.toNat + 72) (by aw) (by omega)
  obtain ⟨X5, I1⟩ := writeAccountInfo_full i1 (n := buf.toNat + 128) (by aw) (by omega)
  obtain ⟨X6, rk, rm, rd, rl⟩ := writeInstruction_full wi (n := buf.toNat) rfl (by omega)
  clear m1 m2 i0 i1 wi
  -- what the call is given
  have R4 : Touch s1 t4 buf.toNat (buf.toNat + 200) :=
    ((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))
  have R5 : Touch s1 t5 buf.toNat (buf.toNat + 200) := R4.trans (X4.mono (by omega) (by omega))
  have hpre : ∀ {st : SvmState}, Touch s1 st buf.toNat (buf.toNat + 200) → ∀ A : UInt64,
      s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      st.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) ∧
      st.mem (A + ABI.accIsWritableOffset) = s.mem (A + ABI.accIsWritableOffset) := by
    intro st R A h1 h2
    exact ⟨(R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _),
      (R.frame _ (by aw)).trans (by rw [hmem])⟩
  obtain ⟨a1, a2⟩ := hpre R4 src hsrc.1 hsrc.2
  rw [a1, a2] at I0
  obtain ⟨a1, a2⟩ := hpre R5 dst hdst.1 hdst.2
  rw [a1, a2] at I1
  clear a1 a2 hpre
  replace I0 := (I0.push X5 (by omega) (by omega)).push X6 (by omega) (by omega)
  replace I1 := I1.push X6 (by omega) (by omega)
  have hop : t7.readU32 (buf + 184 + 0) = 2 :=
    (X6.readU32 (by aw) (by aw)).trans <| (X5.readU32 (by aw) (by aw)).trans <|
      (X4.readU32 (by aw) (by aw)).trans <| (X3.readU32 (by aw) (by aw)).trans <|
      (X2.readU32 (by aw) (by aw)).trans (storeU32_read w1 (by aw))
  have hamt : t7.readU64 (buf + 184 + 4) = amount :=
    (X6.readU64 (by aw) (by aw)).trans <| (X5.readU64 (by aw) (by aw)).trans <|
      (X4.readU64 (by aw) (by aw)).trans <| (X3.readU64 (by aw) (by aw)).trans
      (storeU64_read w2 (by aw))
  have R : Touch s1 t7 buf.toNat (buf.toNat + 200) :=
    (R5.trans (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))
  clear X1 X2 X3 X4 X5 X6 w1 w2 R4 R5
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  have e184 : buf + 184 + 0 = buf + 184 := UInt64.add_zero _
  rw [e0] at rk
  rw [e184] at hop
  have C : TransferCall s t7 buf sysProg src dst amount :=
    ⟨hb, R.sp.trans hsp1, R.handler.trans hh1, fun x hx => (R.frame x hx).trans (by rw [hmem]), rk,
      rd, hop, hamt, I0.info.lamports, I1.info.lamports⟩
  obtain ⟨k0, k1, k2, k3, hdef⟩ := C.modelled hmodel hsys hkey
  -- the System program, as modelled, lets it through
  have hinfos : (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).infos
      = [infoOf t7.mem (buf + 72), infoOf t7.mem (buf + 72 + 56)] := rfl
  rw [I0.infoOf, I1.infoOf] at hinfos
  have hdp : (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).dataPtr = buf + 184 := rd
  have hdl : (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).dataLen = 12 := rl
  have es : memReadU64 t7.mem (src + 72) = s.readU64 (src + 72) :=
    readU64_congr (s := t7) (t := s) (by aw) fun x h1 _ => C.frame x (by right; revert h1; aw)
  have ed : memReadU64 t7.mem (dst + 72) = s.readU64 (dst + 72) :=
    readU64_congr (s := t7) (t := s) (by aw) fun x h1 _ => C.frame x (by right; revert h1; aw)
  have ha : memReadU64 t7.mem ((decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0).dataPtr + 4)
      = amount := by rw [hdp]; exact hamt
  have hd1 : memReadU64 (memWriteU64 t7.mem (src + 72) (memReadU64 t7.mem (src + 72) - amount))
      (dst + 72) = memReadU64 t7.mem (dst + 72) :=
    memReadU64_congr (by aw) fun x h1 h2 =>
      memWriteU64_frame _ _ _ _ (by aw) (by revert h1 h2; aw)
  have hrc : (t7.cpiHandler t7.mem (decodeCpiInvocation t7.mem buf (buf + 72) 2 0 0)).1 = 0 := by
    rw [hdef]
    refine defaultCpiHandler_transfer_accepts t7.mem _ _ _ [] k0 k1 k2 k3 hdl
      (by rw [hdp]; exact hop) hinfos ?_ ?_ ?_ ?_
    · simpa [Writable, SvmState.readU8] using hws
    · simpa [Writable, SvmState.readU8] using hwd
    · show ¬ memReadU64 t7.mem (src + 72) < _
      rw [ha, es]
      replace hhas : amount.toNat ≤ (s.readU64 (src + 72)).toNat := hhas
      exact fun h => absurd (UInt64.lt_iff_toNat_lt.mp h) (by omega)
    · show ¬ memReadU64 (memWriteU64 t7.mem (src + 72) (memReadU64 t7.mem (src + 72) - _)) (dst + 72)
          + _ < memReadU64 (memWriteU64 t7.mem (src + 72) (memReadU64 t7.mem (src + 72) - _)) (dst + 72)
      rw [ha, hd1, ed]
      intro h
      have h' := UInt64.lt_iff_toNat_lt.mp h
      rw [UInt64.toNat_add] at h'
      replace hfit : (s.readU64 (dst + 72)).toNat + amount.toNat < 2 ^ 64 := hfit
      rw [Nat.mod_eq_of_lt hfit] at h'
      omega
  have z0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨v, hv⟩ := sysInvoke_runs (ix := buf) (infos := buf + 72) (n := 2) (sp := 0) (sl := 0)
    (by intro h0; rw [h0, z0] at hb; omega)
    (by intro h0; have := congrArg UInt64.toNat h0; rw [z0] at this; revert this; aw)
    (by decide) hrc
  exact ⟨v, ok_bind hv rfl⟩

/-! ## The call to Metaplex Core -/

/-- `coreCreateSigned`, up to its call: it always gets there, in a state `t` of which `CreateCall`
holds, and if the call then answers 0, `coreCreateSigned` goes through. (The other direction, and
with the same `CreateCall`, is `LeanDrop.VerifyCore.coreCreateSigned_call`.) -/
theorem coreCreateSigned_at {c : ClaimAccounts} {accs data dataLen dropKey : UInt64} {bump : UInt8}
    {s : SvmState} {sp : Splits}
    (hsp : 576 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat) (L : Layout s c sp)
    (r0 : s.readU64 (accs + 0) = c.coreProg) (r1 : s.readU64 (accs + 8) = c.asset)
    (r2 : s.readU64 (accs + 16) = c.collection) (r3 : s.readU64 (accs + 24) = c.auth)
    (r4 : s.readU64 (accs + 32) = c.buyer) (r5 : s.readU64 (accs + 40) = c.sysProg)
    (K : ∀ (t : SvmState) (buf : UInt64), CreateCall s t buf c data dataLen →
      ∃ v, sysInvokeSignedC buf (buf + 168) 6 (buf + 504 + 56) 1 t = .ok 0 v) :
    ∃ v, coreCreateSigned accs data dataLen dropKey bump s = .ok () v := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, -⟩ := L
  unfold coreCreateSigned
  step coreProg s1 h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  step asset s1 h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  step collection s1 h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  step auth s1 h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  step buyer s1 h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  step sysProg s1 h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  rw [r0, r1, r2, r3, r4, r5]
  step buf s1 ha
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 576) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 576 ≤ 2 ^ 64 := by omega
  -- the eight account metas
  step u1_ t1 m1
  obtain ⟨Y0, M0⟩ := writeMeta_run m1 (n := buf.toNat + 40) (by aw) (by omega)
  step u2_ t2 m2
  obtain ⟨Y1, M1⟩ := writeMeta_run m2 (n := buf.toNat + 56) (by aw) (by omega)
  step u3_ t3 m3
  obtain ⟨Y2, M2⟩ := writeMeta_run m3 (n := buf.toNat + 72) (by aw) (by omega)
  step u4_ t4 m4
  obtain ⟨Y3, M3⟩ := writeMeta_run m4 (n := buf.toNat + 88) (by aw) (by omega)
  step u5_ t5 m5
  obtain ⟨Y4, M4⟩ := writeMeta_run m5 (n := buf.toNat + 104) (by aw) (by omega)
  step u6_ t6 m6
  obtain ⟨Y5, M5⟩ := writeMeta_run m6 (n := buf.toNat + 120) (by aw) (by omega)
  step u7_ t7 m7
  have Y6 : Touch t6 t7 (buf.toNat + 136) (buf.toNat + 168) :=
    writeMeta_touch m7 (n := buf.toNat + 136) (by aw) (by omega) (by omega) (by omega)
  step u8_ t8 m8
  have Y7 : Touch t7 t8 (buf.toNat + 136) (buf.toNat + 168) :=
    writeMeta_touch m8 (n := buf.toNat + 152) (by aw) (by omega) (by omega) (by omega)
  clear m1 m2 m3 m4 m5 m6 m7 m8
  -- what is written after each of them
  have YT5 : Touch t6 t8 (buf.toNat + 136) (buf.toNat + 168) := Y6.trans Y7
  have YT4 : Touch t5 t8 (buf.toNat + 120) (buf.toNat + 168) :=
    (Y5.mono (by omega) (by omega)).trans (YT5.mono (by omega) (by omega))
  have YT3 : Touch t4 t8 (buf.toNat + 104) (buf.toNat + 168) :=
    (Y4.mono (by omega) (by omega)).trans (YT4.mono (by omega) (by omega))
  have YT2 : Touch t3 t8 (buf.toNat + 88) (buf.toNat + 168) :=
    (Y3.mono (by omega) (by omega)).trans (YT3.mono (by omega) (by omega))
  have YT1 : Touch t2 t8 (buf.toNat + 72) (buf.toNat + 168) :=
    (Y2.mono (by omega) (by omega)).trans (YT2.mono (by omega) (by omega))
  have YT0 : Touch t1 t8 (buf.toNat + 56) (buf.toNat + 168) :=
    (Y1.mono (by omega) (by omega)).trans (YT1.mono (by omega) (by omega))
  have M : Touch s1 t8 (buf.toNat + 40) (buf.toNat + 168) :=
    (Y0.mono (by omega) (by omega)).trans (YT0.mono (by omega) (by omega))
  clear Y0 Y1 Y2 Y3 Y4 Y5 Y6 Y7
  -- the six account infos
  step u9_ u1 i0
  obtain ⟨X0, I0⟩ := writeAccountInfo_full i0 (n := buf.toNat + 168) (by aw) (by omega)
  step u10_ u2 i1
  obtain ⟨X1, I1⟩ := writeAccountInfo_full i1 (n := buf.toNat + 224) (by aw) (by omega)
  step u11_ u3 i2
  obtain ⟨X2, I2⟩ := writeAccountInfo_full i2 (n := buf.toNat + 280) (by aw) (by omega)
  step u12_ u4 i3
  obtain ⟨X3, I3⟩ := writeAccountInfo_full i3 (n := buf.toNat + 336) (by aw) (by omega)
  step u13_ u5 i4
  obtain ⟨X4, I4⟩ := writeAccountInfo_full i4 (n := buf.toNat + 392) (by aw) (by omega)
  step u14_ u6 i5
  obtain ⟨X5, I5⟩ := writeAccountInfo_full i5 (n := buf.toNat + 448) (by aw) (by omega)
  clear i0 i1 i2 i3 i4 i5
  -- each is of the account's entry as it was in `s`: the entries are above the stack
  have R0 : Touch s1 t8 buf.toNat (buf.toNat + 576) := M.mono (by omega) (by omega)
  have R1 : Touch s1 u1 buf.toNat (buf.toNat + 576) := R0.trans (X0.mono (by omega) (by omega))
  have R2 : Touch s1 u2 buf.toNat (buf.toNat + 576) := R1.trans (X1.mono (by omega) (by omega))
  have R3 : Touch s1 u3 buf.toNat (buf.toNat + 576) := R2.trans (X2.mono (by omega) (by omega))
  have R4 : Touch s1 u4 buf.toNat (buf.toNat + 576) := R3.trans (X3.mono (by omega) (by omega))
  have R5 : Touch s1 u5 buf.toNat (buf.toNat + 576) := R4.trans (X4.mono (by omega) (by omega))
  have R6 : Touch s1 u6 buf.toNat (buf.toNat + 576) := R5.trans (X5.mono (by omega) (by omega))
  have hpre : ∀ {st : SvmState}, Touch s1 st buf.toNat (buf.toNat + 576) → ∀ A : UInt64,
      s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      st.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) ∧
      st.mem (A + ABI.accIsWritableOffset) = s.mem (A + ABI.accIsWritableOffset) := by
    intro st R A h1 h2
    exact ⟨(R.readU64 (by aw) (by aw)).trans (readU64_of_mem_eq hmem _),
      (R.frame _ (by aw)).trans (by rw [hmem])⟩
  obtain ⟨a1, a2⟩ := hpre R0 c.asset (by omega) (by omega)
  rw [a1, a2] at I0
  obtain ⟨a1, a2⟩ := hpre R1 c.collection (by omega) (by omega)
  rw [a1, a2] at I1
  obtain ⟨a1, a2⟩ := hpre R2 c.auth (by omega) (by omega)
  rw [a1, a2] at I2
  obtain ⟨a1, a2⟩ := hpre R3 c.buyer (by omega) (by omega)
  rw [a1, a2] at I3
  obtain ⟨a1, a2⟩ := hpre R4 c.sysProg (by omega) (by omega)
  rw [a1, a2] at I4
  obtain ⟨a1, a2⟩ := hpre R5 c.coreProg (by omega) (by omega)
  rw [a1, a2] at I5
  clear a1 a2 hpre R0 R1 R2 R3 R4 R5
  have XT4 : Touch u5 u6 (buf.toNat + 448) (buf.toNat + 504) := X5
  have XT3 : Touch u4 u6 (buf.toNat + 392) (buf.toNat + 504) :=
    (X4.mono (by omega) (by omega)).trans (XT4.mono (by omega) (by omega))
  have XT2 : Touch u3 u6 (buf.toNat + 336) (buf.toNat + 504) :=
    (X3.mono (by omega) (by omega)).trans (XT3.mono (by omega) (by omega))
  have XT1 : Touch u2 u6 (buf.toNat + 280) (buf.toNat + 504) :=
    (X2.mono (by omega) (by omega)).trans (XT2.mono (by omega) (by omega))
  have XT0 : Touch u1 u6 (buf.toNat + 224) (buf.toNat + 504) :=
    (X1.mono (by omega) (by omega)).trans (XT1.mono (by omega) (by omega))
  have XA : Touch t8 u6 (buf.toNat + 168) (buf.toNat + 504) :=
    (X0.mono (by omega) (by omega)).trans (XT0.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4 X5
  -- the instruction
  step u15_ v1 wi
  obtain ⟨XI, rk, rm, rd, rl⟩ := writeInstruction_full wi (n := buf.toNat) rfl (by omega)
  clear wi
  -- the signer seeds
  step u16_ v2 w1
  step u17_ v3 w2
  step u18_ v4 w3
  step u19_ v5 w4
  step u20_ v6 w5
  step u21_ v7 w6
  step u22_ v8 w7
  step u23_ v9 w8
  step u24_ v10 w9
  step u25_ v11 w10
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
  -- the call
  have R : Touch s1 v11 buf.toNat (buf.toNat + 576) :=
    (((M.mono (by omega) (by omega)).trans (XA.mono (by omega) (by omega))).trans
      (XI.mono (by omega) (by omega))).trans (XS.mono (by omega) (by omega))
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  have C : CreateCall s v11 buf c data dataLen := by
    refine ⟨hb, R.handler.trans hh1, fun x hx => (R.frame x hx).trans (by rw [hmem]),
      (XS.readU64 (by omega) (by omega)).trans rk, (XS.readU64 (by aw) (by aw)).trans rm,
      (XS.readU64 (by aw) (by aw)).trans rd, (XS.readU64 (by aw) (by aw)).trans rl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((M0.push YT0 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
        (by omega)).push XS (by omega) (by omega)
    · exact (((M1.push YT1 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
        (by omega)).push XS (by omega) (by omega)
    · exact (((M2.push YT2 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
        (by omega)).push XS (by omega) (by omega)
    · exact (((M3.push YT3 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
        (by omega)).push XS (by omega) (by omega)
    · exact (((M4.push YT4 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
        (by omega)).push XS (by omega) (by omega)
    · exact (((M5.push YT5 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
        (by omega)).push XS (by omega) (by omega)
    · exact ((I0.push XT0 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
        (by omega)
    · exact ((I1.push XT1 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
        (by omega)
    · exact ((I2.push XT2 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
        (by omega)
    · exact ((I3.push XT3 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
        (by omega)
    · exact ((I4.push XT4 (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
        (by omega)
    · exact (I5.push XI (by omega) (by omega)).push XS (by omega) (by omega)
  obtain ⟨v, hv⟩ := K v11 buf C
  exact ⟨v, ok_bind hv rfl⟩

/-- Address arithmetic with offsets that are numbers and not numerals. -/
local macro "aw'" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat',
    UInt32.toNat_toUInt64]) <;> omega))

/-- A byte above the buyer's entry that is none of the lamports a claim's payments and sweep move:
the buyer's, the drop's four treasuries' and the asset's. -/
def Off6 (c : ClaimAccounts) (sp : Splits) (x : UInt64) : Prop :=
  c.buyer.toNat ≤ x.toNat ∧
  (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) ∧
  (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) ∧
  (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) ∧
  (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) ∧
  (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) ∧
  (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat)

/-- Two states the same at every such byte are the same at any one of them. -/
theorem off6_eq {c : ClaimAccounts} {sp : Splits} {t b : SvmState}
    (h : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = b.mem x)
    {x : UInt64} (o : Off6 c sp x) : t.mem x = b.mem x :=
  h x o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2.1 o.2.2.2.2.2.2

/-- **The entries of the six accounts Core is given, but for their own lamports, are clear of every
balance a claim's payments and sweep move**, whichever account the asset is: the sixth, or one past
all the others. -/
theorem _root_.LeanDrop.VerifyFrame.Layout.off_entry {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (L : Layout s c sp) :
    ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      A.toNat ≤ x.toNat → x.toNat < A.toNat + 88 →
      (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) → Off6 c sp x := by
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  intro A hA x h1 h2 h3
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  unfold Off6
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega, by clear m2 m3 m4; omega,
      by clear l3 m3 m4; omega, by clear l3 m2 m4; omega, by clear l3 m2 m3; omega,
      by clear l3 m2 m3 m4; omega⟩

/-- **And so is the collection's entry**, its data and the room its data may grow by. -/
theorem _root_.LeanDrop.VerifyFrame.Layout.off_coll {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (L : Layout s c sp) (x : UInt64) (h1 : c.collection.toNat ≤ x.toNat)
    (h2 : x.toNat < c.collection.toNat + lenOf s c.collection + 10336) : Off6 c sp x := by
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  unfold Off6
  exact ⟨by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega, by clear m2 m3 m4; omega,
    by clear l3 m3 m4; omega, by clear l3 m2 m4; omega, by clear l3 m2 m3; omega,
    by clear l3 m2 m3 m4; omega⟩

set_option maxHeartbeats 1000000 in
/-- **The model of Metaplex Core accepts the call a claim makes**, under the world's conditions.
`t` is the state the call is made in (`CreateCall`, from `u`, where `coreCreateSigned` began), and `b`
a state that `u` differs from, among the accounts, only in the lamports of the buyer, the treasury and
the asset: the state the claim began in. Of `b`: the asset, the collection and the buyer are writable;
the asset has no data and is the System program's; the collection is Core's, a collection with room
for its counts, neither of them full, and has the authority account's address as its update
authority; and the asset's, the collection's, the authority's and the buyer's addresses are apart as
the model needs. Of `u`: the asset holds no lamports, and the buyer holds the asset's rent and Core's
fee. -/
theorem createCall_accepts {c : ClaimAccounts} {data dataLen buf : UInt64} {r : UInt64}
    {b u t : SvmState} {name uri : List UInt8} {sp : Splits}
    (C : CreateCall u t buf c data dataLen) (hmodel : CoreModelled r u)
    (hsp : 576 < u.stackSp.toNat) (hstack : u.stackSp.toNat ≤ c.buyer.toNat) (L : Layout b c sp)
    (hbase : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → u.mem x = b.mem x)
    (hdata : u.stackSp.toNat ≤ data.toNat ∧ data.toNat + 224 ≤ c.buyer.toNat)
    (hbytes : u.readBytes data dataLen.toNat = createV1 name uri) (hdl : dataLen.toNat ≤ 216)
    (hcore : IsCore b (AccountView.keyPtr c.coreProg))
    (wA : Writable b c.asset) (wC : Writable b c.collection) (wB : Writable b c.buyer)
    (hnew : b.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧
      IsSystem b (AccountView.ownerPtr c.asset))
    (hcc : IsCore b (AccountView.ownerPtr c.collection))
    (h5 : b.mem (AccountView.dataPtr c.collection) = 5)
    (hauth : SameKey b (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1))
    (hfits : CollectionFits b c.collection)
    (hcnt : b.readU32 (collCounts b (AccountView.dataPtr c.collection)) ≠ 0xFFFFFFFF ∧
      b.readU32 (collCounts b (AccountView.dataPtr c.collection) + 4) ≠ 0xFFFFFFFF)
    (d01 : ¬ SameKey b (AccountView.keyPtr c.asset) (AccountView.keyPtr c.collection))
    (d03 : ¬ SameKey b (AccountView.keyPtr c.asset) (AccountView.keyPtr c.buyer))
    (d13 : ¬ SameKey b (AccountView.keyPtr c.collection) (AccountView.keyPtr c.buyer))
    (d23 : ¬ SameKey b (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer))
    (hz : u.readU64 (c.asset + ABI.accLamportsOffset) = 0)
    (hpaid : (CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee).toNat
      ≤ (u.readU64 (c.buyer + ABI.accLamportsOffset)).toNat) :
    ∃ v, sysInvokeSignedC buf (buf + 168) 6 (buf + 504 + 56) 1 t = .ok 0 v := by
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have m2 := L.t2
  have m3 := L.t3
  have m4 := L.t4
  have hb := C.took
  have hst := hstack
  have hfr : ∀ x : UInt64, u.stackSp.toNat ≤ x.toNat → t.mem x = u.mem x :=
    fun x hx => C.frame x (by omega)
  -- among the accounts, and off the lamports of six of them, `t` is the base state
  have hfb : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = b.mem x :=
    fun x h0 h1 h2 h3 h4 h5 h6 => (hfr x (by omega)).trans (hbase x h0 h1 h2 h3 h4 h5 h6)
  -- the six accounts' entries but for their lamports, and the collection's, are the base state's
  have tE : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      A.toNat ≤ x.toNat → x.toNat < A.toNat + 72 → t.mem x = b.mem x := fun A hA x h1 h2 =>
    off6_eq hfb (L.off_entry A hA x h1 (by omega) (Or.inl h2))
  have tL : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 → t.mem x = b.mem x := fun A hA x h1 h2 =>
    off6_eq hfb (L.off_entry A hA x (by omega) h2 (Or.inr h1))
  have uE : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      A.toNat ≤ x.toNat → x.toNat < A.toNat + 72 → u.mem x = b.mem x := fun A hA x h1 h2 =>
    off6_eq hbase (L.off_entry A hA x h1 (by omega) (Or.inl h2))
  have uL : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      A.toNat + 80 ≤ x.toNat → x.toNat < A.toNat + 88 → u.mem x = b.mem x := fun A hA x h1 h2 =>
    off6_eq hbase (L.off_entry A hA x (by omega) h2 (Or.inr h1))
  have tC : ∀ x : UInt64, c.collection.toNat ≤ x.toNat →
      x.toNat < c.collection.toNat + lenOf b c.collection + 10336 → t.mem x = b.mem x :=
    fun x h1 h2 => off6_eq hfb (L.off_coll x h1 h2)
  -- the instruction's data: two zeros, the name and the URI with their lengths, a zero
  have hcv : createV1 name uri = ([0, 0] ++ (VerifyNames.le32 name.length ++ (name ++
      (VerifyNames.le32 uri.length ++ uri)))) ++ [0] := by
    simp [createV1, List.append_assoc]
  have hdlen : dataLen.toNat = 11 + name.length + uri.length := by
    have := congrArg List.length hbytes
    rw [VerifyNames.readBytes_length, hcv] at this
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32] at this
    omega
  have hbt : t.readBytes data dataLen.toNat = createV1 name uri := by
    rw [← hbytes]
    exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 _ => hfr x (by omega)
  rw [hcv] at hbt
  obtain ⟨hb1, hlast⟩ := readBytes_split hbt
  obtain ⟨hb2, hmid⟩ := readBytes_split hb1
  obtain ⟨hn4, hrest⟩ := readBytes_split hmid
  obtain ⟨-, hrest2⟩ := readBytes_split hrest
  obtain ⟨hu4, -⟩ := readBytes_split hrest2
  replace hb2 : t.readBytes data 2 = [0, 0] := hb2
  replace hn4 : t.readBytes (data + 2) 4 = VerifyNames.le32 name.length := hn4
  replace hu4 : t.readBytes (data + 2 + UInt64.ofNat 4 + UInt64.ofNat name.length) 4
      = VerifyNames.le32 uri.length := hu4
  have hmidlen0 : ([0, 0] ++ (VerifyNames.le32 name.length ++ (name ++
      (VerifyNames.le32 uri.length ++ uri)))).length = 10 + name.length + uri.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
    omega
  rw [hmidlen0] at hlast
  replace hlast : t.mem (data + UInt64.ofNat (10 + name.length + uri.length)) = 0 := by
    have : t.readBytes (data + UInt64.ofNat (10 + name.length + uri.length)) 1 = [0] := hlast
    simpa [SvmState.readBytes, SvmState.readU8] using this
  clear hb1 hrest hrest2 hbt hmid
  have hnl : (t.readU32 (data + 2)).toNat = name.length := readU32_of_readBytes (by omega) hn4
  have hn64 : (memReadU32 t.mem (data + 2)).toUInt64.toNat = name.length := by
    rw [UInt32.toNat_toUInt64]
    exact hnl
  have haddr : data + 6 + (memReadU32 t.mem (data + 2)).toUInt64
      = data + 2 + UInt64.ofNat 4 + UInt64.ofNat name.length := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64]
    omega
  have hul : (t.readU32 (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toNat = uri.length := by
    rw [haddr]
    exact readU32_of_readBytes (by omega) hu4
  have hu64 : (memReadU32 t.mem (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toUInt64.toNat
      = uri.length := by
    rw [UInt32.toNat_toUInt64]
    exact hul
  have hendaddr : data + 10 + (memReadU32 t.mem (data + 2)).toUInt64
      + (memReadU32 t.mem (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toUInt64
      = data + UInt64.ofNat (10 + name.length + uri.length) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hn64, hu64]
    omega
  clear hnl hul haddr hn4 hu4
  -- what the call is given
  obtain ⟨inv, hinvdef⟩ : ∃ inv, inv = decodeCpiInvocation t.mem buf (buf + 168) 6 (buf + 504 + 56) 1 :=
    ⟨_, rfl⟩
  have hpk : inv.progKeyPtr = c.coreProg + 8 := by rw [hinvdef]; exact C.prog
  have hmp : inv.metasPtr = buf + 40 := by rw [hinvdef]; exact C.metas
  have hdp : inv.dataPtr = data := by rw [hinvdef]; exact C.data
  have hdlq : inv.dataLen = dataLen := by rw [hinvdef]; exact C.dataLen
  have e2 : buf + 168 + 56 + 56 = buf + 168 + 112 := by rw [UInt64.add_assoc (buf + 168)]; rfl
  have e3 : buf + 168 + 56 + 56 + 56 = buf + 168 + 168 := by
    rw [e2, UInt64.add_assoc (buf + 168)]; rfl
  obtain ⟨LA, hLA⟩ : ∃ LA, LA = u.readU64 (c.asset + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wA', hwAdef⟩ : ∃ w, w = u.mem (c.asset + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  obtain ⟨LC, hLC⟩ : ∃ LC, LC = u.readU64 (c.collection + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wC', hwCdef⟩ : ∃ w, w = u.mem (c.collection + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ LB, LB = u.readU64 (c.buyer + ABI.accDataLenOffset) := ⟨_, rfl⟩
  obtain ⟨wB', hwBdef⟩ : ∃ w, w = u.mem (c.buyer + ABI.accIsWritableOffset) := ⟨_, rfl⟩
  have I0 := C.i0
  have I1 := C.i1
  have I2 := C.i2
  have I3 := C.i3
  rw [← hLA, ← hwAdef] at I0
  rw [← hLC, ← hwCdef] at I1
  rw [← hLB, ← hwBdef] at I3
  have hinfos0 : inv.infos = [VerifyFrame.infoOf t.mem (buf + 168),
      VerifyFrame.infoOf t.mem (buf + 168 + 56), VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56 + 56 + 56),
      VerifyFrame.infoOf t.mem (buf + 168 + 56 + 56 + 56 + 56 + 56)] := by
    rw [hinvdef]
    rfl
  rw [e3, e2, I0.acct, I1.acct, I2.acct, I3.acct] at hinfos0
  obtain ⟨sg0, sg1, sg2, sg3, i4, i5, hinfos⟩ : ∃ (sg0 sg1 sg2 sg3 : Bool) (i4 i5 : CpiAccountInfo),
      inv.infos = [acct (buf + 168) c.asset LA sg0 wA', acct (buf + 168 + 56) c.collection LC sg1 wC',
        acct (buf + 168 + 112) c.auth (u.readU64 (c.auth + ABI.accDataLenOffset)) sg2
          (u.mem (c.auth + ABI.accIsWritableOffset)),
        acct (buf + 168 + 168) c.buyer LB sg3 wB', i4, i5] := ⟨_, _, _, _, _, _, hinfos0⟩
  clear hinfos0
  -- the program called is Core, and Core is as modelled
  have hcoreT : IsCore t (c.coreProg + 8) :=
    isCore_of_bytes (s := t) (t := b) (p := c.coreProg + 8) (q := c.coreProg + 8)
      (fun i hi => tE c.coreProg (by simp) _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)) hcore
  have hcoreKey : CoreModel.isCore t.mem inv.progKeyPtr = true := by
    rw [hpk]
    exact (isCore_iff t _).mpr hcoreT
  have hh : t.cpiHandler t.mem inv = ((CoreModel.core r t.mem inv).1,
      CoreModel.apply (CoreModel.core r t.mem inv).2 t.mem) := by
    rw [C.handler]
    exact hmodel _ _ hcoreKey
  have hd0 : t.mem inv.dataPtr = 0 := by
    rw [hdp]
    have := readBytes_getD t data 2 0 (by omega)
    rw [hb2, VerifyNames.add_ofNat_zero] at this
    exact this.symm
  have hd1 : t.mem (inv.dataPtr + 1) = 0 := by
    rw [hdp]
    have := readBytes_getD t data 2 1 (by omega)
    rw [hb2] at this
    exact this.symm
  have hdl0 : inv.dataLen ≠ 0 := by
    rw [hdlq]
    intro h0
    rw [h0] at hdlen
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  -- the accounts the instruction names
  have hk0 : CoreModel.metaKey t.mem inv 0 = c.asset + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    have e : buf + 40 + 16 * 0 = buf + 40 := UInt64.add_zero _
    rw [e]
    exact C.m0.key
  have hk1 : CoreModel.metaKey t.mem inv 1 = c.collection + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m1.key
  have hk2 : CoreModel.metaKey t.mem inv 2 = c.auth + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m2.key
  have hk3 : CoreModel.metaKey t.mem inv 3 = c.buyer + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m3.key
  have hk5 : CoreModel.metaKey t.mem inv 5 = c.coreProg + 8 := by
    unfold CoreModel.metaKey
    rw [hmp]
    exact C.m5.key
  -- two addresses that are apart in the base state are apart where the call is made
  have hkey : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      (A + 8).toNat ≤ x.toNat → x.toNat < (A + 8).toNat + 32 → t.mem x = b.mem x := by
    intro A hA x h1 h2
    have hb := (Layout.six L A hA).2.1
    have e : (A + 8).toNat = A.toNat + 8 := by aw
    rw [e] at h1 h2
    exact tE A hA x (by omega) (by omega)
  have keyApart : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      ∀ B ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg],
      ¬ SameKey b (AccountView.keyPtr A) (AccountView.keyPtr B) →
      CoreModel.keyEq t.mem (A + 8) (B + 8) = false := fun A hA B hB hn =>
    Bool.eq_false_iff.mpr fun hk => hn ((sameKey_congr (p := A + 8) (q := B + 8)
      (by have := (Layout.six L A hA).2.1; aw) (by have := (Layout.six L B hB).2.1; aw)
      (hkey A hA) (hkey B hB)).mp ((keyEq_iff t _ _).mp hk))
  have k01 : CoreModel.keyEq t.mem (c.asset + 8) (c.collection + 8) = false :=
    keyApart c.asset (by simp) c.collection (by simp) d01
  have k03 : CoreModel.keyEq t.mem (c.asset + 8) (c.buyer + 8) = false :=
    keyApart c.asset (by simp) c.buyer (by simp) d03
  have k13 : CoreModel.keyEq t.mem (c.collection + 8) (c.buyer + 8) = false :=
    keyApart c.collection (by simp) c.buyer (by simp) d13
  have k23 : CoreModel.keyEq t.mem (c.auth + 8) (c.buyer + 8) = false :=
    keyApart c.auth (by simp) c.buyer (by simp) d23
  -- which of the accounts it was given the model takes for the asset, the collection and the payer
  have h0 : CoreModel.info? t.mem inv.infos (CoreModel.metaKey t.mem inv 0)
      = some (acct (buf + 168) c.asset LA sg0 wA') := by
    rw [hk0, hinfos, info?_acct_head]
  have h1 : CoreModel.info? t.mem inv.infos (CoreModel.metaKey t.mem inv 1)
      = some (acct (buf + 168 + 56) c.collection LC sg1 wC') := by
    rw [hk1, hinfos, info?_acct_tail _ _ _ _ _ _ _ _ k01, info?_acct_head]
  have h3 : CoreModel.info? t.mem inv.infos (CoreModel.metaKey t.mem inv 3)
      = some (acct (buf + 168 + 168) c.buyer LB sg3 wB') := by
    rw [hk3, hinfos, info?_acct_tail _ _ _ _ _ _ _ _ k03, info?_acct_tail _ _ _ _ _ _ _ _ k13,
      info?_acct_tail _ _ _ _ _ _ _ _ k23, info?_acct_head]
  -- what the model would make, and what it would take for it
  have hmidlen : (8 + (memReadU32 t.mem (data + 2)).toUInt64
      + (memReadU32 t.mem (data + 6 + (memReadU32 t.mem (data + 2)).toUInt64)).toUInt64).toNat
      = 8 + name.length + uri.length := by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, hn64, hu64]
    omega
  have hmadelen : (assetData t.mem inv (acct (buf + 168 + 56) c.collection LC sg1 wC')
      (acct (buf + 168 + 168) c.buyer LB sg3 wB')).length = 75 + name.length + uri.length := by
    unfold assetData
    rw [hdp]
    simp only [List.length_append, bytes_length, List.length_cons, List.length_nil, hmidlen]
    omega
  have hcost : assetCost r t.mem inv (acct (buf + 168 + 56) c.collection LC sg1 wC')
      (acct (buf + 168 + 168) c.buyer LB sg3 wB')
      = CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee := by
    unfold assetCost
    rw [hmadelen]
  -- the collection's counts are where the base state has them
  have hf : 49 + (b.readU32 (c.collection + 88 + 33)).toNat
      + (b.readU32 (c.collection + 88 + 37 + (b.readU32 (c.collection + 88 + 33)).toUInt64)).toNat
      ≤ (b.readU64 (c.collection + ABI.accDataLenOffset)).toNat := hfits
  have hcn : memReadU32 t.mem (c.collection + 88 + 33) = b.readU32 (c.collection + 88 + 33) :=
    readU32_congr (s := t) (t := b) (by aw) fun x h1 h2 => tC x (by revert h1; aw) (by revert h2; aw)
  have hcu : memReadU32 t.mem (c.collection + 88 + 37 + (b.readU32 (c.collection + 88 + 33)).toUInt64)
      = b.readU32 (c.collection + 88 + 37 + (b.readU32 (c.collection + 88 + 33)).toUInt64) :=
    readU32_congr (s := t) (t := b) (by aw') fun x h1 h2 => tC x (by revert h1; aw') (by revert h2; aw')
  have hcntE : countsPtr t.mem (c.collection + 88) = collCounts b (c.collection + 88) := by
    unfold countsPtr collCounts
    rw [hcn, hcu]
  have hcntN : (collCounts b (c.collection + 88)).toNat = c.collection.toNat + 129
      + (b.readU32 (c.collection + 88 + 33)).toNat
      + (b.readU32 (c.collection + 88 + 37 + (b.readU32 (c.collection + 88 + 33)).toUInt64)).toNat := by
    unfold collCounts
    aw'
  have hok : assetOk r t.mem inv (acct (buf + 168) c.asset LA sg0 wA')
      (acct (buf + 168 + 56) c.collection LC sg1 wC')
      (acct (buf + 168 + 168) c.buyer LB sg3 wB') = true := by
    unfold assetOk
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
      beq_iff_eq]
    have e0 : buf + 40 + 16 * 0 = buf + 40 := UInt64.add_zero _
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, k03⟩, k01⟩, k13⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hdp, hendaddr]
      exact hlast
    · rw [hwAdef, uE c.asset (by simp) (c.asset + ABI.accIsWritableOffset) (by aw) (by aw)]
      exact wA
    · unfold CoreModel.metaWritable
      rw [hmp, e0, C.m0.writable]
      rfl
    · unfold CoreModel.metaSigner
      rw [hmp, e0, C.m0.signer]
      rfl
    · unfold CoreModel.isEmpty
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show t.readU64 (c.asset + ABI.accLamportsOffset) = 0
        exact (lamports_congr (by omega) fun x h1 _ => hfr x (by omega)).trans hz
      · show LA = 0
        rw [hLA]
        exact (readU64_congr (by aw) fun x h1 h2 => uL c.asset (by simp) x (by revert h1; aw) (by revert h2; aw)).trans
          hnew.1
      · exact (isSystem_iff t _).mpr (isSystem_congr (s := t) (t := b) (p := c.asset + 40) (by aw)
          (fun x h1 h2 => (tE c.asset (by simp) x (by revert h1; aw) (by revert h2; aw)).symm) hnew.2)
    · rw [hwCdef, uE c.collection (by simp) (c.collection + ABI.accIsWritableOffset) (by aw) (by aw)]
      exact wC
    · unfold CoreModel.metaWritable
      rw [hmp]
      show (t.mem (buf + 40 + 16 + 8) != 0) = true
      rw [C.m1.writable]
      rfl
    · unfold CoreModel.isCollection
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hpk]
        exact (keyEq_iff t _ _).mpr ((sameKey_congr (p := c.collection + 40) (q := c.coreProg + 8)
          (by aw) (by aw)
          (fun x h1 h2 => tE c.collection (by simp) x (by revert h1; aw) (by revert h2; aw))
          (hkey c.coreProg (by simp))).mpr (hcc.sameKey hcore))
      · show (49 : UInt64) ≤ LC
        apply UInt64.le_iff_toNat_le.mpr
        rw [hLC, readU64_congr (s := u) (t := b) (by aw) fun x h1 h2 =>
          uL c.collection (by simp) x (by revert h1; aw) (by revert h2; aw)]
        show 49 ≤ _
        omega
      · exact (tC _ (by aw) (by aw)).trans h5
    · unfold CoreModel.metaSigner
      rw [hmp]
      show (t.mem (buf + 40 + 32 + 9) != 0) = true
      rw [C.m2.signer]
      rfl
    · rw [hk2]
      exact (keyEq_iff t _ _).mpr ((sameKey_congr (p := c.auth + 8) (q := c.collection + 88 + 1)
        (by aw) (by aw) (hkey c.auth (by simp))
        (fun x h1 h2 => tC x (by revert h1; aw) (by revert h1 h2; aw))).mpr hauth)
    · rw [hwBdef, uE c.buyer (by simp) (c.buyer + ABI.accIsWritableOffset) (by aw) (by aw)]
      exact wB
    · unfold CoreModel.metaWritable
      rw [hmp]
      show (t.mem (buf + 40 + 48 + 8) != 0) = true
      rw [C.m3.writable]
      rfl
    · unfold CoreModel.metaSigner
      rw [hmp]
      show (t.mem (buf + 40 + 48 + 9) != 0) = true
      rw [C.m3.signer]
      rfl
    · rw [hk5]
      exact (isCore_iff t _).mpr hcoreT
    · rw [hcntE]
      show ¬ t.readU32 (collCounts b (c.collection + 88)) = 4294967295
      rw [readU32_congr (s := t) (t := b) (a := collCounts b (c.collection + 88))
        (by rw [hcntN]; omega) fun x h1 h2 => tC x (by rw [hcntN] at h1; omega)
          (by rw [hcntN] at h2; omega)]
      exact hcnt.1
    · rw [hcntE]
      show ¬ t.readU32 (collCounts b (c.collection + 88) + 4) = 4294967295
      rw [readU32_congr (s := t) (t := b) (a := collCounts b (c.collection + 88) + 4)
        (by revert hcntN; aw') fun x h1 h2 => tC x (by revert h1 hcntN; aw')
          (by revert h2 hcntN; aw')]
      exact hcnt.2
    · rw [hcost]
      apply UInt64.le_iff_toNat_le.mpr
      show _ ≤ (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      rw [lamports_congr (s := t) (t := u) (by omega) fun x h1 _ => hfr x (by omega)]
      exact hpaid
  have hrc : (t.cpiHandler t.mem inv).1 = 0 := by
    rw [hh]
    show (CoreModel.core r t.mem inv).1 = 0
    rw [core_createAsset hdl0 hd0, createAsset_eq r t.mem inv _ _ _ h0 h1 h3, ite_eq_left hok]
  rw [hinvdef] at hrc
  have z0 : (0 : UInt64).toNat = 0 := rfl
  exact sysInvoke_runs
    (by intro h0; rw [h0, z0] at hb; omega)
    (by intro h0; have := congrArg UInt64.toNat h0; rw [z0] at this; revert this; aw)
    (by decide) hrc

/-! ## The check of what Core made -/

/-- **Bytes that are the same compare as 0.** The other direction of
`LeanDrop.Bytes.memcmpLoop_zero`, and like it without `bv_decide`. -/
theorem memcmpLoop_same (s : SvmState) (a b : UInt64) :
    ∀ (n : Nat) (off : UInt64), s.readBytes (a + off) n = s.readBytes (b + off) n →
      s.memcmpLoop a b n off = 0 := by
  intro n
  induction n with
  | zero => intro off _; rfl
  | succ k ih =>
    intro off h
    simp only [SvmState.readBytes, List.cons.injEq] at h
    obtain ⟨h0, hrest⟩ := h
    rw [UInt64.add_assoc, UInt64.add_assoc] at hrest
    unfold SvmState.memcmpLoop
    dsimp only
    rw [ite_eq_left (beq_iff_eq.mpr h0)]
    exact ih _ hrest

/-- An address that is Core's is found to be. -/
theorem isCoreKey_true {k : Ptr} {s : SvmState} (h : IsCore s k) : isCoreKey k s = .ok true s := by
  obtain ⟨c0, c1, c2, c3⟩ := h
  unfold isCoreKey loadU64 rawLoadU64
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, c0, c1, c2, c3, beq_self_eq_true,
    Bool.and_self]

/-- Two addresses that are the same are found to be. -/
theorem pubkeyEq_true {p q : Ptr} {s : SvmState} (h : SameKey s p q) : pubkeyEq p q s = .ok true s := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold pubkeyEq rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, h0, h1, h2, h3]

/-- **`checkMinted` passes on what it is meant to find.** The converse of
`LeanDrop.VerifyMinted.checkMinted_run`, with that theorem's three conclusions about the state it ran
in as its hypotheses: the asset's account is Core's, its data is `dataLen + 64` bytes long, and those
bytes are `1`, the buyer's address, `2`, the collection's address, and the bytes at `data + 2`, as
many of them as the program compares. -/
theorem checkMinted_goes {asset buyer collection : AccountView} {data dataLen : UInt64}
    {t : SvmState} (hcore : IsCore t (AccountView.ownerPtr asset))
    (hlen : t.readU64 (asset + ABI.accDataLenOffset) = dataLen + 64)
    (hbytes : t.readBytes (AccountView.dataPtr asset) (66 + (dataLen - 2).toNat)
      = [1] ++ t.readBytes (AccountView.keyPtr buyer) 32 ++ [2]
        ++ t.readBytes (AccountView.keyPtr collection) 32
        ++ t.readBytes (data + 2) (dataLen - 2).toNat) :
    ∃ t', checkMinted asset buyer collection data dataLen t = .ok () t' := by
  have e33 : AccountView.dataPtr asset + UInt64.ofNat 1 + UInt64.ofNat 32
      = AccountView.dataPtr asset + 33 := by rw [UInt64.add_assoc]; rfl
  have e34 : AccountView.dataPtr asset + 33 + UInt64.ofNat 1 = AccountView.dataPtr asset + 34 := by
    rw [UInt64.add_assoc]; rfl
  have e66 : AccountView.dataPtr asset + 34 + UInt64.ofNat 32 = AccountView.dataPtr asset + 66 := by
    rw [UInt64.add_assoc]; rfl
  have e : 66 + (dataLen - 2).toNat = 1 + (32 + (1 + (32 + (dataLen - 2).toNat))) := by omega
  rw [e, VerifyNames.readBytes_append, VerifyNames.readBytes_append, e33,
    VerifyNames.readBytes_append, e34, VerifyNames.readBytes_append, e66] at hbytes
  simp only [List.append_assoc] at hbytes
  obtain ⟨o1, hbytes⟩ := List.append_inj hbytes (by simp [VerifyNames.readBytes_length])
  obtain ⟨ob, hbytes⟩ := List.append_inj hbytes (by simp [VerifyNames.readBytes_length])
  obtain ⟨o2, hbytes⟩ := List.append_inj hbytes (by simp [VerifyNames.readBytes_length])
  obtain ⟨oc, hcmp⟩ := List.append_inj hbytes (by simp [VerifyNames.readBytes_length])
  have hk1 : t.readU8 (AccountView.dataPtr asset + 0) = 1 := by
    rw [UInt64.add_zero]
    simpa [SvmState.readBytes] using o1
  have hk2 : t.readU8 (AccountView.dataPtr asset + 33) = 2 := by
    simpa [SvmState.readBytes] using o2
  have hown : SameKey t (AccountView.dataPtr asset + 1) (AccountView.keyPtr buyer) :=
    sameKey_of_bytes ob
  have hcoll : SameKey t (AccountView.dataPtr asset + 34) (AccountView.keyPtr collection) :=
    sameKey_of_bytes oc
  have hz : ({ t with stackSp := t.stackSp - 8 } : SvmState).memcmpLoop
      (AccountView.dataPtr asset + 66) (data + 2) (dataLen - 2).toNat 0 = 0 := by
    apply memcmpLoop_same
    rw [UInt64.add_zero, UInt64.add_zero]
    have hrb : ∀ (a : UInt64) (n : Nat),
        ({ t with stackSp := t.stackSp - 8 } : SvmState).readBytes a n = t.readBytes a n :=
      fun a n => VerifyNames.readBytes_congr fun _ _ => rfl
    rw [hrb, hrb]
    exact hcmp
  apply Exists.intro
  unfold checkMinted
  apply ok_bind (isCoreKey_true hcore)
  apply ok_bind (require_true _ _ rfl)
  apply ok_bind; exact rfl
  apply ok_bind (require_true _ _ (by rw [hlen]; exact beq_self_eq_true _))
  apply ok_bind; exact rfl
  apply ok_bind (require_true _ _ (by rw [hk1]; rfl))
  apply ok_bind (pubkeyEq_true hown)
  apply ok_bind (require_true _ _ rfl)
  apply ok_bind; exact rfl
  apply ok_bind (require_true _ _ (by rw [hk2]; rfl))
  apply ok_bind (pubkeyEq_true hcoll)
  apply ok_bind (require_true _ _ rfl)
  apply ok_bind; exact rfl
  apply ok_bind; exact rfl
  apply ok_bind; exact rfl
  refine require_true _ _ ?_
  have e8 : ((8 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 8 := by decide
  rw [UInt64.add_zero]
  show (SvmState.readU32 (SvmState.writeU32 _ _ _) _ == 0) = true
  rw [Bytes.readU32_writeU32_same, e8, hz]
  rfl

/-! ## Minting -/

/-- How long the URI of what a claim mints is: the URI prefix, the number and ".json", or on a drop of
packs the URI prefix and "pack.json". -/
theorem mintUri_length (s : SvmState) (d number : UInt64) :
    (VerifyFrame.mintUri s d number).length =
      if (s.readU8 (d + offCards)).toUInt64 = 0 then
        (s.readU8 (d + offUriLen)).toNat + (decimal number.toNat).length + 5
      else (s.readU8 (d + offUriLen)).toNat + 9 := by
  unfold VerifyFrame.mintUri
  split <;> simp only [List.length_append, VerifyNames.readBytes_length] <;> rfl

/-- No longer than the URI prefix and 25 bytes. -/
theorem mintUri_length_le (s : SvmState) (d number : UInt64) :
    (VerifyFrame.mintUri s d number).length ≤ (s.readU8 (d + offUriLen)).toNat + 25 := by
  have hdec := VerifyNames.decimal_length number.toNat_lt
  rw [mintUri_length]
  split <;> omega


/-- `mint`, up to its call to Metaplex Core: it always gets there, in a state `u` of which what
`LeanDrop.VerifyFrame.mint_run` says of that state holds, and if the call and the check after it then
go through, `mint` does. -/
theorem mint_at {c : ClaimAccounts} {pp : Pictures} {number : UInt64} {t : SvmState}
    (hpp : pp.count = 0)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hsp : 872 ≤ t.stackSp.toNat)
    (hd : t.stackSp.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ 2 ^ 64)
    (K : ∀ (u : SvmState) (accs data dataLen : UInt64),
      u.stackSp.toNat + 296 = t.stackSp.toNat → accs.toNat = u.stackSp.toNat →
      (∀ y : UInt64, t.stackSp.toNat ≤ y.toNat → u.mem y = t.mem y) →
      u.readU64 (accs + 0) = c.coreProg → u.readU64 (accs + 8) = c.asset →
      u.readU64 (accs + 16) = c.collection → u.readU64 (accs + 24) = c.auth →
      u.readU64 (accs + 32) = c.buyer → u.readU64 (accs + 40) = c.sysProg →
      u.readBytes data dataLen.toNat = createV1
        (t.readBytes (AccountView.dataPtr c.drop + offName)
          (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat)
        (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number) →
      u.cpiHandler = t.cpiHandler → accs.toNat + 72 = data.toNat → dataLen.toNat ≤ 216 →
      ∃ s', (coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
          (t.readU8 (AccountView.dataPtr c.drop + offBump)) >>= fun _ =>
        checkMinted c.asset c.buyer c.collection data dataLen) u = .ok () s') :
    ∃ s', mint c pp number t = .ok () s' := by
  unfold mint
  step bump t0 h0
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  clear h0
  have hlt := t.stackSp.toNat_lt
  have e24 : (24 : UInt64).toNat = 24 := rfl
  -- the 224 bytes of the instruction's data
  step data t1 ha
  obtain ⟨hdata, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 224) ha (by decide) rfl (by omega)
  clear ha
  step kb t1' hk
  obtain ⟨rfl, rfl⟩ := loadU8_ok hk
  clear hk
  dsimp only
  rw [if_pos (by simp [hpp])]
  refine runs_step (VerifyFrame.mintData_ok _ _ _ _) (fun dataLen t2 hcd => ?_)
  obtain ⟨hbytes, hlen, hsp2, hmem2, hh2⟩ := VerifyFrame.mintData_run
    (hl.of_frame (by rw [hmem1]) (by rw [hmem1]))
    (by omega) (by omega) (by rw [hsp1]; omega) (by omega) (by rw [hsp1]; omega) (by rw [hsp1]; omega)
    hcd
  clear hcd
  rw [hsp1] at hsp2 hmem2
  have hsp2' : t2.stackSp.toNat + 24 = data.toNat := by
    rw [hsp2, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e24]; omega)), e24]
    omega
  -- the six accounts
  step accs t3 ha3
  obtain ⟨haccs, hsp3, hmem3, hh3⟩ := stackAlloc_ok (k := 48) ha3 (by decide) rfl (by omega)
  clear ha3
  step u1_ u1 w0
  step u2_ u2 w1
  step u3_ u3 w2
  step u4_ u4 w3
  step u5_ u5 w4
  step u6_ u6 w5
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
      (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number) := by
    have e1 : ∀ (a : UInt64) (k : Nat), t1.readBytes a k = t.readBytes a k :=
      fun a k => VerifyNames.readBytes_congr fun i _ => by rw [hmem1]
    have e2 : ∀ a : UInt64, t1.readU8 a = t.readU8 a :=
      fun a => by show t1.mem a = t.mem a; rw [hmem1]
    simp only [VerifyFrame.mintUri, e1, e2] at hbytes
    unfold VerifyFrame.mintUri
    rw [← hbytes]
    exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
      (T0.frame x (by omega)).trans (by rw [hmem3])
  exact K u6 accs data dataLen (by omega) hsp6.symm hup r0 r1 r2 r3 r4 r5 hbytes'
    (T0.handler.trans (hh3.trans (hh2.trans hh1))) (by omega) hlen

/-- The world's conditions that are not about lamports, as propositions, of the accounts `c` in the
state `b` a claim begins in. `ready_good` gets them from `Ready.claimReady`. -/
structure Good (b : SvmState) (c : ClaimAccounts) : Prop where
  /-- the System program's account is the System program's, and Core's is Core's: these two are of
  the claim's own checks -/
  system : IsSystem b (AccountView.keyPtr c.sysProg)
  core : IsCore b (AccountView.keyPtr c.coreProg)
  /-- the buyer, the asset and the collection are writable -/
  buyer_writable : Writable b c.buyer
  asset_writable : Writable b c.asset
  collection_writable : Writable b c.collection
  /-- the asset's account has no data and is the System program's -/
  asset_new : b.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧
    IsSystem b (AccountView.ownerPtr c.asset)
  /-- the collection is Core's, a collection, with the authority account's address as its update
  authority, room for its counts, and neither of them at its most -/
  collection_cores : IsCore b (AccountView.ownerPtr c.collection)
  collection_kind : b.mem (AccountView.dataPtr c.collection) = 5
  authority : SameKey b (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1)
  fits : CollectionFits b c.collection
  counts : b.readU32 (collCounts b (AccountView.dataPtr c.collection)) ≠ 0xFFFFFFFF ∧
    b.readU32 (collCounts b (AccountView.dataPtr c.collection) + 4) ≠ 0xFFFFFFFF
  /-- and the addresses the model must tell apart are different -/
  asset_collection : ¬ SameKey b (AccountView.keyPtr c.asset) (AccountView.keyPtr c.collection)
  asset_buyer : ¬ SameKey b (AccountView.keyPtr c.asset) (AccountView.keyPtr c.buyer)
  collection_buyer : ¬ SameKey b (AccountView.keyPtr c.collection) (AccountView.keyPtr c.buyer)
  auth_buyer : ¬ SameKey b (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer)

/-- **Minting goes through**, with Metaplex Core as modelled, from a state `t` that differs from the
state `b` the claim began in, among the accounts, only in the lamports of the buyer, the treasury and
the asset: when the world is as a claim needs it in `b` (`Good`), the asset holds no lamports in `t`,
and the buyer holds in `t` the rent of the asset's account and Core's fee. -/
theorem mint_goes {c : ClaimAccounts} {number r : UInt64} {b t : SvmState}
    (hmodel : CoreModelled r t) (hl : Lengths t (AccountView.dataPtr c.drop))
    {sp : Splits} {pp : Pictures} (hpp : pp.count = 0)
    (hsp : 872 < t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat) (L : Layout b c sp)
    (hbase : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = b.mem x)
    (W : Good b c) (hz : t.readU64 (c.asset + ABI.accLamportsOffset) = 0)
    (hpaid : (CoreModel.rent r (75
        + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat + (decimal number.toNat).length)
        + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length).toUInt64
          + CoreModel.assetFee).toNat
      ≤ (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat) :
    ∃ s', mint c pp number t = .ok () s' := by
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have m2 := L.t2
  have m3 := L.t3
  have m4 := L.t4
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  refine mint_at (hpp := hpp) hl (by omega) ⟨by omega, by omega⟩
    fun u accs data dataLen hspu haccs hup r0 r1 r2 r3 r4 r5 hbytes hh hdat hdl => ?_
  obtain ⟨name, hname⟩ : ∃ name, name = t.readBytes (AccountView.dataPtr c.drop + offName)
      (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat := ⟨_, rfl⟩
  obtain ⟨uri, huri⟩ : ∃ uri, uri = VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number :=
    ⟨_, rfl⟩
  rw [← hname, ← huri] at hbytes
  have hnl : name.length = (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
      + (decimal number.toNat).length := by
    rw [hname, List.length_append, VerifyNames.readBytes_length]
  rw [← hnl, ← huri] at hpaid
  -- the state the call begins in, against the state the claim began in
  have hbu : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → u.mem x = b.mem x :=
    fun x h0 h1 h2 h3 h4 h5 h6 => (hup x (by omega)).trans (hbase x h0 h1 h2 h3 h4 h5 h6)
  have Lu : Layout u c ⟨c.buyer, c.buyer, c.buyer⟩ := Layout.of_lamports L hbu
  have hmu : CoreModelled r u := hmodel.of_handler hh
  have hzu : u.readU64 (c.asset + ABI.accLamportsOffset) = 0 :=
    (lamports_congr (by omega) fun x h1 _ => hup x (by omega)).trans hz
  have hpu : (CoreModel.rent r (75 + name.length + uri.length).toUInt64 + CoreModel.assetFee).toNat
      ≤ (u.readU64 (c.buyer + ABI.accLamportsOffset)).toNat := by
    rw [lamports_congr (s := u) (t := t) (by omega) fun x h1 _ => hup x (by omega)]
    exact hpaid
  -- the call
  obtain ⟨v, hcall⟩ := coreCreateSigned_at (c := c) (dropKey := AccountView.keyPtr c.drop)
    (bump := t.readU8 (AccountView.dataPtr c.drop + offBump)) (data := data) (dataLen := dataLen)
    (by omega) (by omega) Lu r0 r1 r2 r3 r4 r5 fun tt buf C =>
      createCall_accepts C hmu (by omega) (by omega) L hbu ⟨by omega, by omega⟩ hbytes hdl W.core
        W.asset_writable W.collection_writable W.buyer_writable W.asset_new W.collection_cores
        W.collection_kind W.authority W.fits W.counts W.asset_collection W.asset_buyer
        W.collection_buyer W.auth_buyer hzu hpu
  refine runs_bind hcall ?_
  -- what Core, as modelled, made (`coreCreateSigned_made`): the check passes on it
  have uE : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      A.toNat ≤ x.toNat → x.toNat < A.toNat + 72 → u.mem x = b.mem x := fun A hA x h1 h2 =>
    off6_eq hbu (L.off_entry A hA x h1 (by omega) (Or.inl h2))
  have hkey : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      (A + 8).toNat ≤ x.toNat → x.toNat < (A + 8).toNat + 32 → u.mem x = b.mem x := by
    intro A hA x h1 h2
    have hb := (Layout.six L A hA).2.1
    have e : (A + 8).toNat = A.toNat + 8 := by aw
    rw [e] at h1 h2
    exact uE A hA x (by omega) (by omega)
  have hcoreU : IsCore u (AccountView.keyPtr c.coreProg) :=
    isCore_of_bytes (s := u) (t := b) (p := c.coreProg + 8) (q := c.coreProg + 8)
      (fun i hi => uE c.coreProg (by simp) _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)) W.core
  have hdistU : ¬ SameKey u (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) :=
    fun hk => W.auth_buyer ((sameKey_congr (p := c.auth + 8) (q := c.buyer + 8) (by aw) (by aw)
      (hkey c.auth (by simp)) (hkey c.buyer (by simp))).mp hk)
  have hfitsU : CollectionFits u c.collection :=
    (W.fits.of_frame (by omega) fun x h1 h2 _ => off6_eq hbu (L.off_coll x (by omega) (by omega))).1
  have M := coreCreateSigned_made hcall hmu (by omega) Lu ⟨by omega, by omega⟩ r0 r1 r2 r3 r4 r5
    hbytes hdl hcoreU hdistU hfitsU
  have lu5 := Lu.asset
  have lu6 := Lu.sysProg
  have hcw := hfitsU.counts_within (by omega)
  have hcv : createV1 name uri = [0, 0] ++ (VerifyNames.le32 name.length ++ (name ++
      (VerifyNames.le32 uri.length ++ (uri ++ [0])))) := by
    simp [createV1, List.append_assoc]
  have hrl : (VerifyNames.le32 name.length ++ (name ++
      (VerifyNames.le32 uri.length ++ (uri ++ [0])))).length = 9 + name.length + uri.length := by
    simp only [List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
    omega
  have hdlen : dataLen.toNat = 11 + name.length + uri.length := by
    have := congrArg List.length hbytes
    rw [VerifyNames.readBytes_length, hcv, List.length_append, hrl] at this
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hlen : v.readU64 (c.asset + ABI.accDataLenOffset) = dataLen + 64 := by
    rw [M.len]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hdlen]
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']
    have : (64 : UInt64).toNat = 64 := rfl
    omega
  have en : (dataLen - 2).toNat = 9 + name.length + uri.length := by
    have e2 : (2 : UInt64).toNat = 2 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e2]; omega)), e2]
    omega
  have kb : v.readBytes (AccountView.keyPtr c.buyer) 32 = u.readBytes (AccountView.keyPtr c.buyer) 32 :=
    VerifyNames.readBytes_eq_of_mem_eq (a := c.buyer + 8) (by aw) fun x h1 h2 =>
      M.frame x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
  have kc : v.readBytes (AccountView.keyPtr c.collection) 32
      = u.readBytes (AccountView.keyPtr c.collection) 32 :=
    VerifyNames.readBytes_eq_of_mem_eq (a := c.collection + 8) (by aw) fun x h1 h2 =>
      M.frame x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
  have hd2 : v.readBytes (data + 2) (9 + name.length + uri.length)
      = VerifyNames.le32 name.length ++ (name ++ (VerifyNames.le32 uri.length ++ (uri ++ [0]))) := by
    rw [hcv] at hbytes
    obtain ⟨-, hrest⟩ := readBytes_split hbytes
    rw [hrl] at hrest
    rw [← hrest]
    exact VerifyNames.readBytes_eq_of_mem_eq (a := data + 2) (by aw) fun x h1 h2 =>
      M.frame x (by revert h1; aw) (by revert h1 h2; aw) (by revert h1 h2; aw) (by revert h1 h2; aw)
  have hb : v.readBytes (AccountView.dataPtr c.asset) (66 + (dataLen - 2).toNat)
      = [1] ++ v.readBytes (AccountView.keyPtr c.buyer) 32 ++ [2]
        ++ v.readBytes (AccountView.keyPtr c.collection) 32
        ++ v.readBytes (data + 2) (dataLen - 2).toNat := by
    rw [en, show 66 + (9 + name.length + uri.length) = 75 + name.length + uri.length by omega,
      M.data, kb, kc, hd2]
    simp [assetV1, List.append_assoc]
  exact checkMinted_goes M.owner hlen hb

/-! ## The payment, the sweep and the minting -/

/-- A step taken only on a condition, and what follows it: if the step goes through when it is taken,
and what follows goes through after, the whole does. (`LeanDrop.VerifyWrites.when_ok`, the other
way.) -/
theorem when_runs {β : Type} {c : Bool} {m : SolanaM Unit} {k : SolanaM β} {s : SvmState} {b : β}
    (h : ∃ s1, ((c = false ∧ s = s1) ∨ (c = true ∧ m s = .ok () s1)) ∧ ∃ s', k s1 = .ok b s') :
    ∃ s', (if c = true then (m >>= fun _ => k) else k) s = .ok b s' := by
  obtain ⟨s1, hc, s', hk⟩ := h
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩
  · exact ⟨s', by simpa using hk⟩
  · exact ⟨s', by simpa using ok_bind hm hk⟩

/-- What the model of Core takes for an asset of `N` bytes, computed in 64 bits as the model computes
it, is no more than the rent and the fee as numbers. (It is less only if they do not fit in 64
bits.) -/
theorem cost_le (r : UInt64) (N : Nat) :
    (CoreModel.rent r N.toUInt64 + CoreModel.assetFee).toNat
      ≤ (128 + N) * r.toNat + CoreModel.assetFee.toNat := by
  have e : (128 + N.toUInt64 : UInt64).toNat ≤ 128 + N := by
    rw [UInt64.toNat_add]
    show ((128 : UInt64).toNat + (UInt64.ofNat N).toNat) % 2 ^ 64 ≤ _
    rw [UInt64.toNat_ofNat']
    have h128 : (128 : UInt64).toNat = 128 := rfl
    rw [h128]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left (Nat.mod_le _ _) _)
  unfold CoreModel.rent
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  exact Nat.le_trans (Nat.mod_le _ _)
    (Nat.add_le_add_right (Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ e)) _)

/-- A byte of the entry of a payee `A` is not one of the lamports of another payee `B`, when each is
the buyer (`b`) or past the buyer's entry, two that are not the buyer are apart, and the byte is not
one of the buyer's lamports. -/
theorem off_other {x A B b : Nat} (h1 : A ≤ x) (h2 : x < A + 88)
    (hA : A = b ∨ b + 10336 ≤ A) (hB : B = b ∨ b + 10336 ≤ B)
    (hAB : A ≠ b → B ≠ b → A + 10336 ≤ B ∨ B + 10336 ≤ A)
    (hxb : x < b + 72 ∨ b + 80 ≤ x) : x < B + 72 ∨ B + 80 ≤ x := by omega

/-- Where a claim's payees are, as numbers: the buyer's entry does not wrap; each of the drop's four
treasuries is the buyer or has an entry of its own past the buyer's, which does not wrap either; and
two that are not the buyer are apart, the first before the second, the second before the third and
the third before the fourth. -/
theorem _root_.LeanDrop.VerifyFrame.Layout.order {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) :
    c.buyer.toNat + 10336 ≤ 2 ^ 64 ∧
    (c.treasury.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ c.treasury.toNat) ∧
    (sp.t2.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ sp.t2.toNat) ∧
    (sp.t3.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ sp.t3.toNat) ∧
    (sp.t4.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ sp.t4.toNat) ∧
    c.treasury.toNat + 10336 ≤ 2 ^ 64 ∧ sp.t2.toNat + 10336 ≤ 2 ^ 64 ∧
    sp.t3.toNat + 10336 ≤ 2 ^ 64 ∧ sp.t4.toNat + 10336 ≤ 2 ^ 64 ∧
    (c.treasury.toNat ≠ c.buyer.toNat → sp.t2.toNat ≠ c.buyer.toNat →
      c.treasury.toNat + 10336 ≤ sp.t2.toNat) ∧
    (c.treasury.toNat ≠ c.buyer.toNat → sp.t3.toNat ≠ c.buyer.toNat →
      c.treasury.toNat + 10336 ≤ sp.t3.toNat) ∧
    (c.treasury.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
      c.treasury.toNat + 10336 ≤ sp.t4.toNat) ∧
    (sp.t2.toNat ≠ c.buyer.toNat → sp.t3.toNat ≠ c.buyer.toNat →
      sp.t2.toNat + 10336 ≤ sp.t3.toNat) ∧
    (sp.t2.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
      sp.t2.toNat + 10336 ≤ sp.t4.toNat) ∧
    (sp.t3.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
      sp.t3.toNat + 10336 ≤ sp.t4.toNat) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, m2, m3, m4, m23, m24, m34⟩ := L
  have hc : c.coreProg.toNat + 10336 ≤ 2 ^ 64 := by omega
  have hb : c.buyer.toNat + 10336 ≤ c.coreProg.toNat := by omega
  have hcol : c.collection.toNat ≤ c.coreProg.toNat := by omega
  clear l4 l5 l6 l7 l8
  have q2 : sp.t2.toNat = c.buyer.toNat ∨ (c.coreProg.toNat + 10336 ≤ sp.t2.toNat ∧
      sp.t2.toNat + 10336 ≤ 2 ^ 64) := m2.imp id fun h => ⟨by omega, by omega⟩
  have q3 : sp.t3.toNat = c.buyer.toNat ∨ (c.coreProg.toNat + 10336 ≤ sp.t3.toNat ∧
      sp.t3.toNat + 10336 ≤ 2 ^ 64) := m3.imp id fun h => ⟨by omega, by omega⟩
  have q4 : sp.t4.toNat = c.buyer.toNat ∨ (c.coreProg.toNat + 10336 ≤ sp.t4.toNat ∧
      sp.t4.toNat + 10336 ≤ 2 ^ 64) := m4.imp id fun h => ⟨by omega, by omega⟩
  have q1 : c.treasury.toNat = c.buyer.toNat ∨ (c.buyer.toNat + 10336 ≤ c.treasury.toNat ∧
      c.treasury.toNat + 10336 ≤ c.coreProg.toNat) := by
    rcases l3 with h | h
    · exact Or.inl h
    · right; have := c.collection.toNat_lt; omega
  have u23 : sp.t2.toNat ≠ c.buyer.toNat → sp.t3.toNat ≠ c.buyer.toNat →
      sp.t2.toNat + 10336 ≤ sp.t3.toNat := fun a b => by have := m23 a b; omega
  have u24 : sp.t2.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
      sp.t2.toNat + 10336 ≤ sp.t4.toNat := fun a b => by have := m24 a b; omega
  have u34 : sp.t3.toNat ≠ c.buyer.toNat → sp.t4.toNat ≠ c.buyer.toNat →
      sp.t3.toNat + 10336 ≤ sp.t4.toNat := fun a b => by have := m34 a b; omega
  clear m2 m3 m4 m23 m24 m34 l3 l1 l2
  refine ⟨by omega, q1.imp id fun h => h.1, q2.imp id fun h => by omega, q3.imp id fun h => by omega,
    q4.imp id fun h => by omega, ?_, ?_, ?_, ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_,
    u23, u24, u34⟩
  · rcases q1 with h | h <;> omega
  · rcases q2 with h | h <;> omega
  · rcases q3 with h | h <;> omega
  · rcases q4 with h | h <;> omega
  · rcases q1 with h | h
    · exact absurd h a
    · rcases q2 with h' | h'
      · exact absurd h' b
      · omega
  · rcases q1 with h | h
    · exact absurd h a
    · rcases q3 with h' | h'
      · exact absurd h' b
      · omega
  · rcases q1 with h | h
    · exact absurd h a
    · rcases q4 with h' | h'
      · exact absurd h' b
      · omega

/-- What the buyer pays a treasury that is not the buyer is the amount. -/
theorem paidTo_of_ne {c : ClaimAccounts} {A : AccountView} {a : UInt64} (h : A ≠ c.buyer) :
    paidTo c A a = a.toNat := by
  unfold paidTo
  rw [if_neg h]

/-- **One payment goes through**, with the System program as lean-svm models it: the buyer pays `A`
the amount `a`, or there is nothing to pay (`a` is 0, or `A` is the buyer) and nothing is done. When
there is something, the buyer's account and `A`'s are writable, the buyer holds `a`, and `A`'s
lamports with `a` fit in 64 bits. -/
theorem payStep_goes {c : ClaimAccounts} {A : AccountView} {a : UInt64} {t : SvmState}
    (hsysm : SystemModelled t) (hsys : IsSystem t (AccountView.keyPtr c.sysProg))
    (hsp : 200 < t.stackSp.toNat)
    (hkey : t.stackSp.toNat ≤ c.sysProg.toNat + 8 ∧ c.sysProg.toNat + 40 ≤ 2 ^ 64)
    (hb : t.stackSp.toNat ≤ c.buyer.toNat ∧ c.buyer.toNat + 88 ≤ 2 ^ 64)
    (hA : t.stackSp.toNat ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64)
    (hdis : A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 80 ≤ A.toNat + 72 ∨
      A.toNat + 80 ≤ c.buyer.toNat + 72)
    (hwb : Writable t c.buyer)
    (hgo : a ≠ 0 → A ≠ c.buyer → Writable t A ∧
      a.toNat ≤ (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
      (t.readU64 (A + ABI.accLamportsOffset)).toNat + a.toNat < 2 ^ 64) :
    ∃ t', ((a != 0 && A != c.buyer) = false ∧ t = t') ∨
      ((a != 0 && A != c.buyer) = true ∧ systemTransfer c.sysProg c.buyer A a t = .ok () t') := by
  by_cases hc : (a != 0 && A != c.buyer) = true
  · have hc' : a ≠ 0 ∧ A ≠ c.buyer := by simpa using hc
    have hne : A.toNat ≠ c.buyer.toNat := fun e => hc'.2 (UInt64.toNat_inj.mp e)
    obtain ⟨hw, hhas, hfit⟩ := hgo hc'.1 hc'.2
    obtain ⟨t', h⟩ := systemTransfer_goes (sysProg := c.sysProg) (src := c.buyer) (dst := A)
      (amount := a) hsysm hsys hsp hkey ⟨hb.1, hb.2⟩ ⟨hA.1, hA.2⟩ (by omega) hwb hw hhas hfit
    exact ⟨t', Or.inr ⟨hc, h⟩⟩
  · exact ⟨t, Or.inl ⟨by simpa using hc, rfl⟩⟩

/-- **The four payments go through**, one after another, with the System program as lean-svm models
it, from a state `t` where the accounts are laid out as a claim's are, the stack is below them with
room, and the System program's account is the System program's: when the buyer's account is
writable, holds what the four payments take between them, and each treasury that is paid is writable
and its lamports with its amount fit in 64 bits. Each payment is made, or there is nothing to pay and
nothing is done (the form `payAndMint` runs them in). -/
theorem pays_go {c : ClaimAccounts} {sp : Splits} {a1 a2 a3 a4 : UInt64} {t : SvmState}
    (L : Layout t c sp) (hroom : 800 < t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (hsys : IsSystem t (AccountView.keyPtr c.sysProg)) (hsysm : SystemModelled t)
    (hwb : Writable t c.buyer)
    (g1 : a1 ≠ 0 → c.treasury ≠ c.buyer → Writable t c.treasury ∧
      (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + a1.toNat < 2 ^ 64)
    (g2 : a2 ≠ 0 → sp.t2 ≠ c.buyer → Writable t sp.t2 ∧
      (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + a2.toNat < 2 ^ 64)
    (g3 : a3 ≠ 0 → sp.t3 ≠ c.buyer → Writable t sp.t3 ∧
      (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + a3.toNat < 2 ^ 64)
    (g4 : a4 ≠ 0 → sp.t4 ≠ c.buyer → Writable t sp.t4 ∧
      (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + a4.toNat < 2 ^ 64)
    (hhas : paidTo c c.treasury a1 + paidTo c sp.t2 a2 + paidTo c sp.t3 a3 + paidTo c sp.t4 a4
      ≤ (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat) :
    ∃ s1 s2 s3 s4 : SvmState,
      (((a1 != 0 && c.treasury != c.buyer) = false ∧ t = s1) ∨
        ((a1 != 0 && c.treasury != c.buyer) = true ∧
          systemTransfer c.sysProg c.buyer c.treasury a1 t = .ok () s1)) ∧
      (((a2 != 0 && sp.t2 != c.buyer) = false ∧ s1 = s2) ∨
        ((a2 != 0 && sp.t2 != c.buyer) = true ∧
          systemTransfer c.sysProg c.buyer sp.t2 a2 s1 = .ok () s2)) ∧
      (((a3 != 0 && sp.t3 != c.buyer) = false ∧ s2 = s3) ∨
        ((a3 != 0 && sp.t3 != c.buyer) = true ∧
          systemTransfer c.sysProg c.buyer sp.t3 a3 s2 = .ok () s3)) ∧
      (((a4 != 0 && sp.t4 != c.buyer) = false ∧ s3 = s4) ∨
        ((a4 != 0 && sp.t4 != c.buyer) = true ∧
          systemTransfer c.sysProg c.buyer sp.t4 a4 s3 = .ok () s4)) := by
  obtain ⟨hb, hk, -, hP⟩ := L.payees
  have K : ∀ _ : Unit, _ := fun _ => hP
  have O : ∀ _ : Unit, _ := fun _ => L.order
  clear hP L
  obtain ⟨bw, -⟩ := O ()
  -- each treasury is the buyer or past the buyer's entry, and its entry does not wrap
  have pos : ∀ {A : UInt64}, (A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ A.toNat) →
      A.toNat + 10336 ≤ 2 ^ 64 →
      t.stackSp.toNat ≤ A.toNat ∧ A.toNat + 88 ≤ 2 ^ 64 ∧
      (A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 80 ≤ A.toNat + 72 ∨
        A.toNat + 80 ≤ c.buyer.toNat + 72) := by
    intro A h1 h2
    rcases h1 with h | h
    · exact ⟨by omega, by omega, Or.inl h⟩
    · exact ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
  have p1 := pos (O ()).2.1 (O ()).2.2.2.2.2.1
  have p2 := pos (O ()).2.2.1 (O ()).2.2.2.2.2.2.1
  have p3 := pos (O ()).2.2.2.1 (O ()).2.2.2.2.2.2.2.1
  have p4 := pos (O ()).2.2.2.2.1 (O ()).2.2.2.2.2.2.2.2.1
  have ne : ∀ {A : AccountView}, A ≠ c.buyer → A.toNat ≠ c.buyer.toNat :=
    fun h e => h (UInt64.toNat_inj.mp e)
  -- a payee's flag and lamports are off the lamports of the buyer and of each other payee
  have flag : ∀ {A B : UInt64}, (A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ A.toNat) →
      (B.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ B.toNat) →
      (A.toNat ≠ c.buyer.toNat → B.toNat ≠ c.buyer.toNat →
        A.toNat + 10336 ≤ B.toNat ∨ B.toNat + 10336 ≤ A.toNat) →
      A.toNat + 88 ≤ 2 ^ 64 →
      (A + ABI.accIsWritableOffset).toNat = A.toNat + 2 ∧
      ((A + ABI.accIsWritableOffset).toNat < c.buyer.toNat + 72 ∨
        c.buyer.toNat + 80 ≤ (A + ABI.accIsWritableOffset).toNat) ∧
      ((A + ABI.accIsWritableOffset).toNat < B.toNat + 72 ∨
        B.toNat + 80 ≤ (A + ABI.accIsWritableOffset).toNat) := by
    intro A B hA hB hAB hw
    have e : (A + ABI.accIsWritableOffset).toNat = A.toNat + 2 := by aw
    rw [e]
    have hxb : A.toNat + 2 < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ A.toNat + 2 := by omega
    exact ⟨rfl, hxb, off_other (by omega) (by omega) hA hB hAB hxb⟩
  have lam : ∀ {A B : UInt64}, c.buyer.toNat + 10336 ≤ A.toNat →
      (B.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ B.toNat) →
      (B.toNat ≠ c.buyer.toNat → A.toNat + 10336 ≤ B.toNat ∨ B.toNat + 10336 ≤ A.toNat) →
      ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < B.toNat + 72 ∨ B.toNat + 80 ≤ x.toNat) := by
    intro A B hA hB hAB x h1 h2
    have hxb : x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat := by omega
    exact ⟨hxb, off_other (by omega) (by omega) (Or.inr hA) hB (fun _ h => hAB h) hxb⟩
  have past : ∀ {A : AccountView}, A ≠ c.buyer →
      (A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ A.toNat) →
      c.buyer.toNat + 10336 ≤ A.toNat := fun h h' => h'.resolve_left (ne h)
  have bflag : ((c.buyer + ABI.accIsWritableOffset).toNat < c.buyer.toNat + 72 ∨
      c.buyer.toNat + 80 ≤ (c.buyer + ABI.accIsWritableOffset).toNat) ∧
      (c.buyer + ABI.accIsWritableOffset).toNat = c.buyer.toNat + 2 := by
    have e : (c.buyer + ABI.accIsWritableOffset).toNat = c.buyer.toNat + 2 := by aw
    rw [e]; omega
  have boff : ∀ {B : UInt64}, (B.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ B.toNat) →
      ((c.buyer + ABI.accIsWritableOffset).toNat < B.toNat + 72 ∨
        B.toNat + 80 ≤ (c.buyer + ABI.accIsWritableOffset).toNat) := by
    intro B hB
    rw [bflag.2]
    omega
  have wr : ∀ {st st' : SvmState} {A : UInt64}, Writable st A →
      st'.mem (A + ABI.accIsWritableOffset) = st.mem (A + ABI.accIsWritableOffset) →
      Writable st' A := by
    intro st st' A hw he
    show st'.mem _ ≠ 0
    rw [he]
    exact hw
  -- the first payment
  have hk1 := (K ()) c.treasury (by simp)
  obtain ⟨s1, w1⟩ := payStep_goes (A := c.treasury) (a := a1) hsysm hsys (by omega) ⟨by omega, hk⟩
    ⟨hstack, by omega⟩ ⟨p1.1, p1.2.1⟩ p1.2.2 hwb fun ha hA =>
      ⟨(g1 ha hA).1, by have := paidTo_of_ne (a := a1) hA; omega, (g1 ha hA).2⟩
  have q1 := payStep_of_when w1
  obtain ⟨a1s, a1l, h1s, h1h, -, h1f⟩ :=
    q1.run hsysm hsys (by omega) ⟨by omega, hk⟩ hb hk1.1 hk1.2.2.1
  obtain ⟨-, mb1, -⟩ := q1.moves hsysm hsys (by omega) ⟨by omega, hk⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ p1.2.2
  -- the second
  have hk2 := (K ()) sp.t2 (by simp)
  have wb1 : Writable s1 c.buyer := wr hwb (h1f _ (by omega) bflag.1 (boff (O ()).2.1))
  obtain ⟨s2, w2⟩ := payStep_goes (A := sp.t2) (a := a2) h1s h1h (by omega) ⟨by omega, hk⟩
    ⟨by omega, by omega⟩ ⟨by omega, p2.2.1⟩ p2.2.2 wb1 fun ha hA => by
      have hp := past hA (O ()).2.2.1
      obtain ⟨fe, fb, f1⟩ := flag (A := sp.t2) (B := c.treasury) (O ()).2.2.1 (O ()).2.1
        (fun a b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.1 b a)) (by omega)
      refine ⟨wr (g2 ha hA).1 (h1f _ (by omega) fb f1), ?_, ?_⟩
      · have := paidTo_of_ne (a := a2) hA; omega
      · rw [lamports_congr (s := s1) (t := t) (by omega) fun x h1 h2 =>
          h1f x (by omega) (lam hp (O ()).2.1 (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.1 b (ne hA)))
            x h1 h2).1 (lam hp (O ()).2.1
            (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.1 b (ne hA))) x h1 h2).2]
        exact (g2 ha hA).2
  have q2 := payStep_of_when w2
  obtain ⟨a2s, a2l, h2s, h2h, -, h2f⟩ :=
    q2.run h1s h1h (by omega) ⟨by omega, hk⟩ hb hk2.1 hk2.2.2.1
  obtain ⟨-, mb2, -⟩ := q2.moves h1s h1h (by omega) ⟨by omega, hk⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ p2.2.2
  -- what the first two payments leave as it was
  have F2 : ∀ x : UInt64, t.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) → s2.mem x = t.mem x :=
    fun x hx g0 g1 g2 => (h2f x (by omega) g0 g2).trans (h1f x hx g0 g1)
  -- the third
  have hk3 := (K ()) sp.t3 (by simp)
  have wb2 : Writable s2 c.buyer :=
    wr hwb (F2 _ (by omega) bflag.1 (boff (O ()).2.1) (boff (O ()).2.2.1))
  obtain ⟨s3, w3⟩ := payStep_goes (A := sp.t3) (a := a3) h2s h2h (by omega) ⟨by omega, hk⟩
    ⟨by omega, by omega⟩ ⟨by omega, p3.2.1⟩ p3.2.2 wb2 fun ha hA => by
      have hp := past hA (O ()).2.2.2.1
      obtain ⟨fe, fb, f1⟩ := flag (A := sp.t3) (B := c.treasury) (O ()).2.2.2.1 (O ()).2.1
        (fun a b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.1 b a)) (by omega)
      obtain ⟨-, -, f2⟩ := flag (A := sp.t3) (B := sp.t2) (O ()).2.2.2.1 (O ()).2.2.1
        (fun a b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.2.1 b a)) (by omega)
      refine ⟨wr (g3 ha hA).1 (F2 _ (by omega) fb f1 f2), ?_, ?_⟩
      · have := paidTo_of_ne (a := a3) hA; omega
      · have l1 := lam hp (O ()).2.1 (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.1 b (ne hA)))
        have l2 := lam hp (O ()).2.2.1
          (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.2.1 b (ne hA)))
        rw [lamports_congr (s := s2) (t := t) (by omega) fun x h1 h2 =>
          F2 x (by omega) (l1 x h1 h2).1 (l1 x h1 h2).2 (l2 x h1 h2).2]
        exact (g3 ha hA).2
  have q3 := payStep_of_when w3
  obtain ⟨a3s, a3l, h3s, h3h, -, h3f⟩ :=
    q3.run h2s h2h (by omega) ⟨by omega, hk⟩ hb hk3.1 hk3.2.2.1
  obtain ⟨-, mb3, -⟩ := q3.moves h2s h2h (by omega) ⟨by omega, hk⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ p3.2.2
  have F3 : ∀ x : UInt64, t.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) → s3.mem x = t.mem x :=
    fun x hx g0 g1 g2 g3 => (h3f x (by omega) g0 g3).trans (F2 x hx g0 g1 g2)
  -- the fourth
  have wb3 : Writable s3 c.buyer :=
    wr hwb (F3 _ (by omega) bflag.1 (boff (O ()).2.1) (boff (O ()).2.2.1) (boff (O ()).2.2.2.1))
  obtain ⟨s4, w4⟩ := payStep_goes (A := sp.t4) (a := a4) h3s h3h (by omega) ⟨by omega, hk⟩
    ⟨by omega, by omega⟩ ⟨by omega, p4.2.1⟩ p4.2.2 wb3 fun ha hA => by
      have hp := past hA (O ()).2.2.2.2.1
      obtain ⟨fe, fb, f1⟩ := flag (A := sp.t4) (B := c.treasury) (O ()).2.2.2.2.1 (O ()).2.1
        (fun a b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.1 b a)) (by omega)
      obtain ⟨-, -, f2⟩ := flag (A := sp.t4) (B := sp.t2) (O ()).2.2.2.2.1 (O ()).2.2.1
        (fun a b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.2.2.1 b a)) (by omega)
      obtain ⟨-, -, f3⟩ := flag (A := sp.t4) (B := sp.t3) (O ()).2.2.2.2.1 (O ()).2.2.2.1
        (fun a b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.2.2.2 b a)) (by omega)
      refine ⟨wr (g4 ha hA).1 (F3 _ (by omega) fb f1 f2 f3), ?_, ?_⟩
      · have := paidTo_of_ne (a := a4) hA; omega
      · have l1 := lam hp (O ()).2.1
          (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.1 b (ne hA)))
        have l2 := lam hp (O ()).2.2.1
          (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.2.2.1 b (ne hA)))
        have l3 := lam hp (O ()).2.2.2.1
          (fun b => Or.inr ((O ()).2.2.2.2.2.2.2.2.2.2.2.2.2.2 b (ne hA)))
        rw [lamports_congr (s := s3) (t := t) (by omega) fun x h1 h2 =>
          F3 x (by omega) (l1 x h1 h2).1 (l1 x h1 h2).2 (l2 x h1 h2).2 (l3 x h1 h2).2]
        exact (g4 ha hA).2
  exact ⟨s1, s2, s3, s4, w1, w2, w3, w4⟩

set_option maxHeartbeats 1000000 in
/-- **`payAndMint` goes through**, with the System program as lean-svm models it and Metaplex Core as
`LeanDrop.CoreModel` models it, from a state `t` that is, among the accounts, the state `b` the claim
began in: when the world is as a claim needs it in `b` (`Good`), each of the drop's treasuries is
writable if it is to be paid, and the lamports are there. The amounts are those the drop's shares
make of the price (`restIn`, `cutIn`), and the buyer pays them all but those it would pay itself
(`paidAll`). The buyer holds that; each treasury's lamports with its amount fit in 64 bits; so do the
buyer's, less what it pays, with what is at the asset's address; and the buyer's with what is at the
asset's address are at least what it pays, the rent of the asset's account and Core's fee. -/
theorem payAndMint_goes {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price r : UInt64}
    {b t : SvmState}
    (hpp : pp.count = 0)
    (hsysm : SystemModelled t) (hmodel : CoreModelled r t)
    (hsp : 1880 ≤ t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (L : Layout b c sp)
    (hup : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = b.mem y)
    (W : Good b c) (hl : Lengths b (AccountView.dataPtr c.drop))
    (g1 : restIn b (AccountView.dataPtr c.drop) price ≠ 0 → c.treasury ≠ c.buyer →
      Writable b c.treasury ∧ (b.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        + (restIn b (AccountView.dataPtr c.drop) price).toNat < 2 ^ 64)
    (g2 : cutIn b (AccountView.dataPtr c.drop) price 1 ≠ 0 → sp.t2 ≠ c.buyer →
      Writable b sp.t2 ∧ (b.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        + (cutIn b (AccountView.dataPtr c.drop) price 1).toNat < 2 ^ 64)
    (g3 : cutIn b (AccountView.dataPtr c.drop) price 2 ≠ 0 → sp.t3 ≠ c.buyer →
      Writable b sp.t3 ∧ (b.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        + (cutIn b (AccountView.dataPtr c.drop) price 2).toNat < 2 ^ 64)
    (g4 : cutIn b (AccountView.dataPtr c.drop) price 3 ≠ 0 → sp.t4 ≠ c.buyer →
      Writable b sp.t4 ∧ (b.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        + (cutIn b (AccountView.dataPtr c.drop) price 3).toNat < 2 ^ 64)
    (hprice : paidAll b c sp price ≤ (b.readU64 (c.buyer + ABI.accLamportsOffset)).toNat)
    (hB : (b.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (b.readU64 (c.asset + ABI.accLamportsOffset)).toNat - paidAll b c sp price < 2 ^ 64)
    (hcost : paidAll b c sp price + ((128 + (75
          + ((b.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
            + (decimal number.toNat).length)
          + (VerifyFrame.mintUri b (AccountView.dataPtr c.drop) number).length)) * r.toNat
          + CoreModel.assetFee.toNat)
      ≤ (b.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
        + (b.readU64 (c.asset + ABI.accLamportsOffset)).toNat) :
    ∃ s', payAndMint c sp pp number price t = .ok () s' := by
  have Lt : Layout t c sp := L.of_frame hup
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysProg
  have l7 := L.coreProg
  have l8 := L.top
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the amounts, as `t` has them, are as `b` has them
  have esh : ∀ k : UInt64, k.toNat ≤ 3 →
      shareIn t (AccountView.dataPtr c.drop) k = shareIn b (AccountView.dataPtr c.drop) k := by
    intro k hk
    unfold shareIn
    exact congrArg UInt8.toUInt64 (hup _ (by show _ ≤ (AccountView.dataPtr c.drop + (448 + k)).toNat; aw))
  have ec : ∀ k : UInt64, k.toNat ≤ 3 →
      cutIn t (AccountView.dataPtr c.drop) price k = cutIn b (AccountView.dataPtr c.drop) price k :=
    fun k hk => by unfold cutIn; rw [esh k hk]
  have e1 := ec 1 (by decide)
  have e2 := ec 2 (by decide)
  have e3 := ec 3 (by decide)
  have er : restIn t (AccountView.dataPtr c.drop) price = restIn b (AccountView.dataPtr c.drop) price :=
    by unfold restIn; rw [e1, e2, e3]
  have epa : paidAll t c sp price = paidAll b c sp price := by unfold paidAll; rw [er, e1, e2, e3]
  have eb : t.readU64 (c.buyer + ABI.accLamportsOffset) = b.readU64 (c.buyer + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 _ => hup x (by omega)
  have hwr : ∀ {st : SvmState} (A : UInt64), Writable b A →
      st.mem (A + ABI.accIsWritableOffset) = b.mem (A + ABI.accIsWritableOffset) → Writable st A := by
    intro st A hw he
    show st.mem (A + ABI.accIsWritableOffset) ≠ 0
    rw [he]
    exact hw
  have O : ∀ _ : Unit, _ := fun _ => Lt.order
  have hsys : IsSystem t (AccountView.keyPtr c.sysProg) :=
    isSystem_of_frame W.system (by omega) fun x h1 _ => hup x (by omega)
  -- each treasury that is paid, as `t` has it
  have gt : ∀ {A : AccountView} {a : UInt64},
      (A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 10336 ≤ A.toNat) → A.toNat + 10336 ≤ 2 ^ 64 →
      (a ≠ 0 → A ≠ c.buyer → Writable b A ∧
        (b.readU64 (A + ABI.accLamportsOffset)).toNat + a.toNat < 2 ^ 64) →
      a ≠ 0 → A ≠ c.buyer → Writable t A ∧
        (t.readU64 (A + ABI.accLamportsOffset)).toNat + a.toNat < 2 ^ 64 := by
    intro A a hA hw g ha hne
    have hp : c.buyer.toNat + 10336 ≤ A.toNat :=
      hA.resolve_left fun e => hne (UInt64.toNat_inj.mp e)
    refine ⟨hwr _ (g ha hne).1 (hup _ (by aw)), ?_⟩
    rw [lamports_congr (s := t) (t := b) (by omega) fun x h1 _ => hup x (by omega)]
    exact (g ha hne).2
  rw [payAndMint_eq]
  step b2 t0 h0
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  step b3 t0 h0
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  step b4 t0 h0
  obtain ⟨rfl, rfl⟩ := loadU8_ok h0
  clear h0
  -- the four payments
  obtain ⟨s1, s2, s3, s4, w1, w2, w3, w4⟩ := pays_go (a1 := restIn t (AccountView.dataPtr c.drop) price)
    (a2 := cutIn t (AccountView.dataPtr c.drop) price 1) (a3 := cutIn t (AccountView.dataPtr c.drop) price 2)
    (a4 := cutIn t (AccountView.dataPtr c.drop) price 3) Lt (by omega) hstack hsys hsysm
    (hwr _ W.buyer_writable (hup _ (by aw)))
    (by rw [er]; exact gt (O ()).2.1 (O ()).2.2.2.2.2.1 g1)
    (by rw [e1]; exact gt (O ()).2.2.1 (O ()).2.2.2.2.2.2.1 g2)
    (by rw [e2]; exact gt (O ()).2.2.2.1 (O ()).2.2.2.2.2.2.2.1 g3)
    (by rw [e3]; exact gt (O ()).2.2.2.2.1 (O ()).2.2.2.2.2.2.2.2.1 g4)
    (by show paidAll t c sp price ≤ _; rw [epa, eb]; exact hprice)
  refine when_runs ⟨s1, w1, when_runs ⟨s2, w2, when_runs ⟨s3, w3, when_runs ⟨s4, w4, ?_⟩⟩⟩⟩
  have p1 := payStep_of_when w1
  have p2 := payStep_of_when w2
  have p3 := payStep_of_when w3
  have p4 := payStep_of_when w4
  clear w1 w2 w3 w4
  obtain ⟨q1, q2, hsysm4, hsys4, ph, pfr⟩ := pays_run p1 p2 p3 p4 Lt (by omega) hstack hsys hsysm
  obtain ⟨-, pb, -⟩ := pays_moves p1 p2 p3 p4 Lt (by omega) hstack hsys hsysm
  have pb' : (s4.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll b c sp price
      = (b.readU64 (c.buyer + ABI.accLamportsOffset)).toNat := by
    rw [← eb, ← epa]; exact pb
  clear pb p1 p2 p3 p4
  -- off the lamports of the buyer and the treasuries, `s4` is the base state
  have pfr' : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) → s4.mem x = b.mem x :=
    fun x hx g0 g1 g2 g3 g4 => (pfr x (by omega) g0 g1 g2 g3 g4).trans (hup x hx)
  -- the asset's entry is off the treasuries' lamports
  have aoff : ∀ x : UInt64, c.asset.toNat ≤ x.toNat → x.toNat < c.asset.toNat + 88 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) := by
    intro x h1 h2
    refine ⟨by omega, by rcases L.treasury with e | ⟨-, e⟩ <;> omega,
      by rcases L.t2 with e | ⟨e, -⟩ <;> omega, by rcases L.t3 with e | ⟨e, -⟩ <;> omega,
      by rcases L.t4 with e | ⟨e, -⟩ <;> omega⟩
  have boff : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → x.toNat < c.buyer.toNat + 72 →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) := by
    intro x h1 h2
    refine ⟨by rcases L.treasury with e | ⟨e, -⟩ <;> omega, by rcases L.t2 with e | ⟨e, -⟩ <;> omega,
      by rcases L.t3 with e | ⟨e, -⟩ <;> omega, by rcases L.t4 with e | ⟨e, -⟩ <;> omega⟩
  -- what is at the asset's address
  step stray s1' hst
  obtain ⟨rfl, rfl⟩ := lamports_ok hst
  clear hst
  have ea : s4.readU64 (c.asset + ABI.accLamportsOffset) = b.readU64 (c.asset + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun x h1 h2 => by
      obtain ⟨o0, o1, o2, o3, o4⟩ := aoff x (by omega) (by omega)
      exact pfr' x (by omega) o0 o1 o2 o3 o4
  have hsysm1 : SystemModelled s4 := hsysm4
  -- the sweep, if there is anything there
  obtain ⟨s5, hsw, r1, r2, qh, qz, qb, qfr⟩ : ∃ s5 : SvmState,
      (((s4.readU64 (c.asset + ABI.accLamportsOffset) != 0) = false ∧ s4 = s5) ∨
        ((s4.readU64 (c.asset + ABI.accLamportsOffset) != 0) = true ∧
          systemTransfer c.sysProg c.asset c.buyer (s4.readU64 (c.asset + ABI.accLamportsOffset)) s4
            = .ok () s5)) ∧
      s5.stackSp.toNat ≤ s4.stackSp.toNat ∧ s4.stackSp.toNat ≤ s5.stackSp.toNat + 200 ∧
      s5.cpiHandler = s4.cpiHandler ∧
      s5.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      (s5.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
        = (b.readU64 (c.buyer + ABI.accLamportsOffset)).toNat - paidAll b c sp price
          + (b.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
      ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → s5.mem x = b.mem x := by
    by_cases hc : (s4.readU64 (c.asset + ABI.accLamportsOffset) != 0) = true
    · have wa : Writable s4 c.asset := hwr _ W.asset_writable (by
        obtain ⟨o0, o1, o2, o3, o4⟩ := aoff (c.asset + ABI.accIsWritableOffset) (by aw) (by aw)
        exact pfr' _ (by aw) o0 o1 o2 o3 o4)
      have wb : Writable s4 c.buyer := hwr _ W.buyer_writable (by
        obtain ⟨o1, o2, o3, o4⟩ := boff (c.buyer + ABI.accIsWritableOffset) (by aw) (by aw)
        exact pfr' _ (by aw) (by aw) o1 o2 o3 o4)
      obtain ⟨s5, h2⟩ := systemTransfer_goes (sysProg := c.sysProg) (src := c.asset)
        (dst := c.buyer) (amount := s4.readU64 (c.asset + ABI.accLamportsOffset)) hsysm1 hsys4
        (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
        wa wb (Nat.le_refl _) (by rw [ea]; omega)
      obtain ⟨-, -, -, hb2, hsp2, hfr2⟩ := systemTransfer_moves h2 hsysm1 hsys4 (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
      have hz := systemTransfer_all h2 hsysm1 hsys4 (by omega) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (by omega) (by omega)
      exact ⟨s5, Or.inr ⟨hc, h2⟩, by omega, by omega, systemTransfer_handler h2 (by omega), hz,
        by rw [hb2, ea]; omega,
        fun x hx g0 g1 g2 g3 g4 g5 => (hfr2 x (by omega) g5 g0).trans (pfr' x hx g0 g1 g2 g3 g4)⟩
    · have hc' : (s4.readU64 (c.asset + ABI.accLamportsOffset) != 0) = false := by simpa using hc
      have hz : s4.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by simpa using hc
      have hz' : (b.readU64 (c.asset + ABI.accLamportsOffset)).toNat = 0 := by rw [← ea, hz]; rfl
      exact ⟨s4, Or.inl ⟨hc', rfl⟩, Nat.le_refl _, by omega, rfl, hz, by omega,
        fun x hx g0 g1 g2 g3 g4 _ => pfr' x hx g0 g1 g2 g3 g4⟩
  refine when_runs ⟨s5, hsw, ?_⟩
  clear hsw
  -- the minting
  have hdn : ∀ k : UInt64, k.toNat ≤ 10 →
      s5.mem (AccountView.dataPtr c.drop + k) = b.mem (AccountView.dataPtr c.drop + k) := by
    intro k hk
    have e : (AccountView.dataPtr c.drop + k).toNat = c.drop.toNat + 88 + k.toNat := by
      show (c.drop + 88 + k).toNat = _; aw
    exact qfr _ (by rw [e]; omega) (by rw [e]; omega)
      (by rw [e]; rcases L.treasury with h | ⟨h, -⟩ <;> omega)
      (by rw [e]; rcases L.t2 with h | ⟨h, -⟩ <;> omega) (by rw [e]; rcases L.t3 with h | ⟨h, -⟩ <;> omega)
      (by rw [e]; rcases L.t4 with h | ⟨h, -⟩ <;> omega) (by rw [e]; omega)
  have n9 := hdn offNameLen (by decide)
  have n10 := hdn offUriLen (by decide)
  refine mint_goes (hpp := hpp) (r := r) (b := b) (((hmodel.of_handler ph).of_handler qh)) (hl.of_frame n9 n10)
    (by omega) (by omega) L qfr W qz ?_
  have e9 : s5.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = b.readU8 (AccountView.dataPtr c.drop + offNameLen) := n9
  have emu : VerifyFrame.mintUri s5 (AccountView.dataPtr c.drop) number
      = VerifyFrame.mintUri b (AccountView.dataPtr c.drop) number :=
    VerifyFrame.mintUri_congr (by omega) fun x h1 h2 =>
      qfr _ (by omega) (by omega)
        (by rcases L.treasury with h | ⟨h, -⟩ <;> omega)
        (by rcases L.t2 with h | ⟨h, -⟩ <;> omega) (by rcases L.t3 with h | ⟨h, -⟩ <;> omega)
        (by rcases L.t4 with h | ⟨h, -⟩ <;> omega) (by omega)
  rw [e9, emu, qb]
  exact Nat.le_trans (cost_le r _) (by omega)

/-! ## A good claim -/

/-- `Ready.digitsUpTo` counts the digits of a numeral of no more than `fuel + 1` of them. -/
theorem digitsUpTo_eq : ∀ (fuel n : Nat), n < 10 ^ (fuel + 1) →
    Ready.digitsUpTo fuel n = (decimal n).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    rw [VerifyNames.decimal_lt (by omega)]
    rfl
  | succ k ih =>
    intro n hn
    by_cases h10 : n < 10
    · rw [VerifyNames.decimal_lt h10]
      simp [Ready.digitsUpTo, h10]
    · rw [VerifyNames.decimal_ge h10, List.length_append]
      have := ih (n / 10) (by rw [Nat.pow_succ] at hn; omega)
      simp only [Ready.digitsUpTo, h10, ite_false, List.length_cons, List.length_nil]
      omega

/-- `Ready.digits` is the length of the numeral the program writes
(`LeanDrop.VerifyNames.decimal`). -/
theorem digits_eq (n : UInt64) : Ready.digits n = (decimal n.toNat).length :=
  digitsUpTo_eq 19 n.toNat (Nat.lt_trans n.toNat_lt (by decide))

/-- A good claim's own checks passed, finding the accounts `c`, the other treasuries `sp`, the entry
`last` those follow and the new assets past the first `xs`, leaving a state `t`; and the world's
conditions hold of them. -/
theorem ready_checked {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (h : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (c : ClaimAccounts) (sp : Splits) (last : AccountView) (xs : List AccountView) (pp : Pictures)
      (t : SvmState),
      Ready.claimChecks a0 n progId ixPtr ixLen s = .ok (c, sp, last, xs, pp) t ∧
      (Ready.sizesAreSolanas s c sp pp && Ready.extrasAreSolanas s c last && Ready.inputIsLow c &&
        Ready.stackHasRoom s && Ready.stackIsBelowInput s c && Ready.prefixesFit s c &&
        Ready.treasuriesAreADrops s c xs && Ready.picturesDraw s c pp xs &&
        Ready.drawnNamesFit s c pp (Ready.draws s c pp xs) && Ready.dropHasRoom s c xs &&
        Ready.walletHasRoom s c last xs && Ready.buyerHasThePrice r s c sp pp (Ready.draws s c pp xs) xs &&
        Ready.buyerHasTheRent r s c sp pp (Ready.draws s c pp xs) xs &&
        Ready.nothingOverflows r s c sp pp (Ready.draws s c pp xs) xs &&
        Ready.assetIsNew s c && Ready.extrasAreNew s xs && Ready.collectionIsCores s c &&
        Ready.collectionIsACollection s c && Ready.collectionAuthority s c &&
        Ready.collectionFits s c && Ready.countsNotFull s c xs && Ready.buyerIsWritable s c &&
        Ready.treasuriesAreWritable s c sp && Ready.assetIsWritable s c &&
        Ready.extrasAreWritable s xs && Ready.collectionIsWritable s c &&
        Ready.distinctAddresses s c sp last xs pp && Ready.assetSigned s c && Ready.buyerIsAWallet s c &&
        Ready.buyerStaysRentExempt r s c sp pp (Ready.draws s c pp xs) xs &&
        Ready.treasuriesStayRentExempt r s c sp) = true := by
  unfold Ready.claimReady Ready.checked? at h
  cases hk : Ready.claimChecks a0 n progId ixPtr ixLen s with
  | ok cs t =>
    rw [hk] at h
    obtain ⟨c, sp, last, xs, pp⟩ := cs
    exact ⟨c, sp, last, xs, pp, t, rfl, h⟩
  | err e t =>
    rw [hk] at h
    exact absurd h Bool.false_ne_true

/-- What `Ready.allPairs` computes is `List.Pairwise`. -/
theorem allPairs_pairwise {α : Type} {p : α → α → Bool} :
    ∀ {l : List α}, Ready.allPairs p l = true → l.Pairwise fun a b => p a b = true
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [Ready.allPairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨h.1, allPairs_pairwise h.2⟩

/-- **Different accounts hold different addresses**, of a claim's accounts as `Ready.distinctAddresses`
tests them: no two of the seven that are full entries in every claim hold the same address, and when
the treasury is not the buyer, no two of all eight. -/
theorem ready_apart {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {last : AccountView}
    {xs : List AccountView} (h : Ready.distinctAddresses s c sp last xs pp = true) :
    [c.buyer, c.drop, c.auth, c.collection, c.asset, c.sysProg, c.coreProg].Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) ∧
    (c.treasury ≠ c.buyer →
      [c.buyer, c.drop, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg].Pairwise
        (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q))) := by
  have hp0 : (Ready.entries c sp last xs pp).Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) :=
    (allPairs_pairwise h).imp fun {p q} hpq hk => by
      rw [(keyEq_iff s _ _).mpr hk] at hpq
      exact absurd hpq (by decide)
  unfold Ready.entries at hp0
  have hp := (((hp0.sublist (List.sublist_append_left _ _)).sublist
    (List.sublist_append_left _ _)).sublist (List.sublist_append_left _ _)).sublist
    (List.sublist_append_left _ _)
  clear hp0
  by_cases hown : c.treasury = c.buyer
  · rw [hown, beq_self_eq_true] at hp
    exact ⟨hp, fun hne => absurd hown hne⟩
  · have hne : (c.treasury == c.buyer) = false := by simpa using hown
    rw [hne] at hp
    exact ⟨hp.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))),
      fun _ => hp⟩

/-- The world's conditions that are not about lamports, from `Ready.claimReady`'s tests of them and
the claim's own checks. -/
theorem ready_good {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {pp : Pictures} {last : AccountView} {xs : List AccountView} (hc : ClaimChecked s a0 progId c)
    (hnew : Ready.assetIsNew s c = true) (hcc : Ready.collectionIsCores s c = true)
    (hk : Ready.collectionIsACollection s c = true) (hauth : Ready.collectionAuthority s c = true)
    (hfits : Ready.collectionFits s c = true) (hcnt : Ready.countsNotFull s c xs = true)
    (hwb : Ready.buyerIsWritable s c = true) (hwa : Ready.assetIsWritable s c = true)
    (hwc : Ready.collectionIsWritable s c = true)
    (hdis : Ready.distinctAddresses s c sp last xs pp = true) : Good s c := by
  obtain ⟨P7, -⟩ := ready_apart hdis
  obtain ⟨hb, P6⟩ := List.pairwise_cons.mp P7
  obtain ⟨-, P5⟩ := List.pairwise_cons.mp P6
  obtain ⟨-, P4⟩ := List.pairwise_cons.mp P5
  obtain ⟨hcl, -⟩ := List.pairwise_cons.mp P4
  unfold Ready.assetIsNew at hnew
  simp only [Bool.and_eq_true, beq_iff_eq] at hnew
  unfold Ready.countsNotFull Ready.nfts at hcnt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnt
  exact
    { system := hc.system
      core := hc.core
      buyer_writable := by simpa [Ready.buyerIsWritable, Ready.writable, Writable] using hwb
      asset_writable := by simpa [Ready.assetIsWritable, Ready.writable, Writable] using hwa
      collection_writable := by
        simpa [Ready.collectionIsWritable, Ready.writable, Writable] using hwc
      asset_new := ⟨UInt64.toNat_inj.mp hnew.1, (isSystem_iff s _).mp hnew.2⟩
      collection_cores := (isCore_iff s _).mp hcc
      collection_kind := by
        simpa [Ready.collectionIsACollection, Ready.collData, SvmState.readU8] using hk
      authority := (keyEq_iff s _ _).mp hauth
      fits := by
        unfold Ready.collectionFits at hfits
        have h := of_decide_eq_true hfits
        exact h
      counts := ⟨fun e => by
          have h1 : (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
              + (xs.length + 1) ≤ 4294967295 := hcnt.1
          rw [e] at h1
          have : (4294967295 : UInt32).toNat = 4294967295 := rfl
          omega,
        fun e => by
          have h1 : (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
              + (xs.length + 1) ≤ 4294967295 := hcnt.2
          rw [e] at h1
          have : (4294967295 : UInt32).toNat = 4294967295 := rfl
          omega⟩
      asset_collection := fun h => hcl c.asset (by simp) h.symm
      asset_buyer := fun h => hb c.asset (by simp) h.symm
      collection_buyer := fun h => hb c.collection (by simp) h.symm
      auth_buyer := fun h => hb c.auth (by simp) h.symm }

/-- `nextAsset` passes on an entry that follows, is a full entry and signed. -/
theorem nextAsset_of {prev a : AccountView} {s : SvmState} (hf : Follows s prev a) (hfull : Full s a)
    (hsg : Signed s a) : nextAsset prev s = .ok a s := by
  have hn : nextDistinct prev s = .ok a s := by
    unfold nextDistinct
    refine ok_bind hf (ok_bind ((AccountView.requireNonDup_ok_iff _ _ _ _).mpr ⟨hfull, rfl⟩) rfl)
  have hsg' : (s.readU8 (a + ABI.accIsSignerOffset) != 0) = true := by simpa [Signed] using hsg
  have hi : AccountView.isSigner a s = .ok true s := by
    rw [← hsg']; rfl
  unfold nextAsset
  exact ok_bind hn (ok_bind hi (ok_bind (require_true _ _ rfl) rfl))

/-- **What `Ready.signedSized` tests**: none of the full, signed entries that follow `prev`, one after
another, as many as `k`, has more than 10 MiB of data. -/
theorem signedSized_spec (s : SvmState) : ∀ (k : Nat) (prev : AccountView) (ys : List AccountView),
    ys.length ≤ k → AssetsFrom s prev ys → Ready.signedSized s k prev = true →
    ∀ A ∈ ys, lenOf s A ≤ 10485760 := by
  intro k
  induction k with
  | zero =>
    intro prev ys hl _ _ A hA
    cases ys with
    | nil => exact absurd hA List.not_mem_nil
    | cons _ _ => simp at hl
  | succ k ih =>
    intro prev ys hl hys h A hA
    cases ys with
    | nil => exact absurd hA List.not_mem_nil
    | cons a rest =>
      obtain ⟨hf, hfull, hsg, hrest⟩ := hys
      unfold Ready.signedSized at h
      rw [nextAsset_of hf hfull hsg] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.mem_cons] at hA
      rcases hA with rfl | hA
      · exact h.1
      · exact ih a rest (by simp at hl; omega) hrest h.2 A hA

/-- `skipEntries` goes, in a state, to the entry `k` entries on (`Skips`). -/
theorem skipEntries_of_skips {s : SvmState} : ∀ (k : Nat) (acc r : AccountView) (j : UInt64),
    j.toNat = k → Skips s acc k r → skipEntries acc j s = .ok r s := by
  intro k
  induction k with
  | zero =>
    intro acc r j hj h
    have hj0 : j = 0 := UInt64.toNat_inj.mp (by rw [hj]; rfl)
    subst hj0
    obtain rfl := h
    unfold skipEntries
    rfl
  | succ k ih =>
    intro acc r j hj h
    obtain ⟨e, hf, hrest⟩ := h
    have hj0 : ¬ j = 0 := fun h0 => by rw [h0] at hj; cases hj
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hj' : (j - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1n]; omega)), h1n]
      omega
    unfold skipEntries
    rw [dif_neg hj0]
    exact ok_bind hf (ih e r (j - 1) hj' hrest)

/-- The entry the drop's other treasuries' entries follow is one entry. -/
theorem lastFixed_unique {s : SvmState} {c : ClaimAccounts} {l l' : AccountView}
    (h : LastFixed s c l) (h' : LastFixed s c l') : l = l' := by
  rcases h with ⟨hl0, rfl⟩ | ⟨hl0, hf, -, -⟩ <;> rcases h' with ⟨hl0', rfl⟩ | ⟨hl0', hf', -, -⟩
  · rfl
  · exact absurd hl0 hl0'
  · exact absurd hl0' hl0
  · exact hf.unique hf'

/-- The machine's conditions, from `Ready.claimReady`'s tests of them: they are
`LeanDrop.VerifyFrame.Setting`. -/
theorem ready_setting {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {last : AccountView}
    (h1 : Ready.sizesAreSolanas s c sp pp = true) (h5 : Ready.extrasAreSolanas s c last = true)
    (hlast : LastFixed s c last)
    (h2 : Ready.inputIsLow c = true) (h3 : Ready.stackHasRoom s = true)
    (h4 : Ready.stackIsBelowInput s c = true) (hnp : NoPictures s c) : Setting s c sp := by
  refine ⟨fun A hA => of_decide_eq_true (List.all_eq_true.mp h1 A
      (List.mem_append_left [pp.pics, pp.slotHashes, pp.ixs] hA)),
    of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4, ?_,
    fun h0 => absurd hnp h0⟩
  intro ys hys ⟨last', prev, hlf, hsk, haf⟩ A hA
  obtain rfl := lastFixed_unique hlf hlast
  unfold Ready.extrasAreSolanas at h5
  rw [skipEntries_of_skips _ last' prev _ rfl hsk] at h5
  exact signedSized_spec s 4 prev ys hys haf h5 A hA

/-- **`Ready.distinctAddresses` is `DistinctAccounts`** of a claim's eight accounts, on the machine a
claim runs on: no two full entries of the input's first eight hold the same address. (The fourth entry
is the treasury's own, and then the test compared it with the other seven; or it is a reference back
to the buyer, which is not a full entry.) -/
theorem ready_distinct {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {pp : Pictures} {last : AccountView} {xs : List AccountView} (hc : ClaimChecked s a0 progId c)
    (hs : Setting s c sp)
    (hdis : Ready.distinctAddresses s c sp last xs pp = true) : DistinctAccounts s a0 8 := by
  obtain ⟨P7, P8⟩ := ready_apart hdis
  obtain ⟨fourth, f3, f4, hcase⟩ := hc.fourth
  have hbuyer : c.buyer = a0 := hc.buyer.1
  have hin : InOrder s [a0, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg, c.coreProg] := by
    rw [← hbuyer]
    exact ⟨hc.drop.1, hc.auth.1, f3, f4, hc.asset.1, hc.sysProg.1, hc.coreProg.1, trivial⟩
  refine distinctAccounts_of_entries
    (l := [c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg, c.coreProg]) hin ?_
  rw [← hbuyer]
  rcases hcase with ⟨hfull, hT⟩ | ⟨hrep, -⟩
  · -- the fourth entry is the treasury's own
    have hne : c.treasury ≠ c.buyer := by
      intro hown
      obtain ⟨f', g3, hrep', -⟩ := (own_iff_repeats hc hs).mp hown
      have e : f' = fourth := g3.unique f3
      rw [e] at hrep'
      exact absurd (hfull.symm.trans hrep'.1) (by decide)
    have h8 := P8 hne
    rw [hT] at h8
    exact h8.imp fun h _ _ => h
  · -- the fourth entry is a reference back, and not a full entry
    have hnf : ¬ Full s fourth := fun hf => absurd (hf.symm.trans hrep.1) (by decide)
    have h7 : ([c.buyer, c.drop, c.auth] ++ [c.collection, c.asset, c.sysProg, c.coreProg]).Pairwise
        (fun p q => Full s p → Full s q →
          ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) := P7.imp fun h _ _ => h
    obtain ⟨a, b, cross⟩ := List.pairwise_append.mp h7
    show ([c.buyer, c.drop, c.auth] ++ fourth :: [c.collection, c.asset, c.sysProg, c.coreProg]).Pairwise _
    refine List.pairwise_append.mpr ⟨a, List.pairwise_cons.mpr ⟨fun q _ hf _ => absurd hf hnf, b⟩,
      fun p hp q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact fun _ hf => absurd hf hnf
    · exact cross p hp q hq

/-- The eight accounts are laid out one after another, from their checks alone (the part of
`LeanDrop.VerifyFrame.layout_low` that is not about the other treasuries). -/
theorem layout_eight {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} (hc : ClaimChecked s a0 progId c)
    (hsizes : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg,
      sp.t2, sp.t3, sp.t4], (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760)
    (hlow : c.buyer.toNat ≤ 2 ^ 48) :
    Layout s c ⟨c.buyer, c.buyer, c.buyer⟩ ∧
      c.coreProg.toNat + lenOf s c.coreProg + 10343 < 2 ^ 49 := by
  have z1 := hsizes c.buyer (by simp)
  have z3 := hsizes c.auth (by simp)
  have z4 := hsizes c.treasury (by simp)
  have z5 := hsizes c.collection (by simp)
  have z6 := hsizes c.asset (by simp)
  have z7 := hsizes c.sysProg (by simp)
  have z8 := hsizes c.coreProg (by simp)
  have z2 : lenOf s c.drop = 560 := by rw [hc.open_drop.size]; rfl
  have b1 := follows_bounds hc.drop.1 hc.buyer.2 (by omega)
  have b2 := follows_bounds hc.auth.1 hc.drop.2 (by omega)
  rcases hc.treasury with ⟨f3, full3, f4⟩ | ⟨hown, fourth, f3, -, hcoll⟩
  · have b3 := follows_bounds f3 hc.auth.2 (by omega)
    have b4 := follows_bounds f4 full3 (by omega)
    have b5 := follows_bounds hc.asset.1 hc.collection (by omega)
    have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
    have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
    exact ⟨⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega, Or.inl (by omega),
      by omega, by omega, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h,
      fun h => absurd rfl h, fun h => absurd rfl h, by omega⟩, by omega⟩
  · have b3 := follows_bounds f3 hc.auth.2 (by omega)
    have b4 : c.collection.toNat = fourth.toNat + 8 := by rw [hcoll]; aw
    have b5 := follows_bounds hc.asset.1 hc.collection (by omega)
    have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
    have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
    exact ⟨⟨by omega, by omega, Or.inl (by rw [hown]), by omega, by omega, Or.inl (by omega),
      by omega, by omega, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h,
      fun h => absurd rfl h, fun h => absurd rfl h, by omega⟩, by omega⟩

/-- **A walk read in one state is a walk in another that is the same above the buyer's entry**, when
the entries are low in the address space and of no more than 10 MiB of data, and the drop's records
read are in its 560 bytes: each step reads only entries above the buyer's, and the drop's data. -/
theorem walk_of_frame {s t : SvmState} {c : ClaimAccounts}
    (hfr : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y)
    (hd : c.buyer.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ 2 ^ 64) :
    ∀ (l : List (UInt64 × AccountView)) (prev : AccountView),
      (∀ p ∈ l, p.1.toNat + 32 ≤ 560) →
      (∀ p ∈ l, lenOf s p.2 ≤ 10485760) →
      c.buyer.toNat ≤ prev.toNat → prev.toNat + (l.length + 1) * 10496103 < 2 ^ 64 →
      (Full s prev → lenOf s prev ≤ 10485760) →
      Walk t c prev l → Walk s c prev l := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons p rest ih =>
    intro prev hoff hsz hb hnw hfull hw
    obtain ⟨off, tt⟩ := p
    obtain ⟨e, hf, hn, hk, hw⟩ := hw
    simp only [List.length_cons] at hnw
    have hf' : Follows s prev e := (follows_of_frame hfr hb (by omega)).mp hf
    have htt := hsz (off, tt) (by simp)
    have hoff1 := hoff (off, tt) (by simp)
    simp only at htt hoff1
    -- where `e` is: past `prev`, within 10 MiB and a little of it
    have hpos : prev.toNat + 8 ≤ e.toNat ∧ e.toNat ≤ prev.toNat + 10496103 := by
      by_cases hpfull : Full s prev
      · have := follows_bounds hf' hpfull (by have := hfull hpfull; omega)
        have := hfull hpfull
        omega
      · have hm : s.mem prev ≠ ABI.nonDupMarker := hpfull
        unfold Follows at hf'
        rw [AccountView.nextCursor_exact, ite_eq_right hm] at hf'
        injection hf' with he _
        rw [← he]
        have := prev.toNat_lt
        constructor <;> aw
    have hme : t.mem e = s.mem e := hfr e (by omega)
    have hn' : Names s c e tt ∧ (tt = e ∨ tt = c.buyer) ∧ (Full s e → lenOf s e ≤ 10485760) := by
      rcases hn with ⟨hfe, rfl⟩ | ⟨hre, rfl⟩
      · exact ⟨Or.inl ⟨hme.symm.trans hfe, rfl⟩, Or.inl rfl, fun _ => htt⟩
      · have hr : Repeats s e 0 := ⟨hme.symm.trans hre.1, hre.2⟩
        exact ⟨Or.inr ⟨hr, rfl⟩, Or.inr rfl, fun hfe => absurd (hfe.symm.trans hr.1) (by decide)⟩
    obtain ⟨hn', htte, hfe⟩ := hn'
    have htn : c.buyer.toNat ≤ tt.toNat ∧ tt.toNat + 40 ≤ 2 ^ 64 := by
      rcases htte with h | h <;> rw [h] <;> constructor <;> omega
    refine ⟨e, hf', hn', ?_, ih e (fun q hq => hoff q (List.mem_cons_of_mem _ hq))
      (fun q hq => hsz q (List.mem_cons_of_mem _ hq)) (by omega) (by omega) hfe hw⟩
    have ep : (AccountView.dataPtr c.drop + off).toNat
        = (AccountView.dataPtr c.drop).toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have eq : (AccountView.keyPtr tt).toNat = tt.toNat + 8 := by
      show (tt + 8).toNat = _
      aw
    exact (sameKey_congr (by omega) (by omega)
      (fun x h1 _ => hfr x (by omega)) (fun x h1 _ => hfr x (by omega))).mp hk

/-- **What a claim's checks found of its other treasuries, read in a state the same above the buyer's
entry, is so of the state it began in** (`walk_of_frame`, of the walk `SplitFrom` is). -/
theorem splitFrom_of_frame {s t : SvmState} {c : ClaimAccounts} {last : AccountView}
    {count : UInt64} {sp : Splits} (h : SplitFrom t c last count sp)
    (hfr : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y)
    (hd : c.buyer.toNat ≤ (AccountView.dataPtr c.drop).toNat ∧
      (AccountView.dataPtr c.drop).toNat + 560 ≤ 2 ^ 64)
    (hsz : lenOf s sp.t2 ≤ 10485760 ∧ lenOf s sp.t3 ≤ 10485760 ∧ lenOf s sp.t4 ≤ 10485760)
    (hb : c.buyer.toNat ≤ last.toNat) (hnw : last.toNat + 4 * 10496103 < 2 ^ 64)
    (hfull : Full s last → lenOf s last ≤ 10485760) : SplitFrom s c last count sp := by
  have hmem : ∀ p ∈ others count sp,
      p = (offTreasury2, sp.t2) ∨ p = (offTreasury3, sp.t3) ∨ p = (offTreasury4, sp.t4) := by
    intro p hp
    unfold others at hp
    by_cases c2 : count ≥ 2 <;> by_cases c3 : count ≥ 3 <;> by_cases c4 : count ≥ 4 <;>
      simp [c2, c3, c4] at hp <;> (rcases hp with h | h | h <;> simp [h])
  have hsz' : ∀ p ∈ others count sp, lenOf s p.2 ≤ 10485760 := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl
    · exact hsz.1
    · exact hsz.2.1
    · exact hsz.2.2
  have hoff : ∀ p ∈ others count sp, p.1.toNat + 32 ≤ 560 := by
    intro p hp
    rcases hmem p hp with rfl | rfl | rfl <;> (dsimp only; decide)
  have hlen : (others count sp).length ≤ 3 := by
    unfold others
    by_cases c2 : count ≥ 2 <;> by_cases c3 : count ≥ 3 <;> by_cases c4 : count ≥ 4 <;>
      simp [c2, c3, c4]
  have hb' : last.toNat + ((others count sp).length + 1) * 10496103 < 2 ^ 64 := by
    generalize (others count sp).length = L at hlen ⊢
    have h4 : (L + 1) * 10496103 ≤ 4 * 10496103 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h4 _) hnw
  exact ⟨walk_of_frame hfr hd _ last hoff hsz' hb hb' hfull h.walk, h.t2, h.t3, h.t4⟩

/-- The claim's checks from the allowlist on, as `Ready.claimChecks` runs them. -/
def checksRest (c : ClaimAccounts) (pp : Pictures) (cards n : UInt64) (progId ixPtr : Ptr)
    (ixLen rootOff : UInt64) :
    SolanaM (ClaimAccounts × Splits × AccountView × List AccountView × Pictures) := do
  let d := AccountView.dataPtr c.drop
  let prev := if cards != 0 then pp.pics else if pp.count == 0 then c.coreProg else pp.ixs
  let extra : UInt64 := if cards != 0 then 1 else if pp.count == 0 then 0 else 3
  allowRule d (AccountView.keyPtr c.buyer) ixPtr ixLen rootOff
  let limit := (← loadU32 d offLimit).toUInt64
  let treasuries := (← loadU8 d offTreasuries).toUInt64
  let (_, _, last) ← walletRule c prev n progId limit (extra + (treasuries - 1))
  let sp ← splitAccounts c last treasuries
  let fixed := (if limit == 0 then 8 else 9) + extra + (treasuries - 1)
  let more := n - fixed
  let lastTreasury ← skipEntries last (treasuries - 1)
  let ex ← extraAssets c lastTreasury more
  return (c, sp, last, Ready.extrasOf ex more, pp)

/-- `Ready.claimChecks`, to its allowlist: the accounts, the rule on pictures, the price and the
allowlist's root (`priceRule`), the counts (`claimStep`), the time (`timeRule`), and the rest
(`checksRest`). -/
theorem checks_front {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} {r : ClaimAccounts × Splits × AccountView × List AccountView × Pictures}
    (h : Ready.claimChecks a0 n progId ixPtr ixLen s = .ok r s') :
    ∃ (c : ClaimAccounts) (s0 : SvmState), claimAccounts a0 progId s = .ok c s0 ∧
      ∃ (pp : Pictures) (s1 : SvmState),
        claimPictures c n (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 progId s0
          = .ok pp s1 ∧
      ∃ (price rootOff : UInt64) (sF : SvmState) (number newCollected : UInt64) (sT : SvmState),
        priceRule (AccountView.dataPtr c.drop) (phasesOf s1 (AccountView.dataPtr c.drop)) s1
          = .ok (price, rootOff) sF ∧
        claimStep (s1.readU64 (AccountView.dataPtr c.drop + offMinted))
          (s1.readU64 (AccountView.dataPtr c.drop + offCap)) price
          (s1.readU64 (AccountView.dataPtr c.drop + offCollected)) sF = .ok (number, newCollected) sF ∧
        timeRule (AccountView.dataPtr c.drop) (phasesOf s1 (AccountView.dataPtr c.drop)) sF = .ok () sT ∧
        checksRest c pp (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 n progId ixPtr ixLen rootOff sT = .ok r s' := by
  unfold Ready.claimChecks at h
  obtain ⟨c, s0, h0, h⟩ := bind_ok h
  obtain ⟨pc, sx, hx, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok hx
  obtain ⟨pp, s0', hpr, h⟩ := bind_ok h
  refine ⟨c, s0, h0, pp, s0', hpr, ?_⟩
  clear hpr h0
  generalize (s0.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = K at h ⊢
  generalize s0' = s0 at h ⊢
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨cap, s2, h2, h⟩ := bind_ok h
  obtain ⟨collected, s3, h3, h⟩ := bind_ok h
  obtain ⟨ph, s4, h4, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨rfl, rfl⟩ := loadU64_ok h3
  obtain ⟨hph, rfl⟩ := loadU8_ok h4
  obtain ⟨pr, sF, hF, h⟩ : ∃ (pr : UInt64 × UInt64) (sF : SvmState),
      priceRule c.drop.dataPtr ph.toUInt64 s0 = .ok pr sF ∧
      (claimStep (s0.readU64 (c.drop.dataPtr + offMinted)) (s0.readU64 (c.drop.dataPtr + offCap)) pr.1
          (s0.readU64 (c.drop.dataPtr + offCollected)) >>= fun _ =>
        (if ph.toUInt64 ≤ 1 then (windowRule c.drop.dataPtr >>= fun _ =>
          checksRest c pp K n progId ixPtr ixLen pr.2)
          else checksRest c pp K n progId ixPtr ixLen pr.2)) sF = .ok r s' := by
    unfold priceRule
    by_cases hp : ph.toUInt64 ≤ 1
    · rw [if_pos hp] at h ⊢
      obtain ⟨p, s2, h2, h⟩ := bind_ok h
      obtain ⟨hpv, hs2⟩ := loadU64_ok h2
      subst hs2
      subst hpv
      exact ⟨_, _, rfl, h⟩
    · rw [if_neg hp] at h ⊢
      obtain ⟨pr, s2, h2, h⟩ := bind_ok h
      exact ⟨pr, s2, h2, h⟩
  obtain ⟨⟨number, nc⟩, s3, h3, hk⟩ := bind_ok h
  have hs3 := claimStep_same h3
  subst s3
  obtain ⟨sT, hT, hrest⟩ := whenP_ok hk
  subst hph
  exact ⟨pr.1, pr.2, sF, number, nc, sT, hF, h3, hT, hrest⟩

/-- **A claim that goes through has the other treasuries its checks describe.** Its run found
accounts `c` (`ClaimChecked`) and other treasuries `sp`; and on the machine a claim runs on
(`Setting`, of those), the checks describe `sp` of the state the claim began in (`SplitChecked`). So
the theorems about a claim that hold "for the other treasuries its checks describe", as all those of
the form `∀ sp, SplitChecked s c sp → …` do, are about every claim that goes through: there is
always one such `sp`, and on that machine there is no other (`LeanDrop.VerifyFrame.SplitFrom.agree`).
-/
theorem claim_finds_its_split (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧
      (Setting s c sp → NoPictures s c → SplitChecked s c sp) := by
  obtain ⟨c, s0, h0, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, -, hwin, hR⟩ :=
    claim_front h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h0
  refine (Classical.em (NoPictures s c)).elim (fun hnp => ?_)
    (fun hnp => ⟨c, ⟨c.coreProg, c.coreProg, c.coreProg⟩, hc, fun _ h' => absurd h' hnp⟩)
  obtain ⟨hk0, hs1, rfl⟩ := VerifyPictures.claimPictures_none hpr hnp
  subst s1
  replace h := hR
  rw [hk0] at h
  unfold claimRest at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
    UInt64.zero_add] at h
  obtain ⟨_, sa, hallow, h⟩ := bind_ok h
  obtain ⟨limit, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h2
  obtain ⟨cnt, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h2
  obtain ⟨⟨rd, nc, last⟩, t', hrule, h⟩ := bind_ok h
  simp only at h
  obtain ⟨sp', t'', hsplit, -⟩ := bind_ok h
  obtain ⟨ht'', hsf⟩ := splitAccounts_ok hsplit
  subst ht''
  refine ⟨c, sp', hc, fun hs _ => ?_⟩
  -- where the eight accounts are
  obtain ⟨L8, hlo⟩ := layout_eight hc hs.sizes hs.low
  have l1 := L8.drop
  have l2 := L8.auth
  have l4 := L8.collection
  have l5 := L8.asset
  have l6 := L8.sysProg
  have l7 := L8.coreProg
  have l8 := L8.top
  have hroom := hs.room
  have hstack := hs.stack
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the checks before the other treasuries' write only to the stack, below the accounts
  obtain ⟨W0, -, -⟩ := priceRule_timeRule_ok hF hwin (by omega)
  have W0sp := W0.sp_ge
  have Wk : Took s sa 160 := (took_of_clock W0).trans (allowRule_frame hallow (by omega))
  clear W0 W0sp
  have csp1 := Wk.sp_le
  have csp2 := Wk.sp_ge
  have hupa : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → sa.mem y = s.mem y :=
    fun y hy => Wk.frame y (by omega)
  obtain ⟨-, wsp1, wsp2, wfr⟩ := walletRule_frame hrule (by omega)
  have hup : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t'.mem y = s.mem y :=
    fun y hy => (wfr y (by omega)).trans (hupa y hy)
  have elim : sa.readU32 (AccountView.dataPtr c.drop + offLimit)
      = s.readU32 (AccountView.dataPtr c.drop + offLimit) :=
    readU32_congr (by show (c.drop + 88 + 12).toNat + 4 ≤ _; aw) fun y hy _ =>
      hupa y (by revert hy; show (c.drop + 88 + 12).toNat ≤ _ → _; aw)
  have ecnt : sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)
      = s.readU8 (AccountView.dataPtr c.drop + offTreasuries) :=
    hupa _ (by show _ ≤ (c.drop + 88 + 452).toNat; aw)
  have hlast : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧
        last = c.coreProg) ∨
      ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
        Follows s c.coreProg last ∧ Full s last ∧
        s.readU64 (last + ABI.accDataLenOffset) = receiptSize) := by
    rcases walletRule_run hrule with ⟨hl0, -, hr, -⟩ |
      ⟨receipt, count, hl0, -, hfol, hfull, hrc, -, hr, -⟩
    · simp only [Prod.mk.injEq] at hr
      rw [← elim]
      exact Or.inl ⟨hl0, hr.2.2⟩
    · simp only [Prod.mk.injEq] at hr
      rw [hr.2.2, ← elim]
      have hfol' : Follows s c.coreProg receipt :=
        (follows_of_frame hupa (by omega) (by omega)).mp hfol
      have b := follows_bounds hfol' hc.coreProg.2 (by have := hs.sizes c.coreProg (by simp); omega)
      refine Or.inr ⟨hl0, hfol', (hupa receipt (by omega)).symm.trans hfull, ?_⟩
      rw [← (receiptCount_run hrc).2.2.1]
      exact readU64_congr (by aw) fun y hy _ => (hupa y (by revert hy; aw)).symm
  have hfe : fixedEntry s c = c.coreProg := if_pos hnp
  refine ⟨⟨last, by rw [hfe]; exact hlast, ?_⟩, Or.inl hnp⟩
  rw [← ecnt]
  have z8 := hs.sizes c.coreProg (by simp)
  have hb : Full s last ∧ lenOf s last ≤ 10485760 ∧ c.buyer.toNat ≤ last.toNat ∧
      last.toNat + 4 * 10496103 < 2 ^ 64 := by
    rcases hlast with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · exact ⟨hc.coreProg.2, z8, by omega, by omega⟩
    · have b := follows_bounds hf hc.coreProg.2 (by omega)
      have : lenOf s last = 8 := by rw [hsize]; rfl
      exact ⟨hfull, by omega, by omega, by omega⟩
  exact splitFrom_of_frame hsf hup ⟨by omega, by omega⟩
    ⟨hs.sizes sp'.t2 (by simp), hs.sizes sp'.t3 (by simp), hs.sizes sp'.t4 (by simp)⟩
    hb.2.2.1 hb.2.2.2 (fun _ => hb.2.1)

/-- On a drop with no pictures that a claim is ready on, the drop is not of packs: the claim's
checks, which `Ready.claimReady` runs, include the rule on packs, which needs pictures. -/
theorem ready_cards {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∀ c : ClaimAccounts, ClaimChecked s a0 progId c →
      (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0 := by
  intro c hc
  obtain ⟨c0, sp, last0, xs0, pp0, t, hk, -⟩ := ready_checked hready
  obtain ⟨c', s0, h1, pp, s1, hpr, -⟩ := checks_front hk
  obtain ⟨rfl, hc'⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain rfl := VerifyPayment.claimChecked_unique hc hc'
  exact (VerifyPictures.claimPictures_none hpr (hnp _ hc')).1

/-- **What `Ready.claimReady` says, taken apart.** (a) Each of the claim's own checks went through,
in the order `LeanDrop.claim` runs them and each from the state the one before left: the accounts
(`ClaimChecked`), the drop's numbers, the time, the allowlist, the limit per wallet, the drop's
other treasuries, which are as the state the claim began in has them (`SplitChecked`), and the new
assets past the first, `xs`, which are too (`ExtrasChecked`, on a drop with one to four treasuries).
(b) The machine is one a claim runs on (`Setting`), the drop's prefixes fit (`Lengths`), the world is
as a claim needs it (`Good`), and the tests of the counts, the lamports, of the treasuries' and the new
assets' accounts and of the accounts' addresses are `true`. -/
theorem ready_parts {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (c : ClaimAccounts) (sp : Splits) (number newCollected : UInt64) (sw sa t : SvmState)
      (found : Ptr × UInt64 × AccountView) (prev : AccountView) (ex : Extras)
      (xs : List AccountView),
      claimAccounts a0 progId s = .ok c s ∧ ClaimChecked s a0 progId c ∧
      claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
        (s.readU64 (AccountView.dataPtr c.drop + offCap))
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
        (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
      (∃ sF, priceRule (AccountView.dataPtr c.drop) (phasesOf s (AccountView.dataPtr c.drop)) s
          = .ok (priceNow s (AccountView.dataPtr c.drop), rootNow s (AccountView.dataPtr c.drop)) sF ∧
        timeRule (AccountView.dataPtr c.drop) (phasesOf s (AccountView.dataPtr c.drop)) sF
          = .ok () sw) ∧
      allowRule (AccountView.dataPtr c.drop) (AccountView.keyPtr c.buyer) ixPtr ixLen
        (rootNow s (AccountView.dataPtr c.drop)) sw = .ok () sa ∧
      walletRule c c.coreProg n progId (sa.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        ((sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1) sa = .ok found t ∧
      splitAccounts c found.2.2 (sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 t
        = .ok sp t ∧
      skipEntries found.2.2 ((sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1) t
        = .ok prev t ∧
      extraAssets c prev (n - ((if (sa.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0
          then 8 else 9) + ((sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1))) t
        = .ok ex t ∧
      xs = extraList ex (n - ((if (sa.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0
          then 8 else 9) + ((sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1))) ∧
      sa.readU32 (AccountView.dataPtr c.drop + offLimit)
        = s.readU32 (AccountView.dataPtr c.drop + offLimit) ∧
      sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)
        = s.readU8 (AccountView.dataPtr c.drop + offTreasuries) ∧
      NoPictures s c ∧ SplitChecked s c sp ∧
      Setting s c sp ∧ Lengths s (AccountView.dataPtr c.drop) ∧ Good s c ∧
      Ready.treasuriesAreADrops s c xs = true ∧ Ready.dropHasRoom s c xs = true ∧
      Ready.walletHasRoom s c found.2.2 xs = true ∧
      Ready.buyerHasThePrice r s c sp (noPics c) [] xs = true ∧ Ready.buyerHasTheRent r s c sp (noPics c) [] xs = true ∧
      Ready.nothingOverflows r s c sp (noPics c) [] xs = true ∧ Ready.extrasAreNew s xs = true ∧
      Ready.countsNotFull s c xs = true ∧ Ready.treasuriesAreWritable s c sp = true ∧
      Ready.extrasAreWritable s xs = true ∧
      Ready.distinctAddresses s c sp found.2.2 xs (noPics c) = true ∧
      LastFixed s c found.2.2 ∧
      SplitFrom s c found.2.2 (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp ∧
      xs.length = (n - fixedOf s c).toNat ∧ xs.length ≤ 4 ∧
      (fixedOf s c).toNat + xs.length = n.toNat ∧
      (xs ≠ [] → ExtrasChecked s c n xs) := by
  obtain ⟨c, sp, last0, xs0, pp0, t, hk, hw⟩ := ready_checked hready
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, -⟩, -⟩, g8⟩, g9⟩, g10⟩, g11⟩, g12⟩, g13⟩, g14⟩, g15⟩, g16⟩, g17⟩, g18⟩, g19⟩, g20⟩, g21⟩, g22⟩, g23⟩, g24⟩, g25⟩, g26⟩, g27⟩, g28⟩, g29⟩ := hw
  obtain ⟨c', s0, h1, pp, s1, hpr, price, rootOff, sF, number, newCollected, sw, hF, hstep, hwin, hR⟩ :=
    checks_front hk
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  have hnp' := hnp c' hc
  obtain ⟨hk0, hs1, rfl⟩ := VerifyPictures.claimPictures_none hpr hnp'
  subst s1
  have h := hR
  clear hR hpr
  rw [hk0] at h
  replace hstep := claimStep_at s hstep
  unfold checksRest at h
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true,
    UInt64.zero_add, UInt64.add_zero] at h
  obtain ⟨_, sa, hallow, h⟩ := bind_ok h
  obtain ⟨limit, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h2
  obtain ⟨cnt, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h2
  obtain ⟨⟨rd, nc, last⟩, t', hrule, h⟩ := bind_ok h
  dsimp only at h
  obtain ⟨sp', t'', hsplit, h⟩ := bind_ok h
  obtain ⟨ht'', hsf⟩ := splitAccounts_ok hsplit
  subst ht''
  obtain ⟨lastT, tB, hskip, h⟩ := bind_ok h
  obtain ⟨htB, hsk⟩ := skipEntries_ok _ _ _ _ _ _ rfl hskip
  have htB' := htB.symm
  subst htB'
  obtain ⟨ex, tC, hextra, h⟩ := bind_ok h
  obtain ⟨htC, hex⟩ := extraAssets_ok hextra
  subst htC
  obtain ⟨he, -⟩ := pure_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  simp only [draws_noPics] at *
  -- the sizes, and where the eight accounts are
  have hsizes : ∀ A ∈ [c'.buyer, c'.auth, c'.treasury, c'.collection, c'.asset, c'.sysProg,
      c'.coreProg, sp'.t2, sp'.t3, sp'.t4], lenOf s A ≤ 10485760 :=
    fun A hA => of_decide_eq_true (List.all_eq_true.mp g1 A (List.mem_append_left [_, _, _] hA))
  have hlow : c'.buyer.toNat ≤ 2 ^ 48 := of_decide_eq_true g3
  have hroom : 10440 ≤ s.stackSp.toNat := of_decide_eq_true g4
  have hfe : fixedEntry s c' = c'.coreProg := if_pos hnp'
  have hstack : s.stackSp.toNat ≤ c'.buyer.toNat := of_decide_eq_true g5
  obtain ⟨L8, hlo⟩ := layout_eight (sp := sp') hc hsizes hlow
  have l1 := L8.drop
  have l2 := L8.auth
  have l4 := L8.collection
  have l5 := L8.asset
  have l7 := L8.coreProg
  have l8 := L8.top
  have l9 := L8.sysAfter
  have hlt := c'.auth.toNat_lt
  have hd := dataPtr_toNat (A := c'.drop) (by omega)
  -- the checks before the other treasuries' write only to the stack, below the accounts
  obtain ⟨W0, -, hpr⟩ := priceRule_timeRule_ok hF hwin (by omega)
  obtain ⟨rfl, rfl⟩ := hpr ⟨by omega, Or.inr (by omega)⟩
  have W0sp := W0.sp_ge
  have Wk : Took s sa 160 := (took_of_clock W0).trans (allowRule_frame hallow (by omega))
  clear W0 W0sp
  have csp1 := Wk.sp_le
  have csp2 := Wk.sp_ge
  have hupa : ∀ y : UInt64, c'.buyer.toNat ≤ y.toNat → sa.mem y = s.mem y :=
    fun y hy => Wk.frame y (by omega)
  obtain ⟨-, wsp1, wsp2, wfr⟩ := walletRule_frame hrule (by omega)
  have hup : ∀ y : UInt64, c'.buyer.toNat ≤ y.toNat → t'.mem y = s.mem y :=
    fun y hy => (wfr y (by omega)).trans (hupa y hy)
  -- the limit and the count of treasuries read are the drop's as the claim began
  have elim : sa.readU32 (AccountView.dataPtr c'.drop + offLimit)
      = s.readU32 (AccountView.dataPtr c'.drop + offLimit) :=
    readU32_congr (by show (c'.drop + 88 + 12).toNat + 4 ≤ _; aw) fun y hy _ =>
      hupa y (by revert hy; show (c'.drop + 88 + 12).toNat ≤ _ → _; aw)
  have ecnt : sa.readU8 (AccountView.dataPtr c'.drop + offTreasuries)
      = s.readU8 (AccountView.dataPtr c'.drop + offTreasuries) :=
    hupa _ (by show _ ≤ (c'.drop + 88 + 452).toNat; aw)
  -- the entry the other treasuries follow
  have hlast : LastFixed s c' last := by
    rcases walletRule_run hrule with ⟨hl0, -, hr, -⟩ |
      ⟨receipt, count, hl0, -, hfol, hfull, hrc, -, hr, -⟩
    · simp only [Prod.mk.injEq] at hr
      unfold LastFixed
      rw [hfe, ← elim]
      exact Or.inl ⟨hl0, hr.2.2⟩
    · simp only [Prod.mk.injEq] at hr
      unfold LastFixed
      rw [hfe, hr.2.2, ← elim]
      have hfol' : Follows s c'.coreProg receipt :=
        (follows_of_frame hupa (by omega) (by omega)).mp hfol
      have b := follows_bounds hfol' hc.coreProg.2 (by have := hsizes c'.coreProg (by simp); omega)
      refine Or.inr ⟨hl0, hfol', (hupa receipt (by omega)).symm.trans hfull, ?_⟩
      rw [← (receiptCount_run hrc).2.2.1]
      exact readU64_congr (by aw) fun y hy _ => (hupa y (by revert hy; aw)).symm
  have z8 := hsizes c'.coreProg (by simp)
  have hb : Full s last ∧ lenOf s last ≤ 10485760 ∧ c'.buyer.toNat ≤ last.toNat ∧
      last.toNat + 94464927 < 2 ^ 64 := by
    have hlast' := hlast
    unfold LastFixed at hlast'
    rw [hfe] at hlast'
    rcases hlast' with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · exact ⟨hc.coreProg.2, z8, by omega, by omega⟩
    · have b := follows_bounds hf hc.coreProg.2 (by omega)
      have : lenOf s last = 8 := by rw [hsize]; rfl
      exact ⟨hfull, by omega, by omega, by omega⟩
  -- the other treasuries, as the state the claim began in has them
  have hsf' : SplitFrom s c' last (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64
      sp' := by
    rw [← ecnt]
    exact splitFrom_of_frame hsf hup ⟨by omega, by omega⟩
      ⟨hsizes sp'.t2 (by simp), hsizes sp'.t3 (by simp), hsizes sp'.t4 (by simp)⟩
      hb.2.2.1 (by omega) (fun _ => hb.2.1)
  have hsp : SplitChecked s c' sp' := ⟨⟨last, hlast, hsf'⟩, Or.inl hnp'⟩
  have hs : Setting s c' sp' := ready_setting g1 g2 hlast g3 g4 g5 hnp'
  have hl : Lengths s (AccountView.dataPtr c'.drop) := by
    unfold Ready.prefixesFit at g6
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g6
    exact ⟨g6.1, g6.2⟩
  -- how many new assets past the first: the accounts past a claim of one's, up to four
  have hfixed : (if ((sa.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 == 0) = true
      then (8 : UInt64) else 9) + ((sa.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1)
      = fixedOf s c' := by
    have hnp0 : ((s.readU8 (AccountView.dataPtr c'.drop + offPictures)).toUInt64 == 0) = true := by
      unfold NoPictures at hnp'; rw [hnp']; rfl
    unfold fixedOf; rw [elim, ecnt, hnp0, if_pos rfl, UInt64.add_zero]
  have hmore : (n - fixedOf s c').toNat ≤ 4 ∧
      (fixedOf s c').toNat + (n - fixedOf s c').toNat = n.toNat := by
    have hsmall := fixedOf_small s c'
    have h4 : (fixedOf s c' + 4).toNat = (fixedOf s c').toNat + 4 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : (4 : UInt64).toNat = 4 := rfl; omega)
    have hb : fixedOf s c' ≤ n ∧ n ≤ fixedOf s c' + 4 := by
      rw [← hfixed]
      rcases walletRule_run hrule with ⟨hl0, hn, -, -⟩ | ⟨-, -, hl0, hn, -⟩
      · have hl0' : ((sa.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 == 0) = true := by
          simpa using hl0
        rw [hl0']; exact hn
      · have hl0' : ((sa.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 == 0) = false := by
          simpa using hl0
        rw [hl0']; exact hn
    have b1 := UInt64.le_iff_toNat_le.mp hb.1
    have b2 := UInt64.le_iff_toNat_le.mp hb.2
    rw [UInt64.toNat_sub_of_le _ _ hb.1]
    omega
  have hxs : Ready.extrasOf ex (n - ((if ((sa.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64
      == 0) = true then (8 : UInt64) else 9)
        + ((sa.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1)))
      = extraList ex (n - fixedOf s c') := by
    rw [hfixed]; rfl
  have hxs2 : extraList ex (n - ((if ((sa.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64
      == 0) = true then (8 : UInt64) else 9)
        + ((sa.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1)))
      = extraList ex (n - fixedOf s c') := by
    rw [hfixed]
  have hlen := extraList_length ex (n - fixedOf s c')
  refine ⟨c', sp', number, newCollected, sw, sa, t', (rd, nc, last), lastT, ex, _, h1, hc, hstep,
    ⟨sF, hF, hwin⟩, hallow, hrule, hsplit, hskip, hextra, rfl, elim, ecnt, hnp', hsp, hs, hl,
    ready_good hc g13 g15 g16 g17 g18 g19 g20 g22 g24 g25, g7, g8, g9, g10, g11, g12, g14, g19, g21,
    g23, g25, hlast, hsf', ?_, ?_, ?_, ?_⟩
  · rw [hxs2, hlen]; omega
  · rw [hxs2, hlen]; omega
  · rw [hxs2, hlen]; omega
  · -- the new assets past the first are the ones the checks describe of `s`
    intro hne
    rw [hxs2] at hne ⊢
    rw [hxs] at g7
    rw [hfixed] at hex
    have hc14 : 1 ≤ (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toNat ∧
        (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toNat ≤ 4 := by
      unfold Ready.treasuriesAreADrops Ready.treasuries at g7
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at g7
      rcases g7 with h0 | h0
      · exact absurd h0 hne
      · exact h0
    obtain ⟨hc1, hc4⟩ := hc14
    have hcU1 : 1 ≤ (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64.toNat := by
      rw [UInt8.toNat_toUInt64]; exact hc1
    have hcU4 : (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64.toNat ≤ 4 := by
      rw [UInt8.toNat_toUInt64]; exact hc4
    rw [ecnt] at hsk
    have hwalk := hsf'.walk
    have hol := others_length
      (count := (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64) sp' hcU1 hcU4
    have hsz : Sized s last ((others (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64
        sp').length + 1) := by
      refine sized_of_walk _ last hwalk (fun _ => hb.2.1) (fun p hp => ?_)
      rcases others_mem hp with rfl | rfl | rfl
      · exact hsizes sp'.t2 (by simp)
      · exact hsizes sp'.t3 (by simp)
      · exact hsizes sp'.t4 (by simp)
    rw [hol] at hsz
    have hk3 : ((s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1).toNat ≤ 3 := by
      rw [← hol]
      unfold others
      split
      · split
        · split <;> simp
        · simp
      · simp
    have hsk' : Skips s last ((s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1).toNat
        lastT := by
      refine skips_of_frame hup _ last lastT hb.2.2.1 ?_
        (Sized.mono ((s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1).toNat last
          hsz) hsk
      exact near_bound hk3 hb.2.2.2
    have hpos : c'.buyer.toNat ≤ lastT.toNat ∧ lastT.toNat + 62976618 < 2 ^ 64 ∧
        (Full s lastT → lenOf s lastT ≤ 10485760) := by
      have := hb.2.2.2
      have hb2 := hb.2.2.1
      generalize ((s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 - 1).toNat = k
        at hk3 hsk' hsz
      obtain ⟨p1, p2, p3⟩ := Skips.near k last lastT hsk' hsz (near_bound hk3 this)
      exact ⟨Nat.le_trans hb2 p1, near_bound2 hk3 this p2, p3⟩
    refine ⟨⟨last, lastT, hlast, hsk', ?_⟩, by rw [hlen]; omega, by rw [hlen]; omega⟩
    refine assetsFrom_of_frame hup _ lastT hpos.1 (by rw [hlen]; omega) hpos.2.2
      (fun ys hys hy => ?_) hex
    exact hs.extras ys (by rw [hlen] at hys; omega) ⟨last, lastT, hlast, hsk', hy⟩

/-- The price `Ready` says a claim pays is the price of its phase (`priceNow`). -/
theorem price_eq (s : SvmState) (c : ClaimAccounts) :
    Ready.price s c = VerifyWindow.priceNow s (AccountView.dataPtr c.drop) := by
  unfold Ready.price Ready.phase VerifyWindow.priceNow VerifyWindow.phaseNow VerifyWindow.phasesOf
  rfl

/-- What `Ready` says the buyer pays is what the proofs call it (`paidAll`). -/
theorem paid_eq (s : SvmState) (c : ClaimAccounts) (sp : Splits) :
    Ready.paid s c sp = paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) := by
  unfold Ready.paid Ready.rest Ready.cut
  rw [price_eq]
  rfl

/-- One of the drop's treasuries, as `Ready`'s tests of it say: when it is paid it is writable, and
its lamports with what it is paid fit in 64 bits. -/
theorem ready_payee {s : SvmState} {c : ClaimAccounts} {A : AccountView} {a : UInt64}
    (hw : (!Ready.isPaid c (A, a) || Ready.writable s A) = true)
    (ho : decide (Ready.lamports s A + Ready.paidTo c A a < 2 ^ 64) = true) :
    a ≠ 0 → A ≠ c.buyer → Writable s A ∧
      (s.readU64 (A + ABI.accLamportsOffset)).toNat + a.toNat < 2 ^ 64 := by
  intro ha hA
  have hp : Ready.isPaid c (A, a) = true := by simp [Ready.isPaid, ha, hA]
  rw [hp] at hw
  have hw' : Ready.writable s A = true := by simpa using hw
  have ho' := of_decide_eq_true ho
  unfold Ready.paidTo at ho'
  rw [if_neg hA] at ho'
  exact ⟨by simpa [Ready.writable, Writable] using hw', ho'⟩

/-! ## What one NFT leaves, with both models

A claim of more than one NFT runs `payAndMint` once for each, the second from the state the first left
and so on. To run the next one forward, what each leaves must be known: `payAndMint_made` says it, of
any state where the accounts are laid out as a claim's are, with the asset either the sixth account or
one of the new assets past it. -/

/-- **The drop's entry is clear of every balance a claim's payments and sweep move.** -/
theorem _root_.LeanDrop.VerifyFrame.Layout.off_drop {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (L : Layout s c sp) (x : UInt64) (h1 : c.drop.toNat ≤ x.toNat)
    (h2 : x.toNat < c.drop.toNat + 10896) : Off6 c sp x := by
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  unfold Off6
  exact ⟨by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega, by clear m2 m3 m4; omega,
    by clear l3 m3 m4; omega, by clear l3 m2 m4; omega, by clear l3 m2 m3; omega,
    by clear l3 m2 m3 m4; omega⟩

/-- `claimStep` reads nothing of the state: what it gives in one, it gives in any. -/
theorem claimStep_any {m cap price col : UInt64} {r : UInt64 × UInt64} {s s' : SvmState}
    (t : SvmState) (h : claimStep m cap price col s = .ok r s') :
    claimStep m cap price col t = .ok r t := by
  unfold claimStep at h ⊢
  obtain ⟨_, s1, h1, k1⟩ := bind_ok h
  obtain ⟨hlt, rfl⟩ := require_ok h1
  obtain ⟨v, s2, h2, k2⟩ := bind_ok k1
  obtain ⟨hv, rfl⟩ := checkedAdd64_ok h2
  obtain ⟨rfl, rfl⟩ := pure_ok k2
  obtain ⟨v', h', hv'⟩ := checkedAdd64_succeeds col price t (by have := v.toNat_lt; omega)
  have hvv : v' = v := UInt64.toNat_inj.mp (by rw [hv', hv])
  subst hvv
  exact ok_bind (require_true _ _ hlt) (ok_bind h' rfl)

/-- What the model of Core takes for an asset of `N` bytes, when it fits in 64 bits as a number, is
that number. -/
theorem cost_eq (r : UInt64) (N : Nat) (hN : N + 128 < 2 ^ 64)
    (h : (128 + N) * r.toNat + CoreModel.assetFee.toNat < 2 ^ 64) :
    (CoreModel.rent r N.toUInt64 + CoreModel.assetFee).toNat
      = (128 + N) * r.toNat + CoreModel.assetFee.toNat := by
  have e : (128 + N.toUInt64 : UInt64).toNat = 128 + N := by
    rw [UInt64.toNat_add]
    show ((128 : UInt64).toNat + (UInt64.ofNat N).toNat) % 2 ^ 64 = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega)]
    have h128 : (128 : UInt64).toNat = 128 := rfl
    rw [h128]; exact Nat.mod_eq_of_lt (by omega)
  unfold CoreModel.rent
  rw [UInt64.toNat_add, UInt64.toNat_mul, e]
  have hm : (128 + N) * r.toNat % 2 ^ 64 = (128 + N) * r.toNat := Nat.mod_eq_of_lt (by omega)
  rw [hm]
  exact Nat.mod_eq_of_lt h

set_option maxHeartbeats 4000000 in
/-- **What one `payAndMint` leaves, with both models**, in any state `t` where the accounts are laid
out as a claim's are (`Layout`, whichever the asset is), the stack is below them with room, the drop's
prefixes fit, and the world is as a claim needs it (`Good`): the same other programs; at most 1880
bytes more of the stack; every byte of the accounts that is none of the balances the payments and the
sweep move, nor in the asset's entry past its address, nor one of the collection's two counts, as it
was; the buyer holding what it held and what was at the asset's address, less what it paid the
treasuries and what Core took; each treasury that is not the buyer its amount more; and the
collection's two counts one more each. -/
theorem payAndMint_made_of {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price r : UInt64}
    {t t' : SvmState}
    (hpp : pp.count = 0)
    (h : payAndMint c sp pp number price t = .ok () t') (L : Layout t c sp)
    (hroom : 1880 ≤ t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hsm : SystemModelled t) (hcm : CoreModelled r t)
    (hsysW : IsSystem t (AccountView.keyPtr c.sysProg)) (hcoreW : IsCore t (AccountView.keyPtr c.coreProg))
    (hdistW : ¬ SameKey t (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer))
    (hfitsW : CollectionFits t c.collection) :
    t'.cpiHandler = t.cpiHandler ∧ t'.stackSp.toNat ≤ t.stackSp.toNat ∧
      t.stackSp.toNat ≤ t'.stackSp.toNat + 1880 ∧
      (∀ x : UInt64, Off6 c sp x →
        (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 10336 ≤ x.toNat) →
        (x.toNat < (collCounts t (AccountView.dataPtr c.collection)).toNat ∨
          (collCounts t (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
        t'.mem x = t.mem x) ∧
      (t'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll t c sp price
        + (CoreModel.rent r (75
            + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
              + (decimal number.toNat).length)
            + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length).toUInt64 + CoreModel.assetFee).toNat
        = (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (t.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
      (c.treasury ≠ c.buyer → (t'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + (restIn t (AccountView.dataPtr c.drop) price).toNat) ∧
      (sp.t2 ≠ c.buyer → (t'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + (cutIn t (AccountView.dataPtr c.drop) price 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (t'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + (cutIn t (AccountView.dataPtr c.drop) price 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (t'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + (cutIn t (AccountView.dataPtr c.drop) price 3).toNat) ∧
      (t'.readU32 (collCounts t (AccountView.dataPtr c.collection))).toNat
        = (t.readU32 (collCounts t (AccountView.dataPtr c.collection))).toNat + 1 ∧
      (t'.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4)).toNat
        = (t.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4)).toNat + 1 ∧
      t'.readU64 (c.asset + ABI.accLamportsOffset)
        = CoreModel.rent r (75
            + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
              + (decimal number.toNat).length)
            + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length).toUInt64 + CoreModel.assetFee ∧
      (t.readU64 (c.asset + ABI.accDataLenOffset) = 0 ∧ IsSystem t (AccountView.ownerPtr c.asset)) ∧
      (IsCore t (AccountView.ownerPtr c.collection) ∧ t.mem (AccountView.dataPtr c.collection) = 5) ∧
      SameKey t (AccountView.keyPtr c.auth) (AccountView.dataPtr c.collection + 1) ∧
      (∀ x : UInt64, Off6 c sp x →
        (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 88 + (75
            + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
              + (decimal number.toNat).length)
            + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length) ≤ x.toNat) →
        (x.toNat < (collCounts t (AccountView.dataPtr c.collection)).toNat ∨
          (collCounts t (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
        t'.mem x = t.mem x) := by
  have L' := L
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l5 := L.asset
  have l7 := L.coreProg
  have l8 := L.top
  have l9 := L.sysAfter
  have la := L.asset_fits
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨t0, hmint, hsp1, hsp2, -, ht1, ht2, ht3, ht4, hpaid, -, hfr, hh0⟩ :=
    payAndMint_moves_to_mint h L (by omega) hstack hsysW hsm
  have hfr6 : ∀ x : UInt64, Off6 c sp x → t0.mem x = t.mem x := fun x o =>
    hfr x (by have := o.1; omega) o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2.1 o.2.2.2.2.2.2
  have hdrop : ∀ x : UInt64, c.drop.toNat ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      t0.mem x = t.mem x := fun x h1 h2 => hfr6 x (L.off_drop x h1 (by omega))
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have e112 : (AccountView.dataPtr c.drop + offName).toNat = c.drop.toNat + 200 := by
    show (c.drop + 88 + 112).toNat = _; aw
  have e144 : (AccountView.dataPtr c.drop + offUri).toNat = c.drop.toNat + 232 := by
    show (c.drop + 88 + 144).toNat = _; aw
  have hn := hl.name
  have hu := hl.uri
  have r9 : t0.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = t.readU8 (AccountView.dataPtr c.drop + offNameLen) := hdrop _ (by omega) (by omega)
  have r10 : t0.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = t.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  obtain ⟨u, v, accs, data, dataLen, hcall, hchk, hspu, haccs, hupu, r0, r1, r2, r3, r4, r5, hbytes,
    hhu, hdatapos, hdl⟩ := mint_run hmint hpp (hl.of_frame r9 r10) (by omega) (by omega)
  obtain ⟨hspv, hhv⟩ := coreCreateSigned_took hcall (by omega)
  obtain ⟨hsps, hhs, hfrs⟩ := VerifyMinted.checkMinted_frame hchk (by omega)
  rw [r9,
    VerifyNames.readBytes_eq_of_mem_eq (s := t0) (t := t)
      (a := AccountView.dataPtr c.drop + offName) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega),
    VerifyFrame.mintUri_congr (s := t0) (t := t) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega)] at hbytes
  obtain ⟨name, hname⟩ : ∃ name, name = t.readBytes (AccountView.dataPtr c.drop + offName)
      (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat := ⟨_, rfl⟩
  obtain ⟨uri, huri⟩ : ∃ uri, uri = VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number :=
    ⟨_, rfl⟩
  rw [← hname, ← huri] at hbytes
  have hnl : name.length = (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
      + (decimal number.toNat).length := by
    rw [hname, List.length_append, VerifyNames.readBytes_length]
  have hul : uri.length = (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length := by
    rw [huri]
  have hdec := VerifyNames.decimal_length number.toNat_lt
  have hul' := mintUri_length_le t (AccountView.dataPtr c.drop) number
  -- the state the call begins in, against `t`
  have hpu : ∀ x : UInt64, Off6 c sp x → u.mem x = t.mem x := fun x o =>
    (hupu x (by have := o.1; omega)).trans (hfr6 x o)
  have Lu : Layout u c ⟨c.buyer, c.buyer, c.buyer⟩ :=
    Layout.of_lamports L fun x h0 g1 g2 g3 g4 g5 g6 => hpu x ⟨h0, g1, g2, g3, g4, g5, g6⟩
  have hkey : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg], ∀ x : UInt64,
      (A + 8).toNat ≤ x.toNat → x.toNat < (A + 8).toNat + 32 → u.mem x = t.mem x := by
    intro A hA x h1 h2
    have hb := (Layout.six L A hA).2.1
    have e : (A + 8).toNat = A.toNat + 8 := by aw
    rw [e] at h1 h2
    exact hpu x (L.off_entry A hA x (by omega) (by omega) (Or.inl (by omega)))
  have hk88 := (Layout.six L c.coreProg (by simp)).2.1
  have hcoreU : IsCore u (AccountView.keyPtr c.coreProg) :=
    isCore_of_frame hcoreW (by omega)
      fun x h1 h2 => hkey c.coreProg (by simp) x (by revert h1; aw) (by revert h2; aw)
  have hdistU : ¬ SameKey u (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) :=
    fun hk => hdistW ((sameKey_congr (p := c.auth + 8) (q := c.buyer + 8) (by aw) (by aw)
      (hkey c.auth (by simp)) (hkey c.buyer (by simp))).mp hk)
  obtain ⟨hfitsU, hcntU⟩ := CollectionFits.of_frame (t := u) hfitsW (by omega)
    fun x h1 h2 _ => hpu x (L.off_coll x (by omega) (by omega))
  have hcw := hfitsW.counts_within (by omega)
  have AM := coreCreateSigned_made (r := r) hcall (hcm.of_handler (hhu.trans hh0)) (by omega) Lu
    ⟨by omega, by omega⟩ r0 r1 r2 r3 r4 r5 hbytes hdl hcoreU hdistU hfitsU
  obtain ⟨⟨-, wlen, wsys⟩, ⟨wcore, wkey⟩, wauth, wpaid, -, -, -, mlam, mbuyer, mminted, mheld,
    mframe⟩ := AM
  rw [hnl, hul] at mlam
  rw [hcntU] at mminted mheld mframe
  rw [hnl, hul] at mbuyer wpaid mframe
  -- from the call to the end: the check writes only below where the call's stack ends
  have hvs : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → t'.mem x = v.mem x :=
    fun x hx => hfrs x (Or.inr (by omega))
  -- the call leaves every byte off the asset's entry, the buyer's lamports and the counts
  have hvu : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 10336 ≤ x.toNat) →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < (collCounts t (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts t (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
      v.mem x = u.mem x := fun x hx ha hb hc =>
    mframe x (by omega) (by omega) hb hc
  -- each treasury that is not the buyer: what the payments left it, to the end
  have hT : ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4], T ≠ c.buyer →
      t'.readU64 (T + ABI.accLamportsOffset) = t0.readU64 (T + ABI.accLamportsOffset) := by
    intro T hT hne
    have hn : T.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    obtain ⟨g1, g2, -, g4⟩ := (Layout.payees L).2.2.2 T hT
    have hTa : T.toNat + 80 ≤ c.asset.toNat + 40 ∨ c.asset.toNat + 10336 ≤ T.toNat + 72 := by
      have l6 := L.sysProg
      obtain ⟨-, -, l3, -, -, -, -, -, m2, m3, m4, -⟩ := L'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · clear m2 m3 m4; omega
      · clear l3 m3 m4; omega
      · clear l3 m2 m4; omega
      · clear l3 m2 m3; omega
    have hTc : T.toNat + 80 ≤ (collCounts t (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts t (AccountView.dataPtr c.collection)).toNat + 8 ≤ T.toNat + 72 := by
      have l6 := L.sysProg
      obtain ⟨-, -, l3, -, -, -, -, -, m2, m3, m4, -⟩ := L'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · clear m2 m3 m4; omega
      · clear l3 m3 m4; omega
      · clear l3 m2 m4; omega
      · clear l3 m2 m3; omega
    refine lamports_congr g1 fun x h1 h2 => ?_
    rw [hvs x (by omega), hvu x (by omega) (by omega) (by omega) (by omega)]
    exact hupu x (by omega)
  refine ⟨hhs.trans (hhv.trans (hhu.trans hh0)), by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x o ha hc
    rw [hvs x o.1, hvu x o.1 ha o.2.1 hc]
    exact hpu x o
  · -- the buyer paid the treasuries, and Core for the asset
    have elamB : t'.readU64 (c.buyer + ABI.accLamportsOffset)
        = v.readU64 (c.buyer + ABI.accLamportsOffset) :=
      lamports_congr (by omega) fun x h1 h2 => hvs x (by omega)
    have ulamB : u.readU64 (c.buyer + ABI.accLamportsOffset)
        = t0.readU64 (c.buyer + ABI.accLamportsOffset) :=
      lamports_congr (by omega) fun x h1 h2 => hupu x (by omega)
    rw [ulamB] at mbuyer wpaid
    rw [elamB, mbuyer, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr wpaid)]
    omega
  · intro hne
    rw [hT c.treasury (by simp) hne]; exact ht1 hne
  · intro hne
    rw [hT sp.t2 (by simp) hne]; exact ht2 hne
  · intro hne
    rw [hT sp.t3 (by simp) hne]; exact ht3 hne
  · intro hne
    rw [hT sp.t4 (by simp) hne]; exact ht4 hne
  · have e1 : t'.readU32 (collCounts t (AccountView.dataPtr c.collection))
        = v.readU32 (collCounts t (AccountView.dataPtr c.collection)) :=
      readU32_congr (by omega) fun x h1 h2 => hvs x (by omega)
    have e2 : u.readU32 (collCounts t (AccountView.dataPtr c.collection))
        = t.readU32 (collCounts t (AccountView.dataPtr c.collection)) :=
      readU32_congr (by omega) fun x h1 h2 => hpu x (L.off_coll x (by omega) (by omega))
    rw [e1, mminted, e2]
  · have e1 : t'.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4)
        = v.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4) :=
      readU32_congr (by aw) fun x h1 h2 => hvs x (by revert h1; aw)
    have e2 : u.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4)
        = t.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4) :=
      readU32_congr (by aw) fun x h1 h2 => hpu x (L.off_coll x (by revert h1; aw) (by revert h2; aw))
    rw [e1, mheld, e2]
  · rw [← mlam]
    exact lamports_congr (by omega) fun x h1 h2 => hvs x (by omega)
  · rw [← wlen]
    exact (readU64_congr (by aw) fun x h1 h2 => hpu x (L.off_entry c.asset (by simp) x
      (by revert h1; aw) (by revert h2; aw) (Or.inr (by revert h1; aw)))).symm
  · exact isSystem_congr (s := t) (t := u) (p := c.asset + 40) (by aw)
      (fun x h1 h2 => hpu x (L.off_entry c.asset (by simp) x (by revert h1; aw) (by revert h2; aw)
        (Or.inl (by revert h2; aw)))) wsys
  · exact isCore_of_bytes (s := t) (t := u) (p := c.collection + 40) (q := c.collection + 40)
      (fun i hi => (hpu _ (L.off_coll _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw))).symm) wcore
  · show t.mem (c.collection + 88) = 5
    rw [← wkey]
    exact (hpu _ (L.off_coll _ (by aw) (by aw))).symm
  · exact (sameKey_congr (s := t) (t := u) (p := c.auth + 8) (q := c.collection + 88 + 1)
      (by aw) (by aw) (fun x h1 h2 => hkey c.auth (by simp) x (by revert h1; aw) (by revert h2; aw))
      (fun x h1 h2 => hpu x (L.off_coll x (by revert h1; aw) (by revert h2; aw)))).mp wauth
  · intro x o ha hc
    rw [hvs x o.1, mframe x (by have := o.1; omega) ha o.2.1 hc]
    exact hpu x o

/-- `payAndMint_made_of`, with what it needs of the world as `Good` says it. -/
theorem payAndMint_made {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price r : UInt64}
    {t t' : SvmState}
    (hpp : pp.count = 0)
    (h : payAndMint c sp pp number price t = .ok () t') (L : Layout t c sp)
    (hroom : 1880 ≤ t.stackSp.toNat) (hstack : t.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths t (AccountView.dataPtr c.drop))
    (hsm : SystemModelled t) (hcm : CoreModelled r t) (W : Good t c) :
    t'.cpiHandler = t.cpiHandler ∧ t'.stackSp.toNat ≤ t.stackSp.toNat ∧
      t.stackSp.toNat ≤ t'.stackSp.toNat + 1880 ∧
      (∀ x : UInt64, Off6 c sp x →
        (x.toNat < c.asset.toNat + 40 ∨ c.asset.toNat + 10336 ≤ x.toNat) →
        (x.toNat < (collCounts t (AccountView.dataPtr c.collection)).toNat ∨
          (collCounts t (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) →
        t'.mem x = t.mem x) ∧
      (t'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll t c sp price
        + (CoreModel.rent r (75
            + ((t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
              + (decimal number.toNat).length)
            + (VerifyFrame.mintUri t (AccountView.dataPtr c.drop) number).length).toUInt64 + CoreModel.assetFee).toNat
        = (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (t.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
      (c.treasury ≠ c.buyer → (t'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + (restIn t (AccountView.dataPtr c.drop) price).toNat) ∧
      (sp.t2 ≠ c.buyer → (t'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + (cutIn t (AccountView.dataPtr c.drop) price 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (t'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + (cutIn t (AccountView.dataPtr c.drop) price 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (t'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + (cutIn t (AccountView.dataPtr c.drop) price 3).toNat) ∧
      (t'.readU32 (collCounts t (AccountView.dataPtr c.collection))).toNat
        = (t.readU32 (collCounts t (AccountView.dataPtr c.collection))).toNat + 1 ∧
      (t'.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4)).toNat
        = (t.readU32 (collCounts t (AccountView.dataPtr c.collection) + 4)).toNat + 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, -, -, -, -⟩ :=
    payAndMint_made_of (hpp := hpp) h L hroom hstack hl hsm hcm W.system W.core W.auth_buyer W.fits
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩

/-- **The entries of the drop's four treasuries, but for their own lamports, are clear of every
balance a claim's payments and sweep move**, whichever account the asset is. -/
theorem _root_.LeanDrop.VerifyFrame.Layout.off_payee {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (L : Layout s c sp) :
    ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4], ∀ x : UInt64,
      T.toNat ≤ x.toNat → x.toNat < T.toNat + 88 →
      (x.toNat < T.toNat + 72 ∨ T.toNat + 80 ≤ x.toNat) → Off6 c sp x := by
  have l9 := L.sysAfter
  have l6 := L.sysProg
  have O := L.order
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, m23, m24, m34, -⟩ := L
  obtain ⟨-, -, -, -, -, -, -, -, -, o12, o13, o14, -, -, -⟩ := O
  have sep : ∀ {A B : UInt64}, (A.toNat ≠ c.buyer.toNat → B.toNat ≠ c.buyer.toNat →
      A.toNat + 10336 ≤ B.toNat) →
      A.toNat = c.buyer.toNat ∨ B.toNat = c.buyer.toNat ∨ A.toNat + 10336 ≤ B.toNat := by
    intro A B h
    by_cases ha : A.toNat = c.buyer.toNat
    · exact Or.inl ha
    · by_cases hb : B.toNat = c.buyer.toNat
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (h ha hb))
  have s12 := sep o12
  have s13 := sep o13
  have s14 := sep o14
  have s23 := sep (fun a b => by have := m23 a b; omega)
  have s24 := sep (fun a b => by have := m24 a b; omega)
  have s34 := sep (fun a b => by have := m34 a b; omega)
  clear o12 o13 o14 m23 m24 m34 sep
  intro T hT x h1 h2 h3
  unfold Off6
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · exact ⟨by clear m2 m3 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear m2 m3 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear m2 m3 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear m3 m4 s13 s14 s23 s24 s34; omega,
      by clear m2 m4 s12 s14 s23 s24 s34; omega,
      by clear m2 m3 s12 s13 s23 s24 s34; omega,
      by clear m2 m3 m4 s12 s13 s14 s23 s24 s34; omega⟩
  · exact ⟨by clear l3 m3 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear l3 m3 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear m3 m4 s13 s14 s23 s24 s34; omega,
      by clear l3 m3 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear l3 m4 s12 s13 s14 s24 s34; omega,
      by clear l3 m3 s12 s13 s14 s23 s34; omega,
      by clear l3 m3 m4 s12 s13 s14 s23 s24 s34; omega⟩
  · exact ⟨by clear l3 m2 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear l3 m2 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear m2 m4 s12 s14 s23 s24 s34; omega,
      by clear l3 m4 s12 s13 s14 s24 s34; omega,
      by clear l3 m2 m4 s12 s13 s14 s23 s24 s34; omega,
      by clear l3 m2 s12 s13 s14 s23 s24; omega,
      by clear l3 m2 m4 s12 s13 s14 s23 s24 s34; omega⟩
  · exact ⟨by clear l3 m2 m3 s12 s13 s14 s23 s24 s34; omega,
      by clear l3 m2 m3 s12 s13 s14 s23 s24 s34; omega,
      by clear m2 m3 s12 s13 s23 s24 s34; omega,
      by clear l3 m3 s12 s13 s14 s23 s34; omega,
      by clear l3 m2 s12 s13 s14 s23 s24; omega,
      by clear l3 m2 m3 s12 s13 s14 s23 s24 s34; omega,
      by clear l3 m2 m3 s12 s13 s14 s23 s24 s34; omega⟩

/-- The bytes a claim's NFTs past the first need to find as the claim found them, in the state `s` it
began in: of the buyer's, the authority's, the drop's four treasuries', the collection's, the System
program's and Core's entries, all but their lamports; of the new assets still to mint, `as`, all of
their entries; and of the collection's entry and data, all but its two counts. -/
def Watched (s : SvmState) (c : ClaimAccounts) (sp : Splits) (as : List AccountView) (x : UInt64) :
    Prop :=
  (∃ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3, sp.t4],
      A.toNat ≤ x.toNat ∧ x.toNat < A.toNat + 88 ∧ (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat)) ∨
    (∃ A ∈ as, A.toNat ≤ x.toNat ∧ x.toNat < A.toNat + 88) ∨
    (c.collection.toNat ≤ x.toNat ∧ x.toNat < c.collection.toNat + lenOf s c.collection + 10336 ∧
      (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat))

theorem Watched.tail {s : SvmState} {c : ClaimAccounts} {sp : Splits} {a : AccountView}
    {as : List AccountView} {x : UInt64} (h : Watched s c sp as x) : Watched s c sp (a :: as) x := by
  rcases h with h | ⟨A, hA, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨A, List.mem_cons_of_mem _ hA, h⟩)
  · exact Or.inr (Or.inr h)

/-- **What stays, NFT by NFT**, of the state `s` a claim began in, in a state `u` before the next NFT,
with the new assets `as` still to mint and `j` NFTs made: the bytes the next ones need (`Watched`);
the drop's data but for its two counts; the other programs; room on the stack for the rest; the
collection's two counts, `j` more each; the buyer holding `bal`; and each treasury that is not the
buyer `j` times its amount more. -/
structure Along (s u : SvmState) (c : ClaimAccounts) (sp : Splits) (price : UInt64)
    (as : List AccountView) (j bal : Nat) : Prop where
  frame : ∀ x : UInt64, Watched s c sp as x → u.mem x = s.mem x
  drop : ∀ x : UInt64, c.drop.toNat ≤ x.toNat → x.toNat < c.drop.toNat + 10896 →
    (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) → u.mem x = s.mem x
  handler : u.cpiHandler = s.cpiHandler
  room : 1880 * as.length ≤ u.stackSp.toNat
  stack : u.stackSp.toNat ≤ c.buyer.toNat
  minted : (u.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j
  held : (u.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
    = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j
  buyer : (u.readU64 (c.buyer + ABI.accLamportsOffset)).toNat = bal
  t1 : c.treasury ≠ c.buyer → (u.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
      + j * (restIn s (AccountView.dataPtr c.drop) price).toNat
  t2 : sp.t2 ≠ c.buyer → (u.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
    = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
      + j * (cutIn s (AccountView.dataPtr c.drop) price 1).toNat
  t3 : sp.t3 ≠ c.buyer → (u.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
    = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
      + j * (cutIn s (AccountView.dataPtr c.drop) price 2).toNat
  t4 : sp.t4 ≠ c.buyer → (u.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
    = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
      + j * (cutIn s (AccountView.dataPtr c.drop) price 3).toNat

/-- Where things are, for the NFT at the new asset `a` with `rest` still to mint after it: the claim's
accounts laid out as a claim's are with `a` as the asset; the collection with room for its counts; the
rest past `a`, Core's and the drop's other treasuries'; and the buyer's count, on a drop with a limit,
at `rd`, in the receipt's data, after Core's entry and before the other treasuries', and apart from
each new asset's entry. -/
structure Geo (s : SvmState) (c : ClaimAccounts) (sp : Splits) (a : AccountView)
    (rest : List AccountView) (rd : Ptr) (limit : UInt64) : Prop where
  layout : Layout s { c with asset := a } sp
  fits : CollectionFits s c.collection
  after : ∀ A ∈ rest, a.toNat + lenOf s a + 10336 ≤ A.toNat ∧ A.toNat + 10336 ≤ 2 ^ 64 ∧
    c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ A.toNat ∧
    ∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → T.toNat + lenOf s T + 10336 ≤ A.toNat
  receipt : limit = 0 ∨ ∃ R : AccountView, rd.toNat = R.toNat + 88 ∧
    c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ R.toNat ∧ R.toNat + 96 ≤ 2 ^ 64 ∧
    (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → R.toNat + 96 ≤ T.toNat) ∧
    (∀ A ∈ a :: rest, A.toNat + 10336 ≤ R.toNat ∨ R.toNat + 96 ≤ A.toNat)

/-- **No byte a claim's next NFT needs is its count of the buyer's**: every byte of the claim's fixed
accounts' entries, the drop's, and the new assets' still to mint, is past the buyer's entry and, on a
drop with a limit, not one of the 8 bytes at `rd`. -/
theorem Geo.rd {s : SvmState} {c : ClaimAccounts} {sp : Splits} {a : AccountView}
    {rest : List AccountView} {rd : Ptr} {limit : UInt64} (G : Geo s c sp a rest rd limit)
    (x : UInt64)
    (hx : (∃ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
        sp.t4], A.toNat ≤ x.toNat ∧ x.toNat < A.toNat + 88) ∨
      (c.collection.toNat ≤ x.toNat ∧ x.toNat < c.collection.toNat + lenOf s c.collection + 10336) ∨
      (c.drop.toNat ≤ x.toNat ∧ x.toNat < c.drop.toNat + 10896) ∨
      (∃ A ∈ a :: rest, A.toNat ≤ x.toNat ∧ x.toNat < A.toNat + 88)) :
    c.buyer.toNat ≤ x.toNat ∧ (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) := by
  have L := G.layout
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 m2 m3 m4
  have hrest := G.after
  have hb : c.buyer.toNat ≤ x.toNat := by
    rcases hx with ⟨A, hA, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨A, hA, h1, -⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (clear m2 m3 m4; omega) | (clear l3 m3 m4; omega) | (clear l3 m2 m4; omega) | (clear l3 m2 m3; omega)
    · clear l3 m2 m3 m4; omega
    · clear l3 m2 m3 m4; omega
    · simp only [List.mem_cons] at hA
      rcases hA with rfl | hA
      · clear l3 m2 m3 m4; omega
      · have := (hrest A hA).1; clear l3 m2 m3 m4; omega
  refine ⟨hb, ?_⟩
  rcases G.receipt with h0 | ⟨R, e, r1, r2, r3, r4⟩
  · exact Or.inl h0
  right
  rcases hx with ⟨A, hA, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨A, hA, h1, h2⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · clear l3 m2 m3 m4; omega
    · clear l3 m2 m3 m4; omega
    · clear m2 m3 m4; omega
    · clear l3 m2 m3 m4; omega
    · clear l3 m2 m3 m4; omega
    · clear l3 m2 m3 m4; omega
    · by_cases hb2 : sp.t2.toNat = c.buyer.toNat
      · clear l3 m2 m3 m4; omega
      · have := r3 sp.t2 (by simp) hb2; clear l3 m2 m3 m4; omega
    · by_cases hb2 : sp.t3.toNat = c.buyer.toNat
      · clear l3 m2 m3 m4; omega
      · have := r3 sp.t3 (by simp) hb2; clear l3 m2 m3 m4; omega
    · by_cases hb2 : sp.t4.toNat = c.buyer.toNat
      · clear l3 m2 m3 m4; omega
      · have := r3 sp.t4 (by simp) hb2; clear l3 m2 m3 m4; omega
  · clear l3 m2 m3 m4; omega
  · clear l3 m2 m3 m4; omega
  · have := r4 A hA; clear l3 m2 m3 m4; omega

/-- **And every byte the NFTs after the next one need is clear of all the next one writes**: of the
balances its payments and sweep move, of its asset's entry past its address, of the collection's two
counts, of the drop's two counts, and, on a drop with a limit, of the buyer's count. Of the drop's
entry too, but for its two counts. -/
theorem Geo.off {s : SvmState} {c : ClaimAccounts} {sp : Splits} {a : AccountView}
    {rest : List AccountView} {rd : Ptr} {limit : UInt64} (G : Geo s c sp a rest rd limit)
    (x : UInt64)
    (hx : Watched s c sp rest x ∨ (c.drop.toNat ≤ x.toNat ∧ x.toNat < c.drop.toNat + 10896 ∧
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat))) :
    Off6 { c with asset := a } sp x ∧ (x.toNat < a.toNat + 40 ∨ a.toNat + 10336 ≤ x.toNat) ∧
      (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) ∧
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) := by
  have L := G.layout
  have hcw := G.fits.counts_within (by
    have := L.sysAfter; have := L.coreProg; have := L.top; dsimp only at *; omega)
  have hoe := L.off_entry
  have hop := L.off_payee
  have hoc := L.off_coll
  have hod := L.off_drop
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 m2 m3 m4 hoe hop hoc hod
  have hrest := G.after
  rcases hx with (⟨A, hA, h1, h2, h3⟩ | ⟨A, hA, h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hoe _ (by simp) x h1 h2 h3, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega,
        by clear l3 m2 m3 m4; omega⟩
    · exact ⟨hoe _ (by simp) x h1 h2 h3, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega,
        by clear l3 m2 m3 m4; omega⟩
    · exact ⟨hop _ (by simp) x h1 h2 h3, by clear m2 m3 m4; omega, by clear m2 m3 m4; omega,
        by clear m2 m3 m4; omega⟩
    · exact ⟨hoe _ (by simp) x h1 h2 h3, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega,
        by clear l3 m2 m3 m4; omega⟩
    · exact ⟨hoe _ (by simp) x h1 h2 h3, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega,
        by clear l3 m2 m3 m4; omega⟩
    · exact ⟨hoe _ (by simp) x h1 h2 h3, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega,
        by clear l3 m2 m3 m4; omega⟩
    · exact ⟨hop _ (by simp) x h1 h2 h3, by clear l3 m3 m4; omega, by clear l3 m3 m4; omega,
        by clear l3 m3 m4; omega⟩
    · exact ⟨hop _ (by simp) x h1 h2 h3, by clear l3 m2 m4; omega, by clear l3 m2 m4; omega,
        by clear l3 m2 m4; omega⟩
    · exact ⟨hop _ (by simp) x h1 h2 h3, by clear l3 m2 m3; omega, by clear l3 m2 m3; omega,
        by clear l3 m2 m3; omega⟩
  · obtain ⟨g1, g2, g3, g4⟩ := hrest A hA
    have g42 := g4 sp.t2 (by simp)
    have g43 := g4 sp.t3 (by simp)
    have g44 := g4 sp.t4 (by simp)
    clear g4
    unfold Off6
    dsimp only
    exact ⟨⟨by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega, by clear m2 m3 m4; omega,
      by clear l3 m3 m4; omega, by clear l3 m2 m4; omega, by clear l3 m2 m3; omega,
      by clear l3 m2 m3 m4; omega⟩, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega,
      by clear l3 m2 m3 m4; omega⟩
  · exact ⟨hoc x h1 h2, by clear l3 m2 m3 m4; omega, h3, by clear l3 m2 m3 m4; omega⟩
  · exact ⟨hod x h1 h2, by clear l3 m2 m3 m4; omega, by clear l3 m2 m3 m4; omega, h3⟩

/-- A watched byte is past the buyer's entry and, on a drop with a limit, not the buyer's count. -/
theorem Geo.watched {s : SvmState} {c : ClaimAccounts} {sp : Splits} {a : AccountView}
    {rest : List AccountView} {rd : Ptr} {limit : UInt64} (G : Geo s c sp a rest rd limit)
    {x : UInt64} (hx : Watched s c sp (a :: rest) x) :
    c.buyer.toNat ≤ x.toNat ∧ (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) := by
  refine G.rd x ?_
  rcases hx with ⟨A, hA, h1, h2, -⟩ | ⟨A, hA, h1, h2⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨A, hA, h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr ⟨A, hA, h1, h2⟩))
  · exact Or.inr (Or.inl ⟨h1, h2⟩)

/-- The length of `A`'s data is the same in two states the same on its 8 bytes. -/
theorem len_eq {s t : SvmState} {A : UInt64} (hA : A.toNat + 88 ≤ 2 ^ 64)
    (h : ∀ y : UInt64, A.toNat + 80 ≤ y.toNat → y.toNat < A.toNat + 88 → t.mem y = s.mem y) :
    t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
  readU64_congr (by show (A + 80).toNat + 8 ≤ _; aw) fun y h1 h2 =>
    h y (by revert h1; show (A + 80).toNat ≤ _ → _; aw) (by revert h2; show _ < (A + 80).toNat + 8 → _; aw)

set_option maxHeartbeats 4000000 in
/-- **Before the next NFT, the world is still as a claim needs it.** From `Along` in `u`, and a state
`t` that is `u` past the buyer's entry but for the buyer's count: the accounts are laid out as a
claim's are with the next new asset `a` as the asset, the world is as a claim needs it (`Good`), the
drop's prefixes fit, the buyer holds `bal`, and the treasuries, the asset's lamports and the drop's
shares and prefixes are where `Along` and `s` have them. -/
theorem along_good {s u t : SvmState} {c : ClaimAccounts} {sp : Splits} {price : UInt64}
    {a : AccountView} {rest : List AccountView} {j bal : Nat} {rd : Ptr} {limit : UInt64}
    (G : Geo s c sp a rest rd limit) (W : Good s { c with asset := a })
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hA : Along s u c sp price (a :: rest) j bal)
    (ht : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) → t.mem x = u.mem x)
    (hcnt : (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j < 4294967295 ∧
      (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j < 4294967295) :
    Layout t { c with asset := a } sp ∧ Good t { c with asset := a } ∧
      Lengths t (AccountView.dataPtr c.drop) ∧
      (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat = bal ∧
      t.readU64 (a + ABI.accLamportsOffset) = s.readU64 (a + ABI.accLamportsOffset) ∧
      (∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4],
        t.readU64 (T + ABI.accLamportsOffset) = u.readU64 (T + ABI.accLamportsOffset) ∧
        t.mem (T + ABI.accIsWritableOffset) = s.mem (T + ABI.accIsWritableOffset)) ∧
      (∀ k : UInt64, k.toNat < 4 → t.readU8 (AccountView.dataPtr c.drop + (offShares + k))
        = s.readU8 (AccountView.dataPtr c.drop + (offShares + k))) ∧
      t.readU8 (AccountView.dataPtr c.drop + offNameLen)
        = s.readU8 (AccountView.dataPtr c.drop + offNameLen) ∧
      t.readU8 (AccountView.dataPtr c.drop + offUriLen)
        = s.readU8 (AccountView.dataPtr c.drop + offUriLen) ∧
      t.readU8 (AccountView.dataPtr c.drop + offCards)
        = s.readU8 (AccountView.dataPtr c.drop + offCards) ∧
      collCounts t (AccountView.dataPtr c.collection) = collCounts s (AccountView.dataPtr c.collection) ∧
      (t.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
        = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j ∧
      (t.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
        = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j := by
  have L := G.layout
  have L' := L
  have hcw := G.fits.counts_within (by
    have := L.sysAfter; have := L.coreProg; have := L.top; dsimp only at *; omega)
  have l9 := L.sysAfter
  have l6 := L.sysProg
  have hsix := Layout.six L
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L'
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 m2 m3 m4 hsix
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- `t` is `s` on the watched bytes, and on the drop's but for its counts
  have tw : ∀ x : UInt64, Watched s c sp (a :: rest) x → t.mem x = s.mem x := fun x hx =>
    (ht x (G.watched hx).1 (G.watched hx).2).trans (hA.frame x hx)
  have td : ∀ x : UInt64, c.drop.toNat ≤ x.toNat → x.toNat < c.drop.toNat + 10896 →
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) → t.mem x = s.mem x :=
    fun x h1 h2 h3 => (ht x (G.rd x (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))).1
      (G.rd x (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))).2).trans (hA.drop x h1 h2 h3)
  have tu : ∀ x : UInt64, (∃ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg,
      sp.t2, sp.t3, sp.t4], A.toNat ≤ x.toNat ∧ x.toNat < A.toNat + 88) ∨
      (c.collection.toNat ≤ x.toNat ∧ x.toNat < c.collection.toNat + lenOf s c.collection + 10336) →
      t.mem x = u.mem x := fun x hx => by
    have g := G.rd x (by rcases hx with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    exact ht x g.1 g.2
  -- the fixed accounts' entries but for their lamports, the new asset's entry, and the collection
  have wF : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4], ∀ x : UInt64, A.toNat ≤ x.toNat → x.toNat < A.toNat + 88 →
      (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x :=
    fun A hA x h1 h2 h3 => tw x (Or.inl ⟨A, hA, h1, h2, h3⟩)
  have wA : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → t.mem x = s.mem x :=
    fun x h1 h2 => tw x (Or.inr (Or.inl ⟨a, List.mem_cons_self .., h1, h2⟩))
  have wC : ∀ x : UInt64, c.collection.toNat ≤ x.toNat →
      x.toNat < c.collection.toNat + lenOf s c.collection + 10336 →
      (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) → t.mem x = s.mem x :=
    fun x h1 h2 h3 => tw x (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  have bF : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4], A.toNat + 88 ≤ 2 ^ 64 := by
    intro A hA
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (clear m2 m3 m4; omega) | (clear l3 m3 m4; omega) | (clear l3 m2 m4; omega) | (clear l3 m2 m3; omega)
  have hA88 : a.toNat + 88 ≤ 2 ^ 64 := by have := L.asset_fits; dsimp only at this; omega
  -- the lengths
  have lF : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4], t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    fun A hA => len_eq (bF A hA) fun y h1 h2 => wF A hA y (by omega) h2 (Or.inr h1)
  have lA : t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) :=
    len_eq hA88 fun y h1 h2 => wA y (by omega) h2
  have Lt : Layout t { c with asset := a } sp := G.layout.of_lens fun A hA => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lF c.buyer (by simp)
    · exact lF c.auth (by simp)
    · exact lF c.treasury (by simp)
    · exact lF c.collection (by simp)
    · exact lA
    · exact lF c.sysProg (by simp)
    · exact lF c.coreProg (by simp)
    · exact lF sp.t2 (by simp)
    · exact lF sp.t3 (by simp)
    · exact lF sp.t4 (by simp)
  -- the collection, and its counts
  have Wfits : CollectionFits s c.collection := W.fits
  obtain ⟨hfitsT, hccT⟩ := CollectionFits.of_frame (t := t) Wfits (by omega)
    fun x h1 h2 h3 => wC x (by omega) (by omega) h3
  have tC : ∀ k : UInt64, k.toNat ≤ 4 → t.readU32 (collCounts s (AccountView.dataPtr c.collection) + k)
      = u.readU32 (collCounts s (AccountView.dataPtr c.collection) + k) := fun k hk =>
    readU32_congr (by have := k.toNat_lt; aw) fun x h1 h2 =>
      tu x (Or.inr ⟨by revert h1; have := k.toNat_lt; aw, by revert h2; have := k.toNat_lt; aw⟩)
  have e0 : collCounts s (AccountView.dataPtr c.collection) + 0
      = collCounts s (AccountView.dataPtr c.collection) := UInt64.add_zero _
  have cm : (t.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat
      = (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j := by
    have := tC 0 (by decide); rw [e0] at this; rw [this]; exact hA.minted
  have ch : (t.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
      = (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j := by
    rw [tC 4 (by decide)]; exact hA.held
  -- keys
  have hkey : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4], ∀ x : UInt64, (A + 8).toNat ≤ x.toNat → x.toNat < (A + 8).toNat + 32 →
      t.mem x = s.mem x := by
    intro A hA x h1 h2
    have hb := bF A hA
    have e : (A + 8).toNat = A.toNat + 8 := by aw
    rw [e] at h1 h2
    exact wF A hA x (by omega) (by omega) (Or.inl (by omega))
  have hkeyA : ∀ x : UInt64, (a + 8).toNat ≤ x.toNat → x.toNat < (a + 8).toNat + 32 →
      t.mem x = s.mem x := by
    intro x h1 h2
    have e : (a + 8).toNat = a.toNat + 8 := by aw
    rw [e] at h1 h2
    exact wA x (by omega) (by omega)
  have W' : Good t { c with asset := a } := by
    obtain ⟨wsys, wcore, wb, wa, wc, ⟨wn1, wn2⟩, wcc, wk, wau, -, ⟨wcnt1, wcnt2⟩, d01, d03, d13, d23⟩ := W
    dsimp only at wsys wcore wb wa wc wn1 wn2 wcc wk wau d01 d03 d13 d23
    have hcB := hkey c.buyer (by simp)
    have hcA := hkey c.auth (by simp)
    have hcC := hkey c.collection (by simp)
    have hbB := bF c.buyer (by simp)
    have hbA := bF c.auth (by simp)
    have hbC := bF c.collection (by simp)
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, hfitsT, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      try dsimp only
    · exact isSystem_of_frame wsys (by have := bF c.sysProg (by simp); omega)
        fun x h1 h2 => wF c.sysProg (by simp) x (by omega) (by omega) (Or.inl (by omega))
    · exact isCore_of_frame wcore (by have := bF c.coreProg (by simp); omega)
        fun x h1 h2 => wF c.coreProg (by simp) x (by omega) (by omega) (Or.inl (by omega))
    · show t.mem _ ≠ 0
      rw [wF c.buyer (by simp) _ (by aw) (by aw) (Or.inl (by aw))]; exact wb
    · show t.mem _ ≠ 0
      rw [wA _ (by aw) (by aw)]; exact wa
    · show t.mem _ ≠ 0
      rw [wF c.collection (by simp) _ (by aw) (by aw) (Or.inl (by aw))]; exact wc
    · rw [lA]; exact wn1
    · exact isSystem_congr (s := t) (t := s) (p := a + 40) (by aw)
        (fun x h1 h2 => (wA x (by revert h1; aw) (by revert h2; aw)).symm) wn2
    · exact isCore_of_bytes (s := t) (t := s) (p := c.collection + 40) (q := c.collection + 40)
        (fun i hi => wF c.collection (by simp) _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
          (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
          (Or.inl (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw))) wcc
    · show t.mem (c.collection + 88) = 5
      rw [wC _ (by aw) (by aw) (Or.inl (by aw))]; exact wk
    · exact (sameKey_congr (p := c.auth + 8) (q := c.collection + 88 + 1) (by aw) (by aw)
        (hkey c.auth (by simp))
        (fun x h1 h2 => wC x (by revert h1; aw) (by revert h1 h2; aw) (Or.inl (by revert h2; aw)))).mpr
        wau
    · rw [hccT]; intro e; rw [e] at cm
      have : (4294967295 : UInt32).toNat = 4294967295 := rfl
      omega
    · rw [hccT]; intro e; rw [e] at ch
      have : (4294967295 : UInt32).toNat = 4294967295 := rfl
      omega
    · exact fun hk => d01 ((sameKey_congr (p := a + 8) (q := c.collection + 8) (by aw) (by aw)
        hkeyA hcC).mp hk)
    · exact fun hk => d03 ((sameKey_congr (p := a + 8) (q := c.buyer + 8) (by aw) (by aw)
        hkeyA hcB).mp hk)
    · exact fun hk => d13 ((sameKey_congr (p := c.collection + 8) (q := c.buyer + 8) (by aw) (by aw)
        hcC hcB).mp hk)
    · exact fun hk => d23 ((sameKey_congr (p := c.auth + 8) (q := c.buyer + 8) (by aw) (by aw)
        hcA hcB).mp hk)
  have e9 : (AccountView.dataPtr c.drop + offNameLen).toNat = c.drop.toNat + 97 := by
    show (c.drop + 88 + 9).toNat = _; aw
  have e10 : (AccountView.dataPtr c.drop + offUriLen).toNat = c.drop.toNat + 98 := by
    show (c.drop + 88 + 10).toNat = _; aw
  have r9 : t.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := td _ (by omega) (by omega) (by omega)
  have r10 : t.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := td _ (by omega) (by omega) (by omega)
  have e554 : (AccountView.dataPtr c.drop + offCards).toNat = c.drop.toNat + 642 := by
    show (c.drop + 88 + 554).toNat = _; aw
  have r554 : t.readU8 (AccountView.dataPtr c.drop + offCards)
      = s.readU8 (AccountView.dataPtr c.drop + offCards) := td _ (by omega) (by omega) (by omega)
  have sub : ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4],
      T ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3, sp.t4] := by
    intro T hT
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT ⊢
    rcases hT with h | h | h | h <;> simp [h]
  refine ⟨Lt, W', hl.of_frame r9 r10, ?_, ?_, ?_, ?_, r9, r10, r554, hccT, cm, ch⟩
  · rw [← hA.buyer]
    have hbB := bF c.buyer (by simp)
    exact congrArg UInt64.toNat (lamports_congr (by omega) fun x h1 h2 =>
      tu x (Or.inl ⟨c.buyer, by simp, by omega, by omega⟩))
  · exact lamports_congr (by omega) fun x h1 h2 => wA x (by omega) (by omega)
  · intro T hT
    have hb := bF T (sub T hT)
    refine ⟨lamports_congr (by omega) fun x h1 h2 => tu x (Or.inl ⟨T, sub T hT, by omega, by omega⟩),
      ?_⟩
    exact wF T (sub T hT) _ (by aw) (by aw) (Or.inl (by aw))
  · intro k hk
    exact td _ (by show _ ≤ (c.drop + 88 + (448 + k)).toNat; aw)
      (by show (c.drop + 88 + (448 + k)).toNat < _; aw)
      (Or.inr (by show _ ≤ (c.drop + 88 + (448 + k)).toNat; aw))

/-- The buyer's count, on a drop with a limit, is clear of every balance the next NFT's payments and
sweep move, of the next asset's entry and of the collection's counts. -/
theorem Geo.rd_clear {s : SvmState} {c : ClaimAccounts} {sp : Splits} {a : AccountView}
    {rest : List AccountView} {rd : Ptr} {limit : UInt64} (G : Geo s c sp a rest rd limit)
    (hl0 : limit ≠ 0) (x : UInt64) (h1 : rd.toNat ≤ x.toNat) (h2 : x.toNat < rd.toNat + 8) :
    Off6 { c with asset := a } sp x ∧ (x.toNat < a.toNat + 40 ∨ a.toNat + 10336 ≤ x.toNat) ∧
      (x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat ∨
        (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 ≤ x.toNat) ∧
      (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) := by
  have L := G.layout
  have hcw := G.fits.counts_within (by
    have := L.sysAfter; have := L.coreProg; have := L.top; dsimp only at *; omega)
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 m2 m3 m4
  rcases G.receipt with h0 | ⟨R, e, r1, r2, r3, r4⟩
  · exact absurd h0 hl0
  have ra := r4 a (List.mem_cons_self ..)
  have q2 : sp.t2.toNat = c.buyer.toNat ∨ R.toNat + 96 ≤ sp.t2.toNat := by
    by_cases h : sp.t2.toNat = c.buyer.toNat
    · exact Or.inl h
    · exact Or.inr (r3 sp.t2 (by simp) h)
  have q3 : sp.t3.toNat = c.buyer.toNat ∨ R.toNat + 96 ≤ sp.t3.toNat := by
    by_cases h : sp.t3.toNat = c.buyer.toNat
    · exact Or.inl h
    · exact Or.inr (r3 sp.t3 (by simp) h)
  have q4 : sp.t4.toNat = c.buyer.toNat ∨ R.toNat + 96 ≤ sp.t4.toNat := by
    by_cases h : sp.t4.toNat = c.buyer.toNat
    · exact Or.inl h
    · exact Or.inr (r3 sp.t4 (by simp) h)
  clear r3 r4 m2 m3 m4
  unfold Off6
  dsimp only
  exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega,
    by omega⟩

set_option maxHeartbeats 4000000 in
/-- **One NFT more keeps `Along`**: from a state `u` where it holds with the new asset `a` next, a
state `t` that is `u` past the buyer's entry but for the buyer's count, `payAndMint` at `a` from `t`
to `u1`, and `u'` that is `u1` but for the drop's two counts and the buyer's count: it holds in `u'`
of the assets after `a`, one NFT more made, and the buyer holding `bal'`, what it held and what was at
`a`'s address, less what it paid the treasuries and Core. -/
theorem along_after {r : UInt64} {s u t u1 u' : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures}
    {number price : UInt64} {a : AccountView} {rest : List AccountView} {j bal bal' : Nat}
    {rd : Ptr} {limit : UInt64}
    (hpp : pp.count = 0)
    (G : Geo s c sp a rest rd limit) (W : Good s { c with asset := a })
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hsm : SystemModelled s) (hcm : CoreModelled r s)
    (hA : Along s u c sp price (a :: rest) j bal)
    (ht : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) → t.mem x = u.mem x)
    (hth : t.cpiHandler = u.cpiHandler) (htsp : t.stackSp = u.stackSp)
    (hcnt : (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j < 4294967295 ∧
      (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j < 4294967295)
    (hpm : payAndMint { c with asset := a } sp pp number price t = .ok () u1)
    (hu' : ∀ x : UInt64, (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) → u'.mem x = u1.mem x)
    (hu'h : u'.cpiHandler = u1.cpiHandler) (hu'sp : u'.stackSp = u1.stackSp)
    (hbal : bal' + paidAll s c sp price
        + (CoreModel.rent r (75
            + ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
              + (decimal number.toNat).length)
            + (VerifyFrame.mintUri s (AccountView.dataPtr c.drop) number).length).toUInt64 + CoreModel.assetFee).toNat
        = bal + (s.readU64 (a + ABI.accLamportsOffset)).toNat) :
    Along s u' c sp price rest (j + 1) bal' ∧ (limit ≠ 0 → u1.readU64 rd = t.readU64 rd) := by
  obtain ⟨Lt, Wt, hlt, hbt, hat, hTt, hsh, hnl, hul, hcd, hcc, cm, ch⟩ := along_good G W hl hA ht hcnt
  have hroom := hA.room
  simp only [List.length_cons] at hroom
  have hroomT : 1880 ≤ t.stackSp.toNat := by rw [htsp]; omega
  have hstkT : t.stackSp.toNat ≤ c.buyer.toNat := by rw [htsp]; exact hA.stack
  obtain ⟨mh, ms1, ms2, mfr, mb, m1, m2, m3, m4, mc1, mc2⟩ :=
    payAndMint_made (hpp := hpp) (r := r) hpm Lt hroomT hstkT hlt (hsm.of_handler (hth.trans hA.handler))
      (hcm.of_handler (hth.trans hA.handler)) Wt
  dsimp only at mfr mb m1 m2 m3 m4 mc1 mc2
  rw [hcc] at mfr mc1 mc2
  obtain ⟨er, e1, e2, e3⟩ := amounts_of_shares (s := s) (t := t) (d := AccountView.dataPtr c.drop)
    price hsh
  have epa : paidAll t { c with asset := a } sp price = paidAll s c sp price := by
    show paidAll t c sp price = _
    unfold paidAll; rw [er, e1, e2, e3]
  rw [epa, hnl, mintUri_length, hul, hcd, ← mintUri_length, hbt, hat] at mb
  rw [er] at m1
  rw [e1] at m2
  rw [e2] at m3
  rw [e3] at m4
  -- where things are
  have L := G.layout
  have hcw := G.fits.counts_within (by
    have := L.sysAfter; have := L.coreProg; have := L.top; dsimp only at *; omega)
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2', m3', m4', -⟩ := L
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 m2' m3' m4'
  -- a byte of a fixed account's entry, which no write after the call touches
  have hF : ∀ A ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
      sp.t4], ∀ x : UInt64, A.toNat ≤ x.toNat → x.toNat < A.toNat + 88 →
      u'.mem x = u1.mem x ∧ t.mem x = u.mem x := by
    intro A hA x h1 h2
    have g := G.rd x (Or.inl ⟨A, hA, h1, h2⟩)
    have hd : x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (clear m2' m3' m4'; omega) | (clear l3 m3' m4'; omega) | (clear l3 m2' m4'; omega) | (clear l3 m2' m3'; omega)
    exact ⟨hu' x hd g.2, ht x g.1 g.2⟩
  have hbF : ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A.toNat + 80 ≤ 2 ^ 64 := by
    intro A hA
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl <;>
      first | (clear m2' m3' m4'; omega) | (clear l3 m3' m4'; omega) | (clear l3 m2' m4'; omega) | (clear l3 m2' m3'; omega)
  have lamT : ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4],
      u'.readU64 (T + ABI.accLamportsOffset) = u1.readU64 (T + ABI.accLamportsOffset) := by
    intro T hT
    have hT' : T ∈ [c.buyer, c.auth, c.treasury, c.collection, c.sysProg, c.coreProg, sp.t2, sp.t3,
        sp.t4] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT ⊢
      rcases hT with h | h | h | h <;> simp [h]
    exact lamports_congr (hbF T hT) fun x h1 h2 => (hF T hT' x (by omega) (by omega)).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨o, ha, hc, hd⟩ := G.off x (Or.inl hx)
    have g := G.watched hx.tail
    rw [hu' x hd g.2, mfr x o ha hc, ht x g.1 g.2]
    exact hA.frame x hx.tail
  · intro x h1 h2 h3
    obtain ⟨o, ha, hc, hd⟩ := G.off x (Or.inr ⟨h1, h2, h3⟩)
    have g := G.rd x (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    rw [hu' x hd g.2, mfr x o ha hc, ht x g.1 g.2]
    exact hA.drop x h1 h2 h3
  · exact hu'h.trans (mh.trans (hth.trans hA.handler))
  · have htsp' := congrArg UInt64.toNat htsp
    rw [hu'sp]; omega
  · have htsp' := congrArg UInt64.toNat htsp
    rw [hu'sp]; omega
  · have hcc' : ∀ x : UInt64, (collCounts s (AccountView.dataPtr c.collection)).toNat ≤ x.toNat →
        x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 →
        u'.mem x = u1.mem x := fun x h1 h2 => by
      have g := G.rd x (Or.inr (Or.inl ⟨by omega, by omega⟩))
      exact hu' x (by clear l3 m2' m3' m4'; omega) g.2
    rw [readU32_congr (by omega) fun x h1 h2 => hcc' x h1 (by omega), mc1, cm]
    omega
  · have hcc' : ∀ x : UInt64, (collCounts s (AccountView.dataPtr c.collection)).toNat ≤ x.toNat →
        x.toNat < (collCounts s (AccountView.dataPtr c.collection)).toNat + 8 →
        u'.mem x = u1.mem x := fun x h1 h2 => by
      have g := G.rd x (Or.inr (Or.inl ⟨by omega, by omega⟩))
      exact hu' x (by clear l3 m2' m3' m4'; omega) g.2
    rw [readU32_congr (by aw) fun x h1 h2 => hcc' x (by revert h1; aw) (by revert h2; aw), mc2, ch]
    omega
  · have eb : u'.readU64 (c.buyer + ABI.accLamportsOffset)
        = u1.readU64 (c.buyer + ABI.accLamportsOffset) :=
      lamports_congr (by omega) fun x h1 h2 => (hF c.buyer (by simp) x (by omega) (by omega)).1
    rw [eb]
    omega
  · intro hne
    rw [lamT c.treasury (by simp), m1 hne, (hTt c.treasury (by simp)).1, hA.t1 hne, Nat.succ_mul]
    omega
  · intro hne
    rw [lamT sp.t2 (by simp), m2 hne, (hTt sp.t2 (by simp)).1, hA.t2 hne, Nat.succ_mul]
    omega
  · intro hne
    rw [lamT sp.t3 (by simp), m3 hne, (hTt sp.t3 (by simp)).1, hA.t3 hne, Nat.succ_mul]
    omega
  · intro hne
    rw [lamT sp.t4 (by simp), m4 hne, (hTt sp.t4 (by simp)).1, hA.t4 hne, Nat.succ_mul]
    omega
  · intro hl0
    have hr8 : rd.toNat + 8 ≤ 2 ^ 64 := by
      rcases G.receipt with h0 | ⟨R, e, -, r2, -⟩
      · exact absurd h0 hl0
      · omega
    exact readU64_congr hr8 fun x h1 h2 => by
      obtain ⟨o, ha, hc, -⟩ := G.rd_clear hl0 x h1 h2
      exact mfr x o ha hc

/-- `receiptStep` passes on a count below the limit, and counts one more. -/
theorem receiptStep_goes {count limit : UInt64} (s : SvmState) (h : count.toNat < limit.toNat) :
    receiptStep count limit s = .ok (count + 1) s := by
  unfold receiptStep
  exact ok_bind (require_true _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h))) rfl

/-- What `Ready` says the `j`th NFT costs is what `payAndMint` asks of the buyer for it, when its number
is the `j`th's, one more than the drop had minted and `j` more. -/
theorem mintCost_eq {pp : Pictures} {ds : List UInt64} (hpp : pp.count = 0) (r : UInt64)
    (s : SvmState) (c : ClaimAccounts) (j : Nat) (number : UInt64)
    (hn : number.toNat = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + j) :
    Ready.mintCost r s c pp ds j = (128 + (75
        + ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat + (decimal number.toNat).length)
        + (VerifyFrame.mintUri s (AccountView.dataPtr c.drop) number).length)) * r.toNat
        + CoreModel.assetFee.toNat := by
  have hnum : Ready.numberOf s c j = number.toNat := by unfold Ready.numberOf; omega
  unfold Ready.mintCost Ready.assetSize Ready.cardsOf
  rw [if_pos (by simp [hpp]), hnum, digitsUpTo_eq 19 _ (Nat.lt_trans number.toNat_lt (by decide)),
    mintUri_length]
  by_cases hc : (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 = 0
  · rw [if_pos (by simp [hc]), if_pos hc]
  · rw [if_neg (by simp [hc]), if_neg hc]

set_option maxHeartbeats 4000000 in
/-- **One more NFT goes through**, with both models, from a state `u` where `Along` holds with the new
asset `a` next: when the program's `claimStep` passes on the drop's counts in `u`, the wallet's limit
allows one more, the collection's counts are not full, no treasury's balance passes 64 bits, and the
buyer holds the price and, with what is at `a`'s address, the price and the NFT's cost. Then
`mintOneMore` at `a` goes through, to a state where `Along` holds of the assets after it, one NFT more
made, the buyer holding what it held and what was at `a`'s address less the price and the cost; the
drop's counts are `claimStep`'s, and the buyer's count, on a drop with a limit, one more. -/
theorem mintOneMore_goes {r : UInt64} {s u s0 : SvmState} {c : ClaimAccounts} {sp : Splits}
    {cap limit : UInt64} {rd : Ptr} {a : AccountView} {rest : List AccountView} {j bal : Nat}
    {m' col' : UInt64}
    (hpp : pp.count = 0)
    (G : Geo s c sp a rest rd limit) (W : Good s { c with asset := a })
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hsm : SystemModelled s) (hcm : CoreModelled r s)
    (hTw : Ready.treasuriesAreWritable s c sp = true)
    (hA : Along s u c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) (a :: rest) j bal)
    (hm : (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
      = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + j)
    (hcs : claimStep (u.readU64 (AccountView.dataPtr c.drop + offMinted)) cap
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
      (u.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (m', col') s0)
    (hrc : limit ≠ 0 → (u.readU64 rd).toNat + 1 ≤ limit.toNat)
    (hcnt : (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j < 4294967295 ∧
      (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j < 4294967295)
    (hov : ∀ p ∈ Ready.payees s c sp,
      Ready.lamports s p.1 + (j + 1) * Ready.paidTo c p.1 p.2 < 2 ^ 64)
    (hp : Ready.paid s c sp ≤ bal)
    (hr : Ready.paid s c sp + Ready.mintCost r s c pp ds j ≤ bal + Ready.lamports s a)
    (hf : bal + Ready.lamports s a - Ready.paid s c sp < 2 ^ 64) :
    ∃ u', mintOneMore c sp pp a rd (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) cap limit u
        = .ok () u' ∧
      Along s u' c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) rest (j + 1)
        (bal + Ready.lamports s a - Ready.paid s c sp - Ready.mintCost r s c pp ds j) ∧
      u'.readU64 (AccountView.dataPtr c.drop + offMinted) = m' ∧
      u'.readU64 (AccountView.dataPtr c.drop + offCollected) = col' ∧
      (limit ≠ 0 → (u'.readU64 rd).toNat = (u.readU64 rd).toNat + 1) := by
  have hcsu := claimStep_any u hcs
  obtain ⟨-, hnum, -, -, -⟩ := claimStep_ok _ _ _ _ _ _ _ _ hcs
  rw [paid_eq] at hp hr hf
  unfold Ready.lamports at hr hf
  -- where things are
  have L := G.layout
  have l9 := L.sysAfter
  have l6 := L.sysProg
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 m2 m3 m4
  have hd := dataPtr_toNat (A := c.drop) (by clear l3 m2 m3 m4; omega)
  have hr8 : limit ≠ 0 → rd.toNat + 8 ≤ 2 ^ 64 := fun hl0 => by
    rcases G.receipt with h0 | ⟨R, e, -, r2, -⟩
    · exact absurd h0 hl0
    · omega
  have e0 : rd + 0 = rd := UInt64.add_zero rd
  -- the state the payment begins in: `u`, with the buyer's count one more on a drop with a limit
  obtain ⟨t, htdef⟩ : ∃ t : SvmState,
      t = if limit = 0 then u else u.writeU64 (rd + 0) (u.readU64 (rd + 0) + 1) := ⟨_, rfl⟩
  have ht : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
      (limit = 0 ∨ x.toNat < rd.toNat ∨ rd.toNat + 8 ≤ x.toNat) → t.mem x = u.mem x := by
    intro x _ hx
    by_cases hl0 : limit = 0
    · rw [htdef, if_pos hl0]
    · rw [htdef, if_neg hl0]
      rcases hx with h0 | hx
      · exact absurd h0 hl0
      · rw [e0]; exact writeU64_frame _ _ _ _ (hr8 hl0) hx
  have hth : t.cpiHandler = u.cpiHandler := by
    rw [htdef]; split <;> rfl
  have htsp : t.stackSp = u.stackSp := by
    rw [htdef]; split <;> rfl
  obtain ⟨Lt, Wt, hlt, hbt, hat, hTt, hsh, hnl, hul, hcd, -, -, -⟩ := along_good G W hl hA ht hcnt
  have hroom := hA.room
  simp only [List.length_cons] at hroom
  obtain ⟨er, e1, e2, e3⟩ := amounts_of_shares (s := s) (t := t) (d := AccountView.dataPtr c.drop)
    (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) hsh
  have epa : paidAll t { c with asset := a } sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
      = paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) := by
    show paidAll t c sp _ = _
    unfold paidAll; rw [er, e1, e2, e3]
  -- the treasuries, writable when paid and with room for all the NFTs' amounts
  unfold Ready.treasuriesAreWritable at hTw
  simp only [Ready.payees, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hTw
  simp only [Ready.payees, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hov
  obtain ⟨o1, o2, o3, o4⟩ := hov
  obtain ⟨w1, w2, w3, w4⟩ := hTw
  have wr : ∀ T : AccountView, T ∈ [c.treasury, sp.t2, sp.t3, sp.t4] → ∀ (amt : UInt64),
      (!Ready.isPaid c (T, amt) || Ready.writable s T) = true →
      (amt ≠ 0 → T ≠ c.buyer → Writable t T) := by
    intro T hT amt hw ha hne
    have hp : Ready.isPaid c (T, amt) = true := by simp [Ready.isPaid, ha, hne]
    rw [hp] at hw
    have hw' : Ready.writable s T = true := by simpa using hw
    show t.readU8 _ ≠ 0
    rw [show t.readU8 (T + ABI.accIsWritableOffset) = s.readU8 (T + ABI.accIsWritableOffset) from
      (hTt T hT).2]
    simpa [Ready.writable] using hw'
  have ov : ∀ T : AccountView, T ∈ [c.treasury, sp.t2, sp.t3, sp.t4] → ∀ amt : UInt64,
      (T ≠ c.buyer → (u.readU64 (T + ABI.accLamportsOffset)).toNat
        = (s.readU64 (T + ABI.accLamportsOffset)).toNat + j * amt.toNat) →
      Ready.lamports s T + (j + 1) * Ready.paidTo c T amt < 2 ^ 64 →
      T ≠ c.buyer → (t.readU64 (T + ABI.accLamportsOffset)).toNat + amt.toNat < 2 ^ 64 := by
    intro T hT amt hu hov hne
    rw [(hTt T hT).1, hu hne]
    unfold Ready.paidTo Ready.lamports at hov
    rw [if_neg hne, Nat.succ_mul] at hov
    omega
  -- the payment, the sweep and the minting
  have hmc := mintCost_eq (ds := ds) hpp r s c j m' (by omega)
  obtain ⟨u1, hpm⟩ := payAndMint_goes (hpp := hpp) (c := { c with asset := a }) (sp := sp) (number := m')
    (price := VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) (r := r) (b := t) (t := t)
    (hsm.of_handler (hth.trans hA.handler)) (hcm.of_handler (hth.trans hA.handler))
    (by rw [htsp]; omega) (by rw [htsp]; exact hA.stack) Lt (fun _ _ => rfl) Wt hlt
    (fun h1 h2 => ⟨wr c.treasury (by simp) _ w1 (by rw [er] at h1; exact h1) h2,
      by rw [er]; exact ov c.treasury (by simp) _ hA.t1 o1 h2⟩)
    (fun h1 h2 => ⟨wr sp.t2 (by simp) _ w2 (by rw [e1] at h1; exact h1) h2,
      by rw [e1]; exact ov sp.t2 (by simp) _ hA.t2 o2 h2⟩)
    (fun h1 h2 => ⟨wr sp.t3 (by simp) _ w3 (by rw [e2] at h1; exact h1) h2,
      by rw [e2]; exact ov sp.t3 (by simp) _ hA.t3 o3 h2⟩)
    (fun h1 h2 => ⟨wr sp.t4 (by simp) _ w4 (by rw [e3] at h1; exact h1) h2,
      by rw [e3]; exact ov sp.t4 (by simp) _ hA.t4 o4 h2⟩)
    (by rw [epa, hbt]; exact hp)
    (by rw [epa, hbt, hat]; exact hf)
    (by dsimp only; rw [epa, hbt, hat, hnl, mintUri_length, hul, hcd, ← mintUri_length, ← hmc]; exact hr)
  -- and the drop's two counts
  obtain ⟨u', hu'def⟩ : ∃ u' : SvmState, u' = (u1.writeU64 (AccountView.dataPtr c.drop + offMinted)
      m').writeU64 (AccountView.dataPtr c.drop + offCollected) col' := ⟨_, rfl⟩
  have hrun : mintOneMore c sp pp a rd (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) cap limit u
      = .ok () u' := by
    rw [hu'def]
    unfold mintOneMore
    refine ok_bind (a := u.readU64 (AccountView.dataPtr c.drop + offMinted)) (s1 := u) rfl ?_
    refine ok_bind (a := u.readU64 (AccountView.dataPtr c.drop + offCollected)) (s1 := u) rfl ?_
    refine ok_bind hcsu ?_
    dsimp only
    by_cases hl0 : limit = 0
    · have hb : (limit != 0) = false := by simp [hl0]
      rw [htdef, if_pos hl0] at hpm
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ok_bind hpm rfl
    · have hb : (limit != 0) = true := by simp [hl0]
      rw [htdef, if_neg hl0] at hpm
      simp only [hb, ↓reduceIte]
      refine ok_bind (a := u.readU64 (rd + 0)) (s1 := u) rfl ?_
      refine ok_bind (receiptStep_goes u (by rw [e0]; have := hrc hl0; omega)) ?_
      refine ok_bind (a := ()) (s1 := u.writeU64 (rd + 0) (u.readU64 (rd + 0) + 1)) rfl ?_
      exact ok_bind hpm rfl
  have hwr : ∀ x : UInt64, (x.toNat < c.drop.toNat + 120 ∨ c.drop.toNat + 136 ≤ x.toNat) →
      u'.mem x = u1.mem x := by
    intro x hx
    rw [hu'def, writeU64_frame _ _ _ _ (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)
        (by show _ < (c.drop + 88 + 40).toNat ∨ (c.drop + 88 + 40).toNat + 8 ≤ _; aw),
      writeU64_frame _ _ _ _ (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw)
        (by show _ < (c.drop + 88 + 32).toNat ∨ (c.drop + 88 + 32).toNat + 8 ≤ _; aw)]
  have hmc64 : (CoreModel.rent r (75
        + ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
          + (decimal m'.toNat).length)
        + (VerifyFrame.mintUri s (AccountView.dataPtr c.drop) m').length).toUInt64 + CoreModel.assetFee).toNat
      = Ready.mintCost r s c pp ds j := by
    have hn := hl.name
    have hu := hl.uri
    have hdec := VerifyNames.decimal_length m'.toNat_lt
    have hul' := mintUri_length_le s (AccountView.dataPtr c.drop) m'
    rw [hmc]
    exact cost_eq r _ (by omega) (by rw [← hmc]; omega)
  obtain ⟨hA', hrd'⟩ := along_after (hpp := hpp) (r := r) G W hl hsm hcm hA ht hth htsp hcnt hpm
    (fun x hx _ => hwr x hx) (by rw [hu'def]; rfl) (by rw [hu'def]; rfl)
    (bal' := bal + (s.readU64 (a + ABI.accLamportsOffset)).toNat
      - paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) - Ready.mintCost r s c pp ds j)
    (by rw [hmc64]; omega)
  refine ⟨u', hrun, hA', ?_, ?_, fun hl0 => ?_⟩
  · rw [hu'def, read_other_field _ _ _ _ _ (by omega) (by decide) (by decide) (by decide)]
    exact Bytes.readU64_writeU64_same _ _ _
  · rw [hu'def]; exact Bytes.readU64_writeU64_same _ _ _
  · have e1' : u'.readU64 rd = u1.readU64 rd :=
      readU64_congr (hr8 hl0) fun x h1 h2 => hwr x (by
        rcases G.receipt with h0 | ⟨R, e, r1, -⟩
        · exact absurd h0 hl0
        · clear l3 m2 m3 m4; omega)
    rw [e1', hrd' hl0, htdef, if_neg hl0, e0, Bytes.readU64_writeU64_same]
    have := hrc hl0
    have := limit.toNat_lt
    rw [UInt64.toNat_add]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    rw [h1n]
    exact Nat.mod_eq_of_lt (by omega)

/-- What a claim does after its first NFT, one `mintOneMore` at each of its other new assets, goes
through when those do (`LeanDrop.VerifyWrites.claimTail_mints`, the other way). -/
theorem claimTail_of_mints {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {ex : Extras} {receiptData : Ptr}
    {price cap limit more : UInt64} {s s' : SvmState}
    (h : Mints c sp pp receiptData price cap limit (extraList ex more) s s') :
    claimTail c sp pp ex receiptData price cap limit more s = .ok () s' := by
  unfold claimTail
  unfold extraList at h
  by_cases c1 : more ≥ 1
  · rw [if_pos c1]
    by_cases c2 : more ≥ 2
    · rw [if_pos c2]
      by_cases c3 : more ≥ 3
      · rw [if_pos c3]
        by_cases c4 : more ≥ 4
        · rw [if_pos c4]
          simp only [c4, ↓reduceIte] at h
          obtain _ | ⟨h2, h⟩ := h
          obtain _ | ⟨h3, h⟩ := h
          obtain _ | ⟨h4, h⟩ := h
          obtain _ | ⟨h5, h⟩ := h
          cases h
          exact ok_bind h2 (ok_bind h3 (ok_bind h4 h5))
        · rw [if_neg c4]
          simp only [c4, c3, ↓reduceIte] at h
          obtain _ | ⟨h2, h⟩ := h
          obtain _ | ⟨h3, h⟩ := h
          obtain _ | ⟨h4, h⟩ := h
          cases h
          exact ok_bind h2 (ok_bind h3 (ok_bind h4 rfl))
      · rw [if_neg c3]
        have c4 : ¬ more ≥ 4 := ge_lower (by decide) c3
        simp only [c4, c3, c2, ↓reduceIte] at h
        obtain _ | ⟨h2, h⟩ := h
        obtain _ | ⟨h3, h⟩ := h
        cases h
        exact ok_bind h2 (ok_bind h3 rfl)
    · rw [if_neg c2]
      have c3 : ¬ more ≥ 3 := ge_lower (by decide) c2
      have c4 : ¬ more ≥ 4 := ge_lower (by decide) c2
      simp only [c4, c3, c2, c1, ↓reduceIte] at h
      obtain _ | ⟨h2, h⟩ := h
      cases h
      exact ok_bind h2 rfl
  · rw [if_neg c1]
    have c2 : ¬ more ≥ 2 := ge_lower (by decide) c1
    have c3 : ¬ more ≥ 3 := ge_lower (by decide) c1
    have c4 : ¬ more ≥ 4 := ge_lower (by decide) c1
    simp only [c4, c3, c2, c1, ↓reduceIte] at h
    cases h
    rfl

/-- **The NFTs past the first go through, one after another**, with both models, from a state `u`
where `Along` holds of the new assets `rest` still to mint, `j` NFTs made: when, for each of them, the
program's `claimStep` passes (`Ready.stepsPass`), the wallet's limit and the collection's counts have
room, no treasury's balance passes 64 bits, and the buyer has the price and the cost
(`Ready.eachHasThePrice`, `Ready.eachHasTheRent`, `Ready.eachFits`). -/
theorem mints_go {r : UInt64} {s : SvmState} {c : ClaimAccounts} {sp : Splits} {rd : Ptr}
    {cap limit : UInt64} {xs : List AccountView}
    (hpp : pp.count = 0)
    (hsm : SystemModelled s) (hcm : CoreModelled r s) (hl : Lengths s (AccountView.dataPtr c.drop))
    (hTw : Ready.treasuriesAreWritable s c sp = true)
    (hG : ∀ (a : AccountView) (rest : List AccountView), (a :: rest) <:+ xs →
      Geo s c sp a rest rd limit)
    (hW : ∀ a ∈ xs, Good s { c with asset := a }) :
    ∀ (rest : List AccountView) (u : SvmState) (j bal : Nat), rest <:+ xs →
      Along s u c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) rest j bal →
      (u.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
        = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + j →
      Ready.stepsPass s cap (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) rest.length
        (u.readU64 (AccountView.dataPtr c.drop + offMinted))
        (u.readU64 (AccountView.dataPtr c.drop + offCollected)) = true →
      (limit ≠ 0 → (u.readU64 rd).toNat + rest.length ≤ limit.toNat) →
      (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + j + rest.length
        ≤ 4294967295 →
      (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat + j + rest.length
        ≤ 4294967295 →
      (∀ p ∈ Ready.payees s c sp,
        Ready.lamports s p.1 + (j + rest.length) * Ready.paidTo c p.1 p.2 < 2 ^ 64) →
      Ready.eachHasThePrice (Ready.paid s c sp) bal (Ready.costsFrom r s c pp ds j rest) = true →
      Ready.eachHasTheRent (Ready.paid s c sp) bal (Ready.costsFrom r s c pp ds j rest) = true →
      Ready.eachFits (Ready.paid s c sp) bal (Ready.costsFrom r s c pp ds j rest) = true →
      ∃ u', Mints c sp pp rd (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) cap limit rest u u' := by
  intro rest
  induction rest with
  | nil => intro u _ _ _ _ _ _ _ _ _ _ _ _ _; exact ⟨u, .nil u⟩
  | cons a rest ih =>
    intro u j bal hsuf hA hm hst hrc hc1 hc2 hov hp hr hf
    simp only [Ready.costsFrom, Ready.eachHasThePrice, Ready.eachHasTheRent, Ready.eachFits,
      Bool.and_eq_true, decide_eq_true_eq] at hp hr hf
    simp only [List.length_cons] at hst hrc hc1 hc2 hov
    unfold Ready.stepsPass at hst
    split at hst
    · rename_i m' col' s0 hcs
      obtain ⟨u', hrun, hA', hm', hc', hrd'⟩ := mintOneMore_goes (hpp := hpp) (hG a rest hsuf)
        (hW a (hsuf.subset (List.mem_cons_self ..))) hl hsm hcm hTw hA hm hcs
        (fun h => by have := hrc h; omega) ⟨by omega, by omega⟩
        (fun p hp => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
          (hov p hp)) hp.1 hr.1 hf.1
      obtain ⟨_, hcs1, -, -, -⟩ := claimStep_ok _ _ _ _ _ _ _ _ hcs
      obtain ⟨u'', hm''⟩ := ih u' (j + 1) _ (List.IsSuffix.trans (List.suffix_cons a rest) hsuf) hA'
        (by rw [hm']; omega) (by rw [hm', hc']; exact hst)
        (fun h => by rw [hrd' h]; have := hrc h; omega) (by omega) (by omega)
        (fun p hp => by
          have := hov p hp
          rwa [show j + 1 + rest.length = j + (rest.length + 1) by omega])
        hp.2 hr.2 hf.2
      exact ⟨u'', .cons hrun hm''⟩
    · exact absurd hst (by decide)

/-- No new asset past the first holds the collection's address or the buyer's, as
`Ready.distinctAddresses` tests them. -/
theorem ready_apart_extras {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {last : AccountView}
    {xs : List AccountView} (h : Ready.distinctAddresses s c sp last xs pp = true) :
    (∀ A ∈ xs, ¬ SameKey s (AccountView.keyPtr A) (AccountView.keyPtr c.collection)) ∧
    (∀ A ∈ xs, ¬ SameKey s (AccountView.keyPtr A) (AccountView.keyPtr c.buyer)) := by
  have hp0 : (Ready.entries c sp last xs pp).Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) :=
    (allPairs_pairwise h).imp fun {p q} hpq hk => by
      rw [(keyEq_iff s _ _).mpr hk] at hpq
      exact absurd hpq (by decide)
  unfold Ready.entries at hp0
  obtain ⟨-, -, cross⟩ := List.pairwise_append.mp hp0
  exact ⟨fun A hA hk => cross c.collection (by simp) A hA hk.symm,
    fun A hA hk => cross c.buyer (by simp) A hA hk.symm⟩

set_option maxHeartbeats 16000000 in
/-- **A good claim goes through.** On a machine whose other programs are the System program as
lean-svm models it (`SystemModelled`) and Metaplex Core as `LeanDrop.CoreModel` models it, at `r`
lamports of rent a byte (`CoreModelled`): if `LeanDrop.Ready.claimReady` is `true` of the state `s`
and a claim's arguments, the claim, begun in `s`, ends in `.ok`.

`claimReady` is (a) the claim's own checks passing, which are run and not restated, and (b) the
world's conditions, each a named test in `LeanDrop.Ready`. So this says that those are *all* a claim
needs, under the models: a claim that passes its own rules can be made to fail only by making one of
the tests of (b) false, and the head of this file says, of each, who can.

It is about every claim: of one NFT to five; with a receipt or without one, on a drop with an
allowlist or without one, on a drop with one treasury or a price split among up to four, with any of
them its own account or the buyer. Nothing is assumed but the two models: where the input and the
stack are is among the tests.

What it does not say: that the real Core and the real runtime let the claim through. That is a
matter of how far the models are the real programs, which is tested and not proven; the tests of
`claimReady` that the models do not need (`assetSigned`, `buyerIsAWallet`, `buyerStaysRentExempt`,
`treasuriesStayRentExempt`) are there for that comparison and are not used here.

The proof goes through every `require` after the checks: the System program's model lets the four
payments and the sweep through (`pays_go`, `systemTransfer_goes`); Core's model accepts the call
under the world's conditions (`createCall_accepts`) and lean-svm commits what it writes
(`LeanDrop.VerifyCore.coreCreateSigned_made`); and the program's own check of the new account passes
on what the model wrote (`checkMinted_goes`). For each NFT past the first it is the same, from the
state the one before left: what that one left is `payAndMint_made`, and that the world is still as a
claim needs it is `along_good`. -/
theorem claim_goes_through (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64)
    (hsys : SystemModelled s) (hcore : CoreModelled r s)
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ s', claim a0 n progId ixPtr ixLen s = .ok () s' := by
  obtain ⟨c, sp, number, newCollected, sw, sa, t, ⟨receiptData, newCount, last⟩, prev, ex, xs, h1,
    hc, hstep, ⟨sF, hF, hwin⟩, hallow, hrule, hsplit, hskip, hextra, hxs, elim, ecnt, hnpc, hsp, hs, hl, W, g7, g8,
    g9, g10, g11, g12, g14, g19, g21, g23, g25, hlast, hsf, hxlen, hx4, -, hEC⟩ := ready_parts hready hnp
  have hpp : (noPics c).count = 0 := rfl
  have hfe : fixedEntry s c = c.coreProg := if_pos hnpc
  dsimp only at hrule hsplit hskip hextra g9 g25 hlast hsf
  rw [elim, ecnt] at hrule hextra hxs
  rw [ecnt] at hsplit hskip
  -- the machine
  have L := layout hc hsp hs
  have hfirst := layout_first hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  have hlow := hs.low
  have l1 := L.drop
  have l2 := L.auth
  have l4 := L.collection
  have l5 := L.asset
  have l7 := L.coreProg
  have l8 := L.top
  have l9 := L.sysAfter
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- the checks write only to the stack, which is below the accounts
  obtain ⟨W0, -, -⟩ := priceRule_timeRule_ok hF hwin (by omega)
  have W0sp := W0.sp_ge
  have Wk : Took s sa 160 := (took_of_clock W0).trans (allowRule_frame hallow (by omega))
  clear W0 W0sp
  have csp1 := Wk.sp_le
  have csp2 := Wk.sp_ge
  have hupa : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → sa.mem y = s.mem y :=
    fun y hy => Wk.frame y (by omega)
  obtain ⟨wh, wsp1, wsp2, wfr⟩ := walletRule_frame hrule (by omega)
  replace wh := wh.trans Wk.handler
  have hup : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y :=
    fun y hy => (wfr y (by omega)).trans (Wk.frame y (by omega))
  -- the numbers
  have hnum : number.toNat = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 :=
    (claimStep_ok _ _ _ _ _ _ _ _ hstep).2.1
  have hnc : newCollected.toNat = (s.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat
      + (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)).toNat :=
    (claimStep_ok _ _ _ _ _ _ _ _ hstep).2.2.2.1
  -- the buyer's lamports, NFT by NFT
  unfold Ready.buyerHasThePrice Ready.costs at g10
  unfold Ready.buyerHasTheRent Ready.costs at g11
  unfold Ready.nothingOverflows Ready.costs at g12
  simp only [Ready.costsFrom, Ready.eachHasThePrice, Ready.eachHasTheRent, Ready.eachFits,
    Bool.and_eq_true, decide_eq_true_eq] at g10 g11 g12
  obtain ⟨hov, g12⟩ := g12
  have hov' := List.all_eq_true.mp hov
  simp only [decide_eq_true_eq] at hov'
  unfold Ready.treasuriesAreWritable at g21
  have hTw := g21
  simp only [Ready.payees, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at g21
  obtain ⟨w1, w2, w3, w4⟩ := g21
  have hov1 : ∀ p ∈ Ready.payees s c sp, Ready.lamports s p.1 + Ready.paidTo c p.1 p.2 < 2 ^ 64 :=
    fun p hp => Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by
      unfold Ready.nfts; omega)) _) (hov' p hp)
  simp only [Ready.payees, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at hov1
  obtain ⟨o1, o2, o3, o4⟩ := hov1
  obtain ⟨p0, g10⟩ := g10
  obtain ⟨q0, g11⟩ := g11
  obtain ⟨f0, g12⟩ := g12
  rw [paid_eq] at p0 q0 f0
  try simp only [Ready.lamports] at p0 q0 f0
  have hmc0 := mintCost_eq (ds := []) hpp r s c 0 number (by omega)
  -- the payments, the sweep and the minting of the first NFT
  obtain ⟨s3, hpm⟩ := payAndMint_goes (hpp := hpp) (c := c) (sp := sp) (number := number)
    (price := VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) (r := r) (b := s) (t := t)
    (hsys.of_handler wh) (hcore.of_handler wh) (by omega) (by omega) L hup W hl
    (ready_payee w1 (decide_eq_true o1)) (ready_payee w2 (decide_eq_true o2))
    (ready_payee w3 (decide_eq_true o3)) (ready_payee w4 (decide_eq_true o4))
    p0 f0 (by rw [← hmc0]; exact q0)
  -- the buyer's count and the drop's two counts
  obtain ⟨s7, hs7⟩ : ∃ s7 : SvmState, s7 =
      ((if (receiptData != 0) = true then s3.writeU64 (receiptData + 0) newCount else s3).writeU64
        (AccountView.dataPtr c.drop + offMinted) number).writeU64
        (AccountView.dataPtr c.drop + offCollected) newCollected := ⟨_, rfl⟩
  -- the NFTs past the first
  have hmints : ∃ s' : SvmState, Mints c sp (noPics c) receiptData
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
      (s.readU64 (AccountView.dataPtr c.drop + offCap))
      (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 xs s7 s' := by
    by_cases hx0 : xs = []
    · rw [hx0]; exact ⟨s7, .nil s7⟩
    -- a claim of more than one NFT is on a drop with one to four treasuries
    have hc14 : 1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ∧
        (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4 := by
      unfold Ready.treasuriesAreADrops Ready.treasuries at g7
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at g7
      rcases g7 with h0 | h0
      · exact absurd h0 hx0
      · exact h0
    have hEC' := hEC hx0
    have XP := extras_placed hc hsp hs hEC' hc14.1 hc14.2
    obtain ⟨last2, hlast2, a2, a3, a4⟩ := others_above hc hsp hs
    have hcw := W.fits.counts_within (by omega)
    -- the buyer's receipt, on a drop with a limit
    have hR : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧ receiptData = 0) ∨
        ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
          ∃ R : AccountView, receiptData = AccountView.dataPtr R ∧ Follows s c.coreProg R ∧
            last = R ∧ last2 = R ∧ lenOf s R = 8 ∧
            newCount.toNat = (s.readU64 (AccountView.dataPtr R)).toNat + 1) := by
      rcases walletRule_run hrule with ⟨hl0, -, hr, -⟩ |
        ⟨receipt, count, hl0, -, hfol, hfull, hrc, hlt0, hr, hadd⟩
      · simp only [Prod.mk.injEq] at hr
        exact Or.inl ⟨hl0, hr.1⟩
      · simp only [Prod.mk.injEq] at hr
        obtain ⟨hr1, hr2, hr3⟩ := hr
        have hfol' : Follows s c.coreProg receipt :=
          (follows_of_frame hupa (by omega) (by omega)).mp hfol
        obtain ⟨ra, rb⟩ := receipt_above hc hsp hs (by rw [hfe]; exact hfol')
        rcases hlast2 with ⟨he, -⟩ | ⟨-, hf2, -, hsz2⟩
        · exact absurd he hl0
        have e2 : last2 = receipt := hf2.unique (by rw [hfe]; exact hfol')
        have hcount : s.readU64 (AccountView.dataPtr receipt) = count := by
          have := (receiptCount_run hrc).2.2.2.1
          rw [← this]
          exact readU64_congr (by show (receipt + 88).toNat + 8 ≤ _; aw) fun y hy _ =>
            (hupa y (by revert hy; show (receipt + 88).toNat ≤ _ → _; aw)).symm
        refine Or.inr ⟨hl0, receipt, hr1, hfol', hr3, e2, by rw [← e2, hsz2]; rfl, ?_⟩
        rw [hr2, hadd, hcount]
    have hRgeo : ∀ (a : AccountView) (rest : List AccountView),
        (∀ A ∈ a :: rest, A = c.asset ∨ A ∈ xs) →
        (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨
        ∃ R : AccountView, receiptData.toNat = R.toNat + 88 ∧
          c.coreProg.toNat + lenOf s c.coreProg + 10336 ≤ R.toNat ∧ R.toNat + 96 ≤ 2 ^ 64 ∧
          (∀ T ∈ [sp.t2, sp.t3, sp.t4], T.toNat ≠ c.buyer.toNat → R.toNat + 96 ≤ T.toNat) ∧
          (∀ A ∈ a :: rest, A.toNat + 10336 ≤ R.toNat ∨ R.toNat + 96 ≤ A.toNat) := by
      intro a rest hin
      rcases hR with ⟨hl0, -⟩ | ⟨hl0, R, hrd, hfol, -, hl2, hlen, -⟩
      · exact Or.inl hl0
      · subst hl2
        obtain ⟨ra, rb⟩ := receipt_above hc hsp hs (by rw [hfe]; exact hfol)
        refine Or.inr ⟨last2, by rw [hrd]; exact dataPtr_toNat (by omega), ra, by omega, ?_, ?_⟩
        · intro T hT hne
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
          rcases hT with rfl | rfl | rfl
          · have := a2 hne; omega
          · have := a3 hne; omega
          · have := a4 hne; omega
        · intro A hA
          rcases hin A hA with rfl | hA'
          · left; omega
          · right; have := XP.receipt A hA' last2 hl0 (by rw [hfe]; exact hfol); omega
    have hrd0 : (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 → receiptData = 0 := by
      intro h0
      rcases hR with ⟨-, h⟩ | ⟨hl0, -⟩
      · exact h
      · exact absurd h0 hl0
    -- where things are, for each NFT
    have G0 : Geo s c sp c.asset xs receiptData
        (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 := by
      refine ⟨L, W.fits, fun A hA => ?_, hRgeo c.asset xs fun A hA => ?_⟩
      · obtain ⟨g1, g2, g3, g4, g5, -⟩ := XP.after A hA
        refine ⟨by omega, by omega, g1, fun T hT _ => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
        rcases hT with rfl | rfl | rfl
        · exact g2
        · exact g3
        · exact g4
      · simp only [List.mem_cons] at hA
        rcases hA with h | h
        · exact Or.inl h
        · exact Or.inr h
    have hG : ∀ (a : AccountView) (rest : List AccountView), (a :: rest) <:+ xs →
        Geo s c sp a rest receiptData (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 := by
      intro a rest hsuf
      have ha : a ∈ xs := hsuf.subset (List.mem_cons_self ..)
      have hpw := List.pairwise_cons.mp (XP.apart.sublist hsuf.sublist)
      refine ⟨layout_extra L XP ha, W.fits, fun A hA => ?_,
        hRgeo a rest fun A hA => Or.inr (hsuf.subset hA)⟩
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := XP.after A (hsuf.subset (List.mem_cons_of_mem _ hA))
      refine ⟨hpw.1 A hA, by omega, g1, fun T hT _ => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact g2
      · exact g3
      · exact g4
    -- the world, for each NFT past the first
    obtain ⟨hapC, hapB⟩ := ready_apart_extras g25
    have hW : ∀ a ∈ xs, Good s { c with asset := a } := by
      intro a ha
      have hn := List.all_eq_true.mp g14 a ha
      simp only [Bool.and_eq_true, beq_iff_eq] at hn
      have hw := List.all_eq_true.mp g23 a ha
      exact ⟨W.system, W.core, W.buyer_writable,
        by simpa [Ready.writable, Writable] using hw, W.collection_writable,
        ⟨UInt64.toNat_inj.mp hn.1, (isSystem_iff s _).mp hn.2⟩, W.collection_cores,
        W.collection_kind, W.authority, W.fits, W.counts, hapC a ha, hapB a ha, W.collection_buyer,
        W.auth_buyer⟩
    -- what stays when the first NFT is made
    have hroomT : 9400 ≤ t.stackSp.toNat := by omega
    have A0 : Along s t c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) (c.asset :: xs) 0
        (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat := by
      refine ⟨fun x hx => hup x (G0.watched hx).1, fun x h1 h2 _ => hup x (by omega), wh,
        by simp only [List.length_cons]; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [readU32_congr (by omega) fun x h1 h2 => hup x (by omega)]; rfl
      · rw [readU32_congr (by aw) fun x h1 h2 => hup x (by revert h1; aw)]; rfl
      · rw [lamports_congr (by omega) fun x h1 h2 => hup x (by omega)]
      · intro hne
        have := (Layout.payees L).2.2.2 c.treasury (by simp)
        rw [lamports_congr this.1 fun x h1 h2 => hup x (by omega)]; simp
      · intro hne
        have := (Layout.payees L).2.2.2 sp.t2 (by simp)
        rw [lamports_congr this.1 fun x h1 h2 => hup x (by omega)]; simp
      · intro hne
        have := (Layout.payees L).2.2.2 sp.t3 (by simp)
        rw [lamports_congr this.1 fun x h1 h2 => hup x (by omega)]; simp
      · intro hne
        have := (Layout.payees L).2.2.2 sp.t4 (by simp)
        rw [lamports_congr this.1 fun x h1 h2 => hup x (by omega)]; simp
    have hcnt0 := g19
    unfold Ready.countsNotFull Ready.nfts at hcnt0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnt0
    have hc1 : (s.readU32 (collCounts s (AccountView.dataPtr c.collection))).toNat + (xs.length + 1)
        ≤ 4294967295 := hcnt0.1
    have hc2 : (s.readU32 (collCounts s (AccountView.dataPtr c.collection) + 4)).toNat
        + (xs.length + 1) ≤ 4294967295 := hcnt0.2
    have hdec := VerifyNames.decimal_length number.toNat_lt
    have hn := hl.name
    have hu := hl.uri
    obtain ⟨A1, -⟩ := along_after (hpp := hpp) (r := r) G0 W hl hsys hcore A0 (fun _ _ _ => rfl) rfl rfl
      ⟨by omega, by omega⟩ hpm
      (u' := s7) (fun x hx hr => by
        rw [hs7]
        rw [writeU64_frame _ _ _ _ (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)
            (by show _ < (c.drop + 88 + 40).toNat ∨ (c.drop + 88 + 40).toNat + 8 ≤ _; aw),
          writeU64_frame _ _ _ _ (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw)
            (by show _ < (c.drop + 88 + 32).toNat ∨ (c.drop + 88 + 32).toNat + 8 ≤ _; aw)]
        split
        · next hr0 =>
          rcases hr with h0 | hr
          · exact absurd (hrd0 h0) (by simpa using hr0)
          · rcases hR with ⟨h0, -⟩ | ⟨-, R, hrd, hfol, -⟩
            · exact absurd (hrd0 h0) (by simpa using hr0)
            · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs (by rw [hfe]; exact hfol)
              have e := dataPtr_toNat (A := R) (by omega)
              rw [UInt64.add_zero]
              exact writeU64_frame _ _ _ _ (by rw [hrd, e]; omega) hr
        · rfl)
      (by rw [hs7]; split <;> rfl) (by rw [hs7]; split <;> rfl)
      (bal' := (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
        + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
        - paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) - Ready.mintCost r s c (noPics c) [] 0)
      (by
        have hul' := mintUri_length_le s (AccountView.dataPtr c.drop) number
        rw [cost_eq r _ (by omega) (by rw [← hmc0]; omega), ← hmc0]
        omega)
    -- and the NFTs after it
    have hm7 : s7.readU64 (AccountView.dataPtr c.drop + offMinted) = number := by
      rw [hs7, read_other_field _ _ _ _ _ (by omega) (by decide) (by decide) (by decide)]
      exact Bytes.readU64_writeU64_same _ _ _
    have hc7 : s7.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected := by
      rw [hs7]; exact Bytes.readU64_writeU64_same _ _ _
    unfold Ready.dropHasRoom Ready.nfts at g8
    rw [price_eq] at g8
    unfold Ready.stepsPass at g8
    rw [hstep] at g8
    dsimp only at g8
    refine mints_go (hpp := hpp) hsys hcore hl hTw hG hW xs s7 1 _ (List.suffix_refl xs) A1 (by rw [hm7]; omega)
      (by rw [hm7, hc7]; exact g8) ?_ (by omega) (by omega)
      (fun p hp => by have := hov' p hp; unfold Ready.nfts at this; rwa [Nat.add_comm 1]) g10
      g11 g12
    intro hl0
    rcases hR with ⟨h0, -⟩ | ⟨-, R, hrd, hfol, hlR, -, -, hnew⟩
    · exact absurd h0 hl0
    · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs (by rw [hfe]; exact hfol)
      have e := dataPtr_toNat (A := R) (by omega)
      have hne : (receiptData != 0) = true := by
        rw [bne_iff_ne]; intro h0; rw [hrd] at h0; rw [h0] at e
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      have hr7 : s7.readU64 receiptData = newCount := by
        rw [hs7, if_pos hne]
        rw [readU64_congr (a := receiptData) (s := ((s3.writeU64 (receiptData + 0) newCount).writeU64
            (AccountView.dataPtr c.drop + offMinted) number).writeU64
            (AccountView.dataPtr c.drop + offCollected) newCollected)
            (t := s3.writeU64 (receiptData + 0) newCount) (by rw [hrd, e]; omega) fun x h1 h2 => by
          rw [writeU64_frame _ _ _ _ (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)
              (by rw [hrd, e] at h1 h2; show _ < (c.drop + 88 + 40).toNat ∨ _ ≤ _; aw),
            writeU64_frame _ _ _ _ (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw)
              (by rw [hrd, e] at h1 h2; show _ < (c.drop + 88 + 32).toNat ∨ _ ≤ _; aw)]]
        rw [UInt64.add_zero]
        exact Bytes.readU64_writeU64_same _ _ _
      unfold Ready.walletHasRoom Ready.limit Ready.nfts at g9
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at g9
      rcases g9 with h0 | g9
      · exact absurd h0 hl0
      · rw [hr7, hnew, ← hrd]; rw [hlR] at g9; rw [← hrd] at g9; omega
  obtain ⟨s', hm⟩ := hmints
  rw [hxs] at hm
  -- so the claim: its checks, then the first NFT, what it writes, and the others
  refine ⟨s', ?_⟩
  have hk0 := ready_cards hready hnp c hc
  have hP : claimPictures c n (s.readU8 (AccountView.dataPtr c.drop + offCards)).toUInt64 progId s
      = .ok (noPics c) s := by
    rw [hk0]
    unfold claimPictures
    refine ok_bind (a := s.readU8 (AccountView.dataPtr c.drop + offPictures)) (s1 := s) rfl ?_
    unfold pictureRule
    rw [if_pos (by simp), if_pos (by unfold NoPictures at hnpc; simp [hnpc])]
    rfl
  refine claim_of_parts h1 hP hF (claimStep_any sF hstep) hwin ?_
  rw [hk0]
  unfold claimRest
  simp only [noPics, bne_self_eq_false, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    UInt64.zero_add, UInt64.add_zero]
  refine ok_bind hallow ?_
  refine ok_bind (a := sa.readU32 (AccountView.dataPtr c.drop + offLimit)) (s1 := sa) rfl ?_
  refine ok_bind (a := sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)) (s1 := sa) rfl ?_
  rw [elim, ecnt]
  refine ok_bind hrule ?_
  dsimp only
  refine ok_bind hsplit ?_
  refine ok_bind hskip ?_
  refine ok_bind hextra ?_
  refine ok_bind hpm ?_
  by_cases hr : (receiptData != 0) = true
  · rw [if_pos hr] at hs7
    simp only [hr, ↓reduceIte]
    refine ok_bind (a := ()) (s1 := s3.writeU64 (receiptData + 0) newCount) rfl ?_
    refine ok_bind (a := ()) (s1 := (s3.writeU64 (receiptData + 0) newCount).writeU64
      (AccountView.dataPtr c.drop + offMinted) number) rfl ?_
    refine ok_bind (a := ()) (s1 := s7) (by rw [hs7]; rfl) ?_
    exact claimTail_of_mints hm
  · rw [if_neg hr] at hs7
    have hr' : (receiptData != 0) = false := by simpa using hr
    simp only [hr', Bool.false_eq_true, ↓reduceIte]
    refine ok_bind (a := ()) (s1 := s3.writeU64 (AccountView.dataPtr c.drop + offMinted) number) rfl ?_
    refine ok_bind (a := ()) (s1 := s7) (by rw [hs7]; rfl) ?_
    exact claimTail_of_mints hm

/-! ## What a good claim meets, and leaves -/

/-- **A good claim meets what the other theorems about a claim assume.** If `Ready.claimReady` is
`true`, the claim's checks pass on accounts `c` (`ClaimChecked`) and other treasuries `sp`
(`SplitChecked`), and of them: the machine is one a claim runs on (`Setting`); the drop's prefixes fit
(`Lengths`); no two full entries of the input's first eight hold the same address
(`DistinctAccounts`); and the collection has room for its counts (`CollectionFits`). Those are the
hypotheses of `LeanDrop.VerifyCore.claim_mints`, and among them those of every theorem about a claim
that is not about its allowlist or its receipt. -/
theorem ready_assumptions {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧
      Setting s c sp ∧ Lengths s (AccountView.dataPtr c.drop) ∧ DistinctAccounts s a0 8 ∧
      CollectionFits s c.collection := by
  obtain ⟨c, sp, _, _, _, _, _, _, _, _, _, _, hc, _, _, _, _, _, _, _, _, _, _, _, hsp, hs, hl, W, _, _,
    _, _, _, _, _, _, _, _, hdis, _⟩ := ready_parts hready hnp
  exact ⟨c, sp, hc, hsp, hs, hl, ready_distinct hc hs hdis, W.fits⟩

/-- Entries in order, and entries in order from the last of them, are entries in order. -/
theorem inOrder_append {s : SvmState} :
    ∀ {l : List AccountView} {x : AccountView} {m : List AccountView},
      InOrder s (l ++ [x]) → InOrder s (x :: m) → InOrder s (l ++ x :: m)
  | [], _, _, _, h => h
  | [_], _, _, h1, h2 => ⟨h1.1, h2⟩
  | _ :: q :: l, _, _, h1, h2 => ⟨h1.1, inOrder_append (l := q :: l) h1.2 h2⟩

/-- New assets one after another from `p` are entries in order from `p`. -/
theorem inOrder_of_assets {s : SvmState} :
    ∀ (p : AccountView) (xs : List AccountView), AssetsFrom s p xs → InOrder s (p :: xs)
  | _, [], _ => trivial
  | p, a :: xs, h => ⟨h.1, inOrder_of_assets a xs h.2.2.2⟩

/-- Entries in order from `p`, and the new assets after the entry as many on from `p`, are entries in
order. -/
theorem inOrder_skips_assets {s : SvmState} :
    ∀ (es : List AccountView) (p q : AccountView) (xs : List AccountView),
      InOrder s (p :: es) → Skips s p es.length q → AssetsFrom s q xs → InOrder s (p :: (es ++ xs))
  | [], p, q, xs, _, hsk, ha => by
      have hq : q = p := hsk
      subst hq
      exact inOrder_of_assets q xs ha
  | e :: es, p, q, xs, h, hsk, ha => by
      obtain ⟨e', hf, hrest⟩ := hsk
      have he : e = e' := h.1.unique hf
      subst he
      exact ⟨h.1, inOrder_skips_assets es e q xs h.2 hrest ha⟩

/-- **The entries a walk of the other treasuries reads**: one for each treasury walked, one after
another from `prev`; and the full entries among them are the walked treasuries that are not the
buyer, in order (each of the others is a reference back to the buyer), when the entries stay clear of
`2^64` and past the buyer's. -/
theorem walk_entries {s : SvmState} {c : ClaimAccounts} :
    ∀ (l : List (UInt64 × AccountView)) (prev : AccountView),
      c.buyer.toNat + 8 ≤ prev.toNat → prev.toNat + (l.length + 1) * 10496103 < 2 ^ 64 →
      (Full s prev → lenOf s prev ≤ 10485760) → (∀ p ∈ l, lenOf s p.2 ≤ 10485760) →
      Walk s c prev l →
      ∃ es : List AccountView, es.length = l.length ∧ InOrder s (prev :: es) ∧
        es.filter (fun e => (s.mem e == ABI.nonDupMarker)) = (l.map Prod.snd).filter (· != c.buyer) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _; exact ⟨[], rfl, trivial, rfl⟩
  | cons p rest ih =>
    intro prev hb hnw hfull hsz hw
    obtain ⟨off, tt⟩ := p
    obtain ⟨e, hf, hn, -, hw⟩ := hw
    simp only [List.length_cons] at hnw
    have htt := hsz (off, tt) (by simp)
    simp only at htt
    have hpos : prev.toNat + 8 ≤ e.toNat ∧ e.toNat ≤ prev.toNat + 10496103 := by
      by_cases hpfull : Full s prev
      · have := follows_bounds hf hpfull (by have := hfull hpfull; omega)
        have := hfull hpfull
        omega
      · have hm : s.mem prev ≠ ABI.nonDupMarker := hpfull
        have hf' := hf
        unfold Follows at hf'
        rw [AccountView.nextCursor_exact, ite_eq_right hm] at hf'
        injection hf' with he _
        rw [← he]
        have := prev.toNat_lt
        constructor <;> aw
    have hne : e ≠ c.buyer := fun h => by rw [h] at hpos; omega
    obtain ⟨hfe, hcase⟩ : (Full s e → lenOf s e ≤ 10485760) ∧
        (((s.mem e == ABI.nonDupMarker) = true ∧ (tt != c.buyer) = true ∧ tt = e) ∨
          ((s.mem e == ABI.nonDupMarker) = false ∧ (tt != c.buyer) = false)) := by
      rcases hn with ⟨hfe, rfl⟩ | ⟨hre, rfl⟩
      · exact ⟨fun _ => htt, Or.inl ⟨beq_iff_eq.mpr hfe, by simpa using hne, rfl⟩⟩
      · have hnf : ¬ Full s e := fun h => absurd (h.symm.trans hre.1) (by decide)
        exact ⟨fun h => absurd h hnf, Or.inr ⟨beq_eq_false_iff_ne.mpr hnf, by simp⟩⟩
    obtain ⟨es, hlen, hord, hfil⟩ := ih e (by omega) (by omega) hfe
      (fun q hq => hsz q (List.mem_cons_of_mem _ hq)) hw
    refine ⟨e :: es, by simp [hlen], ⟨hf, hord⟩, ?_⟩
    rcases hcase with ⟨h1, h2, rfl⟩ | ⟨h1, h2⟩
    · simp only [List.filter_cons, h1, h2, List.map_cons, ite_true, hfil]
    · simp only [List.filter_cons, h1, h2, List.map_cons, Bool.false_eq_true, ite_false, hfil]

/-- **No two of all the accounts a good claim reads hold the same address**, its new assets past the
first among them: `LeanDrop.VerifyChecks.DistinctAccounts` of the input's first `8 + r + k` entries,
`r` being 1 when the drop has a limit per wallet and the claim reads the buyer's receipt, and `k` the
number of the drop's other treasuries the claim walks (`others`); and, on a drop with one to four
treasuries, of those and the new assets past the first, `xs`, after them. It is what
`Ready.distinctAddresses` tests, of the entries that are full. -/
theorem ready_distinct_every {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (c : ClaimAccounts) (sp : Splits) (xs : List AccountView), ClaimChecked s a0 progId c ∧
      SplitChecked s c sp ∧ (fixedOf s c).toNat + xs.length = n.toNat ∧
      DistinctAccounts s a0
        (8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
          + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length) ∧
      (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
        (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4 →
        DistinctAccounts s a0
          (8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
            + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
            + xs.length)) := by
  obtain ⟨c, sp, _, _, _, _, _, ⟨rd, nc, last⟩, _, _, xs, _, hc, _, _, _, _, _, _, _, _, _, _, hnpc, hsp,
    hs, _, _, _, _, _, _, _, _, _, _, _, _, hdis, hlast, hsf, hxlen, hx4, hfn, hEC⟩ :=
    ready_parts hready hnp
  simp only at hdis hlast hsf
  have hlastE := hlast
  unfold LastFixed at hlastE
  rw [show fixedEntry s c = c.coreProg from if_pos hnpc] at hlastE
  refine ⟨c, sp, xs, hc, hsp, hfn, ?_⟩
  obtain ⟨L8, hlo⟩ := layout_eight hc hs.sizes hs.low
  have l7 := L8.coreProg
  have l1 := L8.drop
  have l2 := L8.auth
  have l4 := L8.collection
  have l5 := L8.asset
  have l9 := L8.sysAfter
  have z8 := hs.sizes c.coreProg (by simp)
  -- the entry the other treasuries follow
  have hb : Full s last ∧ lenOf s last ≤ 10485760 ∧ c.coreProg.toNat ≤ last.toNat ∧
      last.toNat + 4 * 10496103 < 2 ^ 64 := by
    rcases hlastE with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · exact ⟨hc.coreProg.2, z8, by omega, by omega⟩
    · have b := follows_bounds hf hc.coreProg.2 (by omega)
      have : lenOf s last = 8 := by rw [hsize]; rfl
      exact ⟨hfull, by omega, by omega, by omega⟩
  -- the entries the walk reads
  have hlenO : (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
      ≤ 3 := by
    unfold others
    by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 <;>
      by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3 <;>
      by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4 <;>
      simp [c2, c3, c4]
  have hsz' : ∀ p ∈ others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp,
      lenOf s p.2 ≤ 10485760 := by
    intro p hp
    rcases others_mem hp with rfl | rfl | rfl
    · exact hs.sizes sp.t2 (by simp)
    · exact hs.sizes sp.t3 (by simp)
    · exact hs.sizes sp.t4 (by simp)
  obtain ⟨es, hlen, hord, hfil⟩ := walk_entries _ last (by omega) (by
      generalize (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
        = L at hlenO ⊢
      have h4 : (L + 1) * 10496103 ≤ 4 * 10496103 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hlenO)
      omega) (fun _ => hb.2.1) hsz' hsf.walk
  have hK : (Ready.entries c sp last xs (noPics c)).Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) :=
    (allPairs_pairwise hdis).imp fun {p q} hpq hk => by
      rw [(keyEq_iff s _ _).mpr hk] at hpq
      exact absurd hpq (by decide)
  have hfull8 : ∀ A ∈ [c.buyer, c.drop, c.auth, c.collection, c.asset, c.sysProg, c.coreProg],
      (s.mem A == ABI.nonDupMarker) = true := by
    intro A hA
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mpr hc.buyer.2
    · exact beq_iff_eq.mpr hc.drop.2
    · exact beq_iff_eq.mpr hc.auth.2
    · exact beq_iff_eq.mpr hc.collection
    · exact beq_iff_eq.mpr hc.asset.2
    · exact beq_iff_eq.mpr hc.sysProg.2
    · exact beq_iff_eq.mpr hc.coreProg.2
  have hsub3 : ((others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).map
      Prod.snd).Sublist [sp.t2, sp.t3, sp.t4] := by
    unfold others
    by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 <;>
      by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3 <;>
      by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4 <;>
      simp [c2, c3, c4]
  obtain ⟨fourth, f3, f4, hcase⟩ := hc.fourth
  have hbuyer : c.buyer = a0 := hc.buyer.1
  have hT : [fourth].filter (fun e => (s.mem e == ABI.nonDupMarker))
      = (if c.treasury == c.buyer then [] else [c.treasury]) := by
    rcases hcase with ⟨hfu, hT⟩ | ⟨hrep, hown⟩
    · have hne : c.treasury ≠ c.buyer := by
        intro hown
        obtain ⟨f', g3, hrep', -⟩ := (own_iff_repeats hc hs).mp hown
        have e : f' = fourth := g3.unique f3
        rw [e] at hrep'
        exact absurd (hfu.symm.trans hrep'.1) (by decide)
      have hne' : (c.treasury == c.buyer) = false := by simpa using hne
      simp only [hne', Bool.false_eq_true, ite_false]
      rw [hT]
      simp [beq_iff_eq.mpr hfu]
    · have hnf : ¬ Full s fourth := fun hf => absurd (hf.symm.trans hrep.1) (by decide)
      simp [hown, beq_eq_false_iff_ne.mpr hnf]
  -- the accounts, from the first to the last of `ys`, which are full entries among the new assets
  have key : ∀ ys : List AccountView, ys.Sublist xs → (∀ A ∈ ys, Full s A) →
      InOrder s (last :: (es ++ ys)) →
      DistinctAccounts s a0
        (8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
          + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
          + ys.length) := by
    intro ys hys hyf hord'
    -- the receipt, if the claim reads one
    obtain ⟨R, hR, hRord, hRfil⟩ : ∃ R : List AccountView,
        R.length = (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1) ∧
        InOrder s (c.coreProg :: (R ++ (es ++ ys))) ∧
        R.filter (fun e => (s.mem e == ABI.nonDupMarker)) = (if last == c.coreProg then [] else [last]) := by
      rcases hlastE with ⟨h0, rfl⟩ | ⟨h0, hf, hfull, hsize⟩
      · exact ⟨[], by simp [h0], hord', by simp⟩
      · have b := follows_bounds hf hc.coreProg.2 (by omega)
        have hne : (last == c.coreProg) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; rw [h] at b; omega
        exact ⟨[last], by simp [h0], ⟨hf, hord'⟩, by simp [hne, beq_iff_eq.mpr hfull]⟩
    have hin : InOrder s ([a0, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
        c.coreProg :: (R ++ (es ++ ys))) := by
      refine inOrder_append ?_ hRord
      rw [← hbuyer]
      exact ⟨hc.drop.1, hc.auth.1, f3, f4, hc.asset.1, hc.sysProg.1, hc.coreProg.1, trivial⟩
    have hcount : ([c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
        c.coreProg :: (R ++ (es ++ ys))).length + 1
        = 8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
          + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
          + ys.length := by
      simp only [List.length_append, List.length_cons, List.length_nil, hR, hlen]
      omega
    rw [← hcount]
    refine distinctAccounts_of_entries
      (l := [c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++ c.coreProg :: (R ++ (es ++ ys)))
      hin ?_
    rw [← hbuyer]
    have hyfil : ys.filter (fun e => (s.mem e == ABI.nonDupMarker)) = ys :=
      List.filter_eq_self.mpr fun A hA => beq_iff_eq.mpr (hyf A hA)
    have hL : ([c.buyer, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
        c.coreProg :: (R ++ (es ++ ys))).filter (fun e => (s.mem e == ABI.nonDupMarker)) =
        [c.buyer, c.drop, c.auth] ++ (if c.treasury == c.buyer then [] else [c.treasury])
          ++ [c.collection, c.asset, c.sysProg, c.coreProg]
          ++ (if last == c.coreProg then [] else [last])
          ++ es.filter (fun e => (s.mem e == ABI.nonDupMarker)) ++ ys := by
      rw [← hT, ← hRfil, ← hyfil]
      by_cases hf4 : (s.mem fourth == ABI.nonDupMarker) = true <;>
      simp only [List.filter_append, List.filter_cons, List.cons_append, List.nil_append,
        List.append_assoc, hfull8 c.buyer (by simp), hfull8 c.drop (by simp),
        hfull8 c.auth (by simp), hfull8 c.collection (by simp), hfull8 c.asset (by simp),
        hfull8 c.sysProg (by simp), hfull8 c.coreProg (by simp), hf4, ite_true, ite_false,
        Bool.false_eq_true, List.filter_nil, List.filter_filter, Bool.and_self]
    have hsub : (([c.buyer, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
        c.coreProg :: (R ++ (es ++ ys))).filter (fun e => (s.mem e == ABI.nonDupMarker))).Sublist
        (Ready.entries c sp last xs (noPics c)) := by
      rw [hL, hfil]
      unfold Ready.entries
      simp only [noPics, beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, List.append_nil]
      exact List.Sublist.append (List.Sublist.append (List.Sublist.refl _) (hsub3.filter _)) hys
    have hpw := List.pairwise_filter.mp (hK.sublist hsub)
    exact hpw.imp fun h hp hq => h (beq_iff_eq.mpr hp) (beq_iff_eq.mpr hq)
  refine ⟨?_, fun h1c h4c => ?_⟩
  · have := key [] (List.nil_sublist _) (fun _ h => absurd h List.not_mem_nil)
      (by rw [List.append_nil]; exact hord)
    simpa using this
  · by_cases hx0 : xs = []
    · have := key [] (List.nil_sublist _) (fun _ h => absurd h List.not_mem_nil)
        (by rw [List.append_nil]; exact hord)
      rw [hx0]; simpa using this
    obtain ⟨⟨last', prev, hlast', hsk, hxs⟩, -, -⟩ := hEC hx0
    obtain rfl := lastFixed_unique hlast' hlast
    have hcU1 : 1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat := by
      rw [UInt8.toNat_toUInt64]; exact h1c
    have hcU4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64.toNat ≤ 4 := by
      rw [UInt8.toNat_toUInt64]; exact h4c
    have hol := others_length
      (count := (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64) sp hcU1 hcU4
    rw [← hol, ← hlen] at hsk
    exact key xs (List.Sublist.refl _) (fun A hA => (AssetsFrom.full hxs A hA).1)
      (inOrder_skips_assets es last' prev xs hord hsk hxs)

/-- **No two of all the accounts a good claim reads hold the same address**:
`LeanDrop.VerifyChecks.DistinctAccounts` of the input's first `8 + r + k` entries, `r` being 1 when
the drop has a limit per wallet and the claim reads the buyer's receipt, and `k` the number of the
drop's other treasuries the claim walks (`others`). It is what `Ready.distinctAddresses` tests, of the
entries that are full: the fourth entry and an other treasury's may be references back to the buyer,
which are not. (`ready_distinct_every` adds the new assets past the first.) -/
theorem ready_distinct_all {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧
      DistinctAccounts s a0
        (8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
          + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length) := by
  obtain ⟨c, sp, -, hc, hsp, -, hd, -⟩ := ready_distinct_every hready hnp
  exact ⟨c, sp, hc, hsp, hd⟩

/-- **And for the number of accounts the claim was given**, on a drop whose count of treasuries is
one to four, as every drop this program opened has (`DropSplit`,
`LeanDrop.VerifyText.openDrop_records_a_split`, `LeanDrop.VerifyHistory.History.split`): then a
claim that passes its checks was given exactly the accounts it reads (`walletRule` checks `n`, and the
accounts past those of a claim of one NFT are its new assets past the first), and no two full entries
of all `n` hold the same address. -/
theorem ready_distinct_n {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧
      (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
        (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4 →
        DistinctAccounts s a0 n.toNat) := by
  obtain ⟨c, sp, xs, hc, hsp, hfn, -, hd⟩ := ready_distinct_every hready hnp
  refine ⟨c, sp, hc, hsp, fun h1c h4c => ?_⟩
  have hO : (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
      = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat - 1 := by
    have hk := UInt8.toNat_toUInt64 (s.readU8 (AccountView.dataPtr c.drop + offTreasuries))
    rw [others_length sp (by rw [hk]; exact h1c) (by rw [hk]; exact h4c)]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hk, h1n]; exact h1c)), hk, h1n]
  have hfix : (fixedOf s c).toNat = 8
      + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
      + ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat - 1) := by
    have hk := UInt8.toNat_toUInt64 (s.readU8 (AccountView.dataPtr c.drop + offTreasuries))
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have hsub : ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat
        = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hk, h1n]; exact h1c)), hk, h1n]
    have hlt := (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat_lt
    have hnp0 : ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 == 0) = true := by
      have h0 := hnp c hc; unfold NoPictures at h0; rw [h0]; rfl
    unfold fixedOf
    rw [hnp0, if_pos rfl, UInt64.add_zero]
    by_cases hl0 : (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0
    · have hb : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = true := by
        simpa using hl0
      rw [hb, if_pos rfl, if_pos hl0, UInt64.toNat_add, hsub]
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    · have hb : ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 == 0) = false := by
        simpa using hl0
      rw [hb, if_neg (by decide), if_neg hl0, UInt64.toNat_add, hsub]
      have : (9 : UInt64).toNat = 9 := rfl
      omega
  have hn : n.toNat = 8
      + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
      + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
      + xs.length := by
    rw [hO, ← hfn, hfix]
  rw [hn]
  exact hd h1c h4c

/-- **Metaplex Core as modelled keeps the lengths a claim of several NFTs needs kept**
(`LeanDrop.VerifyFrame.CallsKeepLengths`), when the authority account's address is not the buyer's:
a call such as the claim makes leaves the collection with room for its counts and the lengths of the
buyer's, the authority's, the collection's, the System program's and Core's data as it found them. -/
theorem callsKeepLengths_of_model {r : UInt64} {s : SvmState} {c : ClaimAccounts}
    (hcm : CoreModelled r s)
    (hdist : ¬ SameKey s (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer)) :
    CallsKeepLengths s c := by
  intro w v a sp accs data dataLen key bump name uri hh Lw hsp hd1 hd2 r0 r1 r2 r3 r4 r5 hbytes hdl
    hcore hdW hfits hcall
  have AM := coreCreateSigned_made (r := r) hcall (hcm.of_handler hh) hsp Lw ⟨hd1, hd2⟩ r0 r1 r2 r3
    r4 r5 hbytes hdl hcore (fun hk => hdist (hdW hk)) hfits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, mframe⟩ := AM
  dsimp only at mframe
  have hdlen : dataLen.toNat = 11 + name.length + uri.length := by
    have := congrArg List.length hbytes
    rw [VerifyNames.readBytes_length] at this
    simp only [createV1, List.length_append, List.length_cons, List.length_nil, VerifyNames.le32]
      at this
    omega
  have l9 := Lw.sysAfter
  have l6 := Lw.sysProg
  obtain ⟨l1, l2, -, l4, l5, -, l7, l8, -⟩ := Lw
  dsimp only at l1 l2 l4 l5 l6 l7 l8 l9
  have hcw := hfits.counts_within (by omega)
  refine ⟨(CollectionFits.of_frame hfits (by omega) fun x h1 h2 h3 => mframe x (by omega)
    (by omega) (by omega) h3).1, fun A hA x h1 h2 => ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl <;>
    exact mframe x (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
/-- **A good claim goes through, and counts as many NFTs as it was given new assets.** Under the two
models, a claim of which `Ready.claimReady` is `true` ends in `.ok`, and the drop's counts after it
are those of `k` of the model's claims from the counts before, all going through and numbered
`minted + 1` to `minted + k`, `k` being one more than the accounts the claim was given past those of a
claim of one NFT (`fixedOf`): one to five. This is `claim_goes_through` and
`LeanDrop.VerifyFrame.claim_is_k_steps` together, the second's assumptions being met by
`ready_parts` and, of Metaplex Core, by `callsKeepLengths_of_model`. -/
theorem good_claim_counts (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64)
    (hsys : SystemModelled s) (hcore : CoreModelled r s)
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (s' : SvmState) (c : ClaimAccounts), claim a0 n progId ixPtr ixLen s = .ok () s' ∧
      ClaimChecked s a0 progId c ∧
      let d := AccountView.dataPtr c.drop
      let cap := s.readU64 (d + offCap)
      let price := VerifyWindow.priceNow s d
      let k := (n - fixedOf s c).toNat + 1
      1 ≤ k ∧ k ≤ 5 ∧
      Math.claimK (asDrop cap price (s.readU64 (d + offMinted)) (s.readU64 (d + offCollected))) k =
        some (List.range' ((s.readU64 (d + offMinted)).toNat + 1) k,
          asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
      (s'.readU64 (d + offMinted)).toNat = (s.readU64 (d + offMinted)).toNat + k ∧
      (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + k * price.toNat := by
  obtain ⟨s', h⟩ := claim_goes_through r s a0 n progId ixPtr ixLen hsys hcore hready hnp
  obtain ⟨c, sp, _, _, _, _, _, _, _, _, xs, _, hc, _, _, _, _, _, _, _, _, _, _, _, hsp, hs, hl, W, g7,
    _, _, _, _, _, _, _, _, _, _, _, _, hxlen, _, hfn, _⟩ := ready_parts hready hnp
  obtain ⟨c', hc', hk⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  have hmany : ManySetting s c n := by
    by_cases hx0 : xs = []
    · left
      rw [hx0] at hfn
      simp only [List.length_nil, Nat.add_zero] at hfn
      exact UInt64.toNat_inj.mp hfn.symm
    · right
      unfold Ready.treasuriesAreADrops Ready.treasuries at g7
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at g7
      rcases g7 with h0 | h0
      · exact absurd h0 hx0
      · exact ⟨h0.1, h0.2, W.fits, callsKeepLengths_of_model hcore W.auth_buyer⟩
  obtain ⟨k1, k5, hmodel, hm, -, hcol⟩ := hk sp hsp hs hl (hnp c hc) hmany (Or.inl hsys)
  exact ⟨s', c, h, hc, k1, k5, hmodel, hm, hcol⟩

set_option maxHeartbeats 4000000 in
/-- **A good claim leaves its NFTs**: under the two models, a claim of which `Ready.claimReady` is
`true` ends in `.ok`, and in the state it ends in each of its `k` new assets, its sixth account first
and then the new assets its checks found past all its other accounts, holds the NFT numbered
`minted + 1` on, in order (`LeanDrop.VerifyNft.HasNft`): Core's, owned by the buyer, in the
collection, with the drop's name and URI for its number. This is `claim_goes_through` and
`LeanDrop.VerifyNft.claim_leaves_the_nfts` together, as `good_claim_counts` is. -/
theorem good_claim_leaves_the_nfts (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64)
    (hsys : SystemModelled s) (hcore : CoreModelled r s)
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true)
    (hnp : ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c) :
    ∃ (s' : SvmState) (c : ClaimAccounts) (xs : List AccountView),
      claim a0 n progId ixPtr ixLen s = .ok () s' ∧ ClaimChecked s a0 progId c ∧
      xs.length = (n - fixedOf s c).toNat ∧
      ∀ (i : Nat) (hi : i < xs.length + 1),
        VerifyNft.HasNft s' ((c.asset :: xs)[i]'(by simpa using hi))
          (s.readBytes (AccountView.keyPtr c.buyer) 32)
          (s.readBytes (AccountView.keyPtr c.collection) 32)
          (VerifyNft.nameOf s (AccountView.dataPtr c.drop)
            ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i))
          (VerifyNft.uriOf s (AccountView.dataPtr c.drop)
            ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 + i)) := by
  obtain ⟨s', h⟩ := claim_goes_through r s a0 n progId ixPtr ixLen hsys hcore hready hnp
  obtain ⟨c, sp, _, _, _, _, _, _, _, _, xs, _, hc, _, _, _, _, _, _, _, _, _, _, _, hsp, hs, hl, W, g7,
    _, _, _, _, _, _, _, _, _, _, _, _, hxlen, _, hfn, _⟩ := ready_parts hready hnp
  obtain ⟨c', hc', hk⟩ := VerifyNft.claim_leaves_the_nfts a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  have hmany : ManySetting s c n := by
    by_cases hx0 : xs = []
    · left
      rw [hx0] at hfn
      simp only [List.length_nil, Nat.add_zero] at hfn
      exact UInt64.toNat_inj.mp hfn.symm
    · right
      unfold Ready.treasuriesAreADrops Ready.treasuries at g7
      simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, decide_eq_true_eq] at g7
      rcases g7 with h0 | h0
      · exact absurd h0 hx0
      · exact ⟨h0.1, h0.2, W.fits, callsKeepLengths_of_model hcore W.auth_buyer⟩
  obtain ⟨ys, hys, -, -, hall⟩ := hk sp hsp hs hl (hnp c hc) hmany (Or.inl hsys)
  exact ⟨s', c, ys, h, hc, hys, hall⟩

/-! ## It is not about nothing

A state of the machine, written out, of which `Ready.claimReady` is `true`: Lean's kernel runs the
claim's checks on it and computes every one of the world's tests. With `claim_goes_through` that is a
claim that goes through, the first run of an instruction to its end that is exhibited here.
(`LeanDrop.VerifyOwn.checked_setting_can_hold` and `LeanDrop.VerifyLife.claim_step_can_hold` are
states in which what the other theorems assume holds; they are not runs.) -/

/-- The bytes of an instruction's input that are not zero: a claim's eight accounts, all of them full
entries, each where the one before it ends (10336 bytes on from an entry with no data, 10896 from the
drop's, which has 560 bytes, and 10392 from the collection's, which has 49), and after them the
instruction's data and the program's address, as a validator lays them out. -/
def goodBytes : List (UInt64 × UInt8) :=
  [
    -- the buyer: a full entry, which signed and is writable, with an address that begins with 1,
    -- the System program's (zeros), holding 10 SOL
    (17179869192, 0xff), (17179869193, 0x01), (17179869194, 0x01),
    (17179869200, 0x01),
    (17179869265, 0xe4), (17179869266, 0x0b), (17179869267, 0x54), (17179869268, 0x02),
    -- the drop: a full entry, writable, with an address that begins with 2, the program's (7…),
    -- of 560 bytes: "LEANDROP", bump 255, a cap of 10, a price of 1000 lamports, nothing minted,
    -- the treasury's address (4…) and the collection's (5…), and one treasury, with all of the price
    -- (a share of 100)
    (17179879528, 0xff), (17179879530, 0x01),
    (17179879536, 0x02),
    (17179879568, 0x07),
    (17179879608, 0x30), (17179879609, 0x02),
    (17179879616, 0x4c), (17179879617, 0x45), (17179879618, 0x41), (17179879619, 0x4e),
    (17179879620, 0x44), (17179879621, 0x52), (17179879622, 0x4f), (17179879623, 0x50),
    (17179879624, 0xff),
    (17179879632, 0x0a),
    (17179879640, 0xe8), (17179879641, 0x03),
    (17179879664, 0x04),
    (17179879696, 0x05),
    (17179880064, 0x64),
    (17179880068, 0x01),
    -- the authority, with an address that begins with 3
    (17179890424, 0xff),
    (17179890432, 0x03),
    -- the treasury: writable, with an address that begins with 4, holding 1000000 lamports
    (17179900760, 0xff), (17179900762, 0x01),
    (17179900768, 0x04),
    (17179900832, 0x40), (17179900833, 0x42), (17179900834, 0x0f),
    -- the collection: writable, with an address that begins with 5, Metaplex Core's, of 49 bytes:
    -- 5 (a collection), the authority's address (3…) as its update authority, an empty name and
    -- URI, and two counts of 0
    (17179911096, 0xff), (17179911098, 0x01),
    (17179911104, 0x05),
    (17179911136, 0xaf), (17179911137, 0x54), (17179911138, 0xab), (17179911139, 0x10),
    (17179911140, 0xbd), (17179911141, 0x97), (17179911142, 0xa5), (17179911143, 0x42),
    (17179911144, 0xa0), (17179911145, 0x9e), (17179911146, 0xf7), (17179911147, 0xb3),
    (17179911148, 0x98), (17179911149, 0x89), (17179911150, 0xdd), (17179911151, 0x0c),
    (17179911152, 0xd3), (17179911153, 0x94), (17179911154, 0xa4), (17179911155, 0xcc),
    (17179911156, 0xe9), (17179911157, 0xdf), (17179911158, 0xa6), (17179911159, 0xcd),
    (17179911160, 0xc9), (17179911161, 0x7e), (17179911162, 0xbe), (17179911163, 0x2d),
    (17179911164, 0x23), (17179911165, 0x5b), (17179911166, 0xa7), (17179911167, 0x48),
    (17179911176, 0x31),
    (17179911184, 0x05), (17179911185, 0x03),
    -- the new NFT's account: it signed and is writable, with an address that begins with 6, the
    -- System program's, with no data, and 5 lamports a stranger sent it
    (17179921488, 0xff), (17179921489, 0x01), (17179921490, 0x01),
    (17179921496, 0x06),
    (17179921560, 0x05),
    -- the System program, whose address is zeros
    (17179931824, 0xff),
    -- Metaplex Core, and its address
    (17179942160, 0xff),
    (17179942168, 0xaf), (17179942169, 0x54), (17179942170, 0xab), (17179942171, 0x10),
    (17179942172, 0xbd), (17179942173, 0x97), (17179942174, 0xa5), (17179942175, 0x42),
    (17179942176, 0xa0), (17179942177, 0x9e), (17179942178, 0xf7), (17179942179, 0xb3),
    (17179942180, 0x98), (17179942181, 0x89), (17179942182, 0xdd), (17179942183, 0x0c),
    (17179942184, 0xd3), (17179942185, 0x94), (17179942186, 0xa4), (17179942187, 0xcc),
    (17179942188, 0xe9), (17179942189, 0xdf), (17179942190, 0xa6), (17179942191, 0xcd),
    (17179942192, 0xc9), (17179942193, 0x7e), (17179942194, 0xbe), (17179942195, 0x2d),
    (17179942196, 0x23), (17179942197, 0x5b), (17179942198, 0xa7), (17179942199, 0x48),
    -- the instruction's data, one byte: 1, a claim; and after it the program's address (7…)
    (17179952504, 0x01),
    (17179952505, 0x07)
  ]

/-- A machine holding that input, with the stack where lean-svm puts it, and with both models: the
System program as lean-svm models it and Metaplex Core as `LeanDrop.CoreModel` models it, at 6960
lamports of rent a byte, which is what Solana asks. -/
def goodMachine : SvmState :=
  { mem := fun a => (goodBytes.lookup a).getD 0, cpiHandler := CoreModel.handler 6960 }

/-- **`Ready.claimReady` is `true` of that state**, for the claim whose first account is at
`0x400000008`, with eight accounts, one byte of data and the program's address after it. Lean's
kernel computes it (`decide +kernel`, not `native_decide`): it runs the program's own checks on the
state and evaluates each of the world's tests. -/
theorem the_good_claim_is_ready :
    Ready.claimReady 6960 goodMachine 17179869192 8 17179952505 17179952504 1 = true := by
  decide +kernel

/-- A claim's checks find the drop at the entry `d` after the first, and if the byte at `offPictures`
of `d`'s data is 0, the drop has no pictures. -/
theorem noPics_of_drop {s : SvmState} {a0 : AccountView} {progId : Ptr} {d : AccountView}
    (hf : Follows s a0 d) (h0 : (s.readU8 (AccountView.dataPtr d + offPictures)).toUInt64 = 0) :
    ∀ c : ClaimAccounts, ClaimChecked s a0 progId c → NoPictures s c := fun c hc => by
  have e : c.drop = d := (hc.buyer.1 ▸ hc.drop.1).unique hf
  unfold NoPictures; rw [e]; exact h0

/-- **A good claim can be**, on a machine with both models: `claim_goes_through` is not true for want
of anything it could be about. There are a rent, a state of lean-svm's machine and a claim's
arguments of which all three of its hypotheses hold at once. -/
theorem claim_ready_can_hold :
    ∃ (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
      (ixLen : UInt64),
      SystemModelled s ∧ CoreModelled r s ∧ Ready.claimReady r s a0 n progId ixPtr ixLen = true :=
  ⟨6960, goodMachine, 17179869192, 8, 17179952505, 17179952504, 1,
    (modelled_with_handler 6960 goodMachine).1, (modelled_with_handler 6960 goodMachine).2,
    the_good_claim_is_ready⟩

/-- **It is a claim that makes every call a claim on a drop with one treasury can make**: of the
accounts its checks find, the treasury is not the buyer and the drop has a price, all of it the
treasury's, so it pays (`Ready.isPaid`); and there are lamports at the new NFT's address, as if a
stranger had sent them, so it sweeps. With the call to Core that is the System program twice and Core
once. -/
theorem the_good_claim_pays_and_sweeps :
    (Ready.checked? goodMachine 17179869192 8 17179952505 17179952504 1).any
      (fun r => (Ready.payees goodMachine r.1 r.2.1).any (Ready.isPaid r.1) &&
        Ready.stray goodMachine r.1 != 0) = true := by
  decide +kernel

/-- **The claim on that state goes through**, with both models. -/
theorem the_good_claim_goes_through :
    ∃ s', claim 17179869192 8 17179952505 17179952504 1 goodMachine = .ok () s' :=
  claim_goes_through 6960 goodMachine 17179869192 8 17179952505 17179952504 1
    (modelled_with_handler 6960 goodMachine).1 (modelled_with_handler 6960 goodMachine).2
    the_good_claim_is_ready (noPics_of_drop (d := 17179879528) rfl (by decide +kernel))

/-- **A claim that goes through exists.** There are a state of lean-svm's machine and a claim's
arguments from which `LeanDrop.claim` ends in `.ok`.

What this shows: the theorems here that begin "if a claim went through" are about something, and so
is `claim_goes_through`; and that the program, the model of the System program and the model of Core
fit together from the first check to the last write, on one input: an open drop with a price, a
collection as Core leaves one, a buyer with lamports, and a new NFT's address a stranger has sent
lamports to.

What it does not show: anything about the real Metaplex Core or a real validator. The machine is
lean-svm's, its other programs are the two models, and the input was written by hand to be what a
validator would lay out, not taken from one. (That the compiled program does on a real input what
this Lean does, beside the real Core, is `make diff`'s to test.) -/
theorem a_claim_goes_through :
    ∃ (s : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
      (s' : SvmState), claim a0 n progId ixPtr ixLen s = .ok () s' := by
  obtain ⟨s', h⟩ := the_good_claim_goes_through
  exact ⟨goodMachine, 17179869192, 8, 17179952505, 17179952504, 1, s', h⟩

/-! ## A claim that splits the price

The same input, but for a drop that splits its price between two treasuries, 60 and 40 percent, the
second of them a full entry of its own after Metaplex Core's, as a validator lays out the ninth
account of a claim on such a drop. -/

/-- The bytes of that input: those of `goodBytes`, but for what is written first (the first of an
address's bytes in the list is the one the machine holds). The drop has two treasuries, with shares of
60 and 40, and records the second's address (8…); the second is a writable full entry after Core's,
holding 1000000 lamports; and the instruction's data and the program's address come after it. -/
def splitBytes : List (UInt64 × UInt8) :=
  [
    -- the drop: two treasuries, the first with 60 percent of the price and the second with 40
    (17179880068, 0x02), (17179880064, 0x3c), (17179880065, 0x28),
    -- and the second treasury's address, which begins with 8
    (17179879968, 0x08),
    -- the second treasury: a full entry where Core's ends, writable, with an address that begins
    -- with 8, holding 1000000 lamports
    (17179952496, 0xff), (17179952498, 0x01),
    (17179952504, 0x08), (17179952505, 0x00),
    (17179952568, 0x40), (17179952569, 0x42), (17179952570, 0x0f),
    -- the instruction's data, one byte: 1, a claim; and after it the program's address (7…)
    (17179962840, 0x01),
    (17179962841, 0x07)
  ] ++ goodBytes

/-- A machine holding that input, with both models, as `goodMachine`. -/
def splitMachine : SvmState :=
  { mem := fun a => (splitBytes.lookup a).getD 0, cpiHandler := CoreModel.handler 6960 }

/-- **`Ready.claimReady` is `true` of that state**, for the claim with nine accounts whose first is
at `0x400000008`. Lean's kernel computes it. -/
theorem the_split_claim_is_ready :
    Ready.claimReady 6960 splitMachine 17179869192 9 17179962841 17179962840 1 = true := by
  decide +kernel

/-- **It pays both treasuries**: of the accounts and the other treasuries its checks find, the first
treasury and the second are paid something each (`Ready.isPaid`), 600 and 400 lamports of the price
of 1000. -/
theorem the_split_claim_pays_both :
    (Ready.checked? splitMachine 17179869192 9 17179962841 17179962840 1).any
      (fun r => Ready.isPaid r.1 (r.1.treasury, Ready.rest splitMachine r.1) &&
        Ready.isPaid r.1 (r.2.1.t2, Ready.cut splitMachine r.1 1) &&
        Ready.rest splitMachine r.1 == 600 && Ready.cut splitMachine r.1 1 == 400) = true := by
  decide +kernel

/-- **A claim that splits the price goes through**, with both models. -/
theorem the_split_claim_goes_through :
    ∃ s', claim 17179869192 9 17179962841 17179962840 1 splitMachine = .ok () s' :=
  claim_goes_through 6960 splitMachine 17179869192 9 17179962841 17179962840 1
    (modelled_with_handler 6960 splitMachine).1 (modelled_with_handler 6960 splitMachine).2
    the_split_claim_is_ready (noPics_of_drop (d := 17179879528) rfl (by decide +kernel))

/-! ## A claim of three NFTs

The same input, but for a claim of three NFTs: after Metaplex Core's entry, where the good claim's
instruction's data was, two more new assets, each a full entry that signed and is writable, with no
data and the System program's, the first holding 7 lamports a stranger sent it; and the instruction's
data and the program's address after them. The drop, with one treasury and no limit per wallet, has
minted none of its ten. -/

/-- The bytes of that input: those of `goodBytes`, but for what is written first. -/
def tripleBytes : List (UInt64 × UInt8) :=
  [
    -- the second new asset: a full entry where Core's ends, which signed and is writable, with an
    -- address that begins with 9, the System program's, with no data, and 7 lamports
    (17179952496, 0xff), (17179952497, 0x01), (17179952498, 0x01),
    (17179952504, 0x09), (17179952505, 0x00),
    (17179952568, 0x07),
    -- the third: a full entry where the second's ends, which signed and is writable, with an address
    -- that begins with 10, the System program's, with no data
    (17179962832, 0xff), (17179962833, 0x01), (17179962834, 0x01),
    (17179962840, 0x0a),
    -- the instruction's data, one byte: 1, a claim; and after it the program's address (7…)
    (17179973176, 0x01),
    (17179973177, 0x07)
  ] ++ goodBytes

/-- A machine holding that input, with both models, as `goodMachine`. -/
def tripleMachine : SvmState :=
  { mem := fun a => (tripleBytes.lookup a).getD 0, cpiHandler := CoreModel.handler 6960 }

/-- **`Ready.claimReady` is `true` of that state**, for the claim with ten accounts whose first is at
`0x400000008`: eight, and two new assets past the first. Lean's kernel computes it. -/
theorem the_triple_claim_is_ready :
    Ready.claimReady 6960 tripleMachine 17179869192 10 17179973177 17179973176 1 = true := by
  decide +kernel

/-- **It is a claim of three NFTs, numbered one after another**: its checks find the two new assets
past the first, at the two entries after Core's, so it mints three, and the numbers `Ready` works out
their costs by are 1, 2 and 3. -/
theorem the_triple_claim_is_of_three :
    (Ready.checked? tripleMachine 17179869192 10 17179973177 17179973176 1).any
      (fun r => r.2.2.2.1 == [17179952496, 17179962832] && Ready.nfts r.2.2.2.1 == 3 &&
        (List.range (Ready.nfts r.2.2.2.1)).map (Ready.numberOf tripleMachine r.1) == [1, 2, 3]) = true := by
  decide +kernel

/-- **The claim of three NFTs goes through**, with both models. -/
theorem the_triple_claim_goes_through :
    ∃ s', claim 17179869192 10 17179973177 17179973176 1 tripleMachine = .ok () s' :=
  claim_goes_through 6960 tripleMachine 17179869192 10 17179973177 17179973176 1
    (modelled_with_handler 6960 tripleMachine).1 (modelled_with_handler 6960 tripleMachine).2
    the_triple_claim_is_ready (noPics_of_drop (d := 17179879528) rfl (by decide +kernel))

/-- **And it mints three NFTs, numbered 1, 2 and 3**: the claim goes through, and the drop's counts
after it are those of three of the model's claims from none minted, numbered 1, 2 and 3, all going
through; the drop counts 3 minted (`good_claim_counts`). -/
theorem the_triple_claim_mints_three :
    ∃ (s' : SvmState) (c : ClaimAccounts),
      claim 17179869192 10 17179973177 17179973176 1 tripleMachine = .ok () s' ∧
      ClaimChecked tripleMachine 17179869192 17179973177 c ∧
      Math.claimK (asDrop 10 1000 0 0) 3 =
        some ([1, 2, 3], asDrop 10 1000 (s'.readU64 (AccountView.dataPtr c.drop + offMinted))
          (s'.readU64 (AccountView.dataPtr c.drop + offCollected))) ∧
      (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat = 3 := by
  obtain ⟨s', c, h, hc, -, -, hmodel, hm, -⟩ := good_claim_counts 6960 tripleMachine 17179869192 10
    17179973177 17179973176 1 (modelled_with_handler 6960 tripleMachine).1
    (modelled_with_handler 6960 tripleMachine).2 the_triple_claim_is_ready
    (noPics_of_drop (d := 17179879528) rfl (by decide +kernel))
  -- the drop is the second entry: one treasury, no limit per wallet, none minted of ten at 1000
  have hf : Follows tripleMachine 17179869192 17179879528 := rfl
  have hdrop : c.drop = 17179879528 := (hc.buyer.1 ▸ hc.drop.1).unique hf
  have hk : (10 - fixedOf tripleMachine c).toNat + 1 = 3 := by
    unfold fixedOf
    rw [hdrop]
    decide +kernel
  have h0 : tripleMachine.readU64 (AccountView.dataPtr c.drop + offMinted) = 0 := by
    rw [hdrop]; decide +kernel
  have h0' : tripleMachine.readU64 (AccountView.dataPtr c.drop + offCollected) = 0 := by
    rw [hdrop]; decide +kernel
  have hcap : tripleMachine.readU64 (AccountView.dataPtr c.drop + offCap) = 10 := by
    rw [hdrop]; decide +kernel
  have hpr : VerifyWindow.priceNow tripleMachine (AccountView.dataPtr c.drop) = 1000 := by
    rw [hdrop]; decide +kernel
  simp only [hk, h0, h0', hcap, hpr] at hmodel hm
  refine ⟨s', c, h, hc, hmodel, hm⟩

/-! ## A claim in a drop's second phase

The good claim's input, but for a drop that sells in two phases: the first from time 100 at the
drop's price, 1000 lamports, and the second from time 200 at 2000, with no stop and no allowlist in
either; and a clock at time 300, in the second phase. -/

/-- The bytes of that input: those of `goodBytes`, but for what is written first. The drop starts at
100 (`offStart`), its second phase at 200 (`offPhase2`) at a price of 2000, and it has two phases
(`offPhases`). -/
def phaseBytes : List (UInt64 × UInt8) :=
  [
    -- the start: 100
    (17179879888, 0x64),
    -- the second phase: from 200, at 2000 lamports
    (17179880072, 0xc8), (17179880080, 0xd0), (17179880081, 0x07),
    -- two phases
    (17179880168, 0x02)
  ] ++ goodBytes

/-- A machine holding that input, with both models, as `goodMachine`, and a clock at time 300. -/
def phaseMachine : SvmState :=
  { mem := fun a => (phaseBytes.lookup a).getD 0, cpiHandler := CoreModel.handler 6960,
    unixTimestamp := 300 }

/-- **`Ready.claimReady` is `true` of that state**, for the good claim's arguments. Lean's kernel
computes it. -/
theorem the_phase_claim_is_ready :
    Ready.claimReady 6960 phaseMachine 17179869192 8 17179952505 17179952504 1 = true := by
  decide +kernel

/-- **It is in the second phase, and pays that phase's price**: of the accounts its checks find, the
claim is in phase 2 (`Ready.phase`), its price is 2000 (`Ready.price`), and all of it is the
treasury's. -/
theorem the_phase_claim_pays_the_second_price :
    (Ready.checked? phaseMachine 17179869192 8 17179952505 17179952504 1).any
      (fun r => Ready.phase phaseMachine r.1 == 2 && Ready.price phaseMachine r.1 == 2000 &&
        Ready.rest phaseMachine r.1 == 2000) = true := by
  decide +kernel

/-- **The claim in the second phase goes through, and counts its phase's price as collected**, with
both models: it mints one NFT, numbered 1, and the drop counts 2000 lamports collected, the second
phase's price, not the drop's own 1000 (`good_claim_counts`). -/
theorem the_phase_claim_collects_the_second_price :
    ∃ (s' : SvmState) (c : ClaimAccounts),
      claim 17179869192 8 17179952505 17179952504 1 phaseMachine = .ok () s' ∧
      ClaimChecked phaseMachine 17179869192 17179952505 c ∧
      (s'.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat = 1 ∧
      (s'.readU64 (AccountView.dataPtr c.drop + offCollected)).toNat = 2000 := by
  obtain ⟨s', c, h, hc, -, -, -, hm, hcol⟩ := good_claim_counts 6960 phaseMachine 17179869192 8
    17179952505 17179952504 1 (modelled_with_handler 6960 phaseMachine).1
    (modelled_with_handler 6960 phaseMachine).2 the_phase_claim_is_ready
    (noPics_of_drop (d := 17179879528) rfl (by decide +kernel))
  have hf : Follows phaseMachine 17179869192 17179879528 := rfl
  have hdrop : c.drop = 17179879528 := (hc.buyer.1 ▸ hc.drop.1).unique hf
  have hk : (8 - fixedOf phaseMachine c).toNat + 1 = 1 := by
    unfold fixedOf
    rw [hdrop]
    decide +kernel
  have h0 : phaseMachine.readU64 (AccountView.dataPtr c.drop + offMinted) = 0 := by
    rw [hdrop]; decide +kernel
  have h0' : phaseMachine.readU64 (AccountView.dataPtr c.drop + offCollected) = 0 := by
    rw [hdrop]; decide +kernel
  have hpr : VerifyWindow.priceNow phaseMachine (AccountView.dataPtr c.drop) = 2000 := by
    rw [hdrop]; decide +kernel
  simp only [hk, h0, h0', hpr] at hm hcol
  exact ⟨s', c, h, hc, hm, hcol⟩

end LeanDrop.VerifyReady
