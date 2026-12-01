import LeanDrop.Ready
import LeanDrop.VerifyCore

/-!
# A good claim goes through

Every other theorem here about an instruction begins "if it went through". None says an instruction
*will* go through, so none rules out a way of blocking claims: the program once refused any claim
whose new NFT's address a stranger had sent a lamport to, and it was a test that found that, not a
proof. This file is the other direction, for a claim.

* `claim_goes_through`: on a machine whose other programs are the System program as lean-svm models
  it (`SystemModelled`) and Metaplex Core as `LeanDrop.CoreModel` models it (`CoreModelled`), a claim
  of which `LeanDrop.Ready.claimReady` is `true` ends in `.ok`.
* `good_claim_mints`: and so it left what `LeanDrop.VerifyCore.claim_mints` says a claim that goes
  through leaves (`LeanDrop.VerifyCore.Minted`): the NFT, the lamports moved, the collection's counts.
* `ready_assumptions`, `ready_distinct`: `claimReady` gives what the other theorems about a claim
  assume of the machine, the drop and the input (`Setting`, `Lengths`, `DistinctAccounts` of the
  claim's eight accounts, `CollectionFits`), and the other treasuries its checks found
  (`SplitChecked`). `ready_distinct_all`, `ready_distinct_n`: and `DistinctAccounts` of all the
  accounts the claim reads, the receipt and the other treasuries among them, which on a drop with one
  to four treasuries is all `n` it was given.
* `claim_finds_its_split`: and of every claim that goes through, not only good ones, there are other
  treasuries its checks describe (`SplitChecked`), so the theorems that hold of each such are not
  vacuous.
* `claim_ready_can_hold`, `a_claim_goes_through`: it is not about nothing. A state is written out of
  which `claimReady` is `true`, as Lean's kernel computes it, on a machine with both models; so there
  is a claim that goes through. `the_good_claim_pays_and_sweeps`: and it is one that makes all three
  of a claim's calls. `the_split_claim_goes_through`: and so is one on a drop that splits its price
  between two treasuries, paying both.

`claimReady` is in `LeanDrop.Ready`, which is the list of what a claim needs: (a) the claim's own
rules, which are the program's own checks run on the state, and (b) the world's conditions, each a
named test.

## Every kind of claim

The theorem is about every claim: with eight accounts or, on a drop with a limit per wallet, nine,
and one more for each of the drop's treasuries past the first; with each treasury its own account or
the buyer; on a drop with an allowlist or without one. What differs between them is in (a): the
allowlist's proof (`allowRule`), the buyer's receipt (`walletRule`) and the other treasuries
(`splitAccounts`) are among the checks `claimReady` runs. After its checks a claim does three things
that can fail, and they are the same for all: it pays each treasury its part of the price, it sends
the buyer whatever is at the new NFT's address, and it has Core make the NFT and reads it back
(`payAndMint`). What it does after
that is three writes, of the buyer's count to the receipt when there is one and of the drop's two
counts, and a write cannot fail.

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

* *The machine's* (`sizesAreSolanas`, `inputIsLow`, `stackHasRoom`, `stackIsBelowInput`): no one. A
  validator lays every input out so.
* *The drop's* (`prefixesFit`): no one. An opening leaves it so and no instruction of the program
  changes it (`LeanDrop.VerifyWrites.openDrop_lengths`, `LeanDrop.VerifyFrame.claim_keeps_lengths`,
  `LeanDrop.VerifyHandBack.handBack_keeps_lengths`).
* *The buyer's lamports* (`buyerHasThePrice`, `buyerHasTheRent`): the buyer. No one else can take
  lamports from a wallet. (`nothingOverflows` would take more lamports than there are.)
* *The new NFT's account* (`assetIsNew`): the buyer, who makes a new keypair for it. No one else can
  put data at its address or give it to a program. Anyone can send it lamports, and that does not
  matter: there is no condition on them, the claim sends them on to the buyer.
* *The collection's account* (`collectionIsCores`, `collectionIsACollection`, `collectionAuthority`,
  `collectionFits`, `countsNotFull`): while the drop runs, only this program's instructions change it.
  `LeanDrop.VerifyLife` is the proof of that, under its own premises (Core as modelled, and nothing
  but the program's instructions changing the two accounts between them): the collection stays as
  the opening made it but for its two counts, which stay the drop's `minted`, below its cap, which
  is at most what 32 bits hold.
* *How the transaction marked its accounts, and that they are different accounts*
  (`buyerIsWritable`, `treasuriesAreWritable`, `assetIsWritable`, `collectionIsWritable`,
  `distinctAddresses`): whoever makes the transaction, which the buyer signs. (One of these is not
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
  -- an address of the eight accounts' entries, up to Core's key, is off the other treasuries'
  -- lamports when it is off the buyer's
  have hoff : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) := by
    intro x h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rcases m2 with e | ⟨e, -⟩
      · rw [e]; exact h2
      · omega
    · rcases m3 with e | ⟨e, -⟩
      · rw [e]; exact h2
      · omega
    · rcases m4 with e | ⟨e, -⟩
      · rw [e]; exact h2
      · omega
  have hfb3 : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = b.mem x :=
    fun x h0 hc h1 h2 h3 => by
      obtain ⟨o2, o3, o4⟩ := hoff x h0 hc h1
      exact hfb x h0 h1 h2 o2 o3 o4 h3
  have hbase3 : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → u.mem x = b.mem x :=
    fun x h0 hc h1 h2 h3 => by
      obtain ⟨o2, o3, o4⟩ := hoff x h0 hc h1
      exact hbase x h0 h1 h2 o2 o3 o4 h3
  clear hoff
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
      (fun i hi => hfb3 _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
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
  have hsk : ∀ p q : UInt64, c.buyer.toNat ≤ p.toNat → c.buyer.toNat ≤ q.toNat →
      p.toNat + 32 ≤ c.coreProg.toNat + 88 → q.toNat + 32 ≤ c.coreProg.toNat + 88 →
      (∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) ∧
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) ∧
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat)) →
      (∀ x : UInt64, q.toNat ≤ x.toNat → x.toNat < q.toNat + 32 →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) ∧
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) ∧
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat)) →
      (SameKey t p q ↔ SameKey b p q) :=
    fun p q hp hq hpw hqw hpo hqo => sameKey_congr (by omega) (by omega)
      (fun x h1 h2 => hfb3 x (by omega) (by omega) (hpo x h1 h2).1 (hpo x h1 h2).2.1
        (hpo x h1 h2).2.2)
      (fun x h1 h2 => hfb3 x (by omega) (by omega) (hqo x h1 h2).1 (hqo x h1 h2).2.1
        (hqo x h1 h2).2.2)
  -- and off the lamports of the three, each account is as the base state has it
  have reg : ∀ {st : SvmState}, (∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
        x.toNat < c.coreProg.toNat + 88 →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → st.mem x = b.mem x) →
      (∀ x : UInt64, c.buyer.toNat ≤ x.toNat → x.toNat < c.buyer.toNat + 72 → st.mem x = b.mem x) ∧
      (∀ x : UInt64, c.auth.toNat ≤ x.toNat → x.toNat < c.auth.toNat + 88 → st.mem x = b.mem x) ∧
      (∀ x : UInt64, c.collection.toNat ≤ x.toNat → x.toNat < c.asset.toNat + 72 →
        st.mem x = b.mem x) ∧
      (∀ x : UInt64, c.asset.toNat + 80 ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
        st.mem x = b.mem x) := by
    intro st hst
    exact ⟨fun x h1 h2 => hst x (by omega) (by omega) (by omega) (by omega) (by omega),
      fun x h1 h2 => hst x (by omega) (by omega) (by omega) (by omega) (by omega),
      fun x h1 h2 => hst x (by omega) (by omega) (by omega) (by omega) (by omega),
      fun x h1 h2 => hst x (by omega) h2 (by omega) (by omega) (by omega)⟩
  obtain ⟨-, -, tC, -⟩ := reg hfb3
  obtain ⟨uB, -, uC, uA⟩ := reg hbase3
  clear reg
  have k01 : CoreModel.keyEq t.mem (c.asset + 8) (c.collection + 8) = false :=
    Bool.eq_false_iff.mpr fun hk => d01 ((hsk (c.asset + 8) (c.collection + 8) (by aw) (by aw)
      (by aw) (by aw)
      (fun x h1 h2 => by revert h1 h2; aw) (fun x h1 h2 => by revert h1 h2; aw)).mp
      ((keyEq_iff t _ _).mp hk))
  have k03 : CoreModel.keyEq t.mem (c.asset + 8) (c.buyer + 8) = false :=
    Bool.eq_false_iff.mpr fun hk => d03 ((hsk (c.asset + 8) (c.buyer + 8) (by aw) (by aw)
      (by aw) (by aw)
      (fun x h1 h2 => by revert h1 h2; aw) (fun x h1 h2 => by revert h1 h2; aw)).mp
      ((keyEq_iff t _ _).mp hk))
  have k13 : CoreModel.keyEq t.mem (c.collection + 8) (c.buyer + 8) = false :=
    Bool.eq_false_iff.mpr fun hk => d13 ((hsk (c.collection + 8) (c.buyer + 8) (by aw) (by aw)
      (by aw) (by aw)
      (fun x h1 h2 => by revert h1 h2; aw) (fun x h1 h2 => by revert h1 h2; aw)).mp
      ((keyEq_iff t _ _).mp hk))
  have k23 : CoreModel.keyEq t.mem (c.auth + 8) (c.buyer + 8) = false :=
    Bool.eq_false_iff.mpr fun hk => d23 ((hsk (c.auth + 8) (c.buyer + 8) (by aw) (by aw)
      (by aw) (by aw)
      (fun x h1 h2 => by revert h1 h2; aw) (fun x h1 h2 => by revert h1 h2; aw)).mp
      ((keyEq_iff t _ _).mp hk))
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
    · rw [hwAdef, uC (c.asset + ABI.accIsWritableOffset) (by aw) (by aw)]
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
        exact (readU64_congr (by aw) fun x h1 h2 => uA x (by revert h1; aw) (by revert h2; aw)).trans
          hnew.1
      · exact (isSystem_iff t _).mpr (isSystem_congr (s := t) (t := b) (p := c.asset + 40) (by aw)
          (fun x h1 h2 => (tC x (by revert h1; aw) (by revert h2; aw)).symm) hnew.2)
    · rw [hwCdef, uC (c.collection + ABI.accIsWritableOffset) (by aw) (by aw)]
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
        exact (keyEq_iff t _ _).mpr ((hsk (c.collection + 40) (c.coreProg + 8) (by aw) (by aw)
          (by aw) (by aw) (fun x h1 h2 => by revert h1 h2; aw)
          (fun x h1 h2 => by revert h1 h2; aw)).mpr (hcc.sameKey hcore))
      · show (49 : UInt64) ≤ LC
        apply UInt64.le_iff_toNat_le.mpr
        rw [hLC, readU64_congr (s := u) (t := b) (by aw) fun x h1 h2 =>
          uC x (by revert h1; aw) (by revert h2; aw)]
        show 49 ≤ _
        omega
      · exact (tC _ (by aw) (by aw)).trans h5
    · unfold CoreModel.metaSigner
      rw [hmp]
      show (t.mem (buf + 40 + 32 + 9) != 0) = true
      rw [C.m2.signer]
      rfl
    · rw [hk2]
      exact (keyEq_iff t _ _).mpr ((hsk (c.auth + 8) (c.collection + 88 + 1) (by aw) (by aw)
        (by aw) (by aw) (fun x h1 h2 => by revert h1 h2; aw)
        (fun x h1 h2 => by revert h1 h2; aw)).mpr hauth)
    · rw [hwBdef, uB (c.buyer + ABI.accIsWritableOffset) (by aw) (by aw)]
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

/-- `mint`, up to its call to Metaplex Core: it always gets there, in a state `u` of which what
`LeanDrop.VerifyFrame.mint_run` says of that state holds, and if the call and the check after it then
go through, `mint` does. -/
theorem mint_at {c : ClaimAccounts} {number : UInt64} {t : SvmState}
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
        (t.readBytes (AccountView.dataPtr c.drop + offUri)
          (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ++ decimal number.toNat
          ++ dotJson) →
      u.cpiHandler = t.cpiHandler → accs.toNat + 72 = data.toNat → dataLen.toNat ≤ 216 →
      ∃ s', (coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
          (t.readU8 (AccountView.dataPtr c.drop + offBump)) >>= fun _ =>
        checkMinted c.asset c.buyer c.collection data dataLen) u = .ok () s') :
    ∃ s', mint c number t = .ok () s' := by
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
  refine runs_step (VerifyNames.createData_ok _ _ _ _) (fun dataLen t2 hcd => ?_)
  obtain ⟨hbytes, -, hlen, hsp2, hmem2⟩ := VerifyNames.createData_run data (AccountView.dataPtr c.drop)
    number dataLen t1 t2 (hl.of_frame (by rw [hmem1]) (by rw [hmem1]))
    (by omega) (by omega) (by rw [hsp1]; omega) (by omega) (by rw [hsp1]; omega) (by rw [hsp1]; omega)
    hcd
  have hh2 := createData_handler hcd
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
      (t.readBytes (AccountView.dataPtr c.drop + offUri)
        (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ++ decimal number.toNat
        ++ dotJson) := by
    have e1 : ∀ (a : UInt64) (k : Nat), t1.readBytes a k = t.readBytes a k :=
      fun a k => VerifyNames.readBytes_congr fun i _ => by rw [hmem1]
    have e2 : ∀ a : UInt64, t1.readU8 a = t.readU8 a :=
      fun a => by show t1.mem a = t.mem a; rw [hmem1]
    rw [e1, e1, e2, e2] at hbytes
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
    {sp : Splits}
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
        + ((t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat + (decimal number.toNat).length
          + 5)).toUInt64 + CoreModel.assetFee).toNat
      ≤ (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat) :
    ∃ s', mint c number t = .ok () s' := by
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
  refine mint_at hl (by omega) ⟨by omega, by omega⟩
    fun u accs data dataLen hspu haccs hup r0 r1 r2 r3 r4 r5 hbytes hh hdat hdl => ?_
  obtain ⟨name, hname⟩ : ∃ name, name = t.readBytes (AccountView.dataPtr c.drop + offName)
      (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat ++ decimal number.toNat := ⟨_, rfl⟩
  obtain ⟨uri, huri⟩ : ∃ uri, uri = t.readBytes (AccountView.dataPtr c.drop + offUri)
      (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat ++ decimal number.toNat
      ++ dotJson := ⟨_, rfl⟩
  rw [← hname, ← huri] at hbytes
  have hnl : name.length = (t.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
      + (decimal number.toNat).length := by
    rw [hname, List.length_append, VerifyNames.readBytes_length]
  have hul : uri.length = (t.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat
      + (decimal number.toNat).length + 5 := by
    rw [huri, List.length_append, List.length_append, VerifyNames.readBytes_length]
    rfl
  rw [← hnl, ← hul] at hpaid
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
  have hoff : ∀ x : UInt64, c.buyer.toNat + 80 ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) ∧
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) := by
    intro x h0 h1
    refine ⟨?_, ?_, ?_⟩
    · rcases m2 with e | ⟨e, -⟩ <;> omega
    · rcases m3 with e | ⟨e, -⟩ <;> omega
    · rcases m4 with e | ⟨e, -⟩ <;> omega
  have uB : ∀ x : UInt64, c.buyer.toNat ≤ x.toNat → x.toNat < c.buyer.toNat + 72 →
      u.mem x = b.mem x := fun x h1 h2 => hbu x (by omega) (by omega) (by omega)
        (by rcases m2 with e | ⟨e, -⟩ <;> omega) (by rcases m3 with e | ⟨e, -⟩ <;> omega)
        (by rcases m4 with e | ⟨e, -⟩ <;> omega) (by omega)
  have uAu : ∀ x : UInt64, c.auth.toNat ≤ x.toNat → x.toNat < c.auth.toNat + 88 →
      u.mem x = b.mem x := fun x h1 h2 => hbu x (by omega) (by omega) (by omega)
        (hoff x (by omega) (by omega)).1 (hoff x (by omega) (by omega)).2.1
        (hoff x (by omega) (by omega)).2.2 (by omega)
  have uC : ∀ x : UInt64, c.collection.toNat ≤ x.toNat → x.toNat < c.asset.toNat + 72 →
      u.mem x = b.mem x := fun x h1 h2 => hbu x (by omega) (by omega) (by omega)
        (hoff x (by omega) (by omega)).1 (hoff x (by omega) (by omega)).2.1
        (hoff x (by omega) (by omega)).2.2 (by omega)
  have uA : ∀ x : UInt64, c.asset.toNat + 80 ≤ x.toNat → x.toNat < c.coreProg.toNat + 88 →
      u.mem x = b.mem x := fun x h1 h2 => hbu x (by omega) (by omega) (by omega)
        (hoff x (by omega) (by omega)).1 (hoff x (by omega) (by omega)).2.1
        (hoff x (by omega) (by omega)).2.2 (by omega)
  have hcoreU : IsCore u (AccountView.keyPtr c.coreProg) :=
    isCore_of_bytes (s := u) (t := b) (p := c.coreProg + 8) (q := c.coreProg + 8)
      (fun i hi => uA _ (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)
        (by rw [VerifyNames.toNat_add_ofNat _ _ (by aw)]; aw)) W.core
  have hdistU : ¬ SameKey u (AccountView.keyPtr c.auth) (AccountView.keyPtr c.buyer) :=
    fun hk => W.auth_buyer ((sameKey_congr (p := c.auth + 8) (q := c.buyer + 8) (by aw) (by aw)
      (fun x h1 h2 => uAu x (by revert h1; aw) (by revert h2; aw))
      (fun x h1 h2 => uB x (by revert h1; aw) (by revert h2; aw))).mp hk)
  have hfitsU : CollectionFits u c.collection :=
    (W.fits.of_frame (by omega) fun x h1 h2 _ => uC x (by omega) (by omega)).1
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
theorem payAndMint_goes {c : ClaimAccounts} {sp : Splits} {number price r : UInt64}
    {b t : SvmState}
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
          + ((b.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat
            + (decimal number.toNat).length + 5))) * r.toNat + CoreModel.assetFee.toNat)
      ≤ (b.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
        + (b.readU64 (c.asset + ABI.accLamportsOffset)).toNat) :
    ∃ s', payAndMint c sp number price t = .ok () s' := by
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
  refine mint_goes (r := r) (b := b) (((hmodel.of_handler ph).of_handler qh)) (hl.of_frame n9 n10)
    (by omega) (by omega) L qfr W qz ?_
  have e9 : s5.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = b.readU8 (AccountView.dataPtr c.drop + offNameLen) := n9
  have e10 : s5.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = b.readU8 (AccountView.dataPtr c.drop + offUriLen) := n10
  rw [e9, e10, qb]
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

/-- A good claim's own checks passed, finding the accounts `c` and the other treasuries `sp`, leaving
a state `t`; and the world's conditions hold of them. -/
theorem ready_checked {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (h : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (c : ClaimAccounts) (sp : Splits) (last : AccountView) (t : SvmState),
      Ready.claimChecks a0 n progId ixPtr ixLen s = .ok (c, sp, last) t ∧
      (Ready.sizesAreSolanas s c sp && Ready.inputIsLow c && Ready.stackHasRoom s &&
        Ready.stackIsBelowInput s c && Ready.prefixesFit s c && Ready.buyerHasThePrice s c sp &&
        Ready.buyerHasTheRent r s c sp && Ready.nothingOverflows s c sp && Ready.assetIsNew s c &&
        Ready.collectionIsCores s c && Ready.collectionIsACollection s c &&
        Ready.collectionAuthority s c && Ready.collectionFits s c && Ready.countsNotFull s c &&
        Ready.buyerIsWritable s c && Ready.treasuriesAreWritable s c sp &&
        Ready.assetIsWritable s c && Ready.collectionIsWritable s c &&
        Ready.distinctAddresses s c sp last && Ready.assetSigned s c && Ready.buyerIsAWallet s c &&
        Ready.buyerStaysRentExempt r s c sp && Ready.treasuriesStayRentExempt r s c sp) = true := by
  unfold Ready.claimReady Ready.checked? at h
  cases hk : Ready.claimChecks a0 n progId ixPtr ixLen s with
  | ok cs t =>
    rw [hk] at h
    obtain ⟨c, sp, last⟩ := cs
    exact ⟨c, sp, last, t, rfl, h⟩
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
theorem ready_apart {s : SvmState} {c : ClaimAccounts} {sp : Splits} {last : AccountView}
    (h : Ready.distinctAddresses s c sp last = true) :
    [c.buyer, c.drop, c.auth, c.collection, c.asset, c.sysProg, c.coreProg].Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) ∧
    (c.treasury ≠ c.buyer →
      [c.buyer, c.drop, c.auth, c.treasury, c.collection, c.asset, c.sysProg, c.coreProg].Pairwise
        (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q))) := by
  have hp0 : (Ready.entries c sp last).Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) :=
    (allPairs_pairwise h).imp fun {p q} hpq hk => by
      rw [(keyEq_iff s _ _).mpr hk] at hpq
      exact absurd hpq (by decide)
  unfold Ready.entries at hp0
  have hp := (hp0.sublist (List.sublist_append_left _ _)).sublist (List.sublist_append_left _ _)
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
    {sp : Splits} {last : AccountView} (hc : ClaimChecked s a0 progId c)
    (hnew : Ready.assetIsNew s c = true) (hcc : Ready.collectionIsCores s c = true)
    (hk : Ready.collectionIsACollection s c = true) (hauth : Ready.collectionAuthority s c = true)
    (hfits : Ready.collectionFits s c = true) (hcnt : Ready.countsNotFull s c = true)
    (hwb : Ready.buyerIsWritable s c = true) (hwa : Ready.assetIsWritable s c = true)
    (hwc : Ready.collectionIsWritable s c = true)
    (hdis : Ready.distinctAddresses s c sp last = true) : Good s c := by
  obtain ⟨P7, -⟩ := ready_apart hdis
  obtain ⟨hb, P6⟩ := List.pairwise_cons.mp P7
  obtain ⟨-, P5⟩ := List.pairwise_cons.mp P6
  obtain ⟨-, P4⟩ := List.pairwise_cons.mp P5
  obtain ⟨hcl, -⟩ := List.pairwise_cons.mp P4
  unfold Ready.assetIsNew at hnew
  simp only [Bool.and_eq_true, beq_iff_eq] at hnew
  unfold Ready.countsNotFull at hcnt
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcnt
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
      counts := hcnt
      asset_collection := fun h => hcl c.asset (by simp) h.symm
      asset_buyer := fun h => hb c.asset (by simp) h.symm
      collection_buyer := fun h => hb c.collection (by simp) h.symm
      auth_buyer := fun h => hb c.auth (by simp) h.symm }

/-- The machine's conditions, from `Ready.claimReady`'s tests of them: they are
`LeanDrop.VerifyFrame.Setting`. -/
theorem ready_setting {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (h1 : Ready.sizesAreSolanas s c sp = true)
    (h2 : Ready.inputIsLow c = true) (h3 : Ready.stackHasRoom s = true)
    (h4 : Ready.stackIsBelowInput s c = true) : Setting s c sp :=
  ⟨fun A hA => of_decide_eq_true (List.all_eq_true.mp h1 A hA), of_decide_eq_true h2,
    of_decide_eq_true h3, of_decide_eq_true h4⟩

/-- **`Ready.distinctAddresses` is `DistinctAccounts`** of a claim's eight accounts, on the machine a
claim runs on: no two full entries of the input's first eight hold the same address. (The fourth entry
is the treasury's own, and then the test compared it with the other seven; or it is a reference back
to the buyer, which is not a full entry.) -/
theorem ready_distinct {s : SvmState} {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts}
    {sp : Splits} {last : AccountView} (hc : ClaimChecked s a0 progId c) (hs : Setting s c sp)
    (hdis : Ready.distinctAddresses s c sp last = true) : DistinctAccounts s a0 8 := by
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
    {sp : Splits} (hc : ClaimChecked s a0 progId c) (hs : Setting s c sp) :
    Layout s c ⟨c.buyer, c.buyer, c.buyer⟩ ∧
      c.coreProg.toNat + lenOf s c.coreProg + 10343 < 2 ^ 49 := by
  have z1 := hs.sizes c.buyer (by simp)
  have z3 := hs.sizes c.auth (by simp)
  have z4 := hs.sizes c.treasury (by simp)
  have z5 := hs.sizes c.collection (by simp)
  have z6 := hs.sizes c.asset (by simp)
  have z7 := hs.sizes c.sysProg (by simp)
  have z8 := hs.sizes c.coreProg (by simp)
  have z2 : lenOf s c.drop = 560 := by rw [hc.open_drop.size]; rfl
  have hlow := hs.low
  have b1 := follows_bounds hc.drop.1 hc.buyer.2 (by omega)
  have b2 := follows_bounds hc.auth.1 hc.drop.2 (by omega)
  rcases hc.treasury with ⟨f3, full3, f4⟩ | ⟨hown, fourth, f3, -, hcoll⟩
  · have b3 := follows_bounds f3 hc.auth.2 (by omega)
    have b4 := follows_bounds f4 full3 (by omega)
    have b5 := follows_bounds hc.asset.1 hc.collection (by omega)
    have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
    have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
    exact ⟨⟨by omega, by omega, Or.inr ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega,
      by omega, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h, fun h => absurd rfl h,
      fun h => absurd rfl h⟩, by omega⟩
  · have b3 := follows_bounds f3 hc.auth.2 (by omega)
    have b4 : c.collection.toNat = fourth.toNat + 8 := by rw [hcoll]; aw
    have b5 := follows_bounds hc.asset.1 hc.collection (by omega)
    have b6 := follows_bounds hc.sysProg.1 hc.asset.2 (by omega)
    have b7 := follows_bounds hc.coreProg.1 hc.sysProg.2 (by omega)
    exact ⟨⟨by omega, by omega, Or.inl (by rw [hown]), by omega, by omega, by omega, by omega,
      by omega, Or.inl rfl, Or.inl rfl, Or.inl rfl, fun h => absurd rfl h, fun h => absurd rfl h,
      fun h => absurd rfl h⟩, by omega⟩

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
      (Setting s c sp → SplitChecked s c sp) := by
  unfold claim at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨cap, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨price, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨collected, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨⟨number, newCollected⟩, s1, hstep, h⟩ := bind_ok h
  obtain rfl := claimStep_same hstep
  simp only at h
  obtain ⟨_, sw, hwin, h⟩ := bind_ok h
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
  refine ⟨c, sp', hc, fun hs => ?_⟩
  -- where the eight accounts are
  obtain ⟨L8, hlo⟩ := layout_eight hc hs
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
  obtain ⟨-, -, W0⟩ := windowRule_ok hwin (by omega)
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
  refine ⟨⟨last, hlast, ?_⟩⟩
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

/-- **What `Ready.claimReady` says, taken apart.** (a) Each of the claim's own checks went through,
in the order `LeanDrop.claim` runs them and each from the state the one before left: the accounts
(`ClaimChecked`), the drop's numbers, the time, the allowlist, the limit per wallet and the drop's
other treasuries, which are as the state the claim began in has them (`SplitChecked`). (b) The
machine is one a claim runs on (`Setting`), the drop's prefixes fit (`Lengths`), the world is as a
claim needs it (`Good`), and the tests of the lamports, of the treasuries' being writable and of the
accounts' addresses are `true`. -/
theorem ready_parts {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (c : ClaimAccounts) (sp : Splits) (number newCollected : UInt64) (sw sa t : SvmState)
      (found : Ptr × UInt64 × AccountView),
      claimAccounts a0 progId s = .ok c s ∧ ClaimChecked s a0 progId c ∧
      claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
        (s.readU64 (AccountView.dataPtr c.drop + offCap))
        (s.readU64 (AccountView.dataPtr c.drop + offPrice))
        (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
      windowRule (AccountView.dataPtr c.drop) s = .ok () sw ∧
      allowRule (AccountView.dataPtr c.drop) (AccountView.keyPtr c.buyer) ixPtr ixLen sw
        = .ok () sa ∧
      walletRule c n progId (sa.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        ((sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1) sa = .ok found t ∧
      splitAccounts c found.2.2 (sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 t
        = .ok sp t ∧
      SplitChecked s c sp ∧
      Setting s c sp ∧ Lengths s (AccountView.dataPtr c.drop) ∧ Good s c ∧
      Ready.buyerHasThePrice s c sp = true ∧ Ready.buyerHasTheRent r s c sp = true ∧
      Ready.nothingOverflows s c sp = true ∧ Ready.treasuriesAreWritable s c sp = true ∧
      Ready.distinctAddresses s c sp found.2.2 = true ∧
      (((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∧
          found.2.2 = c.coreProg) ∨
        ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 ≠ 0 ∧
          Follows s c.coreProg found.2.2 ∧ Full s found.2.2 ∧
          s.readU64 (found.2.2 + ABI.accDataLenOffset) = receiptSize)) ∧
      SplitFrom s c found.2.2 (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp := by
  obtain ⟨c, sp, last0, t, hk, hw⟩ := ready_checked hready
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩, g12⟩, g13⟩,
    g14⟩, g15⟩, g16⟩, g17⟩, g18⟩, g19⟩, -⟩, -⟩, -⟩, -⟩ := hw
  unfold Ready.claimChecks at hk
  obtain ⟨c', s1, h1, h⟩ := bind_ok hk
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨cap, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨price, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨collected, s1, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  obtain ⟨⟨number, newCollected⟩, s1, hstep, h⟩ := bind_ok h
  obtain rfl := claimStep_same hstep
  obtain ⟨_, sw, hwin, h⟩ := bind_ok h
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
  obtain ⟨he, -⟩ := pure_ok h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  -- the machine, and where the eight accounts are
  have hs := ready_setting g1 g2 g3 g4
  obtain ⟨L8, hlo⟩ := layout_eight hc hs
  have l1 := L8.drop
  have l2 := L8.auth
  have l4 := L8.collection
  have l5 := L8.asset
  have l6 := L8.sysProg
  have l7 := L8.coreProg
  have l8 := L8.top
  have hroom := hs.room
  have hstack := hs.stack
  have hlt := c'.auth.toNat_lt
  have hd := dataPtr_toNat (A := c'.drop) (by omega)
  -- the checks before the other treasuries' write only to the stack, below the accounts
  obtain ⟨-, -, W0⟩ := windowRule_ok hwin (by omega)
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
  -- the other treasuries, as the state the claim began in has them
  have hafter : (((s.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 = 0 ∧
          last = c'.coreProg) ∨
        ((s.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 ≠ 0 ∧
          Follows s c'.coreProg last ∧ Full s last ∧
          s.readU64 (last + ABI.accDataLenOffset) = receiptSize)) ∧
      SplitFrom s c' last (s.readU8 (AccountView.dataPtr c'.drop + offTreasuries)).toUInt64 sp' := by
    have hlast : ((s.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 = 0 ∧
          last = c'.coreProg) ∨
        ((s.readU32 (AccountView.dataPtr c'.drop + offLimit)).toUInt64 ≠ 0 ∧
          Follows s c'.coreProg last ∧ Full s last ∧
          s.readU64 (last + ABI.accDataLenOffset) = receiptSize) := by
      rcases walletRule_run hrule with ⟨hl0, -, hr, -⟩ |
        ⟨receipt, count, hl0, -, hfol, hfull, hrc, -, hr, -⟩
      · simp only [Prod.mk.injEq] at hr
        rw [← elim]
        exact Or.inl ⟨hl0, hr.2.2⟩
      · simp only [Prod.mk.injEq] at hr
        rw [hr.2.2, ← elim]
        have hfol' : Follows s c'.coreProg receipt :=
          (follows_of_frame hupa (by omega) (by omega)).mp hfol
        have b := follows_bounds hfol' hc.coreProg.2 (by have := hs.sizes c'.coreProg (by simp); omega)
        refine Or.inr ⟨hl0, hfol', (hupa receipt (by omega)).symm.trans hfull, ?_⟩
        rw [← (receiptCount_run hrc).2.2.1]
        exact readU64_congr (by aw) fun y hy _ => (hupa y (by revert hy; aw)).symm
    refine ⟨hlast, ?_⟩
    rw [← ecnt]
    have z8 := hs.sizes c'.coreProg (by simp)
    have hb : Full s last ∧ lenOf s last ≤ 10485760 ∧ c'.buyer.toNat ≤ last.toNat ∧
        last.toNat + 4 * 10496103 < 2 ^ 64 := by
      rcases hlast with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
      · exact ⟨hc.coreProg.2, z8, by omega, by omega⟩
      · have b := follows_bounds hf hc.coreProg.2 (by omega)
        have : lenOf s last = 8 := by rw [hsize]; rfl
        exact ⟨hfull, by omega, by omega, by omega⟩
    exact splitFrom_of_frame hsf hup ⟨by omega, by omega⟩
      ⟨hs.sizes sp'.t2 (by simp), hs.sizes sp'.t3 (by simp), hs.sizes sp'.t4 (by simp)⟩
      hb.2.2.1 hb.2.2.2 (fun _ => hb.2.1)
  have hsp : SplitChecked s c' sp' := ⟨⟨last, hafter.1, hafter.2⟩⟩
  have hl : Lengths s (AccountView.dataPtr c'.drop) := by
    unfold Ready.prefixesFit at g5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g5
    exact ⟨g5.1, g5.2⟩
  exact ⟨c', sp', number, newCollected, sw, sa, t', (rd, nc, last), h1, hc, hstep, hwin, hallow,
    hrule, hsplit, hsp, hs, hl, ready_good hc g9 g10 g11 g12 g13 g14 g15 g17 g18 g19, g6, g7, g8,
    g16, g19, hafter.1, hafter.2⟩

/-- What `Ready` says the buyer pays is what the proofs call it (`paidAll`). -/
theorem paid_eq (s : SvmState) (c : ClaimAccounts) (sp : Splits) :
    Ready.paid s c sp = paidAll s c sp (s.readU64 (AccountView.dataPtr c.drop + offPrice)) := rfl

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

/-- **A good claim goes through.** On a machine whose other programs are the System program as
lean-svm models it (`SystemModelled`) and Metaplex Core as `LeanDrop.CoreModel` models it, at `r`
lamports of rent a byte (`CoreModelled`): if `LeanDrop.Ready.claimReady` is `true` of the state `s`
and a claim's arguments, the claim, begun in `s`, ends in `.ok`.

`claimReady` is (a) the claim's own checks passing, which are run and not restated, and (b) the
world's conditions, each a named test in `LeanDrop.Ready`. So this says that those are *all* a claim
needs, under the models: a claim that passes its own rules can be made to fail only by making one of
the tests of (b) false, and the head of this file says, of each, who can.

It is about every claim: with a receipt or without one, on a drop with an allowlist or without one,
on a drop with one treasury or a price split among up to four, with any of them its own account or
the buyer. Nothing is assumed but the two models: where the input and the stack are is among the
tests.

What it does not say: that the real Core and the real runtime let the claim through. That is a
matter of how far the models are the real programs, which is tested and not proven; the tests of
`claimReady` that the models do not need (`assetSigned`, `buyerIsAWallet`, `buyerStaysRentExempt`,
`treasuriesStayRentExempt`) are there for that comparison and are not used here.

The proof goes through every `require` after the checks: the System program's model lets the four
payments and the sweep through (`pays_go`, `systemTransfer_goes`); Core's model accepts the call
under the world's conditions (`createCall_accepts`) and lean-svm commits what it writes
(`LeanDrop.VerifyCore.coreCreateSigned_made`); and the program's own check of the new account passes
on what the model wrote (`checkMinted_goes`). -/
theorem claim_goes_through (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64)
    (hsys : SystemModelled s) (hcore : CoreModelled r s)
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ s', claim a0 n progId ixPtr ixLen s = .ok () s' := by
  obtain ⟨c, sp, number, newCollected, sw, sa, t, ⟨receiptData, newCount, last⟩, h1, hc, hstep, hwin,
    hallow, hrule, hsplit, hsp, hs, hl, W, g6, g7, g8, g16, -, -, -⟩ := ready_parts hready
  -- the machine
  have L := layout hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  -- the checks write only to the stack, which is below the accounts
  obtain ⟨-, -, W0⟩ := windowRule_ok hwin (by omega)
  have W0sp := W0.sp_ge
  have Wk : Took s sa 160 := (took_of_clock W0).trans (allowRule_frame hallow (by omega))
  clear W0 W0sp
  have csp1 := Wk.sp_le
  have csp2 := Wk.sp_ge
  obtain ⟨wh, wsp1, wsp2, wfr⟩ := walletRule_frame hrule (by omega)
  replace wh := wh.trans Wk.handler
  have hup : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y :=
    fun y hy => (wfr y (by omega)).trans (Wk.frame y (by omega))
  -- the numbers
  have hnum : number.toNat = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 :=
    (claimStep_ok _ _ _ _ _ _ _ _ hstep).2.1
  have hnum' : Ready.number s c = number := by
    apply UInt64.toNat_inj.mp
    unfold Ready.number
    rw [UInt64.toNat_add, hnum]
    have := number.toNat_lt
    have e1 : (1 : UInt64).toNat = 1 := rfl
    omega
  unfold Ready.buyerHasThePrice at g6
  unfold Ready.buyerHasTheRent Ready.mintCost Ready.assetSize at g7
  unfold Ready.nothingOverflows at g8
  unfold Ready.treasuriesAreWritable at g16
  rw [hnum', digits_eq] at g7
  simp only [Ready.payees, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at g6 g7 g8 g16
  obtain ⟨o1, o2, o3, o4⟩ := g8.1
  obtain ⟨w1, w2, w3, w4⟩ := g16
  rw [paid_eq] at g6 g7 g8
  -- the payments, the sweep and the minting
  obtain ⟨s3, hpm⟩ := payAndMint_goes (c := c) (sp := sp) (number := number)
    (price := s.readU64 (AccountView.dataPtr c.drop + offPrice)) (r := r) (b := s) (t := t)
    (hsys.of_handler wh) (hcore.of_handler wh) (by omega) (by omega) L hup W hl
    (ready_payee w1 (decide_eq_true o1)) (ready_payee w2 (decide_eq_true o2))
    (ready_payee w3 (decide_eq_true o3)) (ready_payee w4 (decide_eq_true o4))
    g6 g8.2 g7
  -- so the claim: its checks, then that, then what it writes
  unfold claim
  refine runs_bind h1 ?_
  step minted s1 h2
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  step cap s1 h2
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  step price s1 h2
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  step collected s1 h2
  obtain ⟨rfl, rfl⟩ := loadU64_ok h2
  refine runs_bind hstep ?_
  dsimp only
  refine runs_bind hwin ?_
  refine runs_bind hallow ?_
  step limit s1 h2
  obtain ⟨rfl, rfl⟩ := loadU32_ok h2
  step cnt s1 h2
  obtain ⟨rfl, rfl⟩ := loadU8_ok h2
  refine runs_bind hrule ?_
  dsimp only
  refine runs_bind hsplit ?_
  refine runs_bind hpm ?_
  by_cases hr : (receiptData != 0) = true
  · exact when_runs ⟨_, Or.inr ⟨hr, rfl⟩, _, rfl⟩
  · exact when_runs ⟨_, Or.inl ⟨by simpa using hr, rfl⟩, _, rfl⟩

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
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧
      Setting s c sp ∧ Lengths s (AccountView.dataPtr c.drop) ∧ DistinctAccounts s a0 8 ∧
      CollectionFits s c.collection := by
  obtain ⟨c, sp, -, -, -, -, -, found, -, hc, -, -, -, -, -, hsp, hs, hl, W, -, -, -, -, hdis, -,
    -⟩ := ready_parts hready
  exact ⟨c, sp, hc, hsp, hs, hl, ready_distinct hc hs hdis, W.fits⟩

/-- Entries in order, and entries in order from the last of them, are entries in order. -/
theorem inOrder_append {s : SvmState} :
    ∀ {l : List AccountView} {x : AccountView} {m : List AccountView},
      InOrder s (l ++ [x]) → InOrder s (x :: m) → InOrder s (l ++ x :: m)
  | [], _, _, _, h => h
  | [_], _, _, h1, h2 => ⟨h1.1, h2⟩
  | _ :: q :: l, _, _, h1, h2 => ⟨h1.1, inOrder_append (l := q :: l) h1.2 h2⟩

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

/-- **No two of all the accounts a good claim reads hold the same address**:
`LeanDrop.VerifyChecks.DistinctAccounts` of the input's first `8 + r + k` entries, `r` being 1 when
the drop has a limit per wallet and the claim reads the buyer's receipt, and `k` the number of the
drop's other treasuries the claim walks (`others`). It is what `Ready.distinctAddresses` tests, of the
entries that are full: the fourth entry and an other treasury's may be references back to the buyer,
which are not. -/
theorem ready_distinct_all {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧
      DistinctAccounts s a0
        (8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
          + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length) := by
  obtain ⟨c, sp, -, -, -, -, -, ⟨rd, nc, last⟩, -, hc, -, -, -, -, -, hsp, hs, -, -, -, -, -, -,
    hdis, hlast, hsf⟩ := ready_parts hready
  simp only at hdis hlast hsf
  refine ⟨c, sp, hc, hsp, ?_⟩
  obtain ⟨L8, hlo⟩ := layout_eight hc hs
  have l7 := L8.coreProg
  have l1 := L8.drop
  have l2 := L8.auth
  have l4 := L8.collection
  have l5 := L8.asset
  have l6 := L8.sysProg
  have z8 := hs.sizes c.coreProg (by simp)
  -- the entry the other treasuries follow
  have hb : Full s last ∧ lenOf s last ≤ 10485760 ∧ c.coreProg.toNat ≤ last.toNat ∧
      last.toNat + 4 * 10496103 < 2 ^ 64 := by
    rcases hlast with ⟨-, rfl⟩ | ⟨-, hf, hfull, hsize⟩
    · exact ⟨hc.coreProg.2, z8, by omega, by omega⟩
    · have b := follows_bounds hf hc.coreProg.2 (by omega)
      have : lenOf s last = 8 := by rw [hsize]; rfl
      exact ⟨hfull, by omega, by omega, by omega⟩
  -- the entries the walk reads
  have hlenO : (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
      ≤ 3 := by
    unfold others
    by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 <;> by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3 <;>
      by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4 <;> simp [c2, c3, c4]
  have hsz' : ∀ p ∈ others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp,
      lenOf s p.2 ≤ 10485760 := by
    intro p hp
    unfold others at hp
    by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 <;>
      by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3 <;>
      by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4 <;>
      simp [c2, c3, c4] at hp <;>
      (rcases hp with rfl | rfl | rfl <;> first
        | exact hs.sizes sp.t2 (by simp) | exact hs.sizes sp.t3 (by simp)
        | exact hs.sizes sp.t4 (by simp))
  obtain ⟨es, hlen, hord, hfil⟩ := walk_entries _ last (by omega) (by
      generalize (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
        = L at hlenO ⊢
      have h4 : (L + 1) * 10496103 ≤ 4 * 10496103 := Nat.mul_le_mul_right _ (Nat.succ_le_succ hlenO)
      omega) (fun _ => hb.2.1) hsz' hsf.walk
  -- the receipt, if the claim reads one
  obtain ⟨R, hR, hRord, hRfil⟩ : ∃ R : List AccountView,
      R.length = (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1) ∧
      InOrder s (c.coreProg :: (R ++ es)) ∧
      R.filter (fun e => (s.mem e == ABI.nonDupMarker)) = (if last == c.coreProg then [] else [last]) := by
    rcases hlast with ⟨h0, rfl⟩ | ⟨h0, hf, hfull, hsize⟩
    · exact ⟨[], by simp [h0], hord, by simp⟩
    · have b := follows_bounds hf hc.coreProg.2 (by omega)
      have hne : (last == c.coreProg) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; rw [h] at b; omega
      exact ⟨[last], by simp [h0], ⟨hf, hord⟩, by simp [hne, beq_iff_eq.mpr hfull]⟩
  -- the eight, in order
  obtain ⟨fourth, f3, f4, hcase⟩ := hc.fourth
  have hbuyer : c.buyer = a0 := hc.buyer.1
  subst hbuyer
  have hin : InOrder s ([c.buyer, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
      c.coreProg :: (R ++ es)) := by
    refine inOrder_append ?_ hRord
    exact ⟨hc.drop.1, hc.auth.1, f3, f4, hc.asset.1, hc.sysProg.1, hc.coreProg.1, trivial⟩
  have hcount : ([c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
      c.coreProg :: (R ++ es)).length + 1
      = 8 + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
        + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, hR, hlen]
    omega
  rw [← hcount]
  refine distinctAccounts_of_entries
    (l := [c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++ c.coreProg :: (R ++ es)) hin ?_
  -- the full entries among them are among those `Ready.distinctAddresses` tested
  have hK : (Ready.entries c sp last).Pairwise
      (fun p q => ¬ SameKey s (AccountView.keyPtr p) (AccountView.keyPtr q)) :=
    (allPairs_pairwise hdis).imp fun {p q} hpq hk => by
      rw [(keyEq_iff s _ _).mpr hk] at hpq
      exact absurd hpq (by decide)
  have hfull : ∀ A ∈ [c.buyer, c.drop, c.auth, c.collection, c.asset, c.sysProg, c.coreProg],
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
  have hsub3 : ((others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).map
      Prod.snd).Sublist [sp.t2, sp.t3, sp.t4] := by
    unfold others
    by_cases c2 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 2 <;> by_cases c3 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 3 <;>
      by_cases c4 : (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 ≥ 4 <;> simp [c2, c3, c4]
  have hL : ([c.buyer, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
      c.coreProg :: (R ++ es)).filter (fun e => (s.mem e == ABI.nonDupMarker)) =
      [c.buyer, c.drop, c.auth] ++ (if c.treasury == c.buyer then [] else [c.treasury])
        ++ [c.collection, c.asset, c.sysProg, c.coreProg]
        ++ (if last == c.coreProg then [] else [last])
        ++ es.filter (fun e => (s.mem e == ABI.nonDupMarker)) := by
    rw [← hT, ← hRfil]
    by_cases hf4 : (s.mem fourth == ABI.nonDupMarker) = true <;>
    simp only [List.filter_append, List.filter_cons, List.cons_append, List.nil_append,
      List.append_assoc, hfull c.buyer (by simp), hfull c.drop (by simp), hfull c.auth (by simp),
      hfull c.collection (by simp), hfull c.asset (by simp), hfull c.sysProg (by simp),
      hfull c.coreProg (by simp), hf4, ite_true, ite_false, Bool.false_eq_true, List.filter_nil]
  have hsub : (([c.buyer, c.drop, c.auth, fourth, c.collection, c.asset, c.sysProg] ++
      c.coreProg :: (R ++ es)).filter (fun e => (s.mem e == ABI.nonDupMarker))).Sublist
      (Ready.entries c sp last) := by
    rw [hL, hfil]
    unfold Ready.entries
    exact List.Sublist.append (List.Sublist.refl _) (hsub3.filter _)
  have hpw := List.pairwise_filter.mp (hK.sublist hsub)
  exact hpw.imp fun h hp hq => h (beq_iff_eq.mpr hp) (beq_iff_eq.mpr hq)

/-- **And for the number of accounts the claim was given**, on a drop whose count of treasuries is
one to four, as every drop this program opened has (`DropSplit`,
`LeanDrop.VerifyText.openDrop_records_a_split`, `LeanDrop.VerifyHistory.History.split`): then a
claim that passes its checks was given exactly the accounts it reads (`walletRule` checks `n`), and no
two full entries of all `n` hold the same address. -/
theorem ready_distinct_n {r : UInt64} {s : SvmState} {a0 : AccountView} {n : UInt64}
    {progId ixPtr : Ptr} {ixLen : UInt64}
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (c : ClaimAccounts) (sp : Splits), ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧
      (1 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
        (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat ≤ 4 →
        DistinctAccounts s a0 n.toNat) := by
  obtain ⟨c, sp, hc, hsp, hd⟩ := ready_distinct_all hready
  obtain ⟨c', sp', -, -, sw, sa, t, ⟨rd, nc, last⟩, h1, hc', -, hwin, hallow, hrule, -, hsp',
    hs, -⟩ := ready_parts hready
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, sp, hc, hsp, fun h1c h4c => ?_⟩
  -- the limit and the count the claim read are the drop's as it began
  have hs' := hs
  obtain ⟨L8, hlo⟩ := layout_eight hc hs
  have l1 := L8.drop
  have l2 := L8.auth
  have hroom := hs.room
  have hstack := hs.stack
  have hlt := c.auth.toNat_lt
  have hdp := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨-, -, W0⟩ := windowRule_ok hwin (by omega)
  have W0sp := W0.sp_ge
  have Wk : Took s sa 160 := (took_of_clock W0).trans (allowRule_frame hallow (by omega))
  have hupa : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → sa.mem y = s.mem y :=
    fun y hy => Wk.frame y (by have := Wk.sp_le; omega)
  have elim : sa.readU32 (AccountView.dataPtr c.drop + offLimit)
      = s.readU32 (AccountView.dataPtr c.drop + offLimit) :=
    readU32_congr (by show (c.drop + 88 + 12).toNat + 4 ≤ _; aw) fun y hy _ =>
      hupa y (by revert hy; show (c.drop + 88 + 12).toNat ≤ _ → _; aw)
  have ecnt : sa.readU8 (AccountView.dataPtr c.drop + offTreasuries)
      = s.readU8 (AccountView.dataPtr c.drop + offTreasuries) :=
    hupa _ (by show _ ≤ (c.drop + 88 + 452).toNat; aw)
  rw [elim, ecnt] at hrule
  -- how many accounts `walletRule` asked for
  have hO : (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length
      = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat - 1 := by
    have e : ∀ k : UInt64, k.toNat = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat →
        (others k sp).length = k.toNat - 1 := by
      intro k hk
      have e2 : (2 : UInt64).toNat = 2 := rfl
      have e3 : (3 : UInt64).toNat = 3 := rfl
      have e4 : (4 : UInt64).toNat = 4 := rfl
      rw [← hk] at h1c h4c
      by_cases c2 : 2 ≤ k.toNat <;> by_cases c3 : 3 ≤ k.toNat <;> by_cases c4 : 4 ≤ k.toNat <;>
        simp only [others, ge_iff_le, UInt64.le_iff_toNat_le, e2, e3, e4, c2, c3, c4, if_true,
          if_false, List.length_cons, List.length_nil] <;> omega
    exact e _ (UInt8.toNat_toUInt64 _)
  have hn : n.toNat = 8
      + (if (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 then 0 else 1)
      + (others (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 sp).length := by
    rw [hO]
    have hk := UInt8.toNat_toUInt64 (s.readU8 (AccountView.dataPtr c.drop + offTreasuries))
    have hsub : ((s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toUInt64 - 1).toNat
        = (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hk]; exact h1c)), hk]
      rfl
    rcases walletRule_run hrule with ⟨hl0, hn, -, -⟩ | ⟨-, -, hl0, hn, -⟩
    · rw [if_pos hl0, hn, UInt64.toNat_add, hsub]
      have : (8 : UInt64).toNat = 8 := rfl
      omega
    · rw [if_neg hl0, hn, UInt64.toNat_add, hsub]
      have : (9 : UInt64).toNat = 9 := rfl
      omega
  rw [hn]
  exact hd

/-- **A good claim goes through, and leaves the NFT.** Under the two models, a claim of which
`Ready.claimReady` is `true` ends in `.ok`, in a state `s'` of which
`LeanDrop.VerifyCore.Minted` holds against the state `s` it began in: the new asset's account is
Core's, an asset owned by the buyer in the drop's collection with the drop's name and URI for it,
holding its rent and Core's fee; the buyer and each of the drop's treasuries hold what that theorem
says; the collection counts one more; and nothing else of the claim's accounts changed but the drop's
two counts. This is `claim_goes_through` and `LeanDrop.VerifyCore.claim_mints` together, the second's
assumptions being met by `ready_assumptions`. -/
theorem good_claim_mints (r : UInt64) (s : SvmState) (a0 : AccountView) (n : UInt64)
    (progId ixPtr : Ptr) (ixLen : UInt64)
    (hsys : SystemModelled s) (hcore : CoreModelled r s)
    (hready : Ready.claimReady r s a0 n progId ixPtr ixLen = true) :
    ∃ (s' : SvmState) (c : ClaimAccounts) (sp : Splits), claim a0 n progId ixPtr ixLen s = .ok () s' ∧
      ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧ Minted r s s' c sp := by
  obtain ⟨s', h⟩ := claim_goes_through r s a0 n progId ixPtr ixLen hsys hcore hready
  obtain ⟨c, hc, hm⟩ := claim_mints r a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', sp, hc', hsp, hs, hl, hdis, hfits⟩ := ready_assumptions hready
  obtain rfl := claimChecked_unique hc hc'
  exact ⟨s', c, sp, h, hc, hsp, hm sp hsp hs hl hsys hcore hdis hfits⟩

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
    the_good_claim_is_ready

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

/-- **And it leaves the NFT**: the claim on that state goes through and leaves
`LeanDrop.VerifyCore.Minted`. -/
theorem a_claim_mints :
    ∃ (s s' : SvmState) (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
      (c : ClaimAccounts) (sp : Splits), claim a0 n progId ixPtr ixLen s = .ok () s' ∧
      ClaimChecked s a0 progId c ∧ SplitChecked s c sp ∧ Minted 6960 s s' c sp := by
  obtain ⟨s', c, sp, h, hc, hsp, hm⟩ := good_claim_mints 6960 goodMachine 17179869192 8 17179952505
    17179952504 1 (modelled_with_handler 6960 goodMachine).1
    (modelled_with_handler 6960 goodMachine).2 the_good_claim_is_ready
  exact ⟨goodMachine, s', 17179869192, 8, 17179952505, 17179952504, 1, c, sp, h, hc, hsp, hm⟩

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
    the_split_claim_is_ready

end LeanDrop.VerifyReady
