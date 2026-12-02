import LeanDrop.VerifyFrame
import LeanDrop.VerifyCollection

/-!
# The lamports a claim moves, verified

`LeanDrop.VerifyFrame` proves what a claim's calls leave alone: the drop's account, and every byte
but two balances when the System program is called. This file proves what those calls move. A claim
pays the drop's price from the buyer to the treasury, unless the buyer is the treasury, and sends the
buyer whatever lamports are at the new asset's address, both by the System program's `Transfer`; an
opening sends its payer whatever is at the new collection's address the same way. Here is how many
lamports each of those moves, and from whom to whom, as numbers.

The theorems about a claim's payment are about a claim whose treasury is not its buyer, and say so
(`c.treasury ≠ c.buyer`). A buyer who is the drop's treasury is not paid and does not pay: no
transfer of the price is made at all. What such a claim moves is `LeanDrop.VerifyOwn`.

* `systemTransfer_moves`: one transfer that goes through found the payer holding at least the amount,
  and left the payer's lamports less by the amount and the payee's more by it. With
  `LeanDrop.VerifyFrame.systemTransfer_run`, which it repeats, that is all it did: nothing else
  changes but the 200 bytes of stack it takes.
* `payAndMint_moves`: so, when the treasury is not the buyer, `payAndMint` calls Metaplex Core in a
  state where the treasury has the price more, the buyer the price less and what was at the asset's
  address more, and the asset nothing; and when Core's call is done the treasury still has the price
  more, whatever Core did. (`payAndMint_moves_to_mint` is both cases: when the treasury is the buyer,
  the buyer has what was at the asset's address more and no price less.)
* `claim_moves_the_lamports`: the same of a claim whose treasury is not its buyer, with the price the
  one the drop records, and of the state the claim ends in: the treasury's lamports are then what
  they were when it began, and the price.
* `claim_collects_what_the_treasury_got`: so what such a claim adds to the drop's `collected` is what
  it adds to the treasury's lamports. (A claim by the treasury adds the price to `collected` too, and
  nothing to anyone's lamports: `LeanDrop.VerifyOwn.claim_counts_the_price`.)
* `systemTransferSigned_moves`, `openDrop_sweeps_the_collection`: an opening calls Metaplex Core in a
  state where the collection's address holds no lamports and the payer has what it held.

## The model of the System program

These are about lean-svm's model of the System program's `Transfer` (`defaultCpiHandler`), under
`LeanDrop.VerifyFrame.SystemModelled`: a call to the program whose address is all zeros is answered as
that model answers it. What the model does, on instruction 2 with at least 12 bytes of data and at
least two accounts:

* it refuses unless both accounts are writable, as the `SolAccountInfo`s of the call say, which
  `systemTransfer` copies from the accounts' entries in the instruction's input;
* it refuses if the payer's lamports are less than the amount;
* it refuses if the payee's lamports and the amount would pass `2^64`: it does not wrap;
* otherwise it writes the payer's lamports less the amount, and then the payee's and the amount.

So no theorem here assumes that a sum fits in 64 bits: where one would not, the transfer is refused,
and the claim or the opening it is part of does not go through.

What the model does not look at: whether the payer signed, or was signed for by the calling program
(`systemTransferSigned`'s seeds are not read); who owns the payer; whether the payer has data, which
the real System program refuses to transfer from; whether the two accounts in the call's
`SolAccountInfo`s are the ones its `SolAccountMeta`s name; and rent. If both accounts were the same
one, it would write that account's lamports twice and leave them as they were; the theorems here are
about two accounts whose lamports do not overlap, which is so of every transfer the program makes.
An opening's checks refuse any account named twice. A claim's allow one, the treasury named as the
buyer, and then the claim makes no payment; its other transfer, the sweep, is from the asset to the
buyer, which are two entries of the input. And it is a model of the program's memory: that the
lamports written there are what the runtime then holds for the account is the runtime's.

## What is assumed

For a claim, what `LeanDrop.VerifyFrame` assumes: `ClaimChecked`, which every claim that goes through
has passed; `Setting`, which is about the machine; `Lengths`, which is an invariant of a drop; and
`SystemModelled`. For an opening, `OpenSetting`, which is `Setting` for an opening, and
`SystemModelled`. Of Metaplex Core nothing is assumed.

## What these do not say

What Core does. The buyer's lamports and the asset's are given for the state in which the call to Core
begins, and not after: Core is given both accounts, and takes the rent of the new asset from the
buyer. The treasury's are given for the end of the claim too, because Core is not given the treasury,
and the runtime's bound on a callee, as lean-svm models it, keeps a callee out of an account it was
not given (`LeanDrop.VerifyFrame.coreCreateSigned_keeps`). Likewise an opening's payer and its
collection, which are given for the state in which the call to Core begins.

They are each about one instruction that goes through, in lean-svm's machine. And they are about the
accounts the instruction was given: that the treasury a claim pays is the one the drop recorded is
`ClaimChecked`'s `treasury_recorded`, and that an opening recorded the one its creator named is
`LeanDrop.VerifyWrites.openDrop_records_treasury_and_creator`.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
`claim_collects_what_the_treasury_got` uses `LeanDrop.VerifyWrites.claim_is_the_model's`, which reads
back what a claim wrote by `LeanDrop.Bytes`'s two lemmas and not by lean-svm's, which were proved with
it.
-/

namespace LeanDrop.VerifyPayment

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
open LeanDrop.VerifyNames (Lengths)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## Reading back a word a callee wrote -/

/-- The eight bytes `memWriteU64` writes, as numbers: the word's, the lowest first. (Wherever it
writes: eight addresses one after another are different addresses, wrapped around `2^64` or not.) -/
theorem memWriteU64_bytes (mem : UInt64 → UInt8) (p v : UInt64) :
    (memWriteU64 mem p v p).toNat = v.toNat % 256 ∧
    (memWriteU64 mem p v (p + 1)).toNat = v.toNat / 2 ^ 8 % 256 ∧
    (memWriteU64 mem p v (p + 2)).toNat = v.toNat / 2 ^ 16 % 256 ∧
    (memWriteU64 mem p v (p + 3)).toNat = v.toNat / 2 ^ 24 % 256 ∧
    (memWriteU64 mem p v (p + 4)).toNat = v.toNat / 2 ^ 32 % 256 ∧
    (memWriteU64 mem p v (p + 5)).toNat = v.toNat / 2 ^ 40 % 256 ∧
    (memWriteU64 mem p v (p + 6)).toNat = v.toNat / 2 ^ 48 % 256 ∧
    (memWriteU64 mem p v (p + 7)).toNat = v.toNat / 2 ^ 56 % 256 := by
  have ne : ∀ i j : UInt64, i.toNat < 8 → j.toNat < 8 → i.toNat ≠ j.toNat →
      (p + i == p + j) = false := by
    intro i j hi hj hij
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    revert this; aw
  have ne0 : ∀ j : UInt64, j.toNat < 8 → 0 ≠ j.toNat → (p == p + j) = false := by
    intro j hj hij
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    revert this; aw
  have ne0' : ∀ j : UInt64, j.toNat < 8 → 0 ≠ j.toNat → (p + j == p) = false := by
    intro j hj hij
    rw [beq_eq_false_iff_ne]
    intro e
    have := congrArg UInt64.toNat e
    revert this; aw
  have sh : ∀ k : UInt64, k.toNat < 64 → (v >>> k).toUInt8.toNat = v.toNat / 2 ^ k.toNat % 256 := by
    intro k hk
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne0, beq_self_eq_true, ite_true, ite_false,
      Bool.false_eq_true]
    exact UInt64.toNat_toUInt8 v
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, ne0', beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 8 (by decide)
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, ne0', beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 16 (by decide)
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, ne0', beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 24 (by decide)
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, ne0', beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 32 (by decide)
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, ne0', beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 40 (by decide)
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, ne0', beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 48 (by decide)
  · simp (disch := decide) only [memWriteU64, memWriteU8, ne, beq_self_eq_true, ite_true,
      ite_false, Bool.false_eq_true]
    exact sh 56 (by decide)

/-- Reading a 64-bit word from a raw memory depends only on its eight bytes. -/
theorem memReadU64_congr {m m' : UInt64 → UInt8} {a : UInt64} (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → m x = m' x) :
    memReadU64 m a = memReadU64 m' a :=
  readU64_congr (s := { mem := m }) (t := { mem := m' }) ha h

/-- Reading back a 64-bit word written to a raw memory, as a callee's writes are. -/
theorem memReadU64_memWriteU64 (mem : UInt64 → UInt8) (p v : UInt64) :
    memReadU64 (memWriteU64 mem p v) p = v := by
  apply UInt64.toNat_inj.mp
  have h := readU64_toNat { mem := memWriteU64 mem p v } p
  rw [readU32_toNat, readU32_toNat] at h
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := memWriteU64_bytes mem p v
  have e5 : p + 4 + 1 = p + 5 := by rw [UInt64.add_assoc]; rfl
  have e6 : p + 4 + 2 = p + 6 := by rw [UInt64.add_assoc]; rfl
  have e7 : p + 4 + 3 = p + 7 := by rw [UInt64.add_assoc]; rfl
  rw [e5, e6, e7] at h
  have hv := v.toNat_lt
  refine Eq.trans h ?_
  show (memWriteU64 mem p v p).toNat + (memWriteU64 mem p v (p + 1)).toNat * 256
      + (memWriteU64 mem p v (p + 2)).toNat * 65536 + (memWriteU64 mem p v (p + 3)).toNat * 16777216
      + ((memWriteU64 mem p v (p + 4)).toNat + (memWriteU64 mem p v (p + 5)).toNat * 256
      + (memWriteU64 mem p v (p + 6)).toNat * 65536 + (memWriteU64 mem p v (p + 7)).toNat * 16777216)
        * 4294967296 = v.toNat
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  omega

/-! ## One transfer -/

/-- What lean-svm's System program does on a transfer (instruction 2) that it lets through. Both
accounts were given as writable; the payer had the amount; the payee's lamports and the amount do not
wrap around `2^64` (it refuses a transfer where they would); and what it proposes is the payer's
lamports less the amount, and then the payee's and the amount. It reads the payee's lamports after it
has written the payer's. -/
theorem defaultCpiHandler_transfer_moves (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (src dst : CpiAccountInfo) (rest : List CpiAccountInfo)
    (k0 : memReadU64 mem inv.progKeyPtr = 0) (k1 : memReadU64 mem (inv.progKeyPtr + 8) = 0)
    (k2 : memReadU64 mem (inv.progKeyPtr + 16) = 0) (k3 : memReadU64 mem (inv.progKeyPtr + 24) = 0)
    (hop : memReadU32 mem inv.dataPtr = 2) (hinfos : inv.infos = src :: dst :: rest)
    (hrc : (defaultCpiHandler mem inv).1 = 0) :
    src.isWritable = true ∧ dst.isWritable = true ∧
    ¬ memReadU64 mem src.lamportsPtr < memReadU64 mem (inv.dataPtr + 4) ∧
    ¬ memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr
        + memReadU64 mem (inv.dataPtr + 4)
      < memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr ∧
    (defaultCpiHandler mem inv).2 =
      memWriteU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr
        (memReadU64 (memWriteU64 mem src.lamportsPtr
          (memReadU64 mem src.lamportsPtr - memReadU64 mem (inv.dataPtr + 4))) dst.lamportsPtr
          + memReadU64 mem (inv.dataPtr + 4)) := by
  have z : ((0 : UInt64) ||| 0 ||| 0 ||| 0 == 0) = true := by decide
  unfold defaultCpiHandler at hrc ⊢
  simp only [k0, k1, k2, k3, hop, hinfos, z, beq_self_eq_true, ite_true] at hrc ⊢
  revert hrc
  repeat' split
  all_goals first
    | (intro hrc; exact absurd (show (1 : UInt64) = 0 from hrc) (by decide))
    | (intro _
       rename_i hw hhas hfit _
       refine ⟨?_, ?_, hhas, hfit, rfl⟩
       · cases hs : src.isWritable
         · simp [hs] at hw
         · rfl
       · cases hd : dst.isWritable
         · simp [hd] at hw
         · rfl)

/-- A transfer's call, once made. `t` is the state the call is made in: the instruction is at `buf`,
its data at `buf + 184` is a transfer (instruction 2) of `amount`, and the two accounts given at
`buf + 72` have their lamports at `src + 72` and at `dst + 72`, which do not overlap. The call is to
the program whose address is all zeros and is answered as lean-svm's `defaultCpiHandler` answers it;
it answered 0. Then the payer had the amount, the payee's lamports and the amount do not wrap around
`2^64`, and after the call the payer's lamports are less by the amount and the payee's more by it.

Whether the call is signed for an address of the program's is not looked at (`sp`, `sl`): lean-svm's
System program does not look. -/
theorem transfer_commit {t s' : SvmState} {buf src dst amount sp sl : UInt64}
    (hinv : sysInvokeSignedC buf (buf + 72) 2 sp sl t = .ok 0 s')
    (k0 : memReadU64 t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).progKeyPtr = 0)
    (k1 : memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).progKeyPtr + 8) = 0)
    (k2 : memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).progKeyPtr + 16) = 0)
    (k3 : memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).progKeyPtr + 24) = 0)
    (hdef : t.cpiHandler t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl)
      = defaultCpiHandler t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl))
    (hdata : t.readU64 (buf + 24) = buf + 184) (hop : t.readU32 (buf + 184) = 2)
    (hamt : t.readU64 (buf + 184 + 4) = amount)
    (hpayer : t.readU64 (buf + 72 + 8) = src + 72)
    (hpayee : t.readU64 (buf + 72 + 56 + 8) = dst + 72)
    (hsrc : src.toNat + 80 ≤ 2 ^ 64) (hdst : dst.toNat + 80 ≤ 2 ^ 64)
    (hdis : src.toNat + 80 ≤ dst.toNat + 72 ∨ dst.toNat + 80 ≤ src.toNat + 72) :
    amount.toNat ≤ (t.readU64 (src + 72)).toNat ∧
    (t.readU64 (dst + 72)).toNat + amount.toNat < 2 ^ 64 ∧
    s'.readU64 (src + 72) = t.readU64 (src + 72) - amount ∧
    s'.readU64 (dst + 72) = t.readU64 (dst + 72) + amount := by
  obtain ⟨hrc, hmem⟩ := sysInvoke_commit hinv
  rw [hdef] at hrc hmem
  have hdp : (decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).dataPtr = buf + 184 := hdata
  have hl0 : (infoOf t.mem (buf + 72)).lamportsPtr = src + 72 := hpayer
  have hl1 : (infoOf t.mem (buf + 72 + 56)).lamportsPtr = dst + 72 := hpayee
  obtain ⟨hw0, hw1, hhas, hfit, hprop⟩ := defaultCpiHandler_transfer_moves t.mem _
    (infoOf t.mem (buf + 72)) (infoOf t.mem (buf + 72 + 56)) [] k0 k1 k2 k3
    (by rw [hdp]; exact hop) rfl hrc
  have ha : memReadU64 t.mem ((decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).dataPtr + 4)
      = amount := by rw [hdp]; exact hamt
  -- the payee's lamports, which the callee reads after it has written the payer's, are as they were
  have hd1 : memReadU64 (memWriteU64 t.mem (src + 72) (memReadU64 t.mem (src + 72) - amount))
      (dst + 72) = memReadU64 t.mem (dst + 72) :=
    memReadU64_congr (by aw) fun x h1 h2 =>
      memWriteU64_frame _ _ _ _ (by aw) (by revert h1 h2; aw)
  rw [hl0, ha] at hhas
  rw [hl0, hl1, ha, hd1] at hfit hprop
  -- the callee may write the lamports of both, and what it proposes for them is what is there after
  have hwr : ∀ x : UInt64, (src.toNat + 72 ≤ x.toNat ∧ x.toNat < src.toNat + 80) ∨
      (dst.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.toNat + 80) →
      s'.mem x = memWriteU64 (memWriteU64 t.mem (src + 72) (memReadU64 t.mem (src + 72) - amount))
        (dst + 72) (memReadU64 t.mem (dst + 72) + amount) x := by
    intro x hx
    have hwx : cpiAddrWritable
        (defaultCpiHandler t.mem (decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl)).2
        (decodeCpiInvocation t.mem buf (buf + 72) 2 sp sl).infos x = true := by
      show cpiAddrWritable _ (infoOf t.mem (buf + 72) :: infoOf t.mem (buf + 72 + 56) :: []) x = true
      rw [cpiAddrWritable_cons, cpiAddrWritable_cons]
      rcases hx with hx | hx
      · rw [cpiAccountWritable_lamports _ _ _ hw0 (by rw [hl0]; aw) (by rw [hl0]; aw)]
        rfl
      · rw [cpiAccountWritable_lamports _ (infoOf t.mem (buf + 72 + 56)) _ hw1 (by rw [hl1]; aw)
          (by rw [hl1]; aw), Bool.true_or, Bool.or_true]
    rw [hmem x, ite_eq_left hwx, hprop]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.le_of_not_lt fun hlt => hhas (UInt64.lt_iff_toNat_lt.mpr hlt)
  · have : ¬ (memReadU64 t.mem (dst + 72) + amount).toNat < (memReadU64 t.mem (dst + 72)).toNat :=
      fun hlt => hfit (UInt64.lt_iff_toNat_lt.mpr hlt)
    rw [UInt64.toNat_add] at this
    have h1 := (t.readU64 (dst + 72)).toNat_lt
    have h2 := amount.toNat_lt
    show (memReadU64 t.mem (dst + 72)).toNat + amount.toNat < 2 ^ 64
    omega
  · have hm : ∀ x : UInt64, (src + 72).toNat ≤ x.toNat → x.toNat < (src + 72).toNat + 8 →
        s'.mem x = memWriteU64 t.mem (src + 72) (memReadU64 t.mem (src + 72) - amount) x := by
      intro x h1 h2
      rw [hwr x (Or.inl (by revert h1 h2; aw))]
      exact memWriteU64_frame _ _ _ _ (by aw) (by revert h1 h2; aw)
    exact (memReadU64_congr (by aw) hm).trans (memReadU64_memWriteU64 _ _ _)
  · exact (memReadU64_congr (by aw) fun x h1 h2 => hwr x (Or.inr (by revert h1 h2; aw))).trans
      (memReadU64_memWriteU64 _ _ _)

/-- **A transfer moves exactly its amount, from the payer to the payee.** With the System program as
lean-svm models it, a transfer that goes through (`systemTransfer`: the payment, or the sweep) found
the payer holding at least the amount, and left the payer's lamports less by the amount and the
payee's more by it, as numbers. The payee's did not wrap around `2^64`: lean-svm's System program
refuses a transfer that would take them past it, so a transfer that goes through is one where
they fit, and nothing is assumed about that here.

And it changed nothing else: it took 200 bytes of stack, and every byte outside them and outside the
lamports of the two accounts is as it was (`LeanDrop.VerifyFrame.systemTransfer_run`).

The lamports of the two accounts are above the stack and do not overlap: the two are different
accounts. -/
theorem systemTransfer_moves {sysProg src dst amount : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst amount s = .ok () s')
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hsp : 200 ≤ s.stackSp.toNat)
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64)
    (hsrc : s.stackSp.toNat ≤ src.toNat + 72 ∧ src.toNat + 80 ≤ 2 ^ 64)
    (hdst : s.stackSp.toNat ≤ dst.toNat + 72 ∧ dst.toNat + 80 ≤ 2 ^ 64)
    (hdis : src.toNat + 80 ≤ dst.toNat + 72 ∨ dst.toNat + 80 ≤ src.toNat + 72) :
    amount.toNat ≤ (s.readU64 (src + ABI.accLamportsOffset)).toNat ∧
    (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64 ∧
    (s'.readU64 (src + ABI.accLamportsOffset)).toNat
      = (s.readU64 (src + ABI.accLamportsOffset)).toNat - amount.toNat ∧
    (s'.readU64 (dst + ABI.accLamportsOffset)).toNat
      = (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat ∧
    s'.stackSp.toNat + 200 = s.stackSp.toNat ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 200 ∨ s.stackSp.toNat ≤ x.toNat) →
      (x.toNat < src.toNat + 72 ∨ src.toNat + 80 ≤ x.toNat) →
      (x.toNat < dst.toNat + 72 ∨ dst.toNat + 80 ≤ x.toNat) → s'.mem x = s.mem x := by
  obtain ⟨hsp', hfr⟩ := systemTransfer_run h hmodel hsys hsp hkey hsrc.2 hdst.2
  obtain ⟨t, buf, C, hinv⟩ := systemTransfer_call h hsp
  obtain ⟨k0, k1, k2, k3, hdef⟩ := C.modelled hmodel hsys hkey
  have hb := C.took
  obtain ⟨hhas, hfit, hs, hd⟩ := transfer_commit hinv k0 k1 k2 k3 hdef C.data C.op C.amount C.payer
    C.payee hsrc.2 hdst.2 hdis
  -- the lamports of both are above the stack, so they are in `t` as they were in `s`
  have es : t.readU64 (src + 72) = s.readU64 (src + 72) :=
    readU64_congr (by aw) fun x h1 _ => C.frame x (by right; revert h1; aw)
  have ed : t.readU64 (dst + 72) = s.readU64 (dst + 72) :=
    readU64_congr (by aw) fun x h1 _ => C.frame x (by right; revert h1; aw)
  rw [es] at hhas hs
  rw [ed] at hfit hd
  refine ⟨hhas, hfit, ?_, ?_, hsp', hfr⟩
  · show (s'.readU64 (src + 72)).toNat = _
    rw [hs]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hhas)
  · show (s'.readU64 (dst + 72)).toNat = _
    rw [hd, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hfit

/-! ## The payments and the sweep -/

/-- An account's lamports read the same in two states where their eight bytes are the same. -/
theorem lamports_congr {s t : SvmState} {A : UInt64} (hA : A.toNat + 80 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, A.toNat + 72 ≤ x.toNat → x.toNat < A.toNat + 80 → s.mem x = t.mem x) :
    s.readU64 (A + ABI.accLamportsOffset) = t.readU64 (A + ABI.accLamportsOffset) :=
  readU64_congr (a := A + 72) (by aw) fun x h1 h2 => h x (by revert h1; aw) (by revert h2; aw)

/-- **What one payment moves.** With the System program as lean-svm models it, a payment of `a` to `A`
(`PayStep`) found the buyer holding at least what it pays (`paidTo`: `a`, or nothing when `A` is the
buyer), left the buyer that much less, and, when `A` is not the buyer, left `A` the amount `a` more. -/
theorem _root_.LeanDrop.VerifyFrame.PayStep.moves {c : ClaimAccounts} {A : AccountView} {a : UInt64} {t t' : SvmState}
    (h : PayStep c A a t t') (hmodel : SystemModelled t)
    (hsys : IsSystem t (AccountView.keyPtr c.sysProg)) (hsp : 200 ≤ t.stackSp.toNat)
    (hkey : t.stackSp.toNat ≤ c.sysProg.toNat + 8 ∧ c.sysProg.toNat + 40 ≤ 2 ^ 64)
    (hb : t.stackSp.toNat ≤ c.buyer.toNat + 72 ∧ c.buyer.toNat + 80 ≤ 2 ^ 64)
    (hA : t.stackSp.toNat ≤ A.toNat + 72 ∧ A.toNat + 80 ≤ 2 ^ 64)
    (hdis : A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 80 ≤ A.toNat + 72 ∨
      A.toNat + 80 ≤ c.buyer.toNat + 72) :
    paidTo c A a ≤ (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
    (t'.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidTo c A a
      = (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
    (A ≠ c.buyer → (t'.readU64 (A + ABI.accLamportsOffset)).toNat
      = (t.readU64 (A + ABI.accLamportsOffset)).toNat + a.toNat) := by
  rcases h with ⟨ha, rfl⟩ | ⟨-, hne, hpay⟩
  · have h0 : paidTo c A a = 0 := by
      unfold paidTo
      rcases ha with rfl | rfl
      · split <;> rfl
      · simp
    refine ⟨by omega, by omega, fun hne => ?_⟩
    rcases ha with rfl | rfl
    · rfl
    · exact absurd rfl hne
  · have hne' : A.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    have hp : paidTo c A a = a.toNat := by unfold paidTo; rw [if_neg hne]
    obtain ⟨hhas, -, hb', ht', -⟩ := systemTransfer_moves hpay hmodel hsys hsp hkey hb hA
      (by omega)
    rw [hp]
    exact ⟨hhas, by omega, fun _ => ht'⟩

/-- A byte of `A`'s lamports is not one of `B`'s, when `B` is the buyer, whose lamports are below
`A`'s, or `B`'s lamports are past `A`'s. -/
theorem off_lamports {x A B b : Nat} (h1 : A + 72 ≤ x) (h2 : x < A + 80) (hb : b + 80 ≤ A + 72)
    (hB : B = b ∨ A + 80 ≤ B + 72) : x < B + 72 ∨ B + 80 ≤ x := by omega

/-- And not one of `B`'s when `B` is the buyer or `B`'s lamports are before `A`'s. -/
theorem off_before {x A B b : Nat} (h1 : A + 72 ≤ x) (hb : b + 80 ≤ A + 72)
    (hB : B = b ∨ B + 80 ≤ A + 72) : x < B + 72 ∨ B + 80 ≤ x := by omega

/-- Where the drop's four treasuries' lamports are, two by two: a treasury that is not the buyer has
lamports before those of each later one that is not the buyer either. -/
theorem _root_.LeanDrop.VerifyFrame.Layout.apart {s : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp) :
    (c.treasury.toNat ≠ c.buyer.toNat → ∀ B ∈ [sp.t2, sp.t3, sp.t4],
      B.toNat = c.buyer.toNat ∨ c.treasury.toNat + 80 ≤ B.toNat + 72) ∧
    (sp.t2.toNat ≠ c.buyer.toNat → ∀ B ∈ [sp.t3, sp.t4],
      B.toNat = c.buyer.toNat ∨ sp.t2.toNat + 80 ≤ B.toNat + 72) ∧
    (sp.t3.toNat ≠ c.buyer.toNat →
      sp.t4.toNat = c.buyer.toNat ∨ sp.t3.toNat + 80 ≤ sp.t4.toNat + 72) := by
  have l6 := L.sysAfter
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, m23, m24, m34, -⟩ := L
  refine ⟨fun hne B hB => ?_, fun hne B hB => ?_, fun hne => by omega⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl <;> omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl <;> omega

/-- **What the four payments move, together.** In any state where the accounts are laid out as a
claim's are, the stack is below them with room, and the System program's account is the System
program's, with the System program as lean-svm models it: the buyer had at least what it pays the
four treasuries between them, and is that much less; and each treasury that is not the buyer is its
own amount more. -/
theorem pays_moves {c : ClaimAccounts} {sp : Splits} {a1 a2 a3 a4 : UInt64}
    {s s1 s2 s3 s4 : SvmState}
    (p1 : PayStep c c.treasury a1 s s1) (p2 : PayStep c sp.t2 a2 s1 s2)
    (p3 : PayStep c sp.t3 a3 s2 s3) (p4 : PayStep c sp.t4 a4 s3 s4) (L : Layout s c sp)
    (hroom : 800 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    paidTo c c.treasury a1 + paidTo c sp.t2 a2 + paidTo c sp.t3 a3 + paidTo c sp.t4 a4
      ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
    (s4.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
        + (paidTo c c.treasury a1 + paidTo c sp.t2 a2 + paidTo c sp.t3 a3 + paidTo c sp.t4 a4)
      = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
    (c.treasury ≠ c.buyer → (s4.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
      = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + a1.toNat) ∧
    (sp.t2 ≠ c.buyer → (s4.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + a2.toNat) ∧
    (sp.t3 ≠ c.buyer → (s4.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + a3.toNat) ∧
    (sp.t4 ≠ c.buyer → (s4.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + a4.toNat) := by
  obtain ⟨hb, hk, -, hP⟩ := L.payees
  obtain ⟨ap1, ap2, ap3⟩ := L.apart
  have hbw : c.buyer.toNat + 80 ≤ 2 ^ 64 := by omega
  obtain ⟨g1a, g1b, g1c, g1d⟩ := hP c.treasury (by simp)
  obtain ⟨g2a, g2b, g2c, g2d⟩ := hP sp.t2 (by simp)
  obtain ⟨g3a, g3b, g3c, g3d⟩ := hP sp.t3 (by simp)
  obtain ⟨g4a, g4b, g4c, g4d⟩ := hP sp.t4 (by simp)
  have dis : ∀ {A : UInt64}, (A.toNat = c.buyer.toNat ∨ (c.buyer.toNat + 80 ≤ A.toNat + 72 ∧
      (A.toNat + 80 ≤ c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ A.toNat + 72))) →
      A.toNat = c.buyer.toNat ∨ c.buyer.toNat + 80 ≤ A.toNat + 72 ∨
        A.toNat + 80 ≤ c.buyer.toNat + 72 :=
    fun h => h.imp id fun h => Or.inl h.1
  have ne : ∀ {A : AccountView}, A ≠ c.buyer → A.toNat ≠ c.buyer.toNat :=
    fun h e => h (UInt64.toNat_inj.mp e)
  have below : ∀ {A : AccountView}, A ≠ c.buyer →
      (A.toNat = c.buyer.toNat ∨ (c.buyer.toNat + 80 ≤ A.toNat + 72 ∧
        (A.toNat + 80 ≤ c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ A.toNat + 72))) →
      c.buyer.toNat + 80 ≤ A.toNat + 72 := fun h h' =>
    h'.elim (fun e => absurd e (ne h)) (fun h => h.1)
  -- each step, what it moves and what it leaves
  obtain ⟨a1s, a1l, h1s, h1h, -, h1f⟩ :=
    p1.run hmodel hsys (by omega) ⟨by omega, hk⟩ hb g1a g1c
  obtain ⟨b1h, b1b, b1a⟩ := p1.moves hmodel hsys (by omega) ⟨by omega, hk⟩ ⟨by omega, hbw⟩
    ⟨by omega, g1a⟩ (dis g1d)
  obtain ⟨a2s, a2l, h2s, h2h, -, h2f⟩ :=
    p2.run h1s h1h (by omega) ⟨by omega, hk⟩ hb g2a g2c
  obtain ⟨b2h, b2b, b2a⟩ := p2.moves h1s h1h (by omega) ⟨by omega, hk⟩ ⟨by omega, hbw⟩
    ⟨by omega, g2a⟩ (dis g2d)
  obtain ⟨a3s, a3l, h3s, h3h, -, h3f⟩ :=
    p3.run h2s h2h (by omega) ⟨by omega, hk⟩ hb g3a g3c
  obtain ⟨b3h, b3b, b3a⟩ := p3.moves h2s h2h (by omega) ⟨by omega, hk⟩ ⟨by omega, hbw⟩
    ⟨by omega, g3a⟩ (dis g3d)
  obtain ⟨a4s, a4l, h4s, h4h, -, h4f⟩ :=
    p4.run h3s h3h (by omega) ⟨by omega, hk⟩ hb g4a g4c
  obtain ⟨b4h, b4b, b4a⟩ := p4.moves h3s h3h (by omega) ⟨by omega, hk⟩ ⟨by omega, hbw⟩
    ⟨by omega, g4a⟩ (dis g4d)
  clear p1 p2 p3 p4
  refine ⟨by omega, by omega, fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_⟩
  · -- the treasury: what the first payment left it, the other three leave it
    have hbT := below hne g1d
    rw [← b1a hne]
    refine congrArg UInt64.toNat (lamports_congr g1a fun x x1 x2 => ?_)
    have o2 := off_lamports x1 x2 hbT (ap1 (ne hne) sp.t2 (by simp))
    have o3 := off_lamports x1 x2 hbT (ap1 (ne hne) sp.t3 (by simp))
    have o4 := off_lamports x1 x2 hbT (ap1 (ne hne) sp.t4 (by simp))
    have ob : x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat := Or.inr (by omega)
    exact (h4f x (by omega) ob o4).trans <| (h3f x (by omega) ob o3).trans (h2f x (by omega) ob o2)
  · have hbT := below hne g2d
    have hn := ne hne
    -- the treasury's lamports, when it is not the buyer, come before the second's
    have bT : c.treasury.toNat = c.buyer.toNat ∨ c.treasury.toNat + 80 ≤ sp.t2.toNat + 72 := by
      by_cases e : c.treasury.toNat = c.buyer.toNat
      · exact Or.inl e
      · exact Or.inr ((ap1 e sp.t2 (by simp)).resolve_left hn)
    have pre : s1.readU64 (sp.t2 + ABI.accLamportsOffset) = s.readU64 (sp.t2 + ABI.accLamportsOffset) :=
      lamports_congr g2a fun x x1 x2 =>
        h1f x (by omega) (Or.inr (by omega)) (off_before x1 hbT bT)
    rw [← pre, ← b2a hne]
    refine congrArg UInt64.toNat (lamports_congr g2a fun x x1 x2 => ?_)
    have o3 := off_lamports x1 x2 hbT (ap2 (ne hne) sp.t3 (by simp))
    have o4 := off_lamports x1 x2 hbT (ap2 (ne hne) sp.t4 (by simp))
    have ob : x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat := Or.inr (by omega)
    exact (h4f x (by omega) ob o4).trans (h3f x (by omega) ob o3)
  · have hbT := below hne g3d
    have hn := ne hne
    have bT : c.treasury.toNat = c.buyer.toNat ∨ c.treasury.toNat + 80 ≤ sp.t3.toNat + 72 := by
      by_cases e : c.treasury.toNat = c.buyer.toNat
      · exact Or.inl e
      · exact Or.inr ((ap1 e sp.t3 (by simp)).resolve_left hn)
    have b2 : sp.t2.toNat = c.buyer.toNat ∨ sp.t2.toNat + 80 ≤ sp.t3.toNat + 72 := by
      by_cases e : sp.t2.toNat = c.buyer.toNat
      · exact Or.inl e
      · exact Or.inr ((ap2 e sp.t3 (by simp)).resolve_left hn)
    have pre : s2.readU64 (sp.t3 + ABI.accLamportsOffset) = s.readU64 (sp.t3 + ABI.accLamportsOffset) :=
      lamports_congr g3a fun x x1 x2 =>
        (h2f x (by omega) (Or.inr (by omega)) (off_before x1 hbT b2)).trans
          (h1f x (by omega) (Or.inr (by omega)) (off_before x1 hbT bT))
    rw [← pre, ← b3a hne]
    refine congrArg UInt64.toNat (lamports_congr g3a fun x x1 x2 => ?_)
    have o4 := off_lamports x1 x2 hbT (ap3 (ne hne))
    have ob : x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat := Or.inr (by omega)
    exact h4f x (by omega) ob o4
  · have hbT := below hne g4d
    have hn := ne hne
    have bT : c.treasury.toNat = c.buyer.toNat ∨ c.treasury.toNat + 80 ≤ sp.t4.toNat + 72 := by
      by_cases e : c.treasury.toNat = c.buyer.toNat
      · exact Or.inl e
      · exact Or.inr ((ap1 e sp.t4 (by simp)).resolve_left hn)
    have b2 : sp.t2.toNat = c.buyer.toNat ∨ sp.t2.toNat + 80 ≤ sp.t4.toNat + 72 := by
      by_cases e : sp.t2.toNat = c.buyer.toNat
      · exact Or.inl e
      · exact Or.inr ((ap2 e sp.t4 (by simp)).resolve_left hn)
    have b3 : sp.t3.toNat = c.buyer.toNat ∨ sp.t3.toNat + 80 ≤ sp.t4.toNat + 72 := by
      by_cases e : sp.t3.toNat = c.buyer.toNat
      · exact Or.inl e
      · exact Or.inr ((ap3 e).resolve_left hn)
    have pre : s3.readU64 (sp.t4 + ABI.accLamportsOffset) = s.readU64 (sp.t4 + ABI.accLamportsOffset) :=
      lamports_congr g4a fun x x1 x2 =>
        (h3f x (by omega) (Or.inr (by omega)) (off_before x1 hbT b3)).trans <|
          (h2f x (by omega) (Or.inr (by omega)) (off_before x1 hbT b2)).trans
            (h1f x (by omega) (Or.inr (by omega)) (off_before x1 hbT bT))
    rw [← pre, ← b4a hne]

set_option maxHeartbeats 1000000 in
/-- `payAndMint`, up to the minting, with what the payments and the sweep moved:
`LeanDrop.VerifyFrame`'s `payAndMint_to_mint`, and the lamports. In any state where the accounts are
laid out as a claim's are, the stack is below them with room, and the System program's account is the
System program's, and with the System program as lean-svm models it, `payAndMint` reaches the minting
in a state `t` where, as numbers and against the state `s` it began in, the price split by the shares
the drop records in `s` (`restIn`, `cutIn`):

* the buyer had at least what it pays the drop's treasuries (`paidAll`: each its amount, but a
  treasury that is the buyer nothing);
* each of the four treasuries that is not the buyer has its amount more;
* the buyer has what it had and what was at the asset's address, less what it paid;
* the asset has nothing.

Above the stack nothing else has changed, and the model of the other programs is as it was. -/
theorem payAndMint_moves_to_mint {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState}
    (h : payAndMint c sp pp number price s = .ok () s') (L : Layout s c sp)
    (hroom : 1000 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    ∃ t : SvmState, mint c pp number t = .ok () s' ∧
      t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 1000 ∧
      paidAll s c sp price ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
      (c.treasury ≠ c.buyer → (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + (restIn s (AccountView.dataPtr c.drop) price).toNat) ∧
      (sp.t2 ≠ c.buyer → (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 3).toNat) ∧
      (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
        = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
      t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) ∧
      t.cpiHandler = s.cpiHandler := by
  obtain ⟨s1, s2, s3, s4, s5, p1, p2, p3, p4, hsweep, hmint⟩ := payAndMint_steps h
  obtain ⟨q1, q2, hmodel4, hsys4, hh4, hfr4⟩ := pays_run p1 p2 p3 p4 L (by omega) hstack hsys hmodel
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := pays_moves p1 p2 p3 p4 L (by omega) hstack hsys hmodel
  obtain ⟨hb, hk, ha, hP⟩ := L.payees
  have l6 := L.sysAfter
  have la := L.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, -⟩ := L
  have hb1 := hP c.treasury (by simp)
  have hb2 := hP sp.t2 (by simp)
  have hb3 := hP sp.t3 (by simp)
  have hb4 := hP sp.t4 (by simp)
  have hpaid : paidAll s c sp price = paidTo c c.treasury (restIn s (AccountView.dataPtr c.drop) price)
      + paidTo c sp.t2 (cutIn s (AccountView.dataPtr c.drop) price 1)
      + paidTo c sp.t3 (cutIn s (AccountView.dataPtr c.drop) price 2)
      + paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop) price 3) := rfl
  rw [← hpaid] at m0 m1
  -- the payments leave the asset's lamports
  have ha4 : s4.readU64 (c.asset + ABI.accLamportsOffset)
      = s.readU64 (c.asset + ABI.accLamportsOffset) :=
    lamports_congr (by omega) fun y hy1 hy2 =>
      hfr4 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the sweep, if there is anything to sweep
  rcases hsweep with ⟨hz, rfl⟩ | ⟨-, hsw⟩
  · have hz' : (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat = 0 := by rw [← ha4, hz]; rfl
    exact ⟨s4, hmint, q1, by omega, m0, m2, m3, m4, m5, by omega, hz,
      fun x hx g1 g2 g3 g4 g5 _ => hfr4 x hx g1 g2 g3 g4 g5, hh4⟩
  · obtain ⟨-, -, -, hb5, hsp5, hfr5⟩ := systemTransfer_moves hsw hmodel4 hsys4 (by omega)
      ⟨by omega, hk⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    have hz := systemTransfer_all hsw hmodel4 hsys4 (by omega) ⟨by omega, hk⟩ ⟨by omega, by omega⟩
      (by omega) (by omega)
    rw [ha4] at hb5
    -- the sweep leaves each treasury's lamports, when it is not the buyer
    have keep : ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
        s5.readU64 (A + ABI.accLamportsOffset) = s4.readU64 (A + ABI.accLamportsOffset) := by
      intro A hA hne
      have hn : A.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
      obtain ⟨g1, g2, g3, g4⟩ := hP A hA
      exact lamports_congr g1 fun y hy1 hy2 => hfr5 y (by omega) (by omega) (by omega)
    refine ⟨s5, hmint, by omega, by omega, m0, fun hne => ?_, fun hne => ?_, fun hne => ?_,
      fun hne => ?_, by omega, hz,
      fun x hx g1 g2 g3 g4 g5 g6 => (hfr5 x (by omega) g6 g1).trans (hfr4 x hx g1 g2 g3 g4 g5),
      (systemTransfer_handler hsw (by omega)).trans hh4⟩
    · rw [keep _ (by simp) hne]; exact m2 hne
    · rw [keep _ (by simp) hne]; exact m3 hne
    · rw [keep _ (by simp) hne]; exact m4 hne
    · rw [keep _ (by simp) hne]; exact m5 hne

set_option maxHeartbeats 1000000 in
/-- What the System program moved before Metaplex Core was called, and that Core's call leaves the
treasuries' lamports, in any state where the accounts are laid out as a claim's are, the stack is
below them with room, and the System program's account is the System program's. -/
theorem payAndMint_moves_of_layout {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number price : UInt64}
    {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0) (L : Layout s c sp)
    (hroom : 1880 ≤ s.stackSp.toNat) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (hl : Lengths s (AccountView.dataPtr c.drop))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg)) (hmodel : SystemModelled s) :
    ∃ (t v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      t.readU64 (accs + 8) = c.asset ∧
      paidAll s c sp price ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
      (c.treasury ≠ c.buyer → (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + (restIn s (AccountView.dataPtr c.drop) price).toNat) ∧
      (sp.t2 ≠ c.buyer → (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 3).toNat) ∧
      (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
        = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
      t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      (∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
        s'.readU64 (A + ABI.accLamportsOffset) = t.readU64 (A + ABI.accLamportsOffset)) ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x := by
  obtain ⟨t0, hmint, hsp1, hsp2, hhas, ht1, ht2, ht3, ht4, hb, hz, hfr, -⟩ :=
    payAndMint_moves_to_mint h L (by omega) hstack hsys hmodel
  have L' := L
  obtain ⟨hbk, hk, ha, hP⟩ := L'.payees
  have l6 := L'.sysAfter
  have la := L'.asset_fits
  obtain ⟨l1, l2, l3, l4, l5, -, l7, l8, m2, m3, m4, -⟩ := L'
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
  -- minting, up to its call, writes only to the stack: the lamports are as the sweep left them
  have hlam : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat + 72 → A.toNat + 80 ≤ 2 ^ 64 →
      u.readU64 (A + ABI.accLamportsOffset) = t0.readU64 (A + ABI.accLamportsOffset) := by
    intro A h1 h2
    exact lamports_congr h2 fun y hy _ => hup y (by omega)
  -- the payments and the sweep changed no account's length
  have hlen : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      (A.toNat + 88 ≤ c.buyer.toNat + 72 ∨ c.buyer.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ c.treasury.toNat + 72 ∨ c.treasury.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t2.toNat + 72 ∨ sp.t2.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t3.toNat + 72 ∨ sp.t3.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ sp.t4.toNat + 72 ∨ sp.t4.toNat ≤ A.toNat) →
      (A.toNat + 88 ≤ c.asset.toNat + 72 ∨ c.asset.toNat ≤ A.toNat) →
      t0.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) := by
    intro A g1 g2 g3 g4 g5 g6 g7 g8
    exact readU64_congr (by aw) fun y hy1 hy2 =>
      hfr y (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw) (by revert hy1 hy2; aw) (by revert hy1 hy2; aw)
        (by revert hy1 hy2; aw)
  -- Core is not given the treasuries, so whatever Core does their lamports are after the minting as
  -- the payments left them
  have hkeep : ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
      s'.readU64 (A + ABI.accLamportsOffset) = t0.readU64 (A + ABI.accLamportsOffset) := by
    intro A hA hne
    have hn : A.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    obtain ⟨g1, g2, g3, g4⟩ := hP A hA
    refine lamports_congr g1 fun x hx1 hx2 => ?_
    refine mint_keeps hmint hpp (hl.of_frame (hdrop 9 (by decide)) (hdrop 10 (by decide))) (by omega)
      (by omega) x (by omega) fun B hB => ?_
    have hcl : Clear s 0 s.stackSp.toNat B x := by
      have hA' : A = c.treasury ∨ A ∈ [sp.t2, sp.t3, sp.t4] := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA ⊢
        rcases hA with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases hA' with rfl | hA'
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
      · exact L.clear_other hstack hA' hn (by omega) (by omega) B hB
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := L.six B hB
    refine hcl.of_len (hlen B (by omega) b2 b3 b4 b5 b6 b7 b8) (Or.inl ?_)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine ⟨u, v, accs, data, dataLen, hcall, hchk, r1, hhas, fun hne => ?_, fun hne => ?_,
    fun hne => ?_, fun hne => ?_, ?_, ?_, fun A hA hne => ?_, fun x hx h1 h2 h3 h4 h5 h6 => ?_⟩
  · have g := hP c.treasury (by simp)
    rw [hlam c.treasury (by omega) (by omega)]; exact ht1 hne
  · have g := hP sp.t2 (by simp)
    rw [hlam sp.t2 (by omega) (by omega)]; exact ht2 hne
  · have g := hP sp.t3 (by simp)
    rw [hlam sp.t3 (by omega) (by omega)]; exact ht3 hne
  · have g := hP sp.t4 (by simp)
    rw [hlam sp.t4 (by omega) (by omega)]; exact ht4 hne
  · rw [hlam c.buyer (by omega) (by omega)]; exact hb
  · rw [hlam c.asset (by omega) (by omega)]; exact hz
  · obtain ⟨g1, g2, -⟩ := hP A hA
    exact (hkeep A hA hne).trans (hlam A (by omega) g1).symm
  · exact (hup x (by omega)).trans (hfr x hx h1 h2 h3 h4 h5 h6)

/-- **What a claim's payments and sweep move.** With the System program as lean-svm models it, a
`payAndMint` that goes through made its call to Metaplex Core (`coreCreateSigned`) in a state `t`
where, as numbers and against the state `s` it began in, with `price` the price it was given and the
amounts the price split by the shares the drop records in `s` (`restIn` for the first treasury,
`cutIn` for the other three):

* the buyer had at least what it pays the drop's treasuries (`paidAll`);
* each of the drop's four treasuries that is not the buyer has its amount more;
* the buyer's lamports and what it paid are what the buyer had and what was at the asset's address:
  the buyer paid each treasury that is not itself, and was sent whatever lamports the asset's address
  held;
* the asset has no lamports;
* and nothing else above the stack has changed: every byte there outside the lamports of the buyer, of
  the four treasuries and of the asset is in `t` as it was in `s`.

And in `s'`, the state `payAndMint` ends in, each treasury that is not the buyer still has its amount
more: Core is not given the treasuries, so whatever Core does it does not write there, and the check of
what Core made, which follows the call (from `v`, the state the call left, to `s'`), writes only to the
stack (`LeanDrop.VerifyFrame.mint_keeps`).

Nothing is assumed about the sums fitting in 64 bits. lean-svm's System program refuses a transfer
that would take the payee's lamports past `2^64`, and then `payAndMint` does not go through; these are
about one that does.

A treasury that is the buyer is paid nothing, and is said nothing of apart from the buyer: it is the
buyer's account, which Core is given. -/
theorem payAndMint_moves {a0 : AccountView} {progId : Ptr} {c : ClaimAccounts} {sp : Splits} {pp : Pictures}
    {number price : UInt64} {s s' : SvmState} (h : payAndMint c sp pp number price s = .ok () s') (hpp : pp.count = 0)
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hmodel : SystemModelled s) :
    ∃ (t v : SvmState) (accs data dataLen : UInt64),
      coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
        (s.readU8 (AccountView.dataPtr c.drop + offBump)) t = .ok () v ∧
      checkMinted c.asset c.buyer c.collection data dataLen v = .ok () s' ∧
      t.readU64 (accs + 8) = c.asset ∧
      paidAll s c sp price ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
      (c.treasury ≠ c.buyer → (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + (restIn s (AccountView.dataPtr c.drop) price).toNat) ∧
      (sp.t2 ≠ c.buyer → (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + (cutIn s (AccountView.dataPtr c.drop) price 3).toNat) ∧
      (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
        = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
          + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
      t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
      (∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
        s'.readU64 (A + ABI.accLamportsOffset) = t.readU64 (A + ABI.accLamportsOffset)) ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
        (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
        (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x := by
  have h1 := hs.room
  exact payAndMint_moves_of_layout h hpp (layout hc hsp hs) (by omega) hs.stack hl hc.system hmodel

/-! ## A claim -/

/-- The amounts a claim pays are read from the drop's shares, which are the same in two states the
same above the buyer's entry. -/
theorem cuts_of_frame {s t : SvmState} {c : ClaimAccounts} {sp : Splits} (L : Layout s c sp)
    (hfr : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y) (price : UInt64) :
    restIn t (AccountView.dataPtr c.drop) price = restIn s (AccountView.dataPtr c.drop) price ∧
    cutIn t (AccountView.dataPtr c.drop) price 1 = cutIn s (AccountView.dataPtr c.drop) price 1 ∧
    cutIn t (AccountView.dataPtr c.drop) price 2 = cutIn s (AccountView.dataPtr c.drop) price 2 ∧
    cutIn t (AccountView.dataPtr c.drop) price 3 = cutIn s (AccountView.dataPtr c.drop) price 3 ∧
    paidAll t c sp price = paidAll s c sp price := by
  have l1 := L.drop
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have e : ∀ k : UInt64, k.toNat < 4 →
      shareIn t (AccountView.dataPtr c.drop) k = shareIn s (AccountView.dataPtr c.drop) k := by
    intro k hk
    unfold shareIn
    rw [show t.readU8 (AccountView.dataPtr c.drop + (offShares + k))
        = s.readU8 (AccountView.dataPtr c.drop + (offShares + k)) from
      hfr _ (by show _ ≤ (c.drop + 88 + (448 + k)).toNat; aw)]
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  have e3 := e 3 (by decide)
  have c1 : cutIn t (AccountView.dataPtr c.drop) price 1 = cutIn s (AccountView.dataPtr c.drop) price 1 :=
    by unfold cutIn; rw [e1]
  have c2 : cutIn t (AccountView.dataPtr c.drop) price 2 = cutIn s (AccountView.dataPtr c.drop) price 2 :=
    by unfold cutIn; rw [e2]
  have c3 : cutIn t (AccountView.dataPtr c.drop) price 3 = cutIn s (AccountView.dataPtr c.drop) price 3 :=
    by unfold cutIn; rw [e3]
  have r : restIn t (AccountView.dataPtr c.drop) price = restIn s (AccountView.dataPtr c.drop) price :=
    by unfold restIn; rw [c1, c2, c3]
  refine ⟨r, c1, c2, c3, ?_⟩
  unfold paidAll
  rw [r, c1, c2, c3]


/-- The amounts a claim pays are the same in two states whose drop's shares are the same. -/
theorem amounts_of_shares {s t : SvmState} {d : Ptr} (price : UInt64)
    (h : ∀ k : UInt64, k.toNat < 4 → t.readU8 (d + (offShares + k)) = s.readU8 (d + (offShares + k))) :
    restIn t d price = restIn s d price ∧ cutIn t d price 1 = cutIn s d price 1 ∧
    cutIn t d price 2 = cutIn s d price 2 ∧ cutIn t d price 3 = cutIn s d price 3 := by
  have c1 : cutIn t d price 1 = cutIn s d price 1 := by
    unfold cutIn shareIn; rw [h 1 (by decide)]
  have c2 : cutIn t d price 2 = cutIn s d price 2 := by
    unfold cutIn shareIn; rw [h 2 (by decide)]
  have c3 : cutIn t d price 3 = cutIn s d price 3 := by
    unfold cutIn shareIn; rw [h 3 (by decide)]
  refine ⟨?_, c1, c2, c3⟩
  unfold restIn; rw [c1, c2, c3]

/-- **What the NFTs past the first pay each treasury**: with the System program as lean-svm models
it, from a state where `Kept` holds of the new assets `rest` still to mint, each of the drop's four
treasuries that is not the buyer is, after the `mintOneMore`s at them, its amount more for each: the
amounts the drop's shares make of its price, in the state `s` the claim began in. -/
theorem Kept.pays {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView}
    (hP : Placed s c sp rd limit xs) (hmodel : SystemModelled s)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop)) (hpp : pp.count = 0) :
    ∀ (rest : List AccountView) (u u' : SvmState), rest <:+ xs → Kept s u c sp rest →
      Mints c sp pp rd price cap limit rest u u' →
      (c.treasury ≠ c.buyer → (u'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (u.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + rest.length * (restIn s (AccountView.dataPtr c.drop) price).toNat) ∧
      (sp.t2 ≠ c.buyer → (u'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (u.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + rest.length * (cutIn s (AccountView.dataPtr c.drop) price 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (u'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (u.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + rest.length * (cutIn s (AccountView.dataPtr c.drop) price 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (u'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (u.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + rest.length * (cutIn s (AccountView.dataPtr c.drop) price 3).toNat) := by
  intro rest
  induction rest with
  | nil =>
    intro u u' _ _ hm'
    cases hm'
    simp
  | cons a rest ih =>
    intro u u' hsuf hK hm'
    cases hm' with
    | cons hstep hrest =>
      rename_i t1
      obtain ⟨hK', -, -, -, -, -, ⟨t, u1, number, newCollected, hpm, Lt, hroomT, hstkT, hlt, -, hsysT,
        hth, htsp, htu, hu', -⟩⟩ := Kept.step hP hsuf hK (Or.inl hmodel) hsys hcore hkl hl hstep hpp
      obtain ⟨k1, k2, k3, k4⟩ := ih t1 u' (List.IsSuffix.trans (List.suffix_cons a rest) hsuf) hK'
        hrest
      obtain ⟨w, v, accs, data, dataLen, -, -, -, -, ht1, ht2, ht3, ht4, -, -, hend, -⟩ :=
        payAndMint_moves_of_layout hpm hpp Lt hroomT hstkT hlt hsysT (hmodel.of_handler hth)
      dsimp only at ht1 ht2 ht3 ht4 hend
      -- where things are
      have L1 := hP.layout
      have hlow := hP.low
      have l1 := L1.drop
      have l2 := L1.auth
      have l3 := L1.treasury
      have l4 := L1.collection
      have l7 := L1.coreProg
      have l8 := L1.top
      have l9 := L1.sysAfter
      have m2 := L1.t2
      have m3 := L1.t3
      have m4 := L1.t4
      have z1 := hP.sizes c.buyer (by simp)
      have z8 := hP.sizes c.coreProg (by simp)
      have hd := dataPtr_toNat (A := c.drop) (by omega)
      have hrdT : ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4], T ≠ c.buyer → ∀ y : UInt64,
          T.toNat + 72 ≤ y.toNat → y.toNat < T.toNat + 80 →
          limit = 0 ∨ y.toNat < rd.toNat ∨ rd.toNat + 8 ≤ y.toNat := by
        intro T hT hne y h1 h2
        have hn : T.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        rcases hP.receipt with h0 | ⟨R, r1, rfl, r3, -, r5, -⟩
        · exact Or.inl h0
        · have e := dataPtr_toNat (A := R) (by omega)
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
          rcases hT with rfl | rfl | rfl | rfl
          · right; left; omega
          · right; right; have := r5 sp.t2 (by simp) hn; omega
          · right; right; have := r5 sp.t3 (by simp) hn; omega
          · right; right; have := r5 sp.t4 (by simp) hn; omega
      have hlamT : ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4], T ≠ c.buyer →
          t.readU64 (T + ABI.accLamportsOffset) = u.readU64 (T + ABI.accLamportsOffset) := by
        intro T hT hne
        have hn : T.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        have hb : T.toNat + 80 ≤ 2 ^ 64 := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
          rcases hT with rfl | rfl | rfl | rfl <;> omega
        exact lamports_congr hb fun y h1 h2 => htu y (hrdT T hT hne y h1 h2)
      have hlamU : ∀ T ∈ [c.treasury, sp.t2, sp.t3, sp.t4], T ≠ c.buyer →
          t1.readU64 (T + ABI.accLamportsOffset) = u1.readU64 (T + ABI.accLamportsOffset) := by
        intro T hT hne
        have hn : T.toNat ≠ c.buyer.toNat := fun e => hne (UInt64.toNat_inj.mp e)
        have hT' : T.toNat + 80 ≤ 2 ^ 64 ∧ c.drop.toNat + 88 + 48 ≤ T.toNat + 72 := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
          rcases hT with rfl | rfl | rfl | rfl <;> omega
        rw [hu']
        exact lamports_congr hT'.1 fun y h1 h2 => by
          rw [writeU64_frame _ _ _ _ (by show (c.drop + 88 + 40).toNat + 8 ≤ _; aw)
            (by right; show (c.drop + 88 + 40).toNat + 8 ≤ y.toNat; aw),
            writeU64_frame _ _ _ _ (by show (c.drop + 88 + 32).toNat + 8 ≤ _; aw)
            (by right; show (c.drop + 88 + 32).toNat + 8 ≤ y.toNat; aw)]
      -- the amounts, read in `t`, are as the drop records them in `s`
      obtain ⟨er, e1, e2, e3⟩ := amounts_of_shares (s := s) (t := t)
        (d := AccountView.dataPtr c.drop) price fun k hk => by
          have hx : ∀ x : UInt64, x = AccountView.dataPtr c.drop + (offShares + k) →
              t.mem x = s.mem x := by
            intro x hx
            have ex : x.toNat = c.drop.toNat + 88 + 448 + k.toNat := by rw [hx]; aw
            rw [htu x (by
              rcases hP.receipt with h0 | ⟨R, r1, rfl, r3, -, -, -⟩
              · exact Or.inl h0
              · right; left; have e := dataPtr_toNat (A := R) (by omega); omega)]
            exact hK.drop x (by omega) (by omega) (by omega)
          exact hx _ rfl
      refine ⟨fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_⟩
      · rw [k1 hne, hlamU c.treasury (by simp) hne, hend c.treasury (by simp) hne]
        rw [er, hlamT c.treasury (by simp) hne] at ht1
        rw [ht1 hne]; simp only [List.length_cons, Nat.succ_mul]; omega
      · rw [k2 hne, hlamU sp.t2 (by simp) hne, hend sp.t2 (by simp) hne]
        rw [e1, hlamT sp.t2 (by simp) hne] at ht2
        rw [ht2 hne]; simp only [List.length_cons, Nat.succ_mul]; omega
      · rw [k3 hne, hlamU sp.t3 (by simp) hne, hend sp.t3 (by simp) hne]
        rw [e2, hlamT sp.t3 (by simp) hne] at ht3
        rw [ht3 hne]; simp only [List.length_cons, Nat.succ_mul]; omega
      · rw [k4 hne, hlamU sp.t4 (by simp) hne, hend sp.t4 (by simp) hne]
        rw [e3, hlamT sp.t4 (by simp) hne] at ht4
        rw [ht4 hne]; simp only [List.length_cons, Nat.succ_mul]; omega

set_option maxHeartbeats 2000000 in
/-- **What a claim moves, and to whom.** On the machine a claim runs on (`Setting`), on a drop whose
lengths are a drop's (`Lengths`), with the System program as lean-svm models it: a claim that goes
through passed its checks, and, of the drop's other treasuries its checks found (`SplitChecked`), made
its call to Metaplex Core (`coreCreateSigned`) in a state `t` where, as numbers and against the state
`s` the claim began in, with the price the one the drop records (`offPrice` of its data in `s`) split
by the shares it records (`restIn` for the first treasury, `cutIn` for the second, third and fourth):

* the buyer had at least what it pays the drop's treasuries in `s` (`paidAll`: each its amount, and a
  treasury that is the buyer nothing);
* each of the four treasuries that is not the buyer has, in `t`, its lamports in `s` and its amount;
* the buyer's lamports in `t` and what it paid are the buyer's in `s` and what was at the asset's
  address in `s`;
* the asset has no lamports in `t`;
* each of the four treasuries that is not the buyer has, in `s'`, the state the claim ends in, its
  lamports in `s` and its amount: neither Core, whatever it does, nor the rest of the claim writes
  there;
* and every byte of the instruction's accounts outside the lamports of those six is in `t` as it was
  in `s`.

A treasury that is the buyer pays itself nothing: no transfer is made to it, and its amount is not in
what the buyer pays. What the amounts are, and that they add up to the price, is
`LeanDrop.VerifyChecks.DropSplit.amounts`, of a drop whose split is one it can pay, which every drop
opened is (`claim_pays_the_split`). A drop with one treasury has the buyer in the other three places
(`SplitChecked`) and nothing owed there, so its one treasury, if it is not the buyer, is paid the whole
price.

Nothing is assumed about the sums fitting in 64 bits: lean-svm's System program refuses a transfer
that would take the payee's lamports past `2^64`, and then the claim does not go through.

`t` is the state in which the call to Core begins, as in
`LeanDrop.VerifyFrame.claim_sweeps_the_asset`: this is what the System program did before Core was
called. Of the buyer's lamports and the asset's it says nothing after that: Core is not modelled, it
is given both accounts, and it takes the rent of the new asset from the buyer. Of the treasuries' it
says what they are when the claim ends, because Core is not given them. -/
theorem claim_moves_the_lamports (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        SystemModelled s →
        let d := AccountView.dataPtr c.drop
        let price := VerifyWindow.priceNow s d
        let k := (n - fixedOf s c).toNat + 1
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (d + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          paidAll s c sp price ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
          (c.treasury ≠ c.buyer → (t.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
            = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + (restIn s d price).toNat) ∧
          (sp.t2 ≠ c.buyer → (t.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + (cutIn s d price 1).toNat) ∧
          (sp.t3 ≠ c.buyer → (t.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + (cutIn s d price 2).toNat) ∧
          (sp.t4 ≠ c.buyer → (t.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + (cutIn s d price 3).toNat) ∧
          (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
            = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat ∧
          t.readU64 (c.asset + ABI.accLamportsOffset) = 0 ∧
          (c.treasury ≠ c.buyer → (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
            = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + k * (restIn s d price).toNat) ∧
          (sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 1).toNat) ∧
          (sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 2).toNat) ∧
          (sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
            = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 3).toNat) ∧
          ∀ x : UInt64, c.buyer.toNat ≤ x.toNat →
            (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
            (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
            (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
            (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
            (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
            (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) := by
  obtain ⟨c, hc, hrun⟩ := claim_parts a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm => ?_⟩
  obtain ⟨pp, t0, s3, s7, number, newCollected, xs, rd, hpp0, hpm, Lt, hroom, hstack, hlt', wh, hup, -, -, -, -,
    -, h7, -, -, hlen, -, hmints, hrcp, hmulti⟩ := hrun sp hsp hs hl hnp hmany (Or.inl hm)
  have hpp := hpp0 hnp
  have L := layout hc hsp hs
  have la := L.asset_fits
  have hfirst := layout_first hc hsp hs
  obtain ⟨hbk, hk, ha, hP⟩ := L.payees
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.sysAfter
  have l7 := L.coreProg
  have l8 := L.top
  have m2 := L.t2
  have m3 := L.t3
  have m4 := L.t4
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨t, v, accs, data, dataLen, hcall, -, hacc, hhas, ht1, ht2, ht3, ht4, hb, hz, hend, hfr⟩ :=
    payAndMint_moves_of_layout hpm hpp Lt hroom hstack hlt'
      (isSystem_of_frame hc.system (by omega) fun y hy _ => hup y (by omega)) (hm.of_handler wh)
  have hbump : t0.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hup _ (by show _ ≤ (c.drop + 88 + 8).toNat; aw)
  rw [hbump] at hcall
  -- the amounts, read in `t0`, are as the drop records them in `s`
  obtain ⟨er, e1, e2, e3, ep⟩ := cuts_of_frame L hup (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
  rw [er] at ht1
  rw [e1] at ht2
  rw [e2] at ht3
  rw [e3] at ht4
  rw [ep] at hhas hb
  -- up to its calls a claim writes only below the accounts: their lamports are as they were
  have hlam : ∀ A : UInt64, c.buyer.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t0.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  have g1 := hP c.treasury (by simp)
  have g2 := hP sp.t2 (by simp)
  have g3 := hP sp.t3 (by simp)
  have g4 := hP sp.t4 (by simp)
  rw [hlam c.buyer (Nat.le_refl _) (by omega)] at hhas hb
  rw [hlam c.asset (by omega) (by omega)] at hb
  rw [hlam c.treasury g1.2.1 g1.1] at ht1
  rw [hlam sp.t2 g2.2.1 g2.1] at ht2
  rw [hlam sp.t3 g3.2.1 g3.1] at ht3
  rw [hlam sp.t4 g4.2.1 g4.1] at ht4
  -- after the first NFT a claim writes the buyer's receipt and the drop's two counts, and the
  -- treasuries' lamports are none of them
  have ne : ∀ {A : AccountView}, A ≠ c.buyer → A.toNat ≠ c.buyer.toNat :=
    fun h e => h (UInt64.toNat_inj.mp e)
  obtain ⟨last, hlast, a2, a3, a4⟩ := others_above hc hsp hs
  have hrdR : ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer → ∀ y : UInt64,
      A.toNat + 72 ≤ y.toNat → y.toNat < A.toNat + 80 →
      (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨ y.toNat < rd.toNat ∨
        rd.toNat + 8 ≤ y.toNat := by
    intro A hA hne y h1 h2
    rcases hrcp with ⟨h0, -⟩ | ⟨hl0, R, hf, -, hsize, rfl, -, -⟩
    · exact Or.inl h0
    · obtain ⟨ra, rb⟩ := receipt_above hc hsp hs hf
      have e := dataPtr_toNat (A := R) (by omega)
      have hlR : last = R := by
        rcases hlast with ⟨he, -⟩ | ⟨-, hf', -, -⟩
        · exact absurd he hl0
        · exact hf'.unique hf
      subst hlR
      have : (s.readU64 (last + ABI.accDataLenOffset)).toNat = 8 := by rw [hsize]; rfl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl
      · right; left; omega
      · right; right; have := a2 (ne hne); omega
      · right; right; have := a3 (ne hne); omega
      · right; right; have := a4 (ne hne); omega
  have h7T : ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
      (s7.readU64 (A + ABI.accLamportsOffset)).toNat = (s3.readU64 (A + ABI.accLamportsOffset)).toNat := by
    intro A hA hne
    have hA' : A.toNat + 80 ≤ 2 ^ 64 ∧ c.drop.toNat + 88 + 48 ≤ A.toNat + 72 := by
      have hn := ne hne
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl <;> omega
    rw [lamports_congr hA'.1 fun y h1 h2 => h7 y (by rw [hd]; omega) (hrdR A hA hne y h1 h2)]
  -- and the NFTs after the first
  have hmore : (xs = [] ∧ ∀ A ∈ [c.treasury, sp.t2, sp.t3, sp.t4], A ≠ c.buyer →
      (s'.readU64 (A + ABI.accLamportsOffset)).toNat = (s7.readU64 (A + ABI.accLamportsOffset)).toNat)
      ∨ (xs ≠ [] ∧ (c.treasury ≠ c.buyer → (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        = (s7.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          + xs.length * (restIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))).toNat) ∧
      (sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        = (s7.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          + xs.length * (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 1).toNat) ∧
      (sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        = (s7.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          + xs.length * (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2).toNat) ∧
      (sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        = (s7.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          + xs.length * (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3).toNat)) := by
    by_cases hx0 : xs = []
    · subst hx0; cases hmints; exact Or.inl ⟨rfl, fun _ _ _ => rfl⟩
    · obtain ⟨-, hPl, hK, hkl, -, -⟩ := hmulti hx0
      exact Or.inr ⟨hx0, Kept.pays hPl hm hc.system hc.core hkl hl hpp xs s7 s' (List.suffix_refl xs) hK
        hmints⟩
  have hk1 : (n - fixedOf s c).toNat = xs.length := hlen.symm
  simp only
  rw [hk1]
  refine ⟨t, v, accs, data, dataLen, hcall, hacc, hhas, ht1, ht2, ht3, ht4, hb, hz,
    fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_,
    fun x hx g1 g2 g3 g4 g5 g6 => (hfr x (by omega) g1 g2 g3 g4 g5 g6).trans (hup x hx)⟩
  · have e7 := h7T c.treasury (by simp) hne
    rw [hend c.treasury (by simp) hne] at e7
    rcases hmore with ⟨hx0, hk⟩ | ⟨-, hk, -⟩
    · subst hx0; rw [hk c.treasury (by simp) hne, e7, ht1 hne]; simp
    · rw [hk hne, e7, ht1 hne, Nat.succ_mul]; omega
  · have e7 := h7T sp.t2 (by simp) hne
    rw [hend sp.t2 (by simp) hne] at e7
    rcases hmore with ⟨hx0, hk⟩ | ⟨-, -, hk, -⟩
    · subst hx0; rw [hk sp.t2 (by simp) hne, e7, ht2 hne]; simp
    · rw [hk hne, e7, ht2 hne, Nat.succ_mul]; omega
  · have e7 := h7T sp.t3 (by simp) hne
    rw [hend sp.t3 (by simp) hne] at e7
    rcases hmore with ⟨hx0, hk⟩ | ⟨-, -, -, hk, -⟩
    · subst hx0; rw [hk sp.t3 (by simp) hne, e7, ht3 hne]; simp
    · rw [hk hne, e7, ht3 hne, Nat.succ_mul]; omega
  · have e7 := h7T sp.t4 (by simp) hne
    rw [hend sp.t4 (by simp) hne] at e7
    rcases hmore with ⟨hx0, hk⟩ | ⟨-, -, -, -, hk⟩
    · subst hx0; rw [hk sp.t4 (by simp) hne, e7, ht4 hne]; simp
    · rw [hk hne, e7, ht4 hne, Nat.succ_mul]; omega

/-! ## What the drop counts, and what the treasuries were sent -/

/-- None of the drop's treasuries is the buyer: not the first, and none of the others the drop has (as
many as the count it records says). -/
def NoneIsBuyer (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop :=
  c.treasury ≠ c.buyer ∧
    (2 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat → sp.t2 ≠ c.buyer) ∧
    (3 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat → sp.t3 ≠ c.buyer) ∧
    (4 ≤ (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat → sp.t4 ≠ c.buyer)

/-- What the account `A` gained in lamports from `s` to `s'`. -/
def gained (s s' : SvmState) (A : AccountView) : Nat :=
  (s'.readU64 (A + ABI.accLamportsOffset)).toNat - (s.readU64 (A + ABI.accLamportsOffset)).toNat

/-- **The price, split: what each treasury is paid, and that they get the price between them.** On the
machine a claim runs on, on a drop whose lengths are a drop's and whose split is one it can pay
(`DropSplit`, which every drop the program opened has: `LeanDrop.VerifyText.openDrop_records_a_split`,
`LeanDrop.VerifyHistory.History.split`), with the System program as lean-svm models it: a claim that
goes through passed its checks, and, of the drop's other treasuries its checks found
(`SplitChecked`), with `price` the price the drop records and `count` the number of treasuries it
records:

* what it pays the second, third and fourth treasuries is each one's share of the price rounded down,
  exactly (`Math.cut`, of the shares the drop records); what it pays the first is what those leave of
  the price (`Math.rest`); and the four add up to the price. A treasury past the `count` is paid 0;
* each treasury the drop has that is not the buyer ends the claim with exactly its amount more;
* a treasury that is the buyer is paid nothing: the buyer pays only the others (`paidAll`), and when
  Metaplex Core is called the buyer holds what it held, and what was at the asset's address, less that
  (`LeanDrop.VerifyCore.claim_mints_and_pays_the_split` says what it holds at the end, with Core as
  modelled: that, less the NFT's cost);
* and the drop counts the whole price: its `collected` goes up by `price`, whoever was paid.

Nothing is assumed of Core, which is given none of the treasuries but the buyer. -/
theorem claim_pays_the_split (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        SystemModelled s → DropSplit s (AccountView.dataPtr c.drop) →
        let d := AccountView.dataPtr c.drop
        let price := VerifyWindow.priceNow s d
        let count := (s.readU8 (d + offTreasuries)).toNat
        let k := (n - fixedOf s c).toNat + 1
        (cutIn s d price 1).toNat = Math.cut price.toNat (shareIn s d 1).toNat ∧
        (cutIn s d price 2).toNat = Math.cut price.toNat (shareIn s d 2).toNat ∧
        (cutIn s d price 3).toNat = Math.cut price.toNat (shareIn s d 3).toNat ∧
        (restIn s d price).toNat
          = Math.rest price.toNat (shareIn s d 1).toNat (shareIn s d 2).toNat (shareIn s d 3).toNat ∧
        (restIn s d price).toNat + (cutIn s d price 1).toNat + (cutIn s d price 2).toNat
          + (cutIn s d price 3).toNat = price.toNat ∧
        (count < 2 → cutIn s d price 1 = 0) ∧ (count < 3 → cutIn s d price 2 = 0) ∧
        (count < 4 → cutIn s d price 3 = 0) ∧
        (c.treasury ≠ c.buyer → (s'.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
          = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat + k * (restIn s d price).toNat) ∧
        (2 ≤ count → sp.t2 ≠ c.buyer → (s'.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 1).toNat) ∧
        (3 ≤ count → sp.t3 ≠ c.buyer → (s'.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 2).toNat) ∧
        (4 ≤ count → sp.t4 ≠ c.buyer → (s'.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
          = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat + k * (cutIn s d price 3).toNat) ∧
        paidAll s c sp price ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat ∧
        (∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateSigned accs data dataLen (AccountView.keyPtr c.drop)
            (s.readU8 (d + offBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = c.asset ∧
          (t.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp price
            = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat) ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + k * price.toNat) := by
  obtain ⟨c, hc, hmoves⟩ := claim_moves_the_lamports a0 n progId ixPtr ixLen s s' h
  obtain ⟨c', hc', hcounts⟩ := claim_is_k_steps a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc'
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm hsplit => ?_⟩
  obtain ⟨t, t', accs, data, dataLen, hcall, hacc, hhas, -, -, -, -, hb, -, e1, e2, e3, e4, -⟩ :=
    hmoves sp hsp hs hl hnp hmany hm
  obtain ⟨a1, a2, a3, a4, asum, u2, u3, u4⟩ := hsplit.amounts
    (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
  have L := layout hc hsp hs
  have l2 := L.auth
  have hlt := c.auth.toNat_lt
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  obtain ⟨-, -, -, -, -, hcol⟩ := hcounts sp hsp hs hl hnp hmany (Or.inl hm)
  exact ⟨a1, a2, a3, a4, asum, u2, u3, u4, e1, fun _ => e2, fun _ => e3, fun _ => e4, hhas,
    ⟨t, t', accs, data, dataLen, hcall, hacc, hb⟩, hcol⟩

/-- **What a claim adds to the drop's `collected` is what the treasuries were sent.** On the machine a
claim runs on, on a drop whose lengths are a drop's and whose split is one it can pay, with the System
program as lean-svm models it: in the state `s'` a claim that goes through ends in, against the state
`s` it began in,

* the drop's `collected` is more by the price of the claim's phase, `priceNow`
  (`LeanDrop.VerifyWrites.claim_is_the_model's`), and
* when none of the drop's treasuries is the buyer (`NoneIsBuyer`), each treasury the drop has is more by
  its amount (`claim_pays_the_split`), and those add up to the price.

So the two went up by the same amount: the count the program keeps, and the lamports the System
program moved to the treasuries, between them. The model's `LeanDrop.Math.collected_is_price_times_minted`
is about the first, over any sequence of claims; this is that each of those claims whose buyer was
none of the treasuries moved that much to them.

A claim by one of the treasuries adds the price to `collected` as any claim does, and moves to the
others their amounts and nothing to itself (`claim_pays_the_split`): so over a drop's life `collected`
is the sum of the prices charged (the price times the number minted, on a drop of one phase), and
each treasury was sent its amount for each claim that was
not its own.

Through `claim_is_the_model's` this uses the two lemmas about reading back an 8-byte write:
`LeanDrop.Bytes`'s, proved without `bv_decide`, and not lean-svm's. -/
theorem claim_collects_what_the_treasury_got (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c → ManySetting s c n →
        SystemModelled s → DropSplit s (AccountView.dataPtr c.drop) → NoneIsBuyer s c sp →
        let d := AccountView.dataPtr c.drop
        let count := (s.readU8 (d + offTreasuries)).toNat
        let k := (n - fixedOf s c).toNat + 1
        (s'.readU64 (d + offCollected)).toNat
          = (s.readU64 (d + offCollected)).toNat + k * (VerifyWindow.priceNow s d).toNat ∧
        (s'.readU64 (d + offCollected)).toNat - (s.readU64 (d + offCollected)).toNat
          = gained s s' c.treasury + (if 2 ≤ count then gained s s' sp.t2 else 0)
            + (if 3 ≤ count then gained s s' sp.t3 else 0)
            + (if 4 ≤ count then gained s s' sp.t4 else 0)) := by
  obtain ⟨c, hc, hpays⟩ := claim_pays_the_split a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl hnp hmany hm hsplit hnone => ?_⟩
  obtain ⟨-, -, -, -, asum, u2, u3, u4, e1, e2, e3, e4, -, -, hcol⟩ :=
    hpays sp hsp hs hl hnp hmany hm hsplit
  obtain ⟨n1, n2, n3, n4⟩ := hnone
  refine ⟨hcol, ?_⟩
  have g1 := e1 n1
  unfold gained
  generalize (n - fixedOf s c).toNat + 1 = m at *
  have hmul : ∀ a b : Nat, m * (a + b) = m * a + m * b := fun a b => Nat.mul_add m a b
  generalize (s.readU8 (AccountView.dataPtr c.drop + offTreasuries)).toNat = k at *
  have z0 : (0 : UInt64).toNat = 0 := rfl
  by_cases c2 : 2 ≤ k
  · have g2 := e2 c2 (n2 c2)
    by_cases c3 : 3 ≤ k
    · have g3 := e3 c3 (n3 c3)
      by_cases c4 : 4 ≤ k
      · have g4 := e4 c4 (n4 c4)
        rw [if_pos c2, if_pos c3, if_pos c4]
        have hsum := congrArg (m * ·) asum
        simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero, z0] at hsum
        omega
      · have z4 := u4 (by omega)
        rw [z4] at asum
        rw [if_pos c2, if_pos c3, if_neg c4]
        have hsum := congrArg (m * ·) asum
        simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero, z0] at hsum
        omega
    · have z3 := u3 (by omega)
      have z4 := u4 (by omega)
      rw [z3, z4] at asum
      rw [if_pos c2, if_neg c3, if_neg (show ¬ 4 ≤ k by omega)]
      have hsum := congrArg (m * ·) asum
      simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero, z0] at hsum
      omega
  · have z2 := u2 (by omega)
    have z3 := u3 (by omega)
    have z4 := u4 (by omega)
    rw [z2, z3, z4] at asum
    rw [if_neg c2, if_neg (show ¬ 3 ≤ k by omega), if_neg (show ¬ 4 ≤ k by omega)]
    have hsum := congrArg (m * ·) asum
    simp only [Nat.mul_add, Nat.mul_zero, Nat.add_zero, z0] at hsum
    omega

/-! ## An opening's sweep -/

/-- A call to the program whose account is `sysProg`, made in a state `t` where the 32 bytes of that
account's address are as they were in `s`, where they were the System program's: with the System
program as lean-svm models it, the call is answered as `defaultCpiHandler` answers a call to the
program whose address is all zeros. -/
theorem call_modelled {s t : SvmState} {buf sysProg infos n sp sl : UInt64}
    (hh : t.cpiHandler = s.cpiHandler) (hprog : t.readU64 buf = AccountView.keyPtr sysProg)
    (hfr : ∀ x : UInt64, sysProg.toNat + 8 ≤ x.toNat → x.toNat < sysProg.toNat + 40 →
      t.mem x = s.mem x)
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hk : sysProg.toNat + 40 ≤ 2 ^ 64) :
    memReadU64 t.mem (decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr = 0 ∧
    memReadU64 t.mem ((decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr + 8) = 0 ∧
    memReadU64 t.mem ((decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr + 16) = 0 ∧
    memReadU64 t.mem ((decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr + 24) = 0 ∧
    t.cpiHandler t.mem (decodeCpiInvocation t.mem buf infos n sp sl)
      = defaultCpiHandler t.mem (decodeCpiInvocation t.mem buf infos n sp sl) := by
  obtain ⟨z0, z1, z2, z3⟩ : t.readU64 (sysProg + 8 + 0) = 0 ∧ t.readU64 (sysProg + 8 + 8) = 0 ∧
    t.readU64 (sysProg + 8 + 16) = 0 ∧ t.readU64 (sysProg + 8 + 24) = 0 :=
    isSystem_of_frame hsys hk hfr
  have hpk : (decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr = sysProg + 8 := hprog
  have k0 : memReadU64 t.mem (decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr = 0 := by
    rw [hpk, ← UInt64.add_zero (sysProg + 8)]; exact z0
  have k1 : memReadU64 t.mem ((decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr + 8) = 0 := by
    rw [hpk]; exact z1
  have k2 : memReadU64 t.mem ((decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr + 16) = 0 := by
    rw [hpk]; exact z2
  have k3 : memReadU64 t.mem ((decodeCpiInvocation t.mem buf infos n sp sl).progKeyPtr + 24) = 0 := by
    rw [hpk]; exact z3
  refine ⟨k0, k1, k2, k3, ?_⟩
  rw [hh]
  exact hmodel _ _ k0 k1 k2 k3

/-- `systemTransferSigned`, up to its call, which answered 0: `LeanDrop.VerifyFrame.systemTransfer_call`
for the transfer the program signs for. It has taken the 272 bytes of stack at `buf` and written only
there: the same call as `systemTransfer` writes, to the program whose account is `sysProg`, with
instruction 2 (a transfer) of `lamports` and the two accounts, and after it the seeds it signs with.
Nothing is assumed of the program called. -/
theorem systemTransferSigned_call {sysProg src dst lamports key : UInt64} {tag : UInt32}
    {bump : UInt8} {s s' : SvmState}
    (h : systemTransferSigned sysProg src dst lamports tag key bump s = .ok () s')
    (hsp : 272 ≤ s.stackSp.toNat) :
    ∃ (t : SvmState) (buf : UInt64),
      buf.toNat + 272 = s.stackSp.toNat ∧ t.stackSp = buf ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 272 ≤ x.toNat) → t.mem x = s.mem x) ∧
      t.readU64 buf = AccountView.keyPtr sysProg ∧ t.readU64 (buf + 24) = buf + 184 ∧
      t.readU32 (buf + 184) = 2 ∧ t.readU64 (buf + 184 + 4) = lamports ∧
      t.readU64 (buf + 72 + 8) = src + 72 ∧ t.readU64 (buf + 72 + 56 + 8) = dst + 72 ∧
      sysInvokeSignedC buf (buf + 72) 2 (buf + 200 + 56) 1 t = .ok 0 s' := by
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
  obtain ⟨X6, rk, rd⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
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
  clear m1 m2 i0 i1 wi g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  -- what the call is given
  replace I0 := ((I0.push X5 (by omega) (by omega)).push X6 (by omega) (by omega)).push XS
    (by omega) (by omega)
  replace I1 := (I1.push X6 (by omega) (by omega)).push XS (by omega) (by omega)
  replace rk : v10.readU64 (buf + 0) = AccountView.keyPtr sysProg :=
    (XS.readU64 (by aw) (by aw)).trans rk
  replace rd : v10.readU64 (buf + 24) = buf + 184 := (XS.readU64 (by aw) (by aw)).trans rd
  have hop : v10.readU32 (buf + 184 + 0) = 2 :=
    (XS.readU32 (by aw) (by aw)).trans <|
      (X6.readU32 (by aw) (by aw)).trans <| (X5.readU32 (by aw) (by aw)).trans <|
      (X4.readU32 (by aw) (by aw)).trans <| (X3.readU32 (by aw) (by aw)).trans <|
      (X2.readU32 (by aw) (by aw)).trans (storeU32_read w1 (by aw))
  have hamt : v10.readU64 (buf + 184 + 4) = lamports :=
    (XS.readU64 (by aw) (by aw)).trans <|
      (X6.readU64 (by aw) (by aw)).trans <| (X5.readU64 (by aw) (by aw)).trans <|
      (X4.readU64 (by aw) (by aw)).trans <| (X3.readU64 (by aw) (by aw)).trans
      (storeU64_read w2 (by aw))
  have R : Touch s1 v10 buf.toNat (buf.toNat + 272) :=
    ((((((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))).trans (X4.mono (by omega) (by omega))).trans
      (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))).trans
      (XS.mono (by omega) (by omega))
  clear X1 X2 X3 X4 X5 X6 XS w1 w2
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  have e184 : buf + 184 + 0 = buf + 184 := UInt64.add_zero _
  rw [e0] at rk
  rw [e184] at hop
  exact ⟨v10, buf, hb, R.sp.trans hsp1, R.handler.trans hh1,
    fun x hx => (R.frame x hx).trans (by rw [hmem]), rk, rd, hop, hamt, I0.lamports, I1.lamports,
    hinv⟩

/-- **The transfer the program signs for moves exactly its amount**: `systemTransfer_moves` for
`systemTransferSigned`, which an opening sweeps its collection's address with. With the System program
as lean-svm models it, one that goes through found the payer holding at least the amount, and left the
payer's lamports less by the amount and the payee's more by it, as numbers, the payee's not wrapping
around `2^64`. It took 272 bytes of stack, left the model of the other programs as it was, and changed
no byte outside those 272 and the lamports of the two accounts.

lean-svm's System program does not look at who signed, so this says nothing of the seeds. -/
theorem systemTransferSigned_moves {sysProg src dst amount key : UInt64} {tag : UInt32}
    {bump : UInt8} {s s' : SvmState}
    (h : systemTransferSigned sysProg src dst amount tag key bump s = .ok () s')
    (hmodel : SystemModelled s) (hsys : IsSystem s (AccountView.keyPtr sysProg))
    (hsp : 272 ≤ s.stackSp.toNat)
    (hkey : s.stackSp.toNat ≤ sysProg.toNat + 8 ∧ sysProg.toNat + 40 ≤ 2 ^ 64)
    (hsrc : s.stackSp.toNat ≤ src.toNat + 72 ∧ src.toNat + 80 ≤ 2 ^ 64)
    (hdst : s.stackSp.toNat ≤ dst.toNat + 72 ∧ dst.toNat + 80 ≤ 2 ^ 64)
    (hdis : src.toNat + 80 ≤ dst.toNat + 72 ∨ dst.toNat + 80 ≤ src.toNat + 72) :
    amount.toNat ≤ (s.readU64 (src + ABI.accLamportsOffset)).toNat ∧
    (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat < 2 ^ 64 ∧
    (s'.readU64 (src + ABI.accLamportsOffset)).toNat
      = (s.readU64 (src + ABI.accLamportsOffset)).toNat - amount.toNat ∧
    (s'.readU64 (dst + ABI.accLamportsOffset)).toNat
      = (s.readU64 (dst + ABI.accLamportsOffset)).toNat + amount.toNat ∧
    s'.stackSp.toNat + 272 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 272 ∨ s.stackSp.toNat ≤ x.toNat) →
      (x.toNat < src.toNat + 72 ∨ src.toNat + 80 ≤ x.toNat) →
      (x.toNat < dst.toNat + 72 ∨ dst.toNat + 80 ≤ x.toNat) → s'.mem x = s.mem x := by
  obtain ⟨t, buf, hb, hspt, hht, hfrt, hprog, hdata, hop, hamt, hpayer, hpayee, hinv⟩ :=
    systemTransferSigned_call h hsp
  obtain ⟨k0, k1, k2, k3, hdef⟩ := call_modelled (infos := buf + 72) (n := 2) (sp := buf + 200 + 56)
    (sl := 1) hht hprog (fun x h1 _ => hfrt x (by omega)) hmodel hsys hkey.2
  obtain ⟨hhas, hfit, hs, hd⟩ := transfer_commit hinv k0 k1 k2 k3 hdef hdata hop hamt hpayer hpayee
    hsrc.2 hdst.2 hdis
  -- the lamports of both are above the stack, so they are in `t` as they were in `s`
  have es : t.readU64 (src + 72) = s.readU64 (src + 72) :=
    lamports_congr hsrc.2 fun x h1 _ => hfrt x (by omega)
  have ed : t.readU64 (dst + 72) = s.readU64 (dst + 72) :=
    lamports_congr hdst.2 fun x h1 _ => hfrt x (by omega)
  rw [es] at hhas hs
  rw [ed] at hfit hd
  obtain ⟨hsp8, hh8, hmem8⟩ := sysInvoke_zero hinv
  refine ⟨hhas, hfit, ?_, ?_, by rw [hsp8, hspt]; exact hb, hh8.trans hht, fun x hx hx1 hx2 => ?_⟩
  · show (s'.readU64 (src + 72)).toNat = _
    rw [hs]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hhas)
  · show (s'.readU64 (dst + 72)).toNat = _
    rw [hd, UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hfit
  · have hpre : t.mem x = s.mem x := hfrt x (by omega)
    rcases hmem8 x with hm | hm
    · exact hm.trans hpre
    · rw [hm, hdef]
      have hdp : (decodeCpiInvocation t.mem buf (buf + 72) 2 (buf + 200 + 56) 1).dataPtr = buf + 184 :=
        hdata
      have hl0 : (infoOf t.mem (buf + 72)).lamportsPtr = src + 72 := hpayer
      have hl1 : (infoOf t.mem (buf + 72 + 56)).lamportsPtr = dst + 72 := hpayee
      refine (defaultCpiHandler_transfer t.mem _ (infoOf t.mem (buf + 72))
        (infoOf t.mem (buf + 72 + 56)) [] k0 k1 k2 k3 (by rw [hdp]; exact hop) rfl
        (by rw [hl0]; aw) (by rw [hl1]; aw) x (by rw [hl0]; revert hx1; aw)
        (by rw [hl1]; revert hx2; aw)).trans hpre

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-- What is assumed of the machine an opening runs on, for what it does up to its call to Metaplex
Core: how long the data of the accounts before the System program's may be, and where the input, the
instruction's data and the stack are. It is `LeanDrop.VerifyFrame.Setting` for an opening. -/
structure OpenSetting (s : SvmState) (o : OpenArgs) (ixPtr : Ptr) : Prop where
  /-- no account's data is longer than 10 MiB, which is Solana's limit (the drop's own is 560 bytes,
  which an opening checks) -/
  sizes : ∀ A ∈ [o.collection, o.authority, o.payer],
    (s.readU64 (A + ABI.accDataLenOffset)).toNat ≤ 10485760
  /-- the instruction's input is low in the address space (Solana puts it at `0x400000000`), and so
  is the instruction's data, which is in it -/
  low : o.drop.toNat ≤ 2 ^ 48
  data_low : ixPtr.toNat ≤ 2 ^ 48
  /-- the stack is below the input (Solana puts it at `0x200000000`), with room for the 1040 bytes an
  opening takes of it before it calls Metaplex Core: 88 for the check of a drop of pictures' account's
  address, 144 for the check of the authority's address,
  144 for the check of the collection's, 272 for the sweep of the collection's address, 352 for the
  instruction's data and 40 for the five accounts -/
  room : 1040 ≤ s.stackSp.toNat
  stack : s.stackSp.toNat ≤ o.drop.toNat
  data_above : s.stackSp.toNat ≤ ixPtr.toNat

/-- On the machine an opening runs on, what the check of the collection's address assumes
(`LeanDrop.VerifyCollection.CollectionSetting`) comes to one thing more: that the program's own
address is in none of the 376 bytes of stack the checks of an address take. The collection's
entry and the drop's are in the input, which is above the stack. -/
theorem OpenSetting.collection_setting {s : SvmState} {a0 : AccountView} {progId ixPtr : Ptr} {ixLen : UInt64}
    {o : OpenArgs} (hs : OpenSetting s o ixPtr) (ho : OpenChecked s a0 progId ixPtr ixLen o)
    (hprog : OffStackOf s 376 progId 32) : VerifyCollection.CollectionSetting s o progId ixPtr := by
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
  have hroom := hs.room
  have hstack := hs.stack
  have b1 := follows_bounds ho.collection.1 ho.drop.2 (by omega)
  have ed : (AccountView.keyPtr o.drop).toNat = o.drop.toNat + 8 := by
    show (o.drop + 8).toNat = _; aw
  have ec : (AccountView.keyPtr o.collection).toNat = o.collection.toNat + 8 := by
    show (o.collection + 8).toNat = _; aw
  have hdl := hs.data_low
  have hda := hs.data_above
  have eb : (ixPtr + ixCollBump).toNat = ixPtr.toNat + 40 := by show (ixPtr + 40).toNat = _; aw
  exact ⟨by omega, ⟨by omega, Or.inr (by omega)⟩, ⟨by omega, Or.inr (by omega)⟩, hprog,
    ⟨by omega, Or.inr (by omega)⟩⟩

/-- **An opening calls Metaplex Core with no lamports at the collection's address, and the payer has
them.** Core will not make a collection at an address that holds lamports, and anyone can send
lamports to an address; so an opening first sends whatever is there to the payer
(`systemTransferSigned`, which the program signs for the collection's address). On the machine an
opening runs on (`OpenSetting`), with the System program as lean-svm models it: an opening that goes
through passed its checks, and made its call to Metaplex Core (`coreCreateCollectionSigned`) in a
state `t` where the second of the five accounts it passes is the collection, and, as numbers and
against the state `s` the opening began in:

* the collection has no lamports;
* the payer's lamports are what the payer had and what was at the collection's address;
* and every byte of the instruction's accounts outside the lamports of those two is as it was.

Nothing is assumed about the sum fitting in 64 bits: lean-svm's System program refuses a transfer
that would take the payee's lamports past `2^64`, and then the opening does not go through.

This is about the state `coreCreateCollectionSigned` begins in, and about the program's memory in
lean-svm's machine: what Core then does with the accounts is Core's, and it takes the rent of the new
collection from the payer. -/
theorem openDrop_sweeps_the_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : openDrop a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      (OpenSetting s o ixPtr → SystemModelled s →
        ∃ (t t' : SvmState) (accs data dataLen : UInt64),
          coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
            (s.readU8 (ixPtr + ixCollBump)) t = .ok () t' ∧
          t.readU64 (accs + 8) = o.collection ∧
          t.readU64 (o.collection + ABI.accLamportsOffset) = 0 ∧
          (t.readU64 (o.payer + ABI.accLamportsOffset)).toNat
            = (s.readU64 (o.payer + ABI.accLamportsOffset)).toNat
              + (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat ∧
          ∀ x : UInt64, o.drop.toNat ≤ x.toNat →
            (x.toNat < o.collection.toNat + 72 ∨ o.collection.toNat + 80 ≤ x.toNat) →
            (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) → t.mem x = s.mem x) := by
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
  obtain ⟨_, t, hcall, -⟩ := bind_ok h
  refine ⟨o, ho, fun hs hmodel => ?_⟩
  -- where the accounts are: one after another, each ending before the next begins
  have z1 := hs.sizes o.collection (by simp)
  have z2 := hs.sizes o.authority (by simp)
  have z3 := hs.sizes o.payer (by simp)
  have z0 : lenOf s o.drop = 560 := by rw [ho.size]; rfl
  have hlow := hs.low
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
  -- the sweep, if there is anything to sweep
  have P : s2.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s2.stackSp.toNat + 648 ∧
      s2.readU64 (o.collection + ABI.accLamportsOffset) = 0 ∧
      (s2.readU64 (o.payer + ABI.accLamportsOffset)).toNat
        = (s.readU64 (o.payer + ABI.accLamportsOffset)).toNat
          + (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat ∧
      ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
        (x.toNat < o.collection.toNat + 72 ∨ o.collection.toNat + 80 ≤ x.toNat) →
        (x.toNat < o.payer.toNat + 72 ∨ o.payer.toNat + 80 ≤ x.toNat) → s2.mem x = s.mem x := by
    have ec := hlam1 o.collection (by omega) (by omega)
    have ep := hlam1 o.payer (by omega) (by omega)
    rcases hsweep with ⟨hz, rfl⟩ | ⟨-, hsw⟩
    · have hz0 : s1.readU64 (o.collection + ABI.accLamportsOffset) = 0 := by simpa using hz
      have hz' : (s.readU64 (o.collection + ABI.accLamportsOffset)).toNat = 0 := by
        rw [← ec, hz0]; rfl
      exact ⟨by omega, by omega, hz0, by rw [ep]; omega, fun x hx _ _ => afr x (by omega)⟩
    · obtain ⟨-, -, hc2, hp2, hsp2, -, hfr2⟩ := systemTransferSigned_moves hsw
        (hmodel.of_handler ah)
        (isSystem_of_frame ho.system (by omega) fun x h1 _ => afr x (by omega))
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [ec] at hc2 hp2
      rw [ep] at hp2
      refine ⟨by omega, by omega, UInt64.toNat_inj.mp (by rw [hc2]; show _ = 0; omega), hp2,
        fun x hx h1 h2 => (hfr2 x (by omega) h1 h2).trans (afr x (by omega))⟩
  obtain ⟨p1, p2, hzero, hpayer, hfr⟩ := P
  -- the instruction's data, which is written on the stack
  have hlt := s2.stackSp.toNat_lt
  obtain ⟨hdata, hsp3, hmem3, -⟩ := stackAlloc_ok (k := 352) ha (by decide) rfl (by omega)
  have hnl := ho.name_fits
  have hul := ho.uri_fits
  have hdl := hs.data_low
  have hda := hs.data_above
  have hsrc : (ixPtr + ixHeader + o.nameLen + o.uriLen).toNat
      = ixPtr.toNat + 352 + o.nameLen.toNat + o.uriLen.toNat := by
    show (ixPtr + 352 + o.nameLen + o.uriLen).toNat = _
    aw
  have hcl := ho.coll_name_fits
  have hcu := ho.coll_uri_fits
  have hcr := ho.creators_fit
  obtain ⟨-, -, -, hsp4, hfr4⟩ := VerifyCollection.collectionData_run data
    (ixPtr + ixHeader + o.nameLen + o.uriLen) o.collNameLen o.collUriLen o.creators dataLen _ s3 s4
    hcl hcu hcr (by omega) (by rw [hsrc]; omega) (Or.inr (by rw [hsrc]; omega)) hcd
  -- the five accounts
  obtain ⟨haccs, hsp5, hmem5, -⟩ := stackAlloc_ok (k := 40) ha2 (by decide) rfl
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
  have r1 : t0.readU64 (accs + 8) = o.collection :=
    (T2.readU64 (a := accs + 8) (by aw) (by aw)).trans (storeU64_read w1 (by aw))
  -- all of that is below the stack pointer the sweep left
  have hup : ∀ y : UInt64, s2.stackSp.toNat ≤ y.toNat → t0.mem y = s2.mem y := by
    intro y hy
    rw [T0.frame y (by omega), hmem5, hfr4 y (by omega), hmem3]
  have hlam : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t0.readU64 (A + ABI.accLamportsOffset) = s2.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  have hdl := hs.data_low
  have hda := hs.data_above
  have eb : s0.readU8 (ixPtr + ixCollBump) = s.readU8 (ixPtr + ixCollBump) :=
    TC0.readU8 (n := 88) ⟨by show (ixPtr + 40).toNat + 1 ≤ _; aw,
      Or.inr (by show _ ≤ (ixPtr + 40).toNat; aw)⟩ (Nat.le_refl _)
  rw [eb] at hcall
  refine ⟨t0, t, accs, data, dataLen, hcall, r1, ?_, ?_, fun x hx h1 h2 => ?_⟩
  · rw [hlam o.collection (by omega) (by omega)]; exact hzero
  · rw [hlam o.payer (by omega) (by omega)]; exact hpayer
  · exact (hup x (by omega)).trans (hfr x (by omega) h1 h2)

end LeanDrop.VerifyPayment
