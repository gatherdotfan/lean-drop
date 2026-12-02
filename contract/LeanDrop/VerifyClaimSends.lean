import LeanDrop.VerifySends

/-!
# What a claim asks of Metaplex Core, verified

`LeanDrop.VerifySends` says, of an opening and of a handing back that go through, exactly what the one
call each makes to Metaplex Core asks, with nothing assumed of Core. This file says it of a claim,
whose call is Core's `CreateV1`: the third and last call the program makes to Core. The definitions
are that file's (`Asked`, `asked`, `Called`), and so are the lemmas about the layout of a call.

* `coreCreateSigned_sends`: the program's wrapper for the call wrote only its own 576 bytes of stack
  and then ran lean-svm's `sysInvokeSignedC` on them, with the answer 0; and what that call asks, as
  `asked` reads it, is as stated below.
* `systemTransfer_keeps`: a transfer (lean-svm's `systemTransfer`: a claim's payment, and its sweep of
  the new asset's address) changes no byte outside its own 200 bytes of stack and clear of the two
  accounts it passes, whatever the program called does.
* `claim_sends`: a claim that goes through made one such call to Core, and what it asked is Core's
  `CreateV1`:

      program  Metaplex Core
      accounts the asset (writable, signing), the collection (writable), the authority account
               (signing), the buyer (writable, signing: the payer), the buyer again (the owner),
               Metaplex Core (which Core reads as no update authority), the System program, and
               Metaplex Core (which Core reads as no log wrapper)
      data     `createV1` of the NFT's name and its URI (`LeanDrop.VerifyCore.nftName`, `nftUri`):
               the drop's name prefix and the number; its URI prefix, the number and ".json"
      signing  for one address, with the seeds "auth", the drop's address, and the bump the drop's
               account records

  Every address is the account's own as it was in the state the claim began in, and so are the drop's
  prefixes, its bump, and the number, which is one more than the drop had minted then. It is the same
  call for both kinds of claim: one whose treasury has an account of its own, and one whose treasury
  is the buyer, named twice (`LeanDrop.VerifyOwn`). The treasury is not among the accounts Core is
  asked about.
* `claim_asks_for_the_recorded_collection`: the collection a claim names is the one the drop's account
  records, and the buyer it names as payer and as owner signed the claim; with the data spelled out
  (`createV1_nft`).
* `claim_needs_core`: on a machine whose model of the other programs answers no call to Core's address
  with 0, no claim goes through. `claim_fails_with_only_system`: such a model can be lean-svm's for
  the System program (`onlySystem`), and on a machine with it no claim goes through.

## How "it made this call" is said

As in `LeanDrop.VerifySends`: there are a memory `mem` and a call `inv` such that
`Called s.cpiHandler mem inv mem'` and `asked mem inv = …`, where

* `mem` is tied to the state `s` the claim began in by `BeforeCore`. Before its call to Core a claim
  writes its stack and calls the System program, at most five times: to pay each of the drop's up to
  four treasuries its part of the price, unless that part is 0 or the treasury is the buyer; and to
  send the buyer whatever lamports are at the new asset's address, if there are any. So every byte
  from the stack pointer up is in `mem` as it was in `s`, but those the runtime lets the System
  program write of the buyer's entry, the treasuries' and the asset's (`BeforeCore.kept`); and with
  the System program as lean-svm models it, `mem` is `Paid`: the asset's address holds nothing, the
  lamports are where the payments and the sweep put them, and every other byte from the stack pointer
  up is as it was;
* `mem'` is tied to the state `s'` the claim ended in by `AfterCore`: after its call a claim writes
  the answer of its check of what Core made, which is 4 bytes of its own stack
  (`LeanDrop.checkMinted`); the drop's two counts; and, on a drop with a limit per wallet, the buyer's
  count in the receipt; and nothing else.

## What is assumed

`LeanDrop.VerifyFrame.Setting`, of the machine: no account's data is longer than Solana's 10 MiB, the
input is below `2^48`, and the stack is below the input with 10440 bytes to take. It is needed to know
that the addresses read through the call's pointers are the accounts' own, as they were.

`LeanDrop.VerifyNames.Lengths`, of the drop: its two prefixes are no longer than a drop opens with.
That is an invariant of a drop and not an assumption about one (`LeanDrop.VerifyWrites.openDrop_lengths`,
`LeanDrop.VerifyFrame.claim_keeps_lengths`, `LeanDrop.VerifyHandBack.handBack_keeps_lengths`).

Nothing of Metaplex Core. Of the System program, one of two things (`claim_sends` takes their
disjunction, and so does `claim_needs_core`):

* `LeanDrop.VerifyFrame.SystemModelled`: it is as lean-svm models it; or
* `AtMostOneTransfer`: the claim calls it at most once before it calls Core: of the drop's treasuries'
  parts and the lamports at the new asset's address, at most one is paid or swept (a part is not paid
  when it is 0 or its treasury is the buyer). Then nothing is assumed of it.

That is less than the theorems of `LeanDrop.VerifyFrame` about a claim's calls take, which ask the
model unless the drop is free and there is nothing at the asset's address. It cannot be dropped. A
claim that makes two of those calls (two payments, or a payment and the sweep) gives the buyer's
account to two calls of the System program, and
lean-svm's bound on what a called program may write (`cpiAddrWritable`) lets a program rewrite the
length of the data of an account it was given. A System program that, in the first call, made the
buyer's data out to be long enough to reach the other accounts could, in the second, write over their
addresses, the address of Metaplex Core among them, and over the drop's data. On such a machine a
claim could go through having asked something else of some other program. (This is about lean-svm's
machine; the System program on Solana does neither.)

## What these do not say

What Core does with what it is asked: that is `LeanDrop.VerifyCore` and `LeanDrop.VerifyOwn`, under a
model of Core. (But what the asset's account holds when the claim ends is known without one: a claim
checks it after the call, and `LeanDrop.VerifyNft.claim_leaves_the_nft` is what that check gives.)

That the runtime lets the call through. On Solana the runtime checks, before the program called runs,
that every account the call names as signing either was signing in the instruction that makes the
call or is at an address derived from the caller's own address and one of the lists of seeds it gave.
lean-svm does not model that, so the flags and the seeds are stated here as sent and nothing is
concluded from them. A claim checks that its buyer signed (`ClaimChecked.signed`); it does not check
that the asset's account did, which the call names as signing; and it does not look at the address of
the account it is given as the drop's authority, so no theorem here says that account is at the
address the seeds "auth", the drop's address and the bump derive.

Which accounts the call hands over beside naming them (the `SolAccountInfo`s, of which the program
writes six: `LeanDrop.VerifyCore.CreateCall`).

That a claim goes through: these are about one that did.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyClaimSends

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist LeanDrop.VerifyWrites LeanDrop.VerifyFrame
  LeanDrop.VerifyPayment LeanDrop.VerifyHandBack LeanDrop.VerifyCore LeanDrop.VerifySends
open LeanDrop.VerifyNames (Lengths createV1 decimal dotJson le32 readBytes_eq_of_mem_eq
  readBytes_length)
open LeanDrop.VerifyCollection (authTag)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-- The length of `A`'s data, as its entry in the instruction's input has it. -/
local macro "lenOf" s:term:max A:term:max : term =>
  `(UInt64.toNat (SvmState.readU64 $s ($A + ABI.accDataLenOffset)))

/-! ## The call a claim makes -/

/-- `coreCreateSigned`, up to its call, which answered 0: it took the 576 bytes of stack at `buf`,
wrote only there, and in the state `t` it then was in made one call, which asks Metaplex Core's
`CreateV1` as stated, with the `dataLen` bytes at `data` as the instruction's data. Nothing is assumed
of the program called. The six accounts' addresses, the drop's and the data are above the stack. -/
theorem coreCreateSigned_sends {c : ClaimAccounts} {accs data dataLen dropKey : UInt64}
    {bump : UInt8} {s s' : SvmState}
    (h : coreCreateSigned accs data dataLen dropKey bump s = .ok () s')
    (hsp : 576 ≤ s.stackSp.toNat)
    (habove : ∀ A ∈ [c.asset, c.collection, c.auth, c.buyer, c.sysProg, c.coreProg],
      s.stackSp.toNat ≤ A.toNat ∧ A.toNat + 40 ≤ 2 ^ 64)
    (hkey : s.stackSp.toNat ≤ dropKey.toNat ∧ dropKey.toNat + 32 ≤ 2 ^ 64)
    (hdata : s.stackSp.toNat ≤ data.toNat ∧ data.toNat + dataLen.toNat ≤ 2 ^ 64)
    (r0 : s.readU64 (accs + 0) = c.coreProg) (r1 : s.readU64 (accs + 8) = c.asset)
    (r2 : s.readU64 (accs + 16) = c.collection) (r3 : s.readU64 (accs + 24) = c.auth)
    (r4 : s.readU64 (accs + 32) = c.buyer) (r5 : s.readU64 (accs + 40) = c.sysProg) :
    ∃ (t : SvmState) (buf : UInt64),
      buf.toNat + 576 = s.stackSp.toNat ∧ t.cpiHandler = s.cpiHandler ∧
      (∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 576 ≤ x.toNat) → t.mem x = s.mem x) ∧
      sysInvokeSignedC buf (buf + 168) 6 (buf + 504 + 56) 1 t = .ok 0 s' ∧
      asked t.mem (decodeCpiInvocation t.mem buf (buf + 168) 6 (buf + 504 + 56) 1) =
        { program := s.readBytes (AccountView.keyPtr c.coreProg) 32
          metas := [(s.readBytes (AccountView.keyPtr c.asset) 32, true, true),
                    (s.readBytes (AccountView.keyPtr c.collection) 32, true, false),
                    (s.readBytes (AccountView.keyPtr c.auth) 32, false, true),
                    (s.readBytes (AccountView.keyPtr c.buyer) 32, true, true),
                    (s.readBytes (AccountView.keyPtr c.buyer) 32, false, false),
                    (s.readBytes (AccountView.keyPtr c.coreProg) 32, false, false),
                    (s.readBytes (AccountView.keyPtr c.sysProg) 32, false, false),
                    (s.readBytes (AccountView.keyPtr c.coreProg) 32, false, false)]
          data := s.readBytes data dataLen.toNat
          seeds := [[authTag, s.readBytes dropKey 32, [bump]]] } := by
  have hA := habove c.asset (by simp)
  have hC := habove c.collection (by simp)
  have hU := habove c.auth (by simp)
  have hB := habove c.buyer (by simp)
  have hS := habove c.sysProg (by simp)
  have hK := habove c.coreProg (by simp)
  clear habove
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
  rw [r0, r1, r2, r3, r4, r5] at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem, hh1⟩ := stackAlloc_ok (k := 576) ha (by decide) rfl hsp
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB3 : buf.toNat + 576 ≤ 2 ^ 64 := by omega
  -- the eight account metas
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
  obtain ⟨_, t7, m7, h⟩ := bind_ok h
  obtain ⟨Y6, M6⟩ := writeMeta_run m7 (n := buf.toNat + 136) (by aw) (by omega)
  obtain ⟨_, t8, m8, h⟩ := bind_ok h
  obtain ⟨Y7, M7⟩ := writeMeta_run m8 (n := buf.toNat + 152) (by aw) (by omega)
  clear m1 m2 m3 m4 m5 m6 m7 m8
  -- what is written after each of them
  have YT6 : Touch t7 t8 (buf.toNat + 152) (buf.toNat + 168) := Y7
  have YT5 : Touch t6 t8 (buf.toNat + 136) (buf.toNat + 168) :=
    (Y6.mono (by omega) (by omega)).trans (YT6.mono (by omega) (by omega))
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
  have XA : Touch t8 u6 (buf.toNat + 168) (buf.toNat + 504) :=
    (((((X0.mono (by omega) (by omega)).trans (X1.mono (by omega) (by omega))).trans
      (X2.mono (by omega) (by omega))).trans (X3.mono (by omega) (by omega))).trans
      (X4.mono (by omega) (by omega))).trans (X5.mono (by omega) (by omega))
  clear X0 X1 X2 X3 X4 X5
  -- the instruction
  obtain ⟨_, v1, wi, h⟩ := bind_ok h
  obtain ⟨XI, rk, rm, rn, rd, rl⟩ := writeInstruction_all wi (n := buf.toNat) rfl (by omega)
  clear wi
  have R1 : Touch s1 v1 buf.toNat (buf.toNat + 576) :=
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
  obtain ⟨XS, hseeds⟩ := signer_seeds (n := buf.toNat + 504) (by aw) (by omega) (Or.inr (by omega))
    hkey.2 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
  -- the call
  obtain ⟨rc, v12, hinv, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' h
  have hrc0 : rc = 0 := by simpa using hrc
  subst hrc0
  have R : Touch s1 v11 buf.toNat (buf.toNat + 576) := R1.trans (XS.mono (by omega) (by omega))
  have hfr : ∀ x : UInt64, (x.toNat < buf.toNat ∨ buf.toNat + 576 ≤ x.toNat) → v11.mem x = s.mem x :=
    fun x hx => (R.frame x hx).trans (by rw [hmem])
  -- an address above the stack is, at the call, what it was
  have hk : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 40 ≤ 2 ^ 64 →
      v11.readBytes (A + 8) 32 = s.readBytes (AccountView.keyPtr A) 32 := fun A g1 g2 =>
    readBytes_eq_of_mem_eq (a := A + 8) (by aw) fun x x1 _ => hfr x (by revert x1; aw)
  have e0 : buf + 0 = buf := UInt64.add_zero buf
  rw [e0] at rk
  refine ⟨v11, buf, hb, R.handler.trans hh1, hfr, hinv, ?_⟩
  rw [asked_decode (pk := AccountView.keyPtr c.coreProg) (mp := buf + 40) (nm := 8)
    (dp := data) (dl := dataLen)
    ((XS.readU64 (by omega) (by omega)).trans rk) ((XS.readU64 (by aw) (by aw)).trans rm)
    ((XS.readU64 (by aw) (by aw)).trans rn) ((XS.readU64 (by aw) (by aw)).trans rd)
    ((XS.readU64 (by aw) (by aw)).trans rl)]
  -- the eight metas, as they are where the call is made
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
  replace M5 := (((M5.push YT5 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M6 := (((M6.push YT6 (by omega) (by omega)).push XA (by omega) (by omega)).push XI (by omega)
    (by omega)).push XS (by omega) (by omega)
  replace M7 := ((M7.push XA (by omega) (by omega)).push XI (by omega) (by omega)).push XS (by omega)
    (by omega)
  have a2 : buf + 40 + 16 + 16 = buf + 40 + 32 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a3 : buf + 40 + 32 + 16 = buf + 40 + 48 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a4 : buf + 40 + 48 + 16 = buf + 40 + 64 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a5 : buf + 40 + 64 + 16 = buf + 40 + 80 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a6 : buf + 40 + 80 + 16 = buf + 40 + 96 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have a7 : buf + 40 + 96 + 16 = buf + 40 + 112 := by rw [UInt64.add_assoc (buf + 40)]; rfl
  have hmetas : metasAt v11.mem (buf + 40) (8 : UInt64).toNat =
      [(s.readBytes (AccountView.keyPtr c.asset) 32, true, true),
       (s.readBytes (AccountView.keyPtr c.collection) 32, true, false),
       (s.readBytes (AccountView.keyPtr c.auth) 32, false, true),
       (s.readBytes (AccountView.keyPtr c.buyer) 32, true, true),
       (s.readBytes (AccountView.keyPtr c.buyer) 32, false, false),
       (s.readBytes (AccountView.keyPtr c.coreProg) 32, false, false),
       (s.readBytes (AccountView.keyPtr c.sysProg) 32, false, false),
       (s.readBytes (AccountView.keyPtr c.coreProg) 32, false, false)] := by
    show [metaAt v11.mem (buf + 40), metaAt v11.mem (buf + 40 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16), metaAt v11.mem (buf + 40 + 16 + 16 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16 + 16 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16 + 16 + 16 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16 + 16 + 16 + 16 + 16),
      metaAt v11.mem (buf + 40 + 16 + 16 + 16 + 16 + 16 + 16 + 16)] = _
    rw [a2, a3, a4, a5, a6, a7, M0.sent, M1.sent, M2.sent, M3.sent, M4.sent, M5.sent, M6.sent,
      M7.sent, hk _ hA.1 hA.2, hk _ hC.1 hC.2, hk _ hU.1 hU.2, hk _ hB.1 hB.2, hk _ hK.1 hK.2,
      hk _ hS.1 hS.2]
    rfl
  have hdat : v11.readBytes data dataLen.toNat = s.readBytes data dataLen.toNat :=
    readBytes_eq_of_mem_eq hdata.2 fun x x1 _ => hfr x (by omega)
  have hprog : v11.readBytes (AccountView.keyPtr c.coreProg) 32
      = s.readBytes (AccountView.keyPtr c.coreProg) 32 := hk _ hK.1 hK.2
  have hdk : v1.readBytes dropKey 32 = s.readBytes dropKey 32 :=
    readBytes_eq_of_mem_eq hkey.2 fun x x1 _ => (R1.frame x (by omega)).trans (by rw [hmem])
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [hmetas, hdat, hprog, h1, hseeds, hdk, VerifyCollection.u32Bytes_auth]

/-! ## The transfers before it -/

/-- **A transfer changes no byte that is outside its own 200 bytes of stack and clear of the two
accounts it passes**, whatever the program called does: this is for any model of the programs called.
It takes those 200 bytes of stack and leaves the model as it was. (lean-svm's `systemTransfer`: a
claim's payment and its sweep. `LeanDrop.VerifySends.systemTransferSigned_keeps` is this for the
transfer an opening signs for.) -/
theorem systemTransfer_keeps {sysProg src dst lamports : UInt64} {s s' : SvmState}
    (h : systemTransfer sysProg src dst lamports s = .ok () s')
    (hsp : 200 ≤ s.stackSp.toNat) :
    s'.stackSp.toNat + 200 = s.stackSp.toNat ∧ s'.cpiHandler = s.cpiHandler ∧
    ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 200 ∨ s.stackSp.toNat ≤ x.toNat) →
      Clear s (s.stackSp.toNat - 200) s.stackSp.toNat src x →
      Clear s (s.stackSp.toNat - 200) s.stackSp.toNat dst x → s'.mem x = s.mem x := by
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
  obtain ⟨X6, -, -⟩ := writeInstruction_run wi (n := buf.toNat) rfl (by omega)
  clear m1 m2 i0 i1 wi w1 w2
  replace I0 := (I0.push X5 (by omega) (by omega)).push X6 (by omega) (by omega)
  replace I1 := I1.push X6 (by omega) (by omega)
  have R4 : Touch s1 t4 buf.toNat (buf.toNat + 200) :=
    ((X1.mono (by omega) (by omega)).trans (X2.mono (by omega) (by omega))).trans
      (X3.mono (by omega) (by omega))
  have R5 : Touch s1 t5 buf.toNat (buf.toNat + 200) := R4.trans (X4.mono (by omega) (by omega))
  have R : Touch s1 t7 buf.toNat (buf.toNat + 200) :=
    (R5.trans (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))
  clear X1 X2 X3 X4 X5 X6
  obtain ⟨hsp8, hh8, -⟩ := sysInvoke_zero hinv
  have hB1 : s.stackSp.toNat - 200 = buf.toNat := by omega
  have hB2 : s.stackSp.toNat = buf.toNat + 200 := by omega
  refine ⟨by rw [hsp8, R.sp, hsp1]; exact hb, hh8.trans (R.handler.trans hh1), fun x hx c0 c1 => ?_⟩
  rw [hB1, hB2] at c0 c1 hx
  have hpre : t7.mem x = s.mem x := (R.frame x (by omega)).trans (by rw [hmem])
  refine Eq.trans ?_ hpre
  refine (sysInvokeSignedC_preserves_non_writable _ _ _ _ _ _ _ _ hinv).2 x ?_
  show cpiAddrWritable _ (infoOf t7.mem (buf + 72) :: infoOf t7.mem (buf + 72 + 56) :: []) x = false
  simp only [cpiAddrWritable_cons, info_clear_in I0 hmem R4 c0 (by omega) hx _,
    info_clear_in I1 hmem R5 c1 (by omega) hx _, Bool.false_or]
  rfl

/-! ## What a claim does before its call, and after it -/

/-- How many times a claim calls the System program before it calls Metaplex Core, by the state it
begins in: once for each of the drop's four treasuries it pays (each owed something and not the buyer:
`paidTo`), and once more if there are lamports at the new asset's address to sweep. -/
def transfers (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Nat :=
  let d := AccountView.dataPtr c.drop
  let price := VerifyWindow.priceNow s d
  (if paidTo c c.treasury (restIn s d price) = 0 then 0 else 1) +
  (if paidTo c sp.t2 (cutIn s d price 1) = 0 then 0 else 1) +
  (if paidTo c sp.t3 (cutIn s d price 2) = 0 then 0 else 1) +
  (if paidTo c sp.t4 (cutIn s d price 3) = 0 then 0 else 1) +
  (if s.readU64 (c.asset + ABI.accLamportsOffset) = 0 then 0 else 1)

/-- A claim that calls the System program at most once before it calls Metaplex Core (`transfers`):
on a drop with one treasury, when the drop is free, or the treasury is the buyer, or there are no
lamports at the new asset's address; on a drop with more, when at most one of them is paid and there
is nothing to sweep, or none is paid. -/
def AtMostOneTransfer (s : SvmState) (c : ClaimAccounts) (sp : Splits) : Prop :=
  transfers s c sp ≤ 1

/-- The memory a claim calls Metaplex Core with, against the state `s` the claim began in, with the
System program as lean-svm models it. As numbers, with the price the one the drop records in `s`,
split by the shares it records (`restIn`, `cutIn`):

* the asset's address holds no lamports: the buyer was sent whatever was there;
* the buyer had what it pays the drop's treasuries (`paidAll`: a treasury that is the buyer nothing),
  and has that less and what was at the asset's address more
  (`LeanDrop.VerifyPayment.claim_moves_the_lamports`);
* each of the four treasuries that is not the buyer has its amount more;
* and every other byte from the stack pointer up, which is all the claim's accounts and the
  instruction's data, is as it was. -/
structure Paid (s : SvmState) (c : ClaimAccounts) (sp : Splits) (mem : UInt64 → UInt8) : Prop where
  asset : memReadU64 mem (c.asset + ABI.accLamportsOffset) = 0
  had : paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
    ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
  buyer : (memReadU64 mem (c.buyer + ABI.accLamportsOffset)).toNat
      + paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
    = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
      + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat
  treasury : c.treasury ≠ c.buyer → (memReadU64 mem (c.treasury + ABI.accLamportsOffset)).toNat
    = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
      + (restIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))).toNat
  t2 : sp.t2 ≠ c.buyer → (memReadU64 mem (sp.t2 + ABI.accLamportsOffset)).toNat
    = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
      + (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 1).toNat
  t3 : sp.t3 ≠ c.buyer → (memReadU64 mem (sp.t3 + ABI.accLamportsOffset)).toNat
    = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
      + (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2).toNat
  t4 : sp.t4 ≠ c.buyer → (memReadU64 mem (sp.t4 + ABI.accLamportsOffset)).toNat
    = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
      + (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3).toNat
  rest : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
    (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
    (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
    (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
    (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
    (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → mem x = s.mem x

/-- `Paid`, of the memory of a state. -/
theorem Paid.of_state {s v : SvmState} {c : ClaimAccounts} {sp : Splits}
    (h1 : v.readU64 (c.asset + ABI.accLamportsOffset) = 0)
    (h2 : paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) ≤ (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat)
    (h3 : (v.readU64 (c.buyer + ABI.accLamportsOffset)).toNat + paidAll s c sp (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
      = (s.readU64 (c.buyer + ABI.accLamportsOffset)).toNat
        + (s.readU64 (c.asset + ABI.accLamportsOffset)).toNat)
    (h4 : c.treasury ≠ c.buyer → (v.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
      = (s.readU64 (c.treasury + ABI.accLamportsOffset)).toNat
        + (restIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))).toNat)
    (h5 : sp.t2 ≠ c.buyer → (v.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t2 + ABI.accLamportsOffset)).toNat
        + (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 1).toNat)
    (h6 : sp.t3 ≠ c.buyer → (v.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t3 + ABI.accLamportsOffset)).toNat
        + (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2).toNat)
    (h7 : sp.t4 ≠ c.buyer → (v.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
      = (s.readU64 (sp.t4 + ABI.accLamportsOffset)).toNat
        + (cutIn s (AccountView.dataPtr c.drop) (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3).toNat)
    (h8 : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      (x.toNat < c.buyer.toNat + 72 ∨ c.buyer.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.treasury.toNat + 72 ∨ c.treasury.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t2.toNat + 72 ∨ sp.t2.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t3.toNat + 72 ∨ sp.t3.toNat + 80 ≤ x.toNat) →
      (x.toNat < sp.t4.toNat + 72 ∨ sp.t4.toNat + 80 ≤ x.toNat) →
      (x.toNat < c.asset.toNat + 72 ∨ c.asset.toNat + 80 ≤ x.toNat) → v.mem x = s.mem x) :
    Paid s c sp v.mem := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The bytes a program called with the account `A` may write of it, as `A`'s entry has them in `s`:
none of them is `x`. -/
def OffAccount (s : SvmState) (A x : UInt64) : Prop :=
  x.toNat < A.toNat + 40 ∨ A.toNat + 88 + lenOf s A + 10240 ≤ x.toNat

/-- The memory a claim calls Metaplex Core with, against the state `s` the claim began in. Before that
call a claim writes its stack and calls the System program, at most five times: with the buyer and
each of the drop's four treasuries, to pay it its amount, unless that is nothing or the treasury is
the buyer; and with the asset and the buyer, to send the buyer whatever lamports are at the asset's
address, if there are any. The runtime lets a program called with an account write, of it, only its
owner, its lamports, the length of its data and its data with the 10240 bytes it may grow by: the
bytes from 40 of its entry on. So every byte from the stack pointer up that is none of those of the
buyer, the four treasuries or the asset is as it was (`kept`). And with the System program as lean-svm
models it, the memory is `Paid`.

`kept` is not so of every claim on every machine: see `claim_sends` for when it is. -/
structure BeforeCore (s : SvmState) (c : ClaimAccounts) (sp : Splits) (mem : UInt64 → UInt8) :
    Prop where
  kept : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
    OffAccount s c.buyer x → OffAccount s c.treasury x → OffAccount s sp.t2 x →
    OffAccount s sp.t3 x → OffAccount s sp.t4 x → OffAccount s c.asset x → mem x = s.mem x
  paid : SystemModelled s → Paid s c sp mem

/-- What a claim writes after `payAndMint`, `mem'` being the memory `payAndMint` left and `fin` the
memory the claim ends with: the drop's two counts, `minted` and `collected`, which are bytes 32 to 48
of its data; and, on a drop with a limit per wallet, the buyer's count, which is the first 8 bytes of
the data of the receipt, the entry that follows Metaplex Core's in the instruction's input. Every
other byte is in `fin` as it is in `mem'`. (What it writes there is
`LeanDrop.VerifyWrites.claim_is_the_model's` and `LeanDrop.VerifyFrame.claim_adds_one_to_the_receipt`.)
The limit is the one the drop records in `s`, the state the claim began in.

(Until a claim checked the NFT Core made, `payAndMint` ended with its call to Core, and this was all a
claim wrote after that call. What it writes after that call now is `AfterCore`.) -/
def AfterMint (s : SvmState) (c : ClaimAccounts) (mem' fin : UInt64 → UInt8) : Prop :=
  ∀ x : UInt64,
    (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
    ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨
      ∀ receipt : AccountView, Follows s (fixedEntry s c) receipt →
        (x.toNat < (AccountView.dataPtr receipt).toNat ∨
          (AccountView.dataPtr receipt).toNat + 8 ≤ x.toNat)) →
    fin x = mem' x

/-- What a claim writes after its call to Metaplex Core, `mem'` being the memory that call left and
`fin` the memory the claim ends with:

* the answer of its check of what Core made (`LeanDrop.checkMinted`): 4 bytes of its own stack, at
  some `out` among the 10440 bytes below the stack pointer the claim began with (the most a claim
  takes of its stack: `LeanDrop.VerifyFrame.Setting.room`);
* the drop's two counts, `minted` and `collected`, which are bytes 32 to 48 of its data;
* and, on a drop with a limit per wallet, the buyer's count, which is the first 8 bytes of the data of
  the receipt, the entry that follows Metaplex Core's in the instruction's input.

Every other byte is in `fin` as it is in `mem'`. (What it writes to the drop and the receipt is
`LeanDrop.VerifyWrites.claim_is_the_model's` and `LeanDrop.VerifyFrame.claim_adds_one_to_the_receipt`;
what the check found is `LeanDrop.VerifyNft.claim_leaves_the_nft`.) The limit is the one the drop
records in `s`, the state the claim began in. -/
def AfterCore (s : SvmState) (c : ClaimAccounts) (mem' fin : UInt64 → UInt8) : Prop :=
  ∃ out : UInt64, s.stackSp.toNat ≤ out.toNat + 10440 ∧ out.toNat + 8 ≤ s.stackSp.toNat ∧
    ∀ x : UInt64,
      (x.toNat < out.toNat ∨ out.toNat + 4 ≤ x.toNat) →
      (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
        (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) →
      ((s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64 = 0 ∨
        ∀ receipt : AccountView, Follows s (fixedEntry s c) receipt →
          (x.toNat < (AccountView.dataPtr receipt).toNat ∨
            (AccountView.dataPtr receipt).toNat + 8 ≤ x.toNat)) →
      fin x = mem' x

/-- **The last of a claim's NFTs past its first**: of a run of `mintOneMore`s at a list of new assets
that is not empty, the last ends with a `payAndMint` at one of them, and after it writes the drop's
two counts, the first of them the number of the NFT it made, and nothing else. -/
theorem Mints.last_call {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr} {price cap limit : UInt64} :
    ∀ {as : List AccountView} {s s' : SvmState}, Mints c sp pp rd price cap limit as s s' → as ≠ [] →
      ∃ (a : AccountView) (number newCollected : UInt64) (t u : SvmState),
        payAndMint { c with asset := a } sp pp number price t = .ok () u ∧
        s' = (u.writeU64 (AccountView.dataPtr c.drop + offMinted) number).writeU64
          (AccountView.dataPtr c.drop + offCollected) newCollected := by
  intro as s s' h hne
  induction h with
  | nil => exact absurd rfl hne
  | @cons a as s t u hm hrest ih =>
    cases as with
    | cons b bs => exact ih (List.cons_ne_nil _ _)
    | nil =>
      cases hrest
      obtain ⟨number, newCollected, t1, u1, -, -, hpm, rfl⟩ := mintOneMore_run hm
      exact ⟨a, number, newCollected, t1, u1, hpm, rfl⟩

/-- Writing the drop's two counts writes nothing else. -/
theorem writes_keep {u : SvmState} {c : ClaimAccounts} {number newCollected : UInt64}
    (hd : (AccountView.dataPtr c.drop).toNat + 48 ≤ 2 ^ 64) (x : UInt64)
    (hx : x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
      (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) :
    ((u.writeU64 (AccountView.dataPtr c.drop + offMinted) number).writeU64
      (AccountView.dataPtr c.drop + offCollected) newCollected).mem x = u.mem x := by
  have ec : (AccountView.dataPtr c.drop + offCollected).toNat
      = (AccountView.dataPtr c.drop).toNat + 40 := by
    show (AccountView.dataPtr c.drop + 40).toNat = _; aw
  have em : (AccountView.dataPtr c.drop + offMinted).toNat
      = (AccountView.dataPtr c.drop).toNat + 32 := by
    show (AccountView.dataPtr c.drop + 32).toNat = _; aw
  rw [writeU64_frame _ _ x _ (by rw [ec]; omega) (by rw [ec]; omega),
    writeU64_frame _ _ x _ (by rw [em]; omega) (by rw [em]; omega)]

/-- So writing the drop's two counts is all `AfterMint` lets be written. -/
theorem afterMint_of_writes {s u : SvmState} {c : ClaimAccounts} {number newCollected : UInt64}
    (hd : (AccountView.dataPtr c.drop).toNat + 48 ≤ 2 ^ 64) :
    AfterMint s c u.mem ((u.writeU64 (AccountView.dataPtr c.drop + offMinted) number).writeU64
      (AccountView.dataPtr c.drop + offCollected) newCollected).mem :=
  fun x hx _ => writes_keep hd x hx

set_option maxHeartbeats 4000000 in
/-- **The last call to Metaplex Core of a claim of more than one NFT**: from a state where `Kept`
holds of the new assets `rest` still to mint, not none of them, the last `mintOneMore` made a call
(`Called`) of the machine's model of the other programs, and after it wrote the answer of its check of
what Core made, 4 bytes of its stack at `out`, within 1880 bytes for each NFT below the stack pointer
it began with, and the drop's two counts; every other byte the run ends with is as that call left
it. -/
theorem Kept.last_call {s : SvmState} {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {rd : Ptr}
    {price cap limit : UInt64} {xs : List AccountView}
    (hP : Placed s c sp rd limit xs)
    (hm : SystemModelled s ∨ (price = 0 ∧ ∀ A ∈ xs, s.readU64 (A + ABI.accLamportsOffset) = 0))
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hcore : IsCore s (AccountView.keyPtr c.coreProg))
    (hkl : CallsKeepLengths s c) (hl : Lengths s (AccountView.dataPtr c.drop)) (hpp : pp.count = 0) :
    ∀ (rest : List AccountView) (u u' : SvmState), rest <:+ xs → Kept s u c sp rest →
      Mints c sp pp rd price cap limit rest u u' → rest ≠ [] →
      ∃ (mem : UInt64 → UInt8) (inv : CpiInvocation) (mem' : UInt64 → UInt8) (out : UInt64),
        Called s.cpiHandler mem inv mem' ∧
        u.stackSp.toNat ≤ out.toNat + 1880 * rest.length ∧ out.toNat + 8 ≤ u.stackSp.toNat ∧
        ∀ x : UInt64, (x.toNat < out.toNat ∨ out.toNat + 4 ≤ x.toNat) →
          (x.toNat < (AccountView.dataPtr c.drop).toNat + 32 ∨
            (AccountView.dataPtr c.drop).toNat + 48 ≤ x.toNat) → u'.mem x = mem' x := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons a rest ih =>
    intro u u' hsuf hK hm' _
    cases hm' with
    | cons hstep hrest =>
      rename_i t1
      obtain ⟨hK', -, -, -, -, -, t, u1, number, newCollected, hpm, Lt, hroomT, hstkT, hlt, hmt,
        -, hhT, htsp, -, hu', -⟩ := Kept.step hP hsuf hK hm hsys hcore hkl hl hstep hpp
      obtain ⟨-, hs1, hs2⟩ := payAndMint_took_of_layout hpm hpp Lt hroomT hstkT hlt hmt
      have hsp1 : t1.stackSp = u1.stackSp := by rw [hu']; rfl
      by_cases hr : rest = []
      · subst hr
        cases hrest
        -- this is the last NFT, and its call
        obtain ⟨w, v, accs, data, dataLen, hcall, hchk, hhw, hw0, hw1, hw2, hd1, hd2, hdl, r0, r1,
          r2, r3, r4, r5, -, -⟩ := payAndMint_call_of_layout hpm hpp Lt hroomT hstkT hlt hmt
        have l1 := Lt.drop
        have l2 := Lt.auth
        have l4 := Lt.collection
        have l5 := Lt.asset
        have la := Lt.asset_fits
        have l7 := Lt.coreProg
        have l8 := Lt.top
        have l9 := Lt.sysAfter
        dsimp only at l1 l2 l4 l5 la l7 l8 l9 hstkT r0 r1 r2 r3 r4 r5 hd2
        have hlt0 := c.auth.toNat_lt
        obtain ⟨hvsp, -⟩ := coreCreateSigned_took hcall (by omega)
        obtain ⟨t0, buf, hb, th0, -, hinv, -⟩ := coreCreateSigned_sends (c := { c with asset := a })
          hcall (by omega)
          (fun A hA => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
            rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
          ⟨by show _ ≤ (c.drop + 8).toNat; aw, by show (c.drop + 8).toNat + 32 ≤ _; aw⟩
          ⟨by omega, by omega⟩ r0 r1 r2 r3 r4 r5
        obtain ⟨ssp, -, sfr⟩ := VerifyMinted.checkMinted_frame hchk (by omega)
        have hcalled := called_of_sysInvoke hinv
        rw [th0, hhw, hhT] at hcalled
        have hd : (AccountView.dataPtr c.drop).toNat + 48 ≤ 2 ^ 64 := by
          show (c.drop + 88).toNat + 48 ≤ _; aw
        have htsp' : t.stackSp.toNat = u.stackSp.toNat := by rw [htsp]
        refine ⟨_, _, _, u1.stackSp, hcalled, ?_, by omega, fun x h1 h2 => ?_⟩
        · simp only [List.length_cons, List.length_nil]; omega
        · rw [hu', writes_keep hd x h2]
          exact sfr x h1
      · obtain ⟨mem, inv, mem', out, hc, h1, h2, hfr⟩ := ih t1 u'
          (List.IsSuffix.trans (List.suffix_cons a rest) hsuf) hK' hrest hr
        rw [hsp1] at h1 h2
        have htsp' : t.stackSp.toNat = u.stackSp.toNat := by rw [htsp]
        refine ⟨mem, inv, mem', out, hc, ?_, by omega, hfr⟩
        simp only [List.length_cons]; omega

/-- A claim that goes through, around its calls: `LeanDrop.VerifyFrame.claim_around_its_calls`, with
what is as it was said of every byte from the stack pointer up, and with all a claim writes after its
calls. It passed its checks; and, of the other treasuries its checks found (`SplitChecked`), on the
machine a claim runs on (`Setting`), it reached `payAndMint` with them in a state `t` and left it in
`s3`, with the number of the NFT one more than the drop had minted; every byte from the stack pointer
up is in `t` as it was in `s`, at most 272 bytes of stack have been taken (40 for the clock, 120 for
the check of a proof, 112 for the check of a receipt), and the model of the other programs is as it
was. And its last NFT, the first or the last of those past it, was a `payAndMint` that left a state
`uL`, from which the claim wrote the drop's two counts, the first of them that NFT's number, and
nothing else: `s'` differs from `uL` as `AfterMint` says. For any program at Core's address. -/
theorem claim_run (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
      ∃ pp : Pictures, (NoPictures s c → pp.count = 0) ∧
      (∃ (t s3 : SvmState) (number : UInt64),
        payAndMint c sp pp number (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) t = .ok () s3 ∧
        number.toNat = (s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1 ∧
        t.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ t.stackSp.toNat + 360 ∧
        t.cpiHandler = s.cpiHandler ∧
        (∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t.mem y = s.mem y)) ∧
      ∃ (aL : AccountView) (numL : UInt64) (tL uL : SvmState),
        payAndMint { c with asset := aL } sp pp numL (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
          tL = .ok () uL ∧
        s'.readU64 (AccountView.dataPtr c.drop + offMinted) = numL ∧
        AfterMint s c uL.mem s'.mem := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  refine ⟨c, hc, fun sp hsp hs hl => ?_⟩
  obtain ⟨pp, t, s3, s7, number, hpr0, hpm, hnum, -, -, -, -, wh, -, -, -, -, ⟨tsp1, tsp2, hup⟩, hafter,
    ⟨-, -, hm7, -⟩, -, -, xs, rd, hlen, -, -, hmints, -⟩ := hrun sp hsp hs hl
  have hpp0 := hpr0.none
  refine ⟨pp, hpp0, ⟨t, s3, number, hpm, hnum, tsp1, tsp2, wh, hup⟩, ?_⟩
  by_cases hx : xs = []
  · subst hx
    cases hmints
    exact ⟨c.asset, number, t, s3, hpm, hm7, fun x h1 h2 => hafter x h1 h2⟩
  · obtain ⟨a, numL, nc, tL, uL, hpmL, rfl⟩ := Mints.last_call hmints hx
    have L := layout hc hsp hs
    have l2 := L.auth
    have hlt0 := c.auth.toNat_lt
    have hd : (AccountView.dataPtr c.drop).toNat + 48 < 2 ^ 64 := by
      show (c.drop + 88).toNat + 48 < _; aw
    refine ⟨a, numL, tL, uL, hpmL, ?_, afterMint_of_writes (Nat.le_of_lt hd)⟩
    have e : (AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 := by omega
    rw [read_other_field _ _ _ _ _ e (by decide) (by decide) (by decide),
      Bytes.readU64_writeU64_same]

/-- A transfer, with nothing assumed of the program called, from a state that is `s` from the stack
pointer up: every byte from there up that is none of those the program may write of the payer or the
payee (`OffAccount`, with the accounts' lengths as `s` has them) is as it was in `s`. -/
theorem transfer_kept {sysProg src dst lamports : UInt64} {s t t' : SvmState}
    (h : systemTransfer sysProg src dst lamports t = .ok () t') (hsp : 200 ≤ t.stackSp.toNat)
    (tsp : t.stackSp.toNat ≤ s.stackSp.toNat)
    (hup : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t.mem y = s.mem y)
    (hsrc : s.stackSp.toNat ≤ src.toNat ∧ src.toNat + 88 + lenOf s src + 10240 ≤ 2 ^ 64)
    (hdst : s.stackSp.toNat ≤ dst.toNat ∧ dst.toNat + 88 + lenOf s dst + 10240 ≤ 2 ^ 64) :
    t'.stackSp.toNat + 200 = t.stackSp.toNat ∧ t'.cpiHandler = t.cpiHandler ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → OffAccount s src x → OffAccount s dst x →
      t'.mem x = s.mem x := by
  obtain ⟨ksp, kh, kfr⟩ := systemTransfer_keeps h hsp
  have hlen : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 88 ≤ 2 ^ 64 →
      t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    fun A h1 h2 => readU64_congr (a := A + 80) (by aw) fun y hy _ => hup y (by revert hy; aw)
  refine ⟨ksp, kh, fun x hx g1 g2 => ?_⟩
  have e1 := hlen src hsrc.1 (by omega)
  have e2 := hlen dst hdst.1 (by omega)
  unfold OffAccount at g1 g2
  refine (kfr x (Or.inr (by omega)) ⟨?_, Or.inl (by omega), ?_⟩ ⟨?_, Or.inl (by omega), ?_⟩).trans
    (hup x hx)
  · rw [e1]; exact hsrc.2
  · rw [e1]; exact g1
  · rw [e2]; exact hdst.2
  · rw [e2]; exact g2

/-- `payAndMint`, up to the minting, in a state `t` that differs from the state `s` the claim began in
only below the stack pointer. With the System program as lean-svm models it, or with at most one call
to it made, it reaches the minting in a state `m` whose memory is `BeforeCore`; the payments and the
sweep have taken at most 1000 bytes of stack, and the model of the other programs is as it was. -/
theorem payAndMint_before_mint {c : ClaimAccounts} {sp : Splits} {pp : Pictures} {number : UInt64}
    {s t s3 : SvmState}
    (hpm : payAndMint c sp pp number (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) t = .ok () s3)
    (L : Layout s c sp) (hstack : s.stackSp.toNat ≤ c.buyer.toNat)
    (tsp1 : t.stackSp.toNat ≤ s.stackSp.toNat) (hroom : 1000 ≤ t.stackSp.toNat)
    (th : t.cpiHandler = s.cpiHandler)
    (hup : ∀ y : UInt64, s.stackSp.toNat ≤ y.toNat → t.mem y = s.mem y)
    (hsys : IsSystem s (AccountView.keyPtr c.sysProg))
    (hm : SystemModelled s ∨ AtMostOneTransfer s c sp) :
    ∃ m : SvmState, mint c pp number m = .ok () s3 ∧
      m.stackSp.toNat ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ m.stackSp.toNat + 1000 ∧
      m.cpiHandler = s.cpiHandler ∧ BeforeCore s c sp m.mem := by
  obtain ⟨hbk, hk, ha, hP⟩ := L.payees
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := L.asset_fits
  have l9 := L.sysAfter
  have l7 := L.coreProg
  have l8 := L.top
  have hupB : ∀ y : UInt64, c.buyer.toNat ≤ y.toNat → t.mem y = s.mem y :=
    fun y hy => hup y (by omega)
  -- the accounts' lamports and lengths are in `t` as they were in `s`
  have hlamT : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
      t.readU64 (A + ABI.accLamportsOffset) = s.readU64 (A + ABI.accLamportsOffset) :=
    fun A h1 h2 => lamports_congr h2 fun y hy _ => hup y (by omega)
  have g1 := hP c.treasury (by simp)
  have g2 := hP sp.t2 (by simp)
  have g3 := hP sp.t3 (by simp)
  have g4 := hP sp.t4 (by simp)
  -- the bytes a program may write of an account cover its lamports
  have off : ∀ (A x : UInt64), OffAccount s A x →
      (x.toNat < A.toNat + 72 ∨ A.toNat + 80 ≤ x.toNat) := by
    intro A x hx; unfold OffAccount at hx; omega
  by_cases hmod : SystemModelled s
  · -- with the System program as modelled, the transfers move lamports and nothing else
    obtain ⟨m, hmint, msp1, msp2, hhas, ht1, ht2, ht3, ht4, hb, hz, hfr, mh⟩ :=
      payAndMint_moves_to_mint hpm (L.of_frame hupB) hroom (by omega)
      (isSystem_of_frame hsys (by omega) fun y hy _ => hup y (by omega)) (hmod.of_handler th)
    obtain ⟨er, e1, e2, e3, ep⟩ := cuts_of_frame L hupB (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
    rw [er] at ht1
    rw [e1] at ht2
    rw [e2] at ht3
    rw [e3] at ht4
    rw [ep] at hhas hb
    rw [hlamT c.buyer (by omega) (by omega)] at hhas hb
    rw [hlamT c.asset (by omega) (by omega)] at hb
    refine ⟨m, hmint, msp1, msp2, mh.trans th,
      fun x hx q0 q1 q2 q3 q4 q5 => (hfr x (by omega) (off _ x q0) (off _ x q1) (off _ x q2)
        (off _ x q3) (off _ x q4) (off _ x q5)).trans (hup x hx),
      fun _ => ⟨hz, hhas, hb, fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_,
        fun x hx q0 q1 q2 q3 q4 q5 => (hfr x (by omega) q0 q1 q2 q3 q4 q5).trans (hup x hx)⟩⟩
    · rw [← hlamT c.treasury (by omega) (by omega)]; exact ht1 hne
    · rw [← hlamT sp.t2 (by omega) (by omega)]; exact ht2 hne
    · rw [← hlamT sp.t3 (by omega) (by omega)]; exact ht3 hne
    · rw [← hlamT sp.t4 (by omega) (by omega)]; exact ht4 hne
  · -- with at most one call to it, whatever it does it writes only what it was given
    have once : transfers s c sp ≤ 1 := hm.resolve_left hmod
    obtain ⟨s1, s2, s3', s4, s5, p1, p2, p3, p4, hsweep, hmint⟩ := payAndMint_steps hpm
    obtain ⟨er, e1, e2, e3, -⟩ := cuts_of_frame L hupB (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))
    rw [er] at p1
    rw [e1] at p2
    rw [e2] at p3
    rw [e3] at p4
    have ea := hlamT c.asset (by omega) (by omega)
    unfold transfers at once
    simp only at once
    -- a payment of what is owed nothing, or to the buyer, is no step; one of something is a transfer
    have pay : ∀ {A : AccountView} {a : UInt64} {u u' : SvmState}, PayStep c A a u u' →
        paidTo c A a ≠ 0 → systemTransfer c.sysProg c.buyer A a u = .ok () u' := by
      intro A a u u' p hne
      rcases p with ⟨h0, -⟩ | ⟨-, -, hp⟩
      · exfalso; apply hne; unfold paidTo
        rcases h0 with rfl | rfl
        · split <;> rfl
        · simp
      · exact hp
    -- the sweep: none, if there was nothing at the asset's address
    have sweep0 : s4.readU64 (c.asset + ABI.accLamportsOffset)
        = s.readU64 (c.asset + ABI.accLamportsOffset) → s.readU64 (c.asset + ABI.accLamportsOffset) = 0 →
        s4 = s5 := fun e hz => by
      rcases hsweep with ⟨-, h⟩ | ⟨hnz, -⟩
      · exact h
      · exact absurd (e.trans hz) hnz
    have wide : ∀ A ∈ [c.coreProg, c.asset, c.collection, c.auth, c.buyer, c.sysProg, c.treasury, sp.t2,
        sp.t3, sp.t4], s.stackSp.toNat ≤ A.toNat ∧ A.toNat + 88 + lenOf s A + 10240 ≤ 2 ^ 64 := by
      intro A hA
      by_cases e : A.toNat = c.buyer.toNat
      · obtain rfl := UInt64.toNat_inj.mp e
        have := (L.six c.buyer (by simp)).2.2.2.2.2.2.2.2
        exact ⟨hstack, this⟩
      · have m2 := L.t2
        have m3 := L.t3
        have m4 := L.t4
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have bB := wide c.buyer (by simp)
    -- the one transfer, if any: what it leaves the asset's lamports, and what it keeps
    have one : ∀ {A : AccountView} {a : UInt64} {u u' : SvmState}, u = t →
        A ∈ [c.treasury, sp.t2, sp.t3, sp.t4] →
        systemTransfer c.sysProg c.buyer A a u = .ok () u' →
        u'.stackSp.toNat + 200 = t.stackSp.toNat ∧ u'.cpiHandler = t.cpiHandler ∧
        u'.readU64 (c.asset + ABI.accLamportsOffset) = s.readU64 (c.asset + ABI.accLamportsOffset) ∧
        ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → OffAccount s c.buyer x → OffAccount s A x →
          u'.mem x = s.mem x := by
      intro A a u u' hu hA hp
      subst hu
      obtain ⟨q1, q2, q3, -⟩ := hP A hA
      have wA := wide A (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA ⊢
        rcases hA with h | h | h | h <;> simp [h])
      obtain ⟨ksp, kh, kfr⟩ := transfer_kept hp (by omega) tsp1 hup bB wA
      refine ⟨ksp, kh, lamports_congr (by omega) fun y y1 y2 => kfr y (by omega) ?_ ?_, kfr⟩
      · unfold OffAccount; omega
      · unfold OffAccount
        by_cases e : A.toNat = c.buyer.toNat
        · obtain rfl := UInt64.toNat_inj.mp e
          omega
        · have m2 := L.t2
          have m3 := L.t3
          have m4 := L.t4
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
          rcases L.sysProg with h6 | ⟨h61, h62, h63, h64, h65, h66⟩ <;>
            rcases hA with rfl | rfl | rfl | rfl <;> omega
    by_cases q1 : paidTo c c.treasury (restIn s (AccountView.dataPtr c.drop)
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop))) = 0
    · obtain rfl := p1.none q1
      by_cases q2 : paidTo c sp.t2 (cutIn s (AccountView.dataPtr c.drop)
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 1) = 0
      · obtain rfl := p2.none q2
        by_cases q3 : paidTo c sp.t3 (cutIn s (AccountView.dataPtr c.drop)
          (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2) = 0
        · obtain rfl := p3.none q3
          by_cases q4 : paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop)
            (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3) = 0
          · obtain rfl := p4.none q4
            -- no payment: the sweep, if any, is the one call
            rcases hsweep with ⟨-, rfl⟩ | ⟨-, hsw⟩
            · exact ⟨_, hmint, Nat.le_refl _, by omega, th,
                fun x hx _ _ _ _ _ _ => hup x hx, fun h => absurd h hmod⟩
            · obtain ⟨ksp, kh, kfr⟩ := transfer_kept hsw (by omega) tsp1 hup (wide c.asset (by simp)) bB
              exact ⟨_, hmint, by omega, by omega, kh.trans th,
                fun x hx q0 _ _ _ _ q5 => kfr x hx q5 q0, fun h => absurd h hmod⟩
          · obtain ⟨ksp, kh, ka, kfr⟩ := one rfl (by simp) (pay p4 q4)
            have hz : s.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
              rw [if_pos q1, if_pos q2, if_pos q3, if_neg q4] at once
              refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
            obtain rfl := sweep0 ka hz
            exact ⟨_, hmint, by omega, by omega, kh.trans th,
              fun x hx q0 _ _ _ q4 _ => kfr x hx q0 q4, fun h => absurd h hmod⟩
        · obtain ⟨ksp, kh, ka, kfr⟩ := one rfl (by simp) (pay p3 q3)
          have q4 : paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop)
              (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3) = 0 := by
            rw [if_pos q1, if_pos q2, if_neg q3] at once
            refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
          obtain rfl := p4.none q4
          have hz : s.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
            rw [if_pos q1, if_pos q2, if_neg q3] at once
            refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
          obtain rfl := sweep0 ka hz
          exact ⟨_, hmint, by omega, by omega, kh.trans th,
            fun x hx q0 _ _ q3 _ _ => kfr x hx q0 q3, fun h => absurd h hmod⟩
      · obtain ⟨ksp, kh, ka, kfr⟩ := one rfl (by simp) (pay p2 q2)
        have q3 : paidTo c sp.t3 (cutIn s (AccountView.dataPtr c.drop)
            (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2) = 0 := by
          rw [if_pos q1, if_neg q2] at once
          refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
        have q4 : paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop)
            (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3) = 0 := by
          rw [if_pos q1, if_neg q2] at once
          refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
        obtain rfl := p3.none q3
        obtain rfl := p4.none q4
        have hz : s.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
          rw [if_pos q1, if_neg q2] at once
          refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
        obtain rfl := sweep0 ka hz
        exact ⟨_, hmint, by omega, by omega, kh.trans th,
          fun x hx q0 _ q2 _ _ _ => kfr x hx q0 q2, fun h => absurd h hmod⟩
    · obtain ⟨ksp, kh, ka, kfr⟩ := one rfl (by simp) (pay p1 q1)
      have r : ∀ {A : AccountView} {a : UInt64}, (if paidTo c A a = 0 then 0 else 1) = 0 →
          paidTo c A a = 0 := fun h => by
        refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at h; exact absurd h (by decide)
      rw [if_neg q1] at once
      have q2 := r (by omega : (if paidTo c sp.t2 (cutIn s (AccountView.dataPtr c.drop)
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 1) = 0 then 0 else 1) = 0)
      have q3 := r (by omega : (if paidTo c sp.t3 (cutIn s (AccountView.dataPtr c.drop)
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 2) = 0 then 0 else 1) = 0)
      have q4 := r (by omega : (if paidTo c sp.t4 (cutIn s (AccountView.dataPtr c.drop)
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop)) 3) = 0 then 0 else 1) = 0)
      obtain rfl := p2.none q2
      obtain rfl := p3.none q3
      obtain rfl := p4.none q4
      have hz : s.readU64 (c.asset + ABI.accLamportsOffset) = 0 := by
        refine Decidable.byContradiction fun hne => ?_; rw [if_neg hne] at once; omega
      obtain rfl := sweep0 ka hz
      exact ⟨_, hmint, by omega, by omega, kh.trans th,
        fun x hx q0 q1 _ _ _ _ => kfr x hx q0 q1, fun h => absurd h hmod⟩

/-! ## A claim, end to end -/

set_option maxHeartbeats 1000000 in
/-- **What a claim asks of Metaplex Core.** On the machine a claim runs on (`Setting`), on a drop
whose lengths are a drop's (`Lengths`), of the other treasuries its checks found (`SplitChecked`), and
with nothing assumed of Core: a claim that goes through at a state `s` passed its checks and made one
call to Core (`Called`). The machine's model of the other programs, `s.cpiHandler`, was applied to a
memory `mem` and a call `inv`, it answered 0, and that left the memory `mem'`. `mem` is `BeforeCore`:
from the stack pointer up, as it was in `s` outside what the payments and the sweep could change,
and, with the System program as lean-svm models it, `Paid`. The memory the claim ends with,
`s'.mem`, is `mem'` but for the answer of the claim's check of what Core made, on its own stack, the
drop's two counts and, on a drop with a limit per wallet, the buyer's count in the receipt
(`AfterCore`, of the claim's last call to Core: this one, for a claim of one NFT; for a claim of
more, the last of its others', with what a claim of more than one NFT takes: `ManySetting`, and the
System program as lean-svm models it or a free claim with nothing at its new assets' addresses).
And what the call asks (`asked`, of the claim's first call) is exactly:

* of the program at Metaplex Core's address;
* naming eight accounts: the asset, writable and signing; the collection, writable; the account given
  as the drop's authority, signing; the buyer, writable and signing, who pays; the buyer again,
  neither, who is to own the asset; Metaplex Core itself, which Core reads as no update authority
  given; the System program; and Metaplex Core again, which Core reads as no log wrapper given;
* with, as data, `LeanDrop.VerifyNames.createV1` of the NFT's name and URI
  (`LeanDrop.VerifyCore.nftName`, `nftUri`): the drop's two prefixes as its account records them in
  `s`, each followed by the number, in decimal, one more than the drop had minted in `s`, and the URI
  then by ".json";
* signing for one address, with three seeds: "auth", the drop's address, and the bump at `offBump`
  of the drop's data.

The addresses are the accounts' own, and the prefixes, the number and the bump the drop's own, as they
were in `s`. This is the same of every kind of claim, whichever accounts its treasuries are. No
treasury but the buyer is among the accounts Core is given.

Of the System program this takes one of two things. Either it is as lean-svm models it
(`SystemModelled`). Or the claim calls it at most once before it calls Core (`AtMostOneTransfer`), and
then nothing is assumed of it. A claim that calls it twice, with the buyer both times; and lean-svm's
bound on what a called program may write lets the first of those calls rewrite the length of the
buyer's data, by which the second is then bounded. A System program that did so could, in the second
call, write over the addresses and the drop's data that the call to Core is made from. So for that
claim the statement is false of an arbitrary System program in lean-svm's machine, and the model is
what rules it out. -/
theorem claim_sends (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ ∀ sp : Splits, SplitChecked s c sp →
      (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) → NoPictures s c →
        (SystemModelled s ∨ AtMostOneTransfer s c sp) →
        ∃ (mem mem' : UInt64 → UInt8) (inv : CpiInvocation),
          BeforeCore s c sp mem ∧
          Called s.cpiHandler mem inv mem' ∧
          ((n = fixedOf s c ∨ (ManySetting s c n ∧ (SystemModelled s ∨
              (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)))) →
            ∃ (memL : UInt64 → UInt8) (invL : CpiInvocation) (memL' : UInt64 → UInt8),
              Called s.cpiHandler memL invL memL' ∧ AfterCore s c memL' s'.mem) ∧
          asked mem inv =
            { program := coreAddress
              metas := [(s.readBytes (AccountView.keyPtr c.asset) 32, true, true),
                        (s.readBytes (AccountView.keyPtr c.collection) 32, true, false),
                        (s.readBytes (AccountView.keyPtr c.auth) 32, false, true),
                        (s.readBytes (AccountView.keyPtr c.buyer) 32, true, true),
                        (s.readBytes (AccountView.keyPtr c.buyer) 32, false, false),
                        (coreAddress, false, false),
                        (systemAddress, false, false),
                        (coreAddress, false, false)]
              data := createV1 (nftName s (AccountView.dataPtr c.drop))
                (nftUri s (AccountView.dataPtr c.drop))
              seeds := [[authTag, s.readBytes (AccountView.keyPtr c.drop) 32,
                         [s.readU8 (AccountView.dataPtr c.drop + offBump)]]] }) := by
  obtain ⟨c, hc, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  obtain ⟨c2, hc2, hparts⟩ := claim_parts a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc2
  refine ⟨c, hc, fun sp hsp hs hl hnp hm => ?_⟩
  obtain ⟨pp, t, s3, s7, number, hpr0, hpm, hnum, -, -, -, -, th, -, -, -, -, ⟨tsp1, tsp2, hup⟩,
    hafter7, -, -, -, xs, rd, hlen, -, -, hmints, -⟩ := hrun sp hsp hs hl
  have hpp0 := hpr0.none
  have hpp := hpp0 hnp
  -- a claim of one NFT ends with what it wrote after its one call
  have hafter : n = fixedOf s c → AfterMint s c s3.mem s'.mem := by
    intro hone
    have hx : xs = [] := by
      rw [hone, UInt64.sub_self] at hlen
      exact List.length_eq_zero_iff.mp (by simpa using hlen)
    subst hx
    cases hmints
    exact fun x h1 h2 => hafter7 x h1 h2
  have L := layout hc hsp hs
  have hroom := hs.room
  have hstack := hs.stack
  have l1 := L.drop
  have l2 := L.auth
  have l3 := L.treasury
  have l4 := L.collection
  have l5 := L.asset
  have l6 := (layout_low hc hsp hs).2.2
  have l7 := L.coreProg
  have l8 := L.top
  have m2 := L.t2
  have m3 := L.t3
  have m4 := L.t4
  have hd := dataPtr_toNat (A := c.drop) (by omega)
  -- a treasury at the buyer's address is the buyer, and its data as long
  have hTB : c.treasury.toNat ≠ c.buyer.toNat ∨ lenOf s c.treasury = lenOf s c.buyer := by
    by_cases e : c.treasury.toNat = c.buyer.toNat
    · exact Or.inr (by rw [UInt64.toNat_inj.mp e])
    · exact Or.inl e
  -- the payments and the sweep
  obtain ⟨m, hmint, msp1, msp2, mh, hbefore⟩ :=
    payAndMint_before_mint hpm L hstack tsp1 (by omega) th hup hc.system hm
  -- a byte among the first eight accounts' that none of the payments and the sweep may write
  have low : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat →
      x.toNat < c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      OffAccount s c.buyer x → OffAccount s c.treasury x → OffAccount s c.asset x →
      m.mem x = s.mem x := by
    intro x hx hx' q0 q1 q5
    have far : ∀ A ∈ [sp.t2, sp.t3, sp.t4], OffAccount s A x := by
      intro A hA
      unfold OffAccount at q0 ⊢
      by_cases e : A.toNat = c.buyer.toNat
      · have : lenOf s A = lenOf s c.buyer := by rw [UInt64.toNat_inj.mp e]
        rw [e, this]; exact q0
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
        rcases hA with rfl | rfl | rfl <;> omega
    exact hbefore.kept x hx q0 q1 (far _ (by simp)) (far _ (by simp)) (far _ (by simp)) q5
  -- the drop's data is none of what they could change
  have hdrop : ∀ x : UInt64, c.drop.toNat + 88 ≤ x.toNat → x.toNat < c.drop.toNat + 648 →
      m.mem x = s.mem x :=
    fun x h1 h2 => low x (by omega) (by omega) (by unfold OffAccount; omega)
      (by unfold OffAccount; omega) (by unfold OffAccount; omega)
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
  have r9 : m.readU8 (AccountView.dataPtr c.drop + offNameLen)
      = s.readU8 (AccountView.dataPtr c.drop + offNameLen) := hdrop _ (by omega) (by omega)
  have r10 : m.readU8 (AccountView.dataPtr c.drop + offUriLen)
      = s.readU8 (AccountView.dataPtr c.drop + offUriLen) := hdrop _ (by omega) (by omega)
  have r8 : m.readU8 (AccountView.dataPtr c.drop + offBump)
      = s.readU8 (AccountView.dataPtr c.drop + offBump) := hdrop _ (by omega) (by omega)
  -- the minting, up to the call's wrapper
  obtain ⟨u, w, accs, data, dataLen, hcall, hchk, usp, haccs, hupu, q0, q1, q2, q3, q4, q5, hbytes,
    uh, hdat, hdl⟩ := mint_run hmint hpp (hl.of_frame r9 r10) (by omega) (by omega)
  -- the check after the call writes its answer to the stack, below where the call's own stack ends
  obtain ⟨wsp, -⟩ := coreCreateSigned_took hcall (by omega)
  obtain ⟨ssp, -, sfr⟩ := VerifyMinted.checkMinted_frame hchk (by omega)
  rw [r8] at hcall
  rw [r9, VerifyFrame.mintUri_congr (s := m) (t := s) (by omega)
      fun x h1 h2 => hdrop x (by omega) (by omega),
    VerifyNft.mintUri_of_number hnum, hnum,
    readBytes_eq_of_mem_eq (s := m) (t := s)
      (a := AccountView.dataPtr c.drop + offName) (by omega) fun x h1 h2 => hdrop x (by omega) (by omega)]
    at hbytes
  -- the call
  obtain ⟨v, buf, hb, vh, vfr, hinv, hasked⟩ := coreCreateSigned_sends (c := c) hcall (by omega)
    (fun A hA => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    ⟨by show _ ≤ (c.drop + 8).toNat; aw, by show (c.drop + 8).toNat + 32 ≤ _; aw⟩
    ⟨by omega, by omega⟩ q0 q1 q2 q3 q4 q5
  -- from the stack pointer up, the memory the call is made with is the memory the minting began with
  have hvm : ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → v.mem x = m.mem x :=
    fun x hx => (vfr x (by omega)).trans (hupu x (by omega))
  -- an address that is none of the bytes the transfers' callee may write was, when the call's
  -- wrapper began, what it was at the start
  have hk : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 40 ≤ 2 ^ 64 →
      A.toNat + 40 ≤ c.coreProg.toNat + lenOf s c.coreProg + 10336 →
      (A.toNat + 40 ≤ c.buyer.toNat + 40 ∨
        c.buyer.toNat + 88 + lenOf s c.buyer + 10240 ≤ A.toNat + 8) →
      (A.toNat + 40 ≤ c.treasury.toNat + 40 ∨
        c.treasury.toNat + 88 + lenOf s c.treasury + 10240 ≤ A.toNat + 8) →
      (A.toNat + 40 ≤ c.asset.toNat + 40 ∨
        c.asset.toNat + 88 + lenOf s c.asset + 10240 ≤ A.toNat + 8) →
      u.readBytes (AccountView.keyPtr A) 32 = s.readBytes (AccountView.keyPtr A) 32 :=
    fun A g1 g2 g0 g3 g4 g5 =>
      readBytes_eq_of_mem_eq (a := A + 8) (by aw) fun x x1 x2 =>
        (hupu x (by revert x1; aw)).trans
          (low x (by revert x1; aw) (by revert x1 x2; aw) (by unfold OffAccount; revert x1 x2; aw)
            (by unfold OffAccount; revert x1 x2; aw) (by unfold OffAccount; revert x1 x2; aw))
  have hcalled := called_of_sysInvoke hinv
  rw [vh.trans (uh.trans mh)] at hcalled
  -- the last call: the one above for a claim of one NFT, and the last of its others' for a claim of
  -- more
  have hlast : (n = fixedOf s c ∨ (ManySetting s c n ∧ (SystemModelled s ∨
      (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)))) →
      ∃ (memL : UInt64 → UInt8) (invL : CpiInvocation) (memL' : UInt64 → UInt8),
        Called s.cpiHandler memL invL memL' ∧ AfterCore s c memL' s'.mem := by
    intro hcase
    by_cases hone : n = fixedOf s c
    · exact ⟨v.mem, _, w.mem, hcalled, s3.stackSp, by omega, by omega,
        fun x hx g1 g2 => (hafter hone x g1 g2).trans (sfr x hx)⟩
    obtain ⟨hMS, hmod⟩ := hcase.resolve_left hone
    obtain ⟨pp', t', s3', s7', number', _, xs', rd', hpp0', hpm', Lt', hroomT', hstkT', hlt', wh', hup', hsp1',
      hsp2', -, -, -, -, hsp7', -, hlen', -, hmints', -, hmore'⟩ := hparts sp hsp hs hl hnp hMS hmod
    have hpp' := hpp0' hnp
    have hx0 : xs' ≠ [] := by
      intro hx
      rw [hx] at hlen'
      have h0 : n - fixedOf s c = 0 := UInt64.toNat_inj.mp (by simpa using hlen'.symm)
      have := congrArg (· + fixedOf s c) h0
      exact hone (by simpa using this)
    obtain ⟨-, hP, hK, hkl, -, hm''⟩ := hmore' hx0
    have hxl : xs'.length ≤ 4 := by
      have := (hmore' hx0).1.few
      exact this
    obtain ⟨memL, invL, memL', out, hcL, o1, o2, ofr⟩ :=
      Kept.last_call hP hm'' hc.system hc.core hkl hl hpp' xs' s7' s' (List.suffix_refl xs') hK hmints'
        hx0
    have hmt' : (IsSystem t' (AccountView.keyPtr c.sysProg) ∧ SystemModelled t') ∨
        (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧
          t'.readU64 (c.asset + ABI.accLamportsOffset) = 0) := by
      rcases hmod with hm1 | ⟨hp0, hz, -⟩
      · exact Or.inl ⟨isSystem_of_frame hc.system (by omega) fun y hy _ => hup' y (by omega),
          hm1.of_handler wh'⟩
      · refine Or.inr ⟨hp0, ?_⟩
        rw [← hz]
        exact readU64_congr (by show (c.asset + 72).toNat + 8 ≤ _; aw) fun y hy _ =>
          hup' y (by revert hy; show (c.asset + 72).toNat ≤ _ → _; aw)
    obtain ⟨-, ht1, ht2⟩ := payAndMint_took_of_layout hpm' hpp' Lt' hroomT' hstkT' hlt' hmt'
    rw [hsp7'] at o1 o2
    exact ⟨memL, invL, memL', hcL, out, by omega, by omega, fun x h1 h2 _ => ofr x h1 h2⟩
  refine ⟨v.mem, w.mem, _, ⟨fun x hx g0 g1 g2 g3 g4 g5 =>
      (hvm x hx).trans (hbefore.kept x hx g0 g1 g2 g3 g4 g5), fun hmodel => ?_⟩, hcalled,
    hlast, ?_⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hbefore.paid hmodel
    have hlam : ∀ A : UInt64, s.stackSp.toNat ≤ A.toNat → A.toNat + 80 ≤ 2 ^ 64 →
        v.readU64 (A + ABI.accLamportsOffset) = m.readU64 (A + ABI.accLamportsOffset) :=
      fun A h1 h2 => lamports_congr h2 fun y hy _ => hvm y (by omega)
    obtain ⟨-, -, -, hP⟩ := L.payees
    have g1 := hP c.treasury (by simp)
    have g2 := hP sp.t2 (by simp)
    have g3 := hP sp.t3 (by simp)
    have g4 := hP sp.t4 (by simp)
    refine ⟨?_, p2, ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_, fun hne => ?_,
      fun x hx q0 q1 q2 q3 q4 q5 => (hvm x hx).trans (p8 x hx q0 q1 q2 q3 q4 q5)⟩
    · show v.readU64 _ = 0
      rw [hlam c.asset (by omega) (by omega)]; exact p1
    · show (v.readU64 _).toNat + _ = _
      rw [hlam c.buyer (by omega) (by omega)]; exact p3
    · show (v.readU64 _).toNat = _
      rw [hlam c.treasury (by omega) (by omega)]; exact p4 hne
    · show (v.readU64 _).toNat = _
      rw [hlam sp.t2 (by omega) (by omega)]; exact p5 hne
    · show (v.readU64 _).toNat = _
      rw [hlam sp.t3 (by omega) (by omega)]; exact p6 hne
    · show (v.readU64 _).toNat = _
      rw [hlam sp.t4 (by omega) (by omega)]; exact p7 hne
  · rw [hasked, hk c.coreProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk c.asset (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk c.collection (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk c.auth (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk c.buyer (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk c.sysProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hk c.drop (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      isCore_bytes hc.core, isSystem_bytes hc.system, hbytes]
    rfl

/-! ## The data spelled out, and whose addresses these are -/

/-- The data of a claim's call, spelled out: `0` (CreateV1) and `0` (kept in the account); the name,
as a 32-bit length and its bytes, which are the drop's name prefix and the number in decimal; the URI
likewise, its bytes the drop's URI prefix, the number and ".json"; and `0`: no plugins. The number is
one more than the drop has minted. `d` is where the drop's data is. -/
theorem createV1_nft (s : SvmState) (d : UInt64) (hk : (s.readU8 (d + offCards)).toUInt64 = 0) :
    createV1 (nftName s d) (nftUri s d) =
      [0, 0]
        ++ le32 ((s.readU8 (d + offNameLen)).toNat
            + (decimal ((s.readU64 (d + offMinted)).toNat + 1)).length)
        ++ s.readBytes (d + offName) (s.readU8 (d + offNameLen)).toNat
        ++ decimal ((s.readU64 (d + offMinted)).toNat + 1)
        ++ le32 ((s.readU8 (d + offUriLen)).toNat
            + (decimal ((s.readU64 (d + offMinted)).toNat + 1)).length + 5)
        ++ s.readBytes (d + offUri) (s.readU8 (d + offUriLen)).toNat
        ++ decimal ((s.readU64 (d + offMinted)).toNat + 1) ++ dotJson ++ [0] := by
  have hn := readBytes_length s (d + offName) (s.readU8 (d + offNameLen)).toNat
  have hu := readBytes_length s (d + offUri) (s.readU8 (d + offUriLen)).toNat
  have h5 : dotJson.length = 5 := rfl
  simp only [createV1, nftName, nftUri, if_pos hk, List.length_append, hn, hu, h5, List.append_assoc,
    Nat.add_assoc]

/-- **A claim asks for an asset in the collection the drop recorded, owned and paid for by the buyer,
who signed.** `claim_sends`, with the collection's address as the drop's account has it when the claim
begins, at `offCollection` of its data, which is what a claim checks the collection it is given
against; and with the data spelled out (`createV1_nft`). The account named fourth and fifth, as payer
and as owner, is the buyer, the instruction's first account, which signed the claim (`Signed`). -/
theorem claim_asks_for_the_recorded_collection (a0 : AccountView) (n : UInt64) (progId ixPtr : Ptr)
    (ixLen : UInt64) (s s' : SvmState) (h : claim a0 n progId ixPtr ixLen s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧ c.buyer = a0 ∧ Signed s c.buyer ∧
      ∀ sp : Splits, SplitChecked s c sp → (Setting s c sp → Lengths s (AccountView.dataPtr c.drop) →
        NoPictures s c → (SystemModelled s ∨ AtMostOneTransfer s c sp) →
        ∃ (mem mem' : UInt64 → UInt8) (inv : CpiInvocation),
          BeforeCore s c sp mem ∧
          Called s.cpiHandler mem inv mem' ∧
          ((n = fixedOf s c ∨ (ManySetting s c n ∧ (SystemModelled s ∨
              (VerifyWindow.priceNow s (AccountView.dataPtr c.drop) = 0 ∧ NoSweep s c n)))) →
            ∃ (memL : UInt64 → UInt8) (invL : CpiInvocation) (memL' : UInt64 → UInt8),
              Called s.cpiHandler memL invL memL' ∧ AfterCore s c memL' s'.mem) ∧
          asked mem inv =
            { program := coreAddress
              metas :=
                [(s.readBytes (AccountView.keyPtr c.asset) 32, true, true),
                 (s.readBytes (AccountView.dataPtr c.drop + offCollection) 32, true, false),
                 (s.readBytes (AccountView.keyPtr c.auth) 32, false, true),
                 (s.readBytes (AccountView.keyPtr c.buyer) 32, true, true),
                 (s.readBytes (AccountView.keyPtr c.buyer) 32, false, false),
                 (coreAddress, false, false),
                 (systemAddress, false, false),
                 (coreAddress, false, false)]
              data :=
                [0, 0]
                  ++ le32 ((s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
                      + (decimal ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
                          + 1)).length)
                  ++ s.readBytes (AccountView.dataPtr c.drop + offName)
                      (s.readU8 (AccountView.dataPtr c.drop + offNameLen)).toNat
                  ++ decimal ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)
                  ++ le32 ((s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat
                      + (decimal ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat
                          + 1)).length + 5)
                  ++ s.readBytes (AccountView.dataPtr c.drop + offUri)
                      (s.readU8 (AccountView.dataPtr c.drop + offUriLen)).toNat
                  ++ decimal ((s.readU64 (AccountView.dataPtr c.drop + offMinted)).toNat + 1)
                  ++ dotJson ++ [0]
              seeds := [[authTag, s.readBytes (AccountView.keyPtr c.drop) 32,
                         [s.readU8 (AccountView.dataPtr c.drop + offBump)]]] }) := by
  obtain ⟨c, hc, k⟩ := claim_sends a0 n progId ixPtr ixLen s s' h
  obtain ⟨c2, hc2, hrun⟩ := claim_around_its_calls a0 n progId ixPtr ixLen s s' h
  obtain rfl := claimChecked_unique hc hc2
  refine ⟨c, hc, hc.buyer.1, hc.signed, fun sp hsp hs hl hnp hm => ?_⟩
  obtain ⟨pp, -, -, -, -, hpr0, -⟩ := hrun sp hsp hs hl
  obtain ⟨mem, mem', inv, hbefore, hcall, hafter, hask⟩ := k sp hsp hs hl hnp hm
  rw [← sameKey_bytes hc.collection_recorded, createV1_nft _ _ (hpr0.cards hnp)] at hask
  exact ⟨mem, mem', inv, hbefore, hcall, hafter, hask⟩

/-! ## That a call was made

`claim_sends` is of the form "there are a memory and a call such that". What keeps that from being
true of a program that calls nobody is `Called`, which holds only if the machine's model of the other
programs answered this very call with 0, and that the theorem is about every machine: one whose model
refuses every call to Metaplex Core has no such memory and call, and so, by `claim_sends`, no claim
that goes through. -/

/-- **No claim goes through unless Metaplex Core answers.** On the machine a claim runs on, on a drop
whose lengths are a drop's, and with of the System program what `claim_sends` takes: if the model of
the other programs answers no call to the program at Core's address with 0, a claim does not go
through. -/
theorem claim_needs_core {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s : SvmState} {c : ClaimAccounts} {sp : Splits} (hc : ClaimChecked s a0 progId c)
    (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hnp : NoPictures s c)
    (hm : SystemModelled s ∨ AtMostOneTransfer s c sp)
    (hno : ∀ (mem : UInt64 → UInt8) (inv : CpiInvocation),
      (asked mem inv).program = coreAddress → (s.cpiHandler mem inv).1 ≠ 0) (s' : SvmState) :
    claim a0 n progId ixPtr ixLen s ≠ .ok () s' := by
  intro h
  obtain ⟨c', hc', k⟩ := claim_sends a0 n progId ixPtr ixLen s s' h
  cases claimChecked_unique hc hc'
  obtain ⟨mem, mem', inv, -, hcall, -, hask⟩ := k sp hsp hs hl hnp hm
  exact hno mem inv (by rw [hask]) hcall.answered

/-- A model of the other programs that is lean-svm's for the System program, the program whose address
is all zeros, and answers every other call with 1, changing nothing. -/
def onlySystem : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8) := fun mem inv =>
  if (memReadU64 mem inv.progKeyPtr = 0 ∧ memReadU64 mem (inv.progKeyPtr + 8) = 0 ∧
      memReadU64 mem (inv.progKeyPtr + 16) = 0 ∧ memReadU64 mem (inv.progKeyPtr + 24) = 0)
  then defaultCpiHandler mem inv else (1, mem)

/-- On a machine with that model the System program is as lean-svm models it. -/
theorem onlySystem_modelled {s : SvmState} (h : s.cpiHandler = onlySystem) : SystemModelled s := by
  intro mem inv k0 k1 k2 k3
  rw [h]
  simp only [onlySystem, k0, k1, k2, k3, and_self, ite_true]

/-- And it answers no call to Metaplex Core's address with 0: Core's address is not the System
program's. -/
theorem onlySystem_refuses_core (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hp : (asked mem inv).program = coreAddress) : (onlySystem mem inv).1 ≠ 0 := by
  -- an address whose first word is 0 does not begin with Core's first byte
  have hne : memReadU64 mem inv.progKeyPtr ≠ 0 := by
    intro h0
    have e : ({ SvmState.empty with mem := mem } : SvmState).readU64 inv.progKeyPtr = 0 := h0
    have b8 := readBytes_of_readU64 e
    have b32 : ({ SvmState.empty with mem := mem } : SvmState).readBytes inv.progKeyPtr (8 + 24)
        = coreAddress := by
      rw [← bytesAt_eq]; exact hp
    rw [VerifyNames.readBytes_append, b8] at b32
    have z : VerifyCollection.u64Bytes 0 = [0, 0, 0, 0, 0, 0, 0, 0] := by decide
    rw [z] at b32
    have hhead := congrArg List.head? b32
    exact absurd (Option.some.inj hhead) (by decide)
  unfold onlySystem
  rw [ite_eq_right fun hz => hne hz.1]
  show (1 : UInt64) ≠ 0
  decide

/-- **On a machine that has the System program and nothing else, no claim goes through.** What
`claim_needs_core` takes of a machine's model of the other programs can be so, and with the System
program as lean-svm models it: `onlySystem` is such a model. So on the machine a claim runs on, on a
drop whose lengths are a drop's, a claim does not go through there, whatever it pays and whatever it
sweeps. -/
theorem claim_fails_with_only_system {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr}
    {ixLen : UInt64} {s : SvmState} {c : ClaimAccounts} {sp : Splits}
    (hh : s.cpiHandler = onlySystem)
    (hc : ClaimChecked s a0 progId c) (hsp : SplitChecked s c sp) (hs : Setting s c sp)
    (hl : Lengths s (AccountView.dataPtr c.drop)) (hnp : NoPictures s c) (s' : SvmState) :
    claim a0 n progId ixPtr ixLen s ≠ .ok () s' :=
  claim_needs_core hc hsp hs hl hnp (Or.inl (onlySystem_modelled hh))
    (fun mem inv hp => by rw [hh]; exact onlySystem_refuses_core mem inv hp) s'

end LeanDrop.VerifyClaimSends
