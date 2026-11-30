import LeanDrop.VerifyReceipts
import LeanDrop.VerifyWindow

/-!
# What the instructions write, verified

`LeanDrop.Verify` is about the arithmetic of a claim and of an opening, `LeanDrop.VerifyChecks` about
the checks an instruction begins with, `LeanDrop.VerifyWindow` about the time, and
`LeanDrop.VerifyReceipts` about the limit per wallet. This file joins them to the instructions
themselves, as lean-svm runs them: what `claim` and `openDrop`
leave in the drop's account, and what `claim` leaves in the buyer's receipt.

`claim_ok`: a claim that goes through passed its checks, read the drop's four counts from its account,
ran `claimStep` on them, and left in the account's `minted` and `collected` exactly `claimStep`'s two
results. `claim_is_the_model's` puts that together with `LeanDrop.Verify.claimStep_ok`: the counts
before and after are one step of `LeanDrop.Math.claim`.

`claim_was_in_the_window`: a claim that goes through was made while the drop was open: at the time
lean-svm's clock gives in the state the claim began in, the drop had started, if it has a start, and
had not stopped, if it has a stop. That is `LeanDrop.Math.Open`.

`claim_counts_the_wallet`: on a drop with no limit per wallet a claim that goes through had eight
accounts. On a drop with one it had nine; the ninth was the buyer's receipt for that drop, at the
address derived from the two; the count in it was below the limit; and the claim left in it that count
and one more. That is one step of `LeanDrop.Math.attempt`.

`openDrop_ok` and `openDrop_opens`: an opening that goes through passed its checks and left the drop as
`LeanDrop.Math.opened` of the cap and price it was given, which is sound, with the limit per wallet,
the start and the stop it was given; and those two leave some time at which the drop is open.
`openDrop_run` is the opening step by step, from which those are read: besides the above, the check
of the authority's address said yes, and what the opening found of the collection in the state its
call to Metaplex Core left (`LeanDrop.VerifyCollection` says what those amount to).

`openDrop_records_treasury_and_creator`: an opening is given the treasury's address and the creator's
in its data, not as accounts, and an opening that goes through leaves the 32 bytes of each in the
drop's account, at `offTreasury` and `offCreator`. They are the bytes at `ixTreasury` and `ixCreator`
of the instruction's data as it is when they are copied, which is after the call to Metaplex Core
(`pubkeyCopy_run` is the copy). What this assumes is that the drop's 352 bytes and the first 112 of the
instruction's data do not wrap around `2^64` and do not overlap. What it does not say is that the
instruction's data is then what it was when the opening began: that the calls an opening makes leave
it alone is true of Solana, which gives no callee the instruction's data to write, and is not proven
here.

What these do not say is that the rest of the drop's account (its cap, its price, its prefixes, its
start and its stop) is the same after a claim's calls to the system program and Metaplex Core as
before them. That is `LeanDrop.VerifyFrame`.

The one assumption about the drop is that the first 48 bytes of its account's data do not run off the
end of the 64-bit address space, as no account's can; for an opening, the first 288, which is as far
as the start and the stop. About the time: that there are 40 bytes of stack for the clock. About the
receipt: that what a claim reads after it has asked the time (the limit, the receipt, and the
addresses hashed to check it) is not in the 152 bytes of stack that the clock and that check take
between them (`WalletSetting`), and that the receipt's data is above the drop's two counts and does
not run off the end either, as it is in an instruction's input, where the receipt comes after the
drop.
-/

namespace LeanDrop.VerifyWrites

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

theorem claimStep_same {minted cap price collected : UInt64} {s s' : SvmState} {r : UInt64 × UInt64}
    (h : claimStep minted cap price collected s = .ok r s') : s = s' := by
  obtain ⟨number, newCollected⟩ := r
  exact (claimStep_ok _ _ _ _ _ _ _ _ h).2.2.2.2.symm

/-! ## Reading back what was written -/

/-- Writing one 8-byte field of an account leaves another, which does not overlap it, as it was. -/
theorem read_other_field (s : SvmState) (d i j v : UInt64)
    (hd : d.toNat + 48 < 18446744073709551616)
    (hi : i.toNat + 8 ≤ 48) (hj : j.toNat + 8 ≤ 48)
    (hij : i.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ i.toNat) :
    (s.writeU64 (d + i) v).readU64 (d + j) = s.readU64 (d + j) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 18446744073709551607 := rfl
  have hdi : (d + i).toNat = d.toNat + i.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hdj : (d + j).toNat = d.toNat + j.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  apply SvmState.readU64_writeU64_disjoint
  · rcases hij with h | h
    · left
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, hdi, hdj, h8]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add, hdi, hdj, h8]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · apply UInt64.le_iff_toNat_le.mpr; rw [hdi, hmax]; omega
  · apply UInt64.le_iff_toNat_le.mpr; rw [hdj, hmax]; omega

/-- A step taken only on a condition, and what follows it: either the step was not taken, and nothing
changed before what follows, or it was. -/
theorem when_ok {β : Type} {c : Bool} {m : SolanaM Unit} {k : SolanaM β} {s s' : SvmState} {b : β}
    (h : (if c = true then (m >>= fun _ => k) else k) s = .ok b s') :
    ∃ s1, ((c = false ∧ s = s1) ∨ (c = true ∧ m s = .ok () s1)) ∧ k s1 = .ok b s' := by
  cases c
  · exact ⟨s, Or.inl ⟨rfl, rfl⟩, by simpa using h⟩
  · obtain ⟨_, s1, h1, h2⟩ := bind_ok (m := m) (f := fun _ => k) (by simpa using h)
    exact ⟨s1, Or.inr ⟨rfl, h1⟩, h2⟩

/-! ## A claim -/

/-- A claim that goes through passed every check; it ran `claimStep` on the four counts in the drop's
account; and it left that function's two results in the account's `minted` and `collected`. -/
theorem claim_ok (a0 : AccountView) (n : UInt64) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 n progId s = .ok () s') :
    ∃ (c : ClaimAccounts) (number newCollected : UInt64),
      ClaimChecked s a0 progId c ∧
      claimStep (s.readU64 (AccountView.dataPtr c.drop + offMinted))
                (s.readU64 (AccountView.dataPtr c.drop + offCap))
                (s.readU64 (AccountView.dataPtr c.drop + offPrice))
                (s.readU64 (AccountView.dataPtr c.drop + offCollected)) s = .ok (number, newCollected) s ∧
      ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 →
        s'.readU64 (AccountView.dataPtr c.drop + offMinted) = number ∧
        s'.readU64 (AccountView.dataPtr c.drop + offCollected) = newCollected) := by
  unfold claim at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨price, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collected, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨⟨number, newCollected⟩, s1, h1, h⟩ := bind_ok h
  obtain rfl := claimStep_same h1
  simp only at h
  obtain ⟨_, sw, _, h⟩ := bind_ok h                           -- the time
  obtain ⟨limit, s2, _, h⟩ := bind_ok h                       -- the limit per wallet
  obtain ⟨⟨receiptData, newCount⟩, s3, _, h⟩ := bind_ok h     -- the wallet's rule
  simp only at h
  obtain ⟨_, s4, _, h⟩ := bind_ok h                           -- the payment and the mint
  obtain ⟨s5, _, h⟩ := when_ok h                              -- the wallet's count
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  have e6 := storeU64_ok h6
  have e7 := storeU64_ok h
  subst e6; subst e7
  refine ⟨c, number, newCollected, hc, h1, fun hd => ⟨?_, ?_⟩⟩
  · rw [read_other_field _ _ _ _ _ hd (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · exact SvmState.readU64_writeU64_same _ _ _

/-- So a claim that goes through is one step of the model: the counts in the drop's account before and
after it are `LeanDrop.Math.claim`'s. The NFT it mints is number `minted + 1`, at most the cap, and
the account counts one more minted and the price more collected. -/
theorem claim_is_the_model's (a0 : AccountView) (n : UInt64) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 n progId s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      ((AccountView.dataPtr c.drop).toNat + 48 < 18446744073709551616 →
        let d := AccountView.dataPtr c.drop
        let cap := s.readU64 (d + offCap)
        let price := s.readU64 (d + offPrice)
        Math.claim (asDrop cap price (s.readU64 (d + offMinted)) (s.readU64 (d + offCollected))) =
          some ((s'.readU64 (d + offMinted)).toNat,
                asDrop cap price (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offMinted)).toNat = (s.readU64 (d + offMinted)).toNat + 1 ∧
        (s'.readU64 (d + offMinted)).toNat ≤ cap.toNat ∧
        (s'.readU64 (d + offCollected)).toNat = (s.readU64 (d + offCollected)).toNat + price.toNat) := by
  obtain ⟨c, number, newCollected, hc, hstep, hw⟩ := claim_ok a0 n progId s s' h
  refine ⟨c, hc, fun hd => ?_⟩
  obtain ⟨hm, hcol⟩ := hw hd
  obtain ⟨hmodel, hnum, hcap, hnc, _⟩ := claimStep_ok _ _ _ _ _ _ _ _ hstep
  simp only
  rw [hm, hcol]
  exact ⟨hmodel, hnum, hcap, hnc⟩

/-! ## A claim, and the time -/

/-- **A claim was made while the drop was open.** A claim that goes through at a state `s` passed its
checks and found the drop open at the time of `s`: with `start` and `stop` the two times in the drop's
account in `s`, and the time `s.unixTimestamp`, which is what lean-svm's clock says in `s`,
`LeanDrop.Math.Open` holds of them as unbounded numbers. That is: the time was at or after the start,
if the drop has one, and before the stop, if it has one. So no claim goes through before a drop's
start, and none at or after its stop.

The one assumption is that there are 40 bytes of stack for the clock to be written to. Nothing is
assumed of where the drop's account is: everything a claim does before it checks the time only reads,
and the two times are read before the clock is written. -/
theorem claim_was_in_the_window (a0 : AccountView) (n : UInt64) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 n progId s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (40 ≤ s.stackSp.toNat →
        let start := s.readU64 (AccountView.dataPtr c.drop + offStart)
        let stop := s.readU64 (AccountView.dataPtr c.drop + offStop)
        Math.Open start.toNat stop.toNat s.unixTimestamp.toNat ∧
        (start = 0 ∨ start.toNat ≤ s.unixTimestamp.toNat) ∧
        (stop = 0 ∨ s.unixTimestamp.toNat < stop.toNat)) := by
  unfold claim at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨price, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collected, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨⟨number, newCollected⟩, s1, h1, h⟩ := bind_ok h
  obtain rfl := claimStep_same h1
  simp only at h
  obtain ⟨_, sw, hwin, -⟩ := bind_ok h
  refine ⟨c, hc, fun hsp => ?_⟩
  obtain ⟨hopen, -, -⟩ := windowRule_ok hwin hsp
  simp only at hopen ⊢
  exact ⟨hopen, hopen.1.imp (toNat_eq_zero_iff _).mp id, hopen.2.imp (toNat_eq_zero_iff _).mp id⟩

/-! ## A claim, and the wallet's count -/

/-- What is assumed of the machine a claim runs on, for the check of the time and, after it, the check
of a receipt's address. Between them the two take 152 bytes of stack, 40 for the clock and 112 for the
hash. There is room for them, and what a claim reads once the clock is written is in none of them
(`OffStackOf`): the drop's limit per wallet; the addresses that are hashed and compared, which are the
buyer's, the drop's and the program's; the entry of Metaplex Core's program in the input, by which
the one after it is found; and that one, which is the receipt when there is one, as far as a claim
reads it: its 88 bytes and the 8 of its data. Solana puts the stack at `0x200000000` and everything
an instruction is given at `0x400000000`. -/
structure WalletSetting (s : SvmState) (c : ClaimAccounts) (progId : Ptr) : Prop where
  room : 152 ≤ s.stackSp.toNat
  limit : OffStackOf s 152 (AccountView.dataPtr c.drop + offLimit) 4
  buyer : OffStackOf s 152 (AccountView.keyPtr c.buyer) 32
  drop : OffStackOf s 152 (AccountView.keyPtr c.drop) 16
  program : OffStackOf s 152 progId 32
  core : OffStackOf s 152 c.coreProg 88
  receipt : ∀ receipt, Follows s c.coreProg receipt → OffStackOf s 152 receipt 96

/-- After the clock is written, things are where the check of a receipt's address needs them. -/
theorem WalletSetting.after_clock {s t : SvmState} {c : ClaimAccounts} {progId : Ptr}
    (hs : WalletSetting s c progId) (T : TookClock s t) : ReceiptSetting t c progId := by
  have h1 := hs.room
  have h2 := T.sp_ge
  refine ⟨by omega, hs.buyer.after_clock T, hs.drop.after_clock T, hs.program.after_clock T,
    fun receipt hf => ?_⟩
  exact ((hs.receipt receipt ((T.follows hs.core (by omega)).mp hf)).part ABI.accKeyOffset 32
    (by decide)).after_clock T

/-- **A claim counts the wallet.** A claim that goes through, on a drop with no limit per wallet, had
eight accounts. On a drop with a limit it had nine: the ninth was a full entry of the input, the
buyer's receipt for this drop (`ReceiptChecked`: writable, this program's, 8 bytes, at the address
derived from the buyer and the drop); the count in it was below the limit; and after the claim it holds
that count and one more. So the count before and after is one step of `LeanDrop.Math.attempt`.

`WalletSetting` is what this assumes of where things are: that what a claim reads after it has asked
the time is not in the stack that the clock and the check of the address take. The last part assumes
that the receipt's data is above the drop's two counts, as it is in an instruction's input, and does
not run off the end of the address space. -/
theorem claim_counts_the_wallet (a0 : AccountView) (n : UInt64) (progId : Ptr) (s s' : SvmState)
    (h : claim a0 n progId s = .ok () s') :
    ∃ c : ClaimAccounts, ClaimChecked s a0 progId c ∧
      (WalletSetting s c progId →
        let limit := (s.readU32 (AccountView.dataPtr c.drop + offLimit)).toUInt64
        (limit = 0 ∧ n = 8) ∨
        (∃ receipt count : UInt64, limit ≠ 0 ∧ n = 9 ∧
          Follows s c.coreProg receipt ∧ Full s receipt ∧
          ReceiptChecked s receipt c.buyer c.drop progId count ∧
          count.toNat < limit.toNat ∧
          ((AccountView.dataPtr c.drop).toNat + 48 ≤ (AccountView.dataPtr receipt).toNat →
            (AccountView.dataPtr receipt).toNat + 8 ≤ 2 ^ 64 →
            (s'.readU64 (AccountView.dataPtr receipt)).toNat = count.toNat + 1 ∧
            Math.attempt limit.toNat count.toNat
              = some (s'.readU64 (AccountView.dataPtr receipt)).toNat))) := by
  unfold claim at h
  obtain ⟨c, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hc⟩ := claimAccounts_ok _ _ _ _ _ h1
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨price, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨collected, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨⟨number, newCollected⟩, s1, h1, h⟩ := bind_ok h
  obtain rfl := claimStep_same h1
  simp only at h
  obtain ⟨_, sw, hwin, h⟩ := bind_ok h
  obtain ⟨limit, s2, h2, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU32_ok h2
  obtain ⟨⟨receiptData, newCount⟩, s3, hrule, h⟩ := bind_ok h
  simp only at h
  obtain ⟨_, s4, _, h⟩ := bind_ok h
  obtain ⟨s5, hrec, h⟩ := when_ok h
  obtain ⟨_, s6, h6, h7⟩ := bind_ok h
  refine ⟨c, hc, fun hs => ?_⟩
  simp only
  -- the time was checked first: what is read after it is read as it was before
  have hroom := hs.room
  obtain ⟨-, -, T⟩ := windowRule_ok hwin (by omega)
  rw [T.readU32 hs.limit (by omega)] at hrule
  rcases walletRule_ok hrule (hs.after_clock T) with ⟨hl, hn, -, -⟩ |
    ⟨receipt, count, hl, hn, hfol, hfull, hchecked, hlt, hr, hadd, -⟩
  · exact Or.inl ⟨hl, hn⟩
  · replace hfol := (T.follows hs.core (by omega)).mp hfol
    have hoff := hs.receipt receipt hfol
    replace hfull : Full s receipt :=
      (T.mem hoff (by omega) receipt (Nat.le_refl _) (by omega)).symm.trans hfull
    replace hchecked := ReceiptChecked.before_clock T hoff hs.buyer hs.drop hs.program (by omega)
      hchecked
    refine Or.inr ⟨receipt, count, hl, hn, hfol, hfull, hchecked, hlt, fun habove hnw => ?_⟩
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    have hne : (AccountView.dataPtr receipt != 0) = true := by
      rw [bne_iff_ne]
      intro h0
      rw [h0] at habove
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    rcases hrec with ⟨hf, -⟩ | ⟨-, hst⟩
    · rw [hne] at hf; cases hf
    · have e0 : AccountView.dataPtr receipt + 0 = AccountView.dataPtr receipt := UInt64.add_zero _
      have hlt' := (AccountView.dataPtr receipt).toNat_lt
      have r5 : s5.readU64 (AccountView.dataPtr receipt) = count + 1 := by
        have := storeU64_read hst (by rw [e0]; exact hnw)
        rwa [e0] at this
      have T6 : Touch s5 s6 ((AccountView.dataPtr c.drop).toNat + 32)
          ((AccountView.dataPtr c.drop).toNat + 40) :=
        storeU64_touch h6 (by show _ ≤ (AccountView.dataPtr c.drop + 32).toNat; aw)
          (by show (AccountView.dataPtr c.drop + 32).toNat + 8 ≤ _; aw) (by omega)
      have T7 : Touch s6 s' ((AccountView.dataPtr c.drop).toNat + 40)
          ((AccountView.dataPtr c.drop).toNat + 48) :=
        storeU64_touch h7 (by show _ ≤ (AccountView.dataPtr c.drop + 40).toNat; aw)
          (by show (AccountView.dataPtr c.drop + 40).toNat + 8 ≤ _; aw) (by omega)
      have r7 : s'.readU64 (AccountView.dataPtr receipt) = count + 1 :=
        ((T7.readU64 hnw (by omega)).trans (T6.readU64 hnw (by omega))).trans r5
      rw [r7, hadd]
      refine ⟨rfl, ?_⟩
      unfold Math.attempt
      rw [ite_eq_left hlt]

/-! ## Copying an address -/

theorem rawLoadU64_ok {p v : UInt64} {s s' : SvmState} (h : rawLoadU64 p s = .ok v s') :
    v = s.readU64 p ∧ s = s' := by
  unfold rawLoadU64 at h; cases h; exact ⟨rfl, rfl⟩

theorem rawStoreU64_ok {p v : UInt64} {s s' : SvmState} {u : Unit}
    (h : rawStoreU64 p v s = .ok u s') : s' = s.writeU64 p v := by
  unfold rawStoreU64 at h; cases h; rfl

/-- Four words that are the same are the same 32 bytes, in two states and at two places. -/
theorem words_bytes {s t : SvmState} {p q : Ptr} (h0 : s.readU64 p = t.readU64 q)
    (h1 : s.readU64 (p + 8) = t.readU64 (q + 8)) (h2 : s.readU64 (p + 16) = t.readU64 (q + 16))
    (h3 : s.readU64 (p + 24) = t.readU64 (q + 24)) : s.readBytes p 32 = t.readBytes q 32 := by
  have e16 : ∀ x : UInt64, x + UInt64.ofNat 8 + UInt64.ofNat 8 = x + 16 := fun x => by
    rw [UInt64.add_assoc]; rfl
  have e24 : ∀ x : UInt64, x + 16 + UInt64.ofNat 8 = x + 24 := fun x => by
    rw [UInt64.add_assoc]; rfl
  show s.readBytes p (8 + (8 + (8 + 8))) = t.readBytes q (8 + (8 + (8 + 8)))
  rw [VerifyNames.readBytes_append, VerifyNames.readBytes_append, VerifyNames.readBytes_append,
    VerifyNames.readBytes_append, VerifyNames.readBytes_append, VerifyNames.readBytes_append,
    e16, e16, e24, e24]
  rw [readU64_bytes h0, readU64_bytes (a := p + UInt64.ofNat 8) (b := q + UInt64.ofNat 8) h1,
    readU64_bytes h2, readU64_bytes h3]

/-- `pubkeyCopy` writes only the 32 bytes at `dst`; and when the 32 bytes at `src` do not wrap around
`2^64` and are none of those, it leaves at `dst` the 32 bytes that were at `src`. -/
theorem pubkeyCopy_run {dst src : Ptr} {s s' : SvmState} {u : Unit}
    (h : pubkeyCopy dst src s = .ok u s') (hd : dst.toNat + 32 ≤ 2 ^ 64) :
    Touch s s' dst.toNat (dst.toNat + 32) ∧
    (src.toNat + 32 ≤ 2 ^ 64 → (src.toNat + 32 ≤ dst.toNat ∨ dst.toNat + 32 ≤ src.toNat) →
      s'.readBytes dst 32 = s.readBytes src 32) := by
  unfold pubkeyCopy at h
  obtain ⟨w0, s0, l0, h⟩ := bind_ok h
  obtain ⟨hw0, rfl⟩ := rawLoadU64_ok l0
  obtain ⟨_, s1, k0, h⟩ := bind_ok h
  obtain ⟨w1, s1', l1, h⟩ := bind_ok h
  obtain ⟨hw1, rfl⟩ := rawLoadU64_ok l1
  obtain ⟨_, s2, k1, h⟩ := bind_ok h
  obtain ⟨w2, s2', l2, h⟩ := bind_ok h
  obtain ⟨hw2, rfl⟩ := rawLoadU64_ok l2
  obtain ⟨_, s3, k2, h⟩ := bind_ok h
  obtain ⟨w3, s3', l3, h⟩ := bind_ok h
  obtain ⟨hw3, rfl⟩ := rawLoadU64_ok l3
  have e0 := rawStoreU64_ok k0
  have e1 := rawStoreU64_ok k1
  have e2 := rawStoreU64_ok k2
  have e3 := rawStoreU64_ok h
  clear l0 l1 l2 l3 k0 k1 k2 h
  have T0 : Touch s s1 dst.toNat (dst.toNat + 8) := by
    rw [e0]; exact (writeU64_touch _ _ _ (Nat.le_refl _) (Nat.le_refl _) (by omega)).1
  have T1 : Touch s1 s2 (dst.toNat + 8) (dst.toNat + 16) := by
    rw [e1]; exact (writeU64_touch _ _ _ (by aw) (by aw) (by omega)).1
  have T2 : Touch s2 s3 (dst.toNat + 16) (dst.toNat + 24) := by
    rw [e2]; exact (writeU64_touch _ _ _ (by aw) (by aw) (by omega)).1
  have T3 : Touch s3 s' (dst.toNat + 24) (dst.toNat + 32) := by
    rw [e3]; exact (writeU64_touch _ _ _ (by aw) (by aw) (by omega)).1
  have r0 : s1.readU64 dst = w0 := by rw [e0]; exact readU64_writeU64 _ _ _ (by omega)
  have r1 : s2.readU64 (dst + 8) = w1 := by rw [e1]; exact readU64_writeU64 _ _ _ (by aw)
  have r2 : s3.readU64 (dst + 16) = w2 := by rw [e2]; exact readU64_writeU64 _ _ _ (by aw)
  have r3 : s'.readU64 (dst + 24) = w3 := by rw [e3]; exact readU64_writeU64 _ _ _ (by aw)
  clear e0 e1 e2 e3
  refine ⟨(((T0.mono (Nat.le_refl _) (by omega)).trans (T1.mono (by omega) (by omega))).trans
    (T2.mono (by omega) (by omega))).trans (T3.mono (by omega) (Nat.le_refl _)), fun hs hdis => ?_⟩
  apply words_bytes
  · rw [T3.readU64 (by omega) (by omega), T2.readU64 (by omega) (by omega),
      T1.readU64 (by omega) (by omega), r0, hw0]
  · rw [T3.readU64 (by aw) (by aw), T2.readU64 (by aw) (by aw), r1, hw1]
    exact T0.readU64 (by aw) (by aw)
  · rw [T3.readU64 (by aw) (by aw), r2, hw2]
    exact (T1.readU64 (by aw) (by aw)).trans (T0.readU64 (by aw) (by aw))
  · rw [r3, hw3]
    exact (T2.readU64 (by aw) (by aw)).trans <| (T1.readU64 (by aw) (by aw)).trans
      (T0.readU64 (by aw) (by aw))

theorem memcpyLoop_touch (dst src len : UInt64) (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    ∀ (i : Nat) (st : SvmState), i ≤ len.toNat →
      Touch st (sysMemcpy.loop dst src len i st) dst.toNat (dst.toNat + len.toNat) := by
  intro i
  induction i with
  | zero =>
    intro st _
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro st hi
    simp only [sysMemcpy.loop]
    have T := ih (st.writeU8 (dst + (len.toNat - (n + 1)).toUInt64)
      (st.readU8 (src + (len.toNat - (n + 1)).toUInt64))) (by omega)
    have hoff : (dst + (len.toNat - (n + 1)).toUInt64).toNat = dst.toNat + (len.toNat - (n + 1)) :=
      VerifyNames.toNat_add_ofNat _ _ (by omega)
    refine ⟨T.sp, T.handler, fun x hx => ?_⟩
    rw [T.frame x hx, VerifyNames.mem_writeU8, ite_eq_right]
    rintro rfl
    omega

/-- `memcpy` writes only the `len` bytes at `dst`, whatever it copies there. -/
theorem memcpy_touch {dst src len : UInt64} {s s' : SvmState} {u : Unit}
    (h : memcpy dst src len s = .ok u s') (hd : dst.toNat + len.toNat ≤ 2 ^ 64) :
    Touch s s' dst.toNat (dst.toNat + len.toNat) := by
  simp only [memcpy, sysMemcpy] at h
  cases h
  exact memcpyLoop_touch dst src len hd len.toNat s (Nat.le_refl _)

/-! ## An opening -/

/-- An opening, step by step. It passed its checks (`OpenChecked`); `isDropAuthority` said yes of the
authority account's address, the drop's and the bump given; it had Metaplex Core create the collection
(`coreCreateCollectionSigned`, from some state `t0` to a state `t`); in `t`, the state that call left,
it found the collection to be an account of Core's, with at least 33 bytes of data of which the first
says it is a collection and the next 32 are the authority account's address, and, when no royalty
creators were asked for, `Plain`; and then it wrote the drop's account.

The last part is about the two addresses an opening is given in its data, the treasury's and the
creator's: the drop's account is left holding, at `offTreasury` and at `offCreator`, the 32 bytes that
were at `ixTreasury` and at `ixCreator` of the instruction's data in `t`, the state the call to Core
left, which is the state they are copied from. It assumes that the drop's 352 bytes and the 112 bytes
the data begins with do not wrap around `2^64` and do not overlap. -/
theorem openDrop_run (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (s1 t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      isDropAuthority (AccountView.keyPtr o.authority) (AccountView.keyPtr o.drop) progId
        (s.readU8 (ixPtr + 1)) s = .ok true s1 ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      IsCore t (AccountView.ownerPtr o.collection) ∧
      (33 : UInt64) ≤ t.readU64 (o.collection + ABI.accDataLenOffset) ∧
      t.readU8 (AccountView.dataPtr o.collection) = coreKeyCollection ∧
      SameKey t (AccountView.dataPtr o.collection + 1) (AccountView.keyPtr o.authority) ∧
      (o.creators = 0 → Plain t o.collection) ∧
      ((AccountView.dataPtr o.drop).toNat + 288 < 18446744073709551616 →
        s'.readU64 (AccountView.dataPtr o.drop + offMagic) = magic ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCap) = o.cap ∧
        s'.readU64 (AccountView.dataPtr o.drop + offPrice) = o.price ∧
        s'.readU64 (AccountView.dataPtr o.drop + offMinted) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCollected) = 0 ∧
        s'.readU32 (AccountView.dataPtr o.drop + offLimit) = o.limit.toUInt32 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStart) = o.start ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStop) = o.stop) ∧
      ((AccountView.dataPtr o.drop).toNat + 352 ≤ 2 ^ 64 → ixPtr.toNat + 112 ≤ 2 ^ 64 →
        (ixPtr.toNat + 112 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 352 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury) 32
          = t.readBytes (ixPtr + ixTreasury) 32 ∧
        s'.readBytes (AccountView.dataPtr o.drop + offCreator) 32
          = t.readBytes (ixPtr + ixCreator) 32) := by
  unfold openDrop at h
  obtain ⟨o, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, ho⟩ := openChecks_ok _ _ _ _ _ _ _ h1
  obtain ⟨bump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨collBump, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨royalty, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  -- the authority named is the drop's own
  obtain ⟨yes, s1, hauth, h⟩ := bind_ok h
  obtain ⟨_, s2, h2, h⟩ := bind_ok h
  obtain ⟨hyes, rfl⟩ := require_ok' h2
  rw [hyes] at hauth
  -- anything sent to the collection's address beforehand goes to the payer
  obtain ⟨stray, s2, _, h⟩ := bind_ok h
  obtain ⟨s2, _, h⟩ := when_ok h
  -- the call to Metaplex Core
  obtain ⟨data, s2, _, h⟩ := bind_ok h      -- room for the instruction's data
  obtain ⟨dataLen, s3, _, h⟩ := bind_ok h   -- the data
  obtain ⟨accs, s4, _, h⟩ := bind_ok h      -- room for the five accounts
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, s5, _, h⟩ := bind_ok h
  obtain ⟨_, t0, _, h⟩ := bind_ok h
  obtain ⟨_, t, hcall, h⟩ := bind_ok h
  -- what it made
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hck⟩ := isCoreKey_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hcb, rfl⟩ := require_ok' h1
  obtain ⟨clen, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hclen, rfl⟩ := require_ok' h1
  obtain ⟨k, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := readDataU8_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hkey, rfl⟩ := require_ok' h1
  obtain ⟨b, t1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hsame⟩ := pubkeyEq_ok h1
  obtain ⟨_, t1, h1, h⟩ := bind_ok h
  obtain ⟨hsb, rfl⟩ := require_ok' h1
  obtain ⟨t1, hplain, h⟩ := when_ok h
  have hpl : o.creators = 0 → Plain t o.collection := by
    intro hz
    rcases hplain with ⟨hf, -⟩ | ⟨-, hp⟩
    · rw [hz] at hf; cases hf
    · exact (checkPlain_ok hp).2
  -- that check, when it is made, only reads
  have ht1 : t = t1 := by
    rcases hplain with ⟨-, e⟩ | ⟨-, hp⟩
    · exact e
    · exact (checkPlain_ok hp).1
  subst ht1
  clear hplain
  -- the writes to the drop's account
  obtain ⟨_, c1, hc1, h⟩ := bind_ok h  -- the treasury's address
  obtain ⟨_, c2, hc2, h⟩ := bind_ok h  -- the creator's
  obtain ⟨_, c3, hc3, h⟩ := bind_ok h  -- the collection's
  obtain ⟨_, c4, hm1, h⟩ := bind_ok h  -- the name prefix
  obtain ⟨_, c5, hm2, h⟩ := bind_ok h  -- the URI prefix
  obtain ⟨_, c6, hb1, h⟩ := bind_ok h  -- the bump
  obtain ⟨_, c7, hb2, h⟩ := bind_ok h  -- the name's length
  obtain ⟨_, c8, hb3, h⟩ := bind_ok h  -- the URI's
  obtain ⟨_, s2, hL, h⟩ := bind_ok h -- the limit per wallet
  obtain ⟨_, sa, hA, h⟩ := bind_ok h -- the start
  obtain ⟨_, sb, hB, h⟩ := bind_ok h -- the stop
  obtain ⟨_, s3, h3, h⟩ := bind_ok h
  obtain ⟨_, s4, h4, h⟩ := bind_ok h
  obtain ⟨_, s5, h5, h⟩ := bind_ok h
  obtain ⟨_, s6, h6, h⟩ := bind_ok h
  refine ⟨o, _, t0, t, accs, data, dataLen, ho, hauth, hcall, hck hcb,
    by simpa using hclen, ?_, hsame hsb, hpl, fun hd288 => ?_, fun hd352 hix hdis => ?_⟩
  · have e : o.collection + (ABI.accDataOffset + 0) = AccountView.dataPtr o.collection := by
      show o.collection + (ABI.accDataOffset + 0) = o.collection + ABI.accDataOffset
      rw [UInt64.add_zero]
    rw [← e]
    simpa using hkey
  · -- each of these is read back through the writes that came after it, none of which is where it is
    have XA : Touch s2 sa ((AccountView.dataPtr o.drop).toNat + 272)
        ((AccountView.dataPtr o.drop).toNat + 280) :=
      storeU64_touch hA (by show _ ≤ (AccountView.dataPtr o.drop + 272).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 272).toNat + 8 ≤ _; aw) (by omega)
    have XB : Touch sa sb ((AccountView.dataPtr o.drop).toNat + 280)
        ((AccountView.dataPtr o.drop).toNat + 288) :=
      storeU64_touch hB (by show _ ≤ (AccountView.dataPtr o.drop + 280).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 280).toNat + 8 ≤ _; aw) (by omega)
    have X3 : Touch sb s3 (AccountView.dataPtr o.drop).toNat ((AccountView.dataPtr o.drop).toNat + 8) :=
      storeU64_touch h3 (by show _ ≤ (AccountView.dataPtr o.drop + 0).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 0).toNat + 8 ≤ _; aw) (by omega)
    have X4 : Touch s3 s4 ((AccountView.dataPtr o.drop).toNat + 16)
        ((AccountView.dataPtr o.drop).toNat + 24) :=
      storeU64_touch h4 (by show _ ≤ (AccountView.dataPtr o.drop + 16).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 16).toNat + 8 ≤ _; aw) (by omega)
    have X5 : Touch s4 s5 ((AccountView.dataPtr o.drop).toNat + 24)
        ((AccountView.dataPtr o.drop).toNat + 32) :=
      storeU64_touch h5 (by show _ ≤ (AccountView.dataPtr o.drop + 24).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 24).toNat + 8 ≤ _; aw) (by omega)
    have X6 : Touch s5 s6 ((AccountView.dataPtr o.drop).toNat + 32)
        ((AccountView.dataPtr o.drop).toNat + 40) :=
      storeU64_touch h6 (by show _ ≤ (AccountView.dataPtr o.drop + 32).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 32).toNat + 8 ≤ _; aw) (by omega)
    have X7 : Touch s6 s' ((AccountView.dataPtr o.drop).toNat + 40)
        ((AccountView.dataPtr o.drop).toNat + 48) :=
      storeU64_touch h (by show _ ≤ (AccountView.dataPtr o.drop + 40).toNat; aw)
        (by show (AccountView.dataPtr o.drop + 40).toNat + 8 ≤ _; aw) (by omega)
    have e12 : (AccountView.dataPtr o.drop + offLimit).toNat = (AccountView.dataPtr o.drop).toNat + 12 := by
      show (AccountView.dataPtr o.drop + 12).toNat = _; aw
    have e272 : (AccountView.dataPtr o.drop + offStart).toNat
        = (AccountView.dataPtr o.drop).toNat + 272 := by
      show (AccountView.dataPtr o.drop + 272).toNat = _; aw
    have e280 : (AccountView.dataPtr o.drop + offStop).toNat
        = (AccountView.dataPtr o.drop).toNat + 280 := by
      show (AccountView.dataPtr o.drop + 280).toNat = _; aw
    have X37 : Touch sb s' (AccountView.dataPtr o.drop).toNat
        ((AccountView.dataPtr o.drop).toNat + 48) :=
      ((((X3.mono (by omega) (by omega)).trans (X4.mono (by omega) (by omega))).trans
        (X5.mono (by omega) (by omega))).trans (X6.mono (by omega) (by omega))).trans
        (X7.mono (by omega) (by omega))
    have e0 : (AccountView.dataPtr o.drop + offMagic).toNat = (AccountView.dataPtr o.drop).toNat := by
      show (AccountView.dataPtr o.drop + 0).toNat = _; aw
    have e16 : (AccountView.dataPtr o.drop + offCap).toNat
        = (AccountView.dataPtr o.drop).toNat + 16 := by
      show (AccountView.dataPtr o.drop + 16).toNat = _; aw
    have e24 : (AccountView.dataPtr o.drop + offPrice).toNat
        = (AccountView.dataPtr o.drop).toNat + 24 := by
      show (AccountView.dataPtr o.drop + 24).toNat = _; aw
    have e32 : (AccountView.dataPtr o.drop + offMinted).toNat
        = (AccountView.dataPtr o.drop).toNat + 32 := by
      show (AccountView.dataPtr o.drop + 32).toNat = _; aw
    have e40 : (AccountView.dataPtr o.drop + offCollected).toNat
        = (AccountView.dataPtr o.drop).toNat + 40 := by
      show (AccountView.dataPtr o.drop + 40).toNat = _; aw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (X7.readU64 (by omega) (by omega)).trans <| (X6.readU64 (by omega) (by omega)).trans <|
        (X5.readU64 (by omega) (by omega)).trans <| (X4.readU64 (by omega) (by omega)).trans
        (storeU64_read h3 (by omega))
    · exact (X7.readU64 (by omega) (by omega)).trans <| (X6.readU64 (by omega) (by omega)).trans <|
        (X5.readU64 (by omega) (by omega)).trans (storeU64_read h4 (by omega))
    · exact (X7.readU64 (by omega) (by omega)).trans <| (X6.readU64 (by omega) (by omega)).trans
        (storeU64_read h5 (by omega))
    · exact (X7.readU64 (by omega) (by omega)).trans (storeU64_read h6 (by omega))
    · exact storeU64_read h (by omega)
    · exact (X7.readU32 (by omega) (by omega)).trans <| (X6.readU32 (by omega) (by omega)).trans <|
        (X5.readU32 (by omega) (by omega)).trans <| (X4.readU32 (by omega) (by omega)).trans <|
        (X3.readU32 (by omega) (by omega)).trans <| (XB.readU32 (by omega) (by omega)).trans <|
        (XA.readU32 (by omega) (by omega)).trans (storeU32_read hL (by omega))
    · exact (X37.readU64 (by omega) (by omega)).trans <| (XB.readU64 (by omega) (by omega)).trans
        (storeU64_read hA (by omega))
    · exact (X37.readU64 (by omega) (by omega)).trans (storeU64_read hB (by omega))
  · -- the two addresses, read back through everything written after them: the writes that follow are
    -- to bytes 0 to 48 and 80 to 288 of the drop's data, and they are at 48 to 80 and 288 to 320
    generalize AccountView.dataPtr o.drop = d at *
    have hn := ho.name_fits
    have hu := ho.uri_fits
    have e48 : (d + offTreasury).toNat = d.toNat + 48 := by show (d + 48).toNat = _; aw
    have e288 : (d + offCreator).toNat = d.toNat + 288 := by show (d + 288).toNat = _; aw
    have e80 : (d + offCollection).toNat = d.toNat + 80 := by show (d + 80).toNat = _; aw
    have e112 : (d + offName).toNat = d.toNat + 112 := by show (d + 112).toNat = _; aw
    have e144 : (d + offUri).toNat = d.toNat + 144 := by show (d + 144).toNat = _; aw
    have i48 : (ixPtr + ixTreasury).toNat = ixPtr.toNat + 48 := by show (ixPtr + 48).toNat = _; aw
    have i80 : (ixPtr + ixCreator).toNat = ixPtr.toNat + 80 := by show (ixPtr + 80).toNat = _; aw
    obtain ⟨C1, B1⟩ := pubkeyCopy_run hc1 (by omega)
    obtain ⟨C2, B2⟩ := pubkeyCopy_run hc2 (by omega)
    obtain ⟨C3, -⟩ := pubkeyCopy_run hc3 (by omega)
    have M1 := memcpy_touch hm1 (by omega)
    have M2 := memcpy_touch hm2 (by omega)
    rw [e48] at C1
    rw [e288] at C2
    rw [e80] at C3
    rw [e112] at M1
    rw [e144] at M2
    have H1 : Touch c2 c5 (d.toNat + 80) (d.toNat + 288) :=
      ((C3.mono (by omega) (by omega)).trans (M1.mono (by omega) (by omega))).trans
        (M2.mono (by omega) (by omega))
    have L1 : Touch c5 s2 d.toNat (d.toNat + 48) :=
      (((storeU8_touch hb1 (by show _ ≤ (d + 8).toNat; aw) (by show (d + 8).toNat + 1 ≤ _; aw)).trans
        (storeU8_touch hb2 (by show _ ≤ (d + 9).toNat; aw) (by show (d + 9).toNat + 1 ≤ _; aw))).trans
        (storeU8_touch hb3 (by show _ ≤ (d + 10).toNat; aw)
          (by show (d + 10).toNat + 1 ≤ _; aw))).trans
        (storeU32_touch hL (by show _ ≤ (d + 12).toNat; aw) (by show (d + 12).toNat + 4 ≤ _; aw)
          (by omega))
    have H2 : Touch s2 sb (d.toNat + 80) (d.toNat + 288) :=
      (storeU64_touch hA (by show _ ≤ (d + 272).toNat; aw) (by show (d + 272).toNat + 8 ≤ _; aw)
        (by omega)).trans
      (storeU64_touch hB (by show _ ≤ (d + 280).toNat; aw) (by show (d + 280).toNat + 8 ≤ _; aw)
        (by omega))
    have L2 : Touch sb s' d.toNat (d.toNat + 48) :=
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
    have G : ∀ x : UInt64, (x.toNat < d.toNat ∨ (d.toNat + 48 ≤ x.toNat ∧ x.toNat < d.toNat + 80) ∨
        d.toNat + 288 ≤ x.toNat) → s'.mem x = c2.mem x := fun x hx =>
      (L2.frame x (by omega)).trans <| (H2.frame x (by omega)).trans <|
        (L1.frame x (by omega)).trans (H1.frame x (by omega))
    refine ⟨?_, ?_⟩
    · rw [← B1 (by omega) (by omega)]
      exact VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 =>
        (G x (by omega)).trans (C2.frame x (by omega))
    · exact ((VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => G x (by omega)).trans
        (B2 (by omega) (by omega))).trans
        (VerifyNames.readBytes_eq_of_mem_eq (by omega) fun x h1 h2 => C1.frame x (by omega))

/-- An opening that goes through passed every check, and left the drop's account marked open, with the
cap, the price, the limit per wallet, the start and the stop it was given, nothing minted and nothing
collected. The start and the stop are bytes 272 to 288 of the account's data, so what is assumed of it
is that its first 288 bytes do not run off the end of the address space. -/
theorem openDrop_ok (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 288 < 18446744073709551616 →
        s'.readU64 (AccountView.dataPtr o.drop + offMagic) = magic ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCap) = o.cap ∧
        s'.readU64 (AccountView.dataPtr o.drop + offPrice) = o.price ∧
        s'.readU64 (AccountView.dataPtr o.drop + offMinted) = 0 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offCollected) = 0 ∧
        s'.readU32 (AccountView.dataPtr o.drop + offLimit) = o.limit.toUInt32 ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStart) = o.start ∧
        s'.readU64 (AccountView.dataPtr o.drop + offStop) = o.stop) := by
  obtain ⟨o, _, _, _, _, _, _, ho, _, _, _, _, _, _, _, hw, _⟩ :=
    openDrop_run a0 progId ixPtr ixLen s s' h
  exact ⟨o, ho, hw⟩

/-- **An opening records the treasury and the creator it is told.** An opening is given two addresses
in its data: the treasury's, which every claim then pays, and the creator's, who may take the
collection back once the drop is over. An opening that goes through leaves the 32 bytes of each in the
drop's account, at `offTreasury` and at `offCreator`: they are the 32 bytes at `ixTreasury` and at
`ixCreator` of the instruction's data, as that data is in `t`, the state the call to Metaplex Core
left, which is where the opening copies them from.

What is assumed: the drop's 352 bytes of data and the 112 bytes the instruction's data begins with do
not wrap around `2^64` and do not overlap, as they do not in an instruction's input, where the data
comes after the accounts.

Nothing is said here of how the instruction's data in `t` relates to the data the opening began with:
that would be a statement about what the two calls an opening makes can write. -/
theorem openDrop_records_treasury_and_creator (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64)
    (s s' : SvmState) (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ (o : OpenArgs) (t0 t : SvmState) (accs data dataLen : UInt64),
      OpenChecked s a0 progId ixPtr ixLen o ∧
      coreCreateCollectionSigned accs data dataLen (AccountView.keyPtr o.drop)
        (s.readU8 (ixPtr + ixCollBump)) t0 = .ok () t ∧
      ((AccountView.dataPtr o.drop).toNat + 352 ≤ 2 ^ 64 → ixPtr.toNat + 112 ≤ 2 ^ 64 →
        (ixPtr.toNat + 112 ≤ (AccountView.dataPtr o.drop).toNat ∨
          (AccountView.dataPtr o.drop).toNat + 352 ≤ ixPtr.toNat) →
        s'.readBytes (AccountView.dataPtr o.drop + offTreasury) 32
          = t.readBytes (ixPtr + ixTreasury) 32 ∧
        s'.readBytes (AccountView.dataPtr o.drop + offCreator) 32
          = t.readBytes (ixPtr + ixCreator) 32) := by
  obtain ⟨o, _, t0, t, accs, data, dataLen, ho, _, hcall, _, _, _, _, _, _, hrec⟩ :=
    openDrop_run a0 progId ixPtr ixLen s s' h
  exact ⟨o, t0, t, accs, data, dataLen, ho, hcall, hrec⟩

/-- So a drop that opens is the model's `opened` drop of the cap and price it was given, which is
sound, and whose whole sale fits in 64 bits: `LeanDrop.Verify.claimStep_succeeds` then says no claim on
it is ever refused for the count of SOL collected. And the start and the stop it records are the ones
it was given, which leave some time at which it is open (`LeanDrop.Math.Open`): no drop opens dead on
arrival. -/
theorem openDrop_opens (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) (s s' : SvmState)
    (h : openDrop a0 progId ixPtr ixLen s = .ok () s') :
    ∃ o : OpenArgs, OpenChecked s a0 progId ixPtr ixLen o ∧
      ((AccountView.dataPtr o.drop).toNat + 288 < 18446744073709551616 →
        let d := AccountView.dataPtr o.drop
        asDrop (s'.readU64 (d + offCap)) (s'.readU64 (d + offPrice))
               (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected)) =
          Math.opened o.cap.toNat o.price.toNat ∧
        Math.Sound (asDrop (s'.readU64 (d + offCap)) (s'.readU64 (d + offPrice))
                           (s'.readU64 (d + offMinted)) (s'.readU64 (d + offCollected))) ∧
        (s'.readU64 (d + offPrice)).toNat * (s'.readU64 (d + offCap)).toNat < 18446744073709551616 ∧
        s'.readU64 (d + offStart) = o.start ∧ s'.readU64 (d + offStop) = o.stop ∧
        ∃ now, Math.Open (s'.readU64 (d + offStart)).toNat (s'.readU64 (d + offStop)).toNat now) := by
  obtain ⟨o, ho, hw⟩ := openDrop_ok a0 progId ixPtr ixLen s s' h
  refine ⟨o, ho, fun hd => ?_⟩
  obtain ⟨_, hcap, hprice, hminted, hcollected, _, hstart, hstop⟩ := hw hd
  simp only
  rw [hcap, hprice, hminted, hcollected, hstart, hstop]
  have heq : asDrop o.cap o.price 0 0 = Math.opened o.cap.toNat o.price.toNat := rfl
  exact ⟨heq, heq ▸ Math.opened_sound _ _, ho.sale_fits, rfl, rfl,
    Math.open_at_some_time (ho.window.imp (toNat_eq_zero_iff _).mpr id)⟩

end LeanDrop.VerifyWrites
