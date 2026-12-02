import LeanDrop.VerifyAllowlist

/-!
# A drop of pictures: the checks, verified

A drop can be opened as a drop of 1 to 100 pictures, kept in a separate account of the program's, its
pictures account (`LeanDrop.Program`). These theorems are about the functions that check and read that
account, as lean-svm runs them:

* `keyIs_ok`, `isSystemKey_ok`: comparing an address with a fixed one only reads.
* `isPicturesKey_frame`: the check of the pictures account's address takes 88 bytes of stack and
  changes nothing else, not the clock and not the model of the other programs.
* `openPictures_ok`: an opening's check of its pictures: with none, six accounts and nothing changed;
  with some, seven, the checks `LeanDrop.VerifyChecks.OpenChecked.pics` lists, the address check, and
  only 88 bytes of stack taken.
* `aloneRule_ok`: if the rule passes, every top-level instruction of the transaction is of this
  program, the System program or Compute Budget, and the one running is this program's own.
* `pictureRule_run`, `pictureRule_frame`: a claim's rule on pictures. On a drop with none it changes
  nothing; on a drop of pictures the three accounts after Core's program are the pictures account,
  SlotHashes and Instructions, every picture has been added (6009 until then), the claim is alone in
  its transaction (`aloneRule`), and only 88 bytes of stack changed. Of a whole claim:
  `LeanDrop.VerifyRandom.claim_checks_its_pictures`, `LeanDrop.VerifyRandom.claim_waits_for_every_picture`.

No proof here uses `bv_decide`, nor any lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyPictures

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
  LeanDrop.VerifyWindow LeanDrop.VerifyAllowlist
open LeanDrop.VerifyNames (readBytes_eq_of_mem_eq ok_bind)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## Taking stack, and keeping the clock -/

/-- From `s` to `s'` no more than `n` bytes of stack below the stack pointer were taken, nothing else
in memory changed, and neither the clock nor the model of the other programs did. -/
structure TookC (s s' : SvmState) (n : Nat) : Prop where
  took : Took s s' n
  clock : SameClock s s'

theorem TookC.refl (s : SvmState) (n : Nat) : TookC s s n := ⟨Took.refl s n, SameClock.refl s⟩

theorem TookC.trans {s t u : SvmState} {n m : Nat} (h1 : TookC s t n) (h2 : TookC t u m) :
    TookC s u (n + m) := ⟨h1.took.trans h2.took, h1.clock.trans h2.clock⟩

theorem _root_.LeanDrop.VerifyAllowlist.Took.mono {s t : SvmState} {n m : Nat} (h : Took s t n) (hnm : n ≤ m) : Took s t m :=
  ⟨h.sp_le, by have := h.sp_ge; omega, h.handler, fun x hx => h.frame x (by omega)⟩

theorem TookC.mono {s t : SvmState} {n m : Nat} (h : TookC s t n) (hnm : n ≤ m) : TookC s t m :=
  ⟨h.took.mono hnm, h.clock⟩

theorem writeU8_clock (s : SvmState) (a : UInt64) (v : UInt8) : SameClock s (s.writeU8 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem writeU64_clock (s : SvmState) (a v : UInt64) : SameClock s (s.writeU64 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem writeU32_clock (s : SvmState) (a : UInt64) (v : UInt32) : SameClock s (s.writeU32 a v) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem writeBytes_clock (s : SvmState) (a : UInt64) (bs : List UInt8) :
    SameClock s (s.writeBytes a bs) := by
  induction bs generalizing s a with
  | nil => exact SameClock.refl s
  | cons b bs ih => exact (writeU8_clock s a b).trans (ih (s.writeU8 a b) (a + 1))

theorem storeU64_clock {p o v : UInt64} {s s' : SvmState} {u : Unit}
    (h : storeU64 p o v s = .ok u s') : SameClock s s' := by
  rw [storeU64_ok h]; exact writeU64_clock _ _ _

theorem storeU32_clock {p o : UInt64} {v : UInt32} {s s' : SvmState} {u : Unit}
    (h : storeU32 p o v s = .ok u s') : SameClock s s' := by
  rw [VerifyNames.storeU32_ok h]; exact writeU32_clock _ _ _

theorem storeU8_clock {p o : UInt64} {v : UInt8} {s s' : SvmState} {u : Unit}
    (h : storeU8 p o v s = .ok u s') : SameClock s s' := by
  rw [VerifyNames.storeU8_ok h]; exact writeU8_clock _ _ _

theorem sha256_clock {vals n res rc : UInt64} {s s' : SvmState} (h : sha256 vals n res s = .ok rc s') :
    SameClock s s' := by
  unfold sha256 sysSha256 at h
  split at h
  · cases h; exact SameClock.refl _
  · cases h; exact writeBytes_clock _ _ _

/-! ## Comparing an address with a fixed one -/

/-- `keyIs` only reads: it says whether the four words at `k` are the four given. -/
theorem keyIs_ok {k : Ptr} {w0 w1 w2 w3 : UInt64} {b : Bool} {s s' : SvmState}
    (h : keyIs k w0 w1 w2 w3 s = .ok b s') :
    s' = s ∧ b = (s.readU64 (k + 0) == w0 && s.readU64 (k + 8) == w1 && s.readU64 (k + 16) == w2 &&
      s.readU64 (k + 24) == w3) := by
  unfold keyIs at h
  obtain ⟨x0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x3, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨rfl, rfl⟩

/-- `isSystemKey` only reads: it says whether the four words at `k` are all zero. -/
theorem isSystemKey_ok {k : Ptr} {b : Bool} {s s' : SvmState} (h : isSystemKey k s = .ok b s') :
    s' = s ∧ b = ((s.readU64 (k + 0) ||| s.readU64 (k + 8) ||| s.readU64 (k + 16) |||
      s.readU64 (k + 24)) == 0) := by
  unfold isSystemKey at h
  obtain ⟨x0, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x1, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x2, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨x3, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨rfl, rfl⟩

/-! ## The pictures account's address -/

/-- **The check of the pictures account's address takes 88 bytes of stack and changes nothing
else**, whatever it answers: not the rest of memory, the clock or the model of the other programs. -/
theorem isPicturesKey_frame {key dropKey progId : Ptr} {b : Bool} {s s' : SvmState}
    (h : isPicturesKey key dropKey progId s = .ok b s') (hsp : 88 ≤ s.stackSp.toNat) :
    TookC s s' 88 ∧ s'.stackSp.toNat + 88 = s.stackSp.toNat := by
  unfold isPicturesKey at h
  obtain ⟨buf, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 88) ha (by decide) rfl hsp
  have C0 := stackAlloc_clock ha
  clear ha
  have hlt := s.stackSp.toNat_lt
  have hB : buf.toNat + 88 ≤ 2 ^ 64 := by omega
  obtain ⟨_, t0, v0, h⟩ := bind_ok h
  obtain ⟨_, t1, v1, h⟩ := bind_ok h
  obtain ⟨_, t2, v2, h⟩ := bind_ok h
  obtain ⟨_, t3, v3, h⟩ := bind_ok h
  obtain ⟨_, t4, v4, h⟩ := bind_ok h
  obtain ⟨_, t5, v5, h⟩ := bind_ok h
  obtain ⟨_, t6, v6, h⟩ := bind_ok h
  have T : Touch s1 t6 buf.toNat (buf.toNat + 88) :=
    ((((((storeU64_touch v0 (by aw) (by aw) hB).trans (storeU64_touch v1 (by aw) (by aw) hB)).trans
      (storeU64_touch v2 (by aw) (by aw) hB)).trans (storeU64_touch v3 (by aw) (by aw) hB)).trans
      (storeU64_touch v4 (by aw) (by aw) hB)).trans (storeU64_touch v5 (by aw) (by aw) hB)).trans
      (storeU64_touch v6 (by aw) (by aw) hB)
  have C1 : SameClock s1 t6 :=
    ((((((storeU64_clock v0).trans (storeU64_clock v1)).trans (storeU64_clock v2)).trans
      (storeU64_clock v3)).trans (storeU64_clock v4)).trans (storeU64_clock v5)).trans
      (storeU64_clock v6)
  obtain ⟨rc, s3, hsha, h⟩ := bind_ok h
  obtain ⟨_, s4, hreq, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' hreq
  obtain ⟨H, -⟩ := sha256_ok hsha (by simpa using hrc) (by aw)
  have C2 := sha256_clock hsha
  obtain ⟨rfl, -⟩ := pubkeyEq_ok h
  have e8 : (buf + 8).toNat = buf.toNat + 8 := by aw
  rw [e8] at H
  have R : Touch s1 s3 buf.toNat (buf.toNat + 88) := T.trans (H.mono (by omega) (by omega))
  refine ⟨⟨⟨by rw [R.sp, hsp1]; omega, by rw [R.sp, hsp1]; omega, R.handler.trans hh1,
    fun x hx => (R.frame x (by omega)).trans (by rw [hmem1])⟩, (C0.trans C1).trans C2⟩,
    by rw [R.sp, hsp1]; exact hb⟩

/-! ## An opening's pictures -/

/-- **An opening's check of its pictures** (`openPictures`): on a drop with none there are six
accounts, Core's program stands for the pictures account, and nothing changed; on a drop of pictures
there are seven, the checks `LeanDrop.VerifyChecks.OpenChecked.pics` lists passed, the address of the
seventh was checked (`isPicturesKey`, which said yes), and only 88 bytes of stack changed. -/
theorem openPictures_ok {drop coreProg pics : AccountView} {n count cap : UInt64} {progId : Ptr}
    {s s' : SvmState} (h : openPictures drop coreProg n count cap progId s = .ok pics s')
    (hsp : 88 ≤ s.stackSp.toNat) :
    (count = 0 ∧ n = 6 ∧ pics = coreProg ∧ s' = s) ∨
    (count ≠ 0 ∧ n = 7 ∧
      isPicturesKey (AccountView.keyPtr pics) (AccountView.keyPtr drop) progId s = .ok true s' ∧
      TookC s s' 88 ∧ s'.stackSp.toNat + 88 = s.stackSp.toNat) := by
  rcases openPictures_checks h with h0 | ⟨h0, hn, -, -, -, -, -, -, -, -, hk⟩
  · exact Or.inl h0
  · obtain ⟨T, hsp'⟩ := isPicturesKey_frame hk hsp
    exact Or.inr ⟨h0, hn, hk, T, hsp'⟩

/-- So an opening's checks change nothing on a drop with no pictures, and on a drop of pictures take
88 bytes of stack and change nothing else. -/
theorem openChecks_took {a0 : AccountView} {n : UInt64} {progId ixPtr : Ptr} {ixLen : UInt64}
    {s s' : SvmState} {o : OpenArgs} (h : openChecks a0 n progId ixPtr ixLen s = .ok o s')
    (hsp : 88 ≤ s.stackSp.toNat) :
    TookC s s' 88 ∧ (o.count = 0 → s' = s) ∧ OpenChecked s a0 progId ixPtr ixLen o := by
  obtain ⟨hk, ho⟩ := openChecks_ok a0 n progId ixPtr ixLen s s' o h
  rcases hk with ⟨h0, -, rfl⟩ | ⟨h0, -, hk⟩
  · exact ⟨TookC.refl _ _, fun _ => rfl, ho⟩
  · exact ⟨(isPicturesKey_frame hk hsp).1, fun h0' => absurd h0' h0, ho⟩

/-! ## Alone in its transaction -/

/-- The address at `k` is Compute Budget's. -/
def IsComputeBudget (s : SvmState) (k : Ptr) : Prop :=
  s.readU64 (k + 0) = COMPUTE_BUDGET_W0 ∧ s.readU64 (k + 8) = COMPUTE_BUDGET_W1 ∧
  s.readU64 (k + 16) = COMPUTE_BUDGET_W2 ∧ s.readU64 (k + 24) = COMPUTE_BUDGET_W3

/-- The address at `k` is the SlotHashes sysvar's. -/
def IsSlotHashes (s : SvmState) (k : Ptr) : Prop :=
  s.readU64 (k + 0) = SLOT_HASHES_W0 ∧ s.readU64 (k + 8) = SLOT_HASHES_W1 ∧
  s.readU64 (k + 16) = SLOT_HASHES_W2 ∧ s.readU64 (k + 24) = SLOT_HASHES_W3

/-- The address at `k` is the Instructions sysvar's. -/
def IsInstructions (s : SvmState) (k : Ptr) : Prop :=
  s.readU64 (k + 0) = INSTRUCTIONS_W0 ∧ s.readU64 (k + 8) = INSTRUCTIONS_W1 ∧
  s.readU64 (k + 16) = INSTRUCTIONS_W2 ∧ s.readU64 (k + 24) = INSTRUCTIONS_W3

theorem keyIs_true {k : Ptr} {w0 w1 w2 w3 : UInt64} {s : SvmState}
    (h : (s.readU64 (k + 0) == w0 && s.readU64 (k + 8) == w1 && s.readU64 (k + 16) == w2 &&
      s.readU64 (k + 24) == w3) = true) :
    s.readU64 (k + 0) = w0 ∧ s.readU64 (k + 8) = w1 ∧ s.readU64 (k + 16) = w2 ∧
      s.readU64 (k + 24) = w3 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem isSystemKey_true {k : Ptr} {s : SvmState}
    (h : ((s.readU64 (k + 0) ||| s.readU64 (k + 8) ||| s.readU64 (k + 16) |||
      s.readU64 (k + 24)) == 0) = true) : IsSystem s k := by
  simp only [beq_iff_eq, UInt64.or_eq_zero_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Where the Instructions sysvar's data at `p` says the program of instruction `i` is: at `2 + 2 i`
is where instruction `i` begins, `off`; there, how many accounts it has; and after them, 33 bytes
each, its program's address. -/
def progAt (s : SvmState) (p : Ptr) (i : UInt64) : UInt64 :=
  (s.readU16 (p + (2 + 2 * i))).toUInt64 + 2 +
    33 * (s.readU16 (p + (s.readU16 (p + (2 + 2 * i))).toUInt64)).toUInt64

/-- Instruction `i`'s program, as the sysvar's data at `p`, of `len` bytes, has it, is within the
data; if `i` is the instruction running, `cur`, it is this program, at `progId`; and otherwise it is
this program, the System program or Compute Budget. -/
def ProgOk (s : SvmState) (p : Ptr) (len : UInt64) (progId : Ptr) (i cur : UInt64) : Prop :=
  progAt s p i + 32 ≤ len ∧
  (i = cur → SameKey s (p + progAt s p i) progId) ∧
  (i ≠ cur → SameKey s (p + progAt s p i) progId ∨ IsSystem s (p + progAt s p i) ∨
    IsComputeBudget s (p + progAt s p i))

theorem aloneLoop_step {p : Ptr} {len : UInt64} {progId : Ptr} {i cur fuel : UInt64} (hn : fuel ≠ 0) :
    aloneLoop p len progId i cur fuel = (do
      let off := (← loadU16 p (2 + 2 * i)).toUInt64
      SolanaM.require (off + 2 <= len) errNotAlone
      let accounts := (← loadU16 p off).toUInt64
      let prog := off + 2 + 33 * accounts
      SolanaM.require (prog + 32 <= len) errNotAlone
      let ours ← pubkeyEq (p + prog) progId
      if i == cur then
        SolanaM.require ours errNotAlone
      else
        let sys ← isSystemKey (p + prog)
        let budget ← keyIs (p + prog) COMPUTE_BUDGET_W0 COMPUTE_BUDGET_W1 COMPUTE_BUDGET_W2
          COMPUTE_BUDGET_W3
        SolanaM.require (ours || sys || budget) errNotAlone
      aloneLoop p len progId (i + 1) cur (fuel - 1)) := by
  rw [aloneLoop]
  simp only [hn, ↓reduceDIte]

/-- **`aloneLoop` only reads**, and each of the instructions it walks has a program `ProgOk` says it
may have. -/
theorem aloneLoop_ok {p : Ptr} {len : UInt64} {progId : Ptr} {cur : UInt64} :
    ∀ (k : Nat) (i fuel : UInt64) (s s' : SvmState), fuel.toNat = k →
      aloneLoop p len progId i cur fuel s = .ok () s' →
      s' = s ∧ ∀ j : Nat, j < k → ProgOk s p len progId (i + UInt64.ofNat j) cur := by
  intro k
  induction k with
  | zero =>
    intro i fuel s s' hk h
    have hn : fuel = 0 := UInt64.toNat_inj.mp hk
    rw [aloneLoop] at h
    simp only [hn, ↓reduceDIte] at h
    obtain ⟨-, rfl⟩ := pure_ok' h
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro i fuel s s' hk h
    have hn : fuel ≠ 0 := by
      intro h0; rw [h0] at hk; cases hk
    have h1nat : (1 : UInt64).toNat = 1 := rfl
    have hn1 : (fuel - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1nat]; omega)), h1nat]
      omega
    rw [aloneLoop_step hn] at h
    obtain ⟨off, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU16_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨-, rfl⟩ := require_ok' h1
    obtain ⟨acc, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU16_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hlen, rfl⟩ := require_ok' h1
    obtain ⟨ours, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hours⟩ := pubkeyEq_ok h1
    have hfirst : ∃ t, ProgOk s p len progId i cur ∧
        aloneLoop p len progId (i + 1) cur (fuel - 1) t = .ok () s' ∧ t = s := by
      by_cases hc : (i == cur) = true
      · rw [if_pos hc] at h
        obtain ⟨_, s2, h2, h⟩ := bind_ok h
        obtain ⟨ho, rfl⟩ := require_ok' h2
        refine ⟨s, ⟨of_decide_eq_true hlen, fun _ => hours ho,
          fun hne => absurd (by simpa using hc) hne⟩, h, rfl⟩
      · rw [if_neg hc] at h
        obtain ⟨sys, s2, h2, h⟩ := bind_ok h
        obtain ⟨hs2, rfl⟩ := isSystemKey_ok h2
        subst s2
        obtain ⟨bud, s2, h2, h⟩ := bind_ok h
        obtain ⟨hs2, rfl⟩ := keyIs_ok h2
        subst s2
        obtain ⟨_, s2, h2, h⟩ := bind_ok h
        obtain ⟨ho, hs2⟩ := require_ok' h2
        subst s2
        refine ⟨s, ⟨of_decide_eq_true hlen, fun heq => absurd (by simpa using heq) hc, fun _ => ?_⟩,
          h, rfl⟩
        simp only [Bool.or_eq_true] at ho
        rcases ho with (ho | ho) | ho
        · exact Or.inl (hours ho)
        · exact Or.inr (Or.inl (isSystemKey_true ho))
        · exact Or.inr (Or.inr (keyIs_true ho))
    obtain ⟨t, hok, hrest, rfl⟩ := hfirst
    obtain ⟨rfl, hall⟩ := ih (i + 1) (fuel - 1) t s' hn1 hrest
    refine ⟨rfl, fun j hj => ?_⟩
    cases j with
    | zero =>
      have e0 : UInt64.ofNat 0 = 0 := rfl
      rw [e0, UInt64.add_zero]; exact hok
    | succ j =>
      have := hall j (by omega)
      rwa [UInt64.add_assoc, show (1 : UInt64) + UInt64.ofNat j = UInt64.ofNat (j + 1) by
        rw [UInt64.ofNat_add, UInt64.add_comm]; rfl] at this

/-- **What `aloneRule` passing says** of the Instructions sysvar's data at `p`, `len` bytes: it has a
count of instructions and the number of the one running, `cur`, below it, and every one of the
instructions has a program within the data that `ProgOk` allows: the one running this program's own,
and the others this program's, the System program's or Compute Budget's. So the transaction has no
other program in it, and the claim is not a call from another program: such a call's running
instruction is the caller's. -/
structure Alone (s : SvmState) (p : Ptr) (len : UInt64) (progId : Ptr) : Prop where
  len_ok : 4 ≤ len
  cur_lt : (s.readU16 (p + (len - 2))).toUInt64 < (s.readU16 (p + 0)).toUInt64
  each : ∀ j : Nat, j < (s.readU16 (p + 0)).toUInt64.toNat →
    ProgOk s p len progId (UInt64.ofNat j) (s.readU16 (p + (len - 2))).toUInt64

/-- **`aloneRule` only reads, and if it passes the claim is alone** (`Alone`). -/
theorem aloneRule_ok {p : Ptr} {len : UInt64} {progId : Ptr} {s s' : SvmState}
    (h : aloneRule p len progId s = .ok () s') : s' = s ∧ Alone s p len progId := by
  unfold aloneRule at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hl, rfl⟩ := require_ok' h1
  obtain ⟨count, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  obtain ⟨cur, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU16_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := require_ok' h1
  obtain ⟨rfl, hall⟩ := aloneLoop_ok _ 0 _ s s' rfl h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨rfl, by simpa using hl, hc.1, fun j hj => ?_⟩
  have := hall j hj
  rw [UInt64.zero_add] at this
  exact this

/-! ## A claim's rule on pictures -/

/-- What a claim's checks found of its pictures, on a drop of `count` pictures, in the state `s` the
claim began in, `t` being the state the check of the pictures account's address left: the three
accounts after Core's program, each a full entry; the first writable, this program's, of the size for
`count` pictures, at the address derived from the drop's (`isPicturesKey` said yes), holding
"LEANPICS" and every picture added; the second the SlotHashes sysvar, with at least one slot hash;
the third the Instructions sysvar, by which the claim is alone in its transaction (`Alone`). -/
structure PicturesChecked (s t : SvmState) (c : ClaimAccounts) (n count : UInt64) (progId : Ptr)
    (pp : Pictures) : Prop where
  count_eq : pp.count = count
  some : count ≠ 0
  accounts : 11 ≤ n
  pics : Follows s c.coreProg pp.pics ∧ Full s pp.pics
  slotHashes : Follows s pp.pics pp.slotHashes ∧ Full s pp.slotHashes
  ixs : Follows s pp.slotHashes pp.ixs ∧ Full s pp.ixs
  writable : Writable s pp.pics
  owned : SameKey s (AccountView.ownerPtr pp.pics) progId
  size : s.readU64 (pp.pics + ABI.accDataLenOffset) = picHeader + picEntry * count
  key : isPicturesKey (AccountView.keyPtr pp.pics) (AccountView.keyPtr c.drop) progId s = .ok true t
  magic : t.readU64 (AccountView.dataPtr pp.pics + 0) = picsMagic
  loaded : (t.readU8 (AccountView.dataPtr pp.pics + picLoaded)).toUInt64 = count
  slot_key : IsSlotHashes t (AccountView.keyPtr pp.slotHashes)
  ixs_key : IsInstructions t (AccountView.keyPtr pp.ixs)
  slot_len : 48 ≤ t.readU64 (pp.slotHashes + ABI.accDataLenOffset)
  slot_some : t.readU64 (AccountView.dataPtr pp.slotHashes + 0) ≠ 0
  alone : Alone t (AccountView.dataPtr pp.ixs) (t.readU64 (pp.ixs + ABI.accDataLenOffset)) progId

/-- **A claim's rule on pictures, step by step.** On a drop with none, it finds nothing, Core's
program standing for the three accounts, and changes nothing. On a drop of pictures it passed every
check `PicturesChecked` lists, and changed only what the check of the address did. -/
theorem pictureRule_run {c : ClaimAccounts} {n count : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : pictureRule c n count progId s = .ok pp s') :
    (count = 0 ∧ pp = ⟨c.coreProg, c.coreProg, c.coreProg, 0⟩ ∧ s' = s) ∨
    PicturesChecked s s' c n count progId pp := by
  unfold pictureRule at h
  by_cases hc : (count == 0) = true
  · rw [if_pos hc] at h
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    exact Or.inl ⟨by simpa using hc, rfl, rfl⟩
  · rw [if_neg hc] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hn, rfl⟩ := require_ok' h1
    obtain ⟨pics, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hp1, hp2⟩ := nextDistinct_ok h1
    obtain ⟨sh, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hs1, hs2⟩ := nextDistinct_ok h1
    obtain ⟨ixs, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hi1, hi2⟩ := nextDistinct_ok h1
    obtain ⟨b, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := isWritable_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hw, rfl⟩ := require_ok' h1
    obtain ⟨b, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨ho, rfl⟩ := require_ok' h1
    obtain ⟨len, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := dataLen_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hlen, rfl⟩ := require_ok' h1
    obtain ⟨b, t, hk, h⟩ := bind_ok h
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hb, hs1⟩ := require_ok' h1
    subst hb
    subst s1
    dsimp only at h
    obtain ⟨m, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU64_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hm, rfl⟩ := require_ok' h1
    obtain ⟨ld, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU8_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hld, rfl⟩ := require_ok' h1
    obtain ⟨b, s1, h1, h⟩ := bind_ok h
    obtain ⟨hs1', rfl⟩ := keyIs_ok h1
    subst s1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hkey1, rfl⟩ := require_ok' h1
    obtain ⟨b, s1, h1, h⟩ := bind_ok h
    obtain ⟨hs1', rfl⟩ := keyIs_ok h1
    subst s1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hkey2, rfl⟩ := require_ok' h1
    obtain ⟨len2, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := dataLen_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hl2, rfl⟩ := require_ok' h1
    obtain ⟨cnt, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU64_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hcnt, rfl⟩ := require_ok' h1
    obtain ⟨len3, s1, h1, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := dataLen_ok h1
    obtain ⟨_, s1, h1, h⟩ := bind_ok h
    obtain ⟨hs1', halone⟩ := aloneRule_ok h1
    subst s1
    obtain ⟨rfl, rfl⟩ := pure_ok' h
    exact Or.inr ⟨rfl, by simpa using hc, by simpa using hn, ⟨hp1, hp2⟩, ⟨hs1, hs2⟩, ⟨hi1, hi2⟩,
      by simpa [Writable] using hw, hown ho, by simpa using hlen, hk, by simpa using hm,
      by simpa using hld, keyIs_true hkey1, keyIs_true hkey2, by simpa using hl2,
      by simpa using hcnt, halone⟩

/-- **A claim's rule on pictures changes nothing on a drop with none, and on a drop of pictures
only the 88 bytes of stack the check of the address takes**: not the rest of memory, the clock or the
model of the other programs. -/
theorem pictureRule_frame {c : ClaimAccounts} {n count : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : pictureRule c n count progId s = .ok pp s') (hsp : 88 ≤ s.stackSp.toNat) :
    TookC s s' 88 ∧ (count = 0 → s' = s) := by
  rcases pictureRule_run h with ⟨h0, -, rfl⟩ | P
  · exact ⟨TookC.refl _ _, fun _ => rfl⟩
  · exact ⟨(isPicturesKey_frame P.key hsp).1, fun h0 => absurd h0 P.some⟩

/-! ## What is read after the check of the address -/

/-- What the drop records of its phases, and so the price and the root of the phase a claim is in,
are the same after some stack was taken, when the drop's data is off it. -/
theorem priceNow_of_took {s t : SvmState} {m n : Nat} {d : Ptr} (T : TookC s t m)
    (h : OffStackOf s n d 560) (hm : m ≤ n) :
    priceNow t d = priceNow s d ∧ rootNow t d = rootNow s d ∧ phasesOf t d = phasesOf s d := by
  have r8 : ∀ o : UInt64, o.toNat + 1 ≤ 560 → t.readU8 (d + o) = s.readU8 (d + o) :=
    fun o ho => T.took.readU8 (h.part o 1 ho) hm
  have r64 : ∀ o : UInt64, o.toNat + 8 ≤ 560 → t.readU64 (d + o) = s.readU64 (d + o) :=
    fun o ho => T.took.readU64 (h.part o 8 ho) hm
  have ep : phasesOf t d = phasesOf s d := by unfold phasesOf; rw [r8 _ (by decide)]
  have en : phaseNow t d = phaseNow s d := by
    unfold phaseNow
    rw [ep, r64 offStart (by decide), r64 offPhase2 (by decide), r64 offPhase3 (by decide),
      T.clock.time]
  refine ⟨?_, ?_, ep⟩
  · unfold priceNow
    rw [en, r64 (offPhase3 + 8) (by decide), r64 (offPhase2 + 8) (by decide), r64 offPrice (by decide)]
  · unfold rootNow; rw [en]

/-! ## A claim's rule on a drop of packs -/

/-- What a claim's checks found of a drop of packs' designs, in the state `s` the claim began in, `t`
being the state the check of the pictures account's address left: the entry after Core's program, a
full one, this program's, of the size for `count` designs, at the address derived from the drop's,
opened and with every design added; and it stands for the two sysvars too, with no picture drawn. -/
structure PackChecked (s t : SvmState) (c : ClaimAccounts) (n count : UInt64) (progId : Ptr)
    (pp : Pictures) : Prop where
  some : count ≠ 0
  accounts : 9 ≤ n
  pics : Follows s c.coreProg pp.pics ∧ Full s pp.pics
  same : pp = ⟨pp.pics, pp.pics, pp.pics, 0⟩
  owned : SameKey s (AccountView.ownerPtr pp.pics) progId
  size : s.readU64 (pp.pics + ABI.accDataLenOffset) = picHeader + picEntry * count
  key : isPicturesKey (AccountView.keyPtr pp.pics) (AccountView.keyPtr c.drop) progId s = .ok true t
  magic : t.readU64 (AccountView.dataPtr pp.pics + 0) = picsMagic
  loaded : (t.readU8 (AccountView.dataPtr pp.pics + picLoaded)).toUInt64 = count

/-- **A claim's rule on a drop of packs, step by step**: it passed every check `PackChecked` lists. -/
theorem packRule_run {c : ClaimAccounts} {n count : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : packRule c n count progId s = .ok pp s') :
    PackChecked s s' c n count progId pp := by
  unfold packRule at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hc, rfl⟩ := require_ok' h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hn, rfl⟩ := require_ok' h1
  obtain ⟨pics, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hp1, hp2⟩ := nextDistinct_ok h1
  obtain ⟨b, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, hown⟩ := pubkeyEq_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨ho, rfl⟩ := require_ok' h1
  obtain ⟨len, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := dataLen_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hlen, rfl⟩ := require_ok' h1
  obtain ⟨b, t, hk, h⟩ := bind_ok h
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hb, hs1⟩ := require_ok' h1
  subst hb
  subst s1
  dsimp only at h
  obtain ⟨m, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hm, rfl⟩ := require_ok' h1
  obtain ⟨ld, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  obtain ⟨_, s1, h1, h⟩ := bind_ok h
  obtain ⟨hld, rfl⟩ := require_ok' h1
  obtain ⟨rfl, rfl⟩ := pure_ok' h
  exact ⟨by simpa using hc, by simpa using hn, ⟨hp1, hp2⟩, rfl, hown ho, by simpa using hlen, hk,
    by simpa using hm, by simpa using hld⟩

/-- **A claim's rule on a drop of packs changes only the 88 bytes of stack the check of the address
takes.** -/
theorem packRule_frame {c : ClaimAccounts} {n count : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : packRule c n count progId s = .ok pp s') (hsp : 88 ≤ s.stackSp.toNat) :
    TookC s s' 88 :=
  (isPicturesKey_frame (packRule_run h).key hsp).1

/-- **A claim's accounts for its pictures**: on a drop claimed directly, the rule on pictures; on a
drop of packs, the rule on its designs. -/
theorem claimPictures_run {c : ClaimAccounts} {n cards : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : claimPictures c n cards progId s = .ok pp s') :
    (cards = 0 ∧
      pictureRule c n (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId s
        = .ok pp s') ∨
    (cards ≠ 0 ∧
      packRule c n (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 progId s
        = .ok pp s') := by
  unfold claimPictures at h
  obtain ⟨cb, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU8_ok h1
  dsimp only at h
  by_cases hc : (cards == 0) = true
  · rw [if_pos hc] at h
    exact Or.inl ⟨by simpa using hc, h⟩
  · rw [if_neg hc] at h
    exact Or.inr ⟨by simpa using hc, h⟩

/-- It changes only 88 bytes of stack, and on a drop with no pictures and no packs nothing. -/
theorem claimPictures_frame {c : ClaimAccounts} {n cards : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : claimPictures c n cards progId s = .ok pp s') (hsp : 88 ≤ s.stackSp.toNat) :
    TookC s s' 88 ∧
      ((s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0 → cards = 0 ∧ s' = s ∧
        pp = ⟨c.coreProg, c.coreProg, c.coreProg, 0⟩) := by
  rcases claimPictures_run h with ⟨hc, hr⟩ | ⟨hc, hr⟩
  · refine ⟨(pictureRule_frame hr hsp).1, fun h0 => ?_⟩
    rcases pictureRule_run hr with ⟨-, rfl, rfl⟩ | P
    · exact ⟨hc, rfl, rfl⟩
    · exact absurd h0 P.some
  · exact ⟨packRule_frame hr hsp, fun h0 => absurd h0 (packRule_run hr).some⟩

/-- On a drop that is not of pictures, a claim's rule on pictures does nothing: it is a drop of
neither pictures nor packs. -/
theorem claimPictures_none {c : ClaimAccounts} {n cards : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : claimPictures c n cards progId s = .ok pp s')
    (h0 : (s.readU8 (AccountView.dataPtr c.drop + offPictures)).toUInt64 = 0) :
    cards = 0 ∧ s' = s ∧ pp = ⟨c.coreProg, c.coreProg, c.coreProg, 0⟩ := by
  rcases claimPictures_run h with ⟨hc, hr⟩ | ⟨hc, hr⟩
  · rcases pictureRule_run hr with ⟨-, rfl, rfl⟩ | P
    · exact ⟨hc, rfl, rfl⟩
    · exact absurd h0 P.some
  · exact absurd h0 (packRule_run hr).some

/-- A claim's rule on pictures leaves `count` 0, whatever the drop, unless it is a drop of pictures
that is not of packs. -/
theorem claimPictures_count {c : ClaimAccounts} {n cards : UInt64} {progId : Ptr} {pp : Pictures}
    {s s' : SvmState} (h : claimPictures c n cards progId s = .ok pp s') (hc : cards ≠ 0) :
    pp.count = 0 := by
  rcases claimPictures_run h with ⟨hc', -⟩ | ⟨-, hr⟩
  · exact absurd hc' hc
  · rw [(packRule_run hr).same]

end LeanDrop.VerifyPictures
