import LeanDrop.VerifyReceipts

/-!
# The time to start and the time to stop, verified

A drop can say when claims start and when they stop. `LeanDrop.Program` applies that to a claim with
`windowRule`, which reads the two times from the drop's account and, if there is either, asks Solana's
clock the time and checks it with `windowStep`. `LeanDrop.Verify` is about `windowStep` on its own.
These theorems are about `windowRule` itself, as lean-svm runs it over its machine state `SvmState`,
whose clock is the state's five clock fields, the time being `unixTimestamp`.

* `getClock_run`: asking the time writes only the 40 bytes it is given, changes neither the stack
  pointer, the clock nor the model of the other programs, and, when it answers 0, leaves the time in
  the last 8 of those bytes.
* `windowRule_ok`: if `windowRule d` passes at a state `s`, then the drop whose data is at `d` is open
  at the time of `s`, in the model's sense (`LeanDrop.Math.Open`), its start and stop being the ones
  in its account in `s`. Either it has neither and nothing at all changed; or it has one, 40 bytes of
  stack were taken for the clock, and the time is at or after the start, if there is one, and before
  the stop, if there is one. Whichever it was, nothing changed but those 40 bytes of stack
  (`TookClock`).
* `windowRule_not_started`, `windowRule_stopped`: before the start it refuses with `errNotStarted`, and
  at or after the stop with `errStopped`. `windowRule_succeeds`: while the drop is open it passes. So
  it passes exactly when the drop is open at the clock's time.

* `handBackRule_ok`: a handing back asks the same clock, to see that the drop is over. If
  `handBackRule d` passes at a state `s`, then the drop whose data is at `d` is over at the time of
  `s`, in the model's sense (`LeanDrop.Math.Over`), its count, its cap and its stop being the ones in
  its account in `s`: it is sold out, or it has a stop and the time is at or past it. Nothing changed
  but the 40 bytes of stack the clock was written to. `handBackRule_not_over`: of a drop that is not
  over it refuses, with `errNotOver`. `handBackRule_succeeds`: of one that is, it passes.

The one assumption is that there are 40 bytes of stack to take (for the theorems that run a rule
forward, more than 40: lean-svm's clock refuses to write at address 0).

What a claim reads after the clock is written, it reads from a state whose stack has changed. The
last part of this file is for carrying what is read then back to the state the claim began in:
`OffStackOf`, and what is the same in two states that differ only in some bytes of stack.

## What these do not say

That the time lean-svm's machine gives is the time: `unixTimestamp` is a field of the state, and what
Solana's clock says at a claim is the cluster's to decide. No proof here uses `bv_decide`, nor any
lemma of lean-svm's that does.
-/

namespace LeanDrop.VerifyWindow

open LeanSVM LeanSVM.CPI LeanDrop.Verify LeanDrop.VerifyChecks LeanDrop.VerifyReceipts
open LeanDrop.VerifyNames (readBytes_eq_of_mem_eq ok_bind)

/-- Address arithmetic: sums of addresses read as natural numbers, then `omega`. -/
local macro "aw" : tactic =>
  `(tactic| ((try simp only [UInt64.toNat_add, UInt64.toNat_ofNat]) <;> omega))

/-! ## The clock -/

/-- The clock says the same in `s'` as in `s`: all five of its fields, the time among them. -/
structure SameClock (s s' : SvmState) : Prop where
  slot : s'.slot = s.slot
  epochStart : s'.epochStartTimestamp = s.epochStartTimestamp
  epoch : s'.epoch = s.epoch
  leaderEpoch : s'.leaderScheduleEpoch = s.leaderScheduleEpoch
  time : s'.unixTimestamp = s.unixTimestamp

theorem SameClock.refl (s : SvmState) : SameClock s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameClock.trans {s s1 s2 : SvmState} (h1 : SameClock s s1) (h2 : SameClock s1 s2) :
    SameClock s s2 :=
  ⟨h2.slot.trans h1.slot, h2.epochStart.trans h1.epochStart, h2.epoch.trans h1.epoch,
    h2.leaderEpoch.trans h1.leaderEpoch, h2.time.trans h1.time⟩

/-- Writing a word to memory writes only its 8 bytes, and nothing of the clock. -/
theorem writeU64_touch (s : SvmState) (a v : UInt64) {lo hi : Nat} (h1 : lo ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ hi) (h3 : hi ≤ 2 ^ 64) :
    Touch s (s.writeU64 a v) lo hi ∧ SameClock s (s.writeU64 a v) :=
  ⟨⟨rfl, rfl, fun x hx => writeU64_frame _ _ _ _ (by omega) (by omega)⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **Asking the time.** `getClock p`, given 40 bytes at `p` that do not wrap around `2^64`, writes
only those 40 bytes; the stack pointer, the clock and the model of the other programs are as they
were; and if it answers 0, the 8 bytes at `p + 32` are left holding the time. -/
theorem getClock_run {p rc : UInt64} {s s' : SvmState} (h : getClock p s = .ok rc s')
    (hp : p.toNat + 40 ≤ 2 ^ 64) :
    Touch s s' p.toNat (p.toNat + 40) ∧ SameClock s s' ∧
    (rc = 0 → s'.readU64 (p + 32) = s.unixTimestamp) := by
  unfold getClock sysGetClock at h
  split at h
  · injection h with h1 h2
    subst h1; subst h2
    exact ⟨⟨rfl, rfl, fun _ _ => rfl⟩, SameClock.refl _, fun h0 => absurd h0 (by decide)⟩
  · dsimp only at h
    injection h with _ h2
    subst h2
    obtain ⟨T1, C1⟩ := writeU64_touch s p s.slot (lo := p.toNat) (hi := p.toNat + 40)
      (by omega) (by omega) hp
    obtain ⟨T2, C2⟩ := writeU64_touch (s.writeU64 p s.slot) (p + 8) s.epochStartTimestamp
      (lo := p.toNat) (hi := p.toNat + 40) (by aw) (by aw) hp
    obtain ⟨T3, C3⟩ := writeU64_touch ((s.writeU64 p s.slot).writeU64 (p + 8) s.epochStartTimestamp)
      (p + 16) s.epoch (lo := p.toNat) (hi := p.toNat + 40) (by aw) (by aw) hp
    obtain ⟨T4, C4⟩ := writeU64_touch
      (((s.writeU64 p s.slot).writeU64 (p + 8) s.epochStartTimestamp).writeU64 (p + 16) s.epoch)
      (p + 24) s.leaderScheduleEpoch (lo := p.toNat) (hi := p.toNat + 40) (by aw) (by aw) hp
    obtain ⟨T5, C5⟩ := writeU64_touch
      ((((s.writeU64 p s.slot).writeU64 (p + 8) s.epochStartTimestamp).writeU64 (p + 16)
        s.epoch).writeU64 (p + 24) s.leaderScheduleEpoch)
      (p + 32) s.unixTimestamp (lo := p.toNat) (hi := p.toNat + 40) (by aw) (by aw) hp
    exact ⟨(((T1.trans T2).trans T3).trans T4).trans T5,
      (((C1.trans C2).trans C3).trans C4).trans C5, fun _ => readU64_writeU64 _ _ _ (by aw)⟩

/-- Taking stack changes nothing of the clock. -/
theorem stackAlloc_clock {size p : UInt64} {s s' : SvmState} (h : stackAlloc size s = .ok p s') :
    SameClock s s' := by
  unfold stackAlloc rawStackAlloc at h
  cases h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The rule -/

/-- From `s` to `s'` no more than the 40 bytes of stack below the stack pointer were taken, and
nothing but they changed: not the rest of memory, not the clock, and not the model of the other
programs. -/
structure TookClock (s s' : SvmState) : Prop where
  /-- the stack pointer went down, by 40 at most -/
  sp_le : s'.stackSp.toNat ≤ s.stackSp.toNat
  sp_ge : s.stackSp.toNat ≤ s'.stackSp.toNat + 40
  handler : s'.cpiHandler = s.cpiHandler
  clock : SameClock s s'
  frame : ∀ x : UInt64, (x.toNat < s.stackSp.toNat - 40 ∨ s.stackSp.toNat ≤ x.toNat) →
    s'.mem x = s.mem x

theorem TookClock.refl (s : SvmState) : TookClock s s :=
  ⟨Nat.le_refl _, by omega, rfl, SameClock.refl _, fun _ _ => rfl⟩

/-- `windowRule`, step by step. Either the drop has no start and no stop, and nothing changed; or it
has one, 40 bytes of stack were taken, the clock was asked, and `windowStep` passed on the drop's two
times and the time of the state the rule began in. -/
theorem windowRule_run {d : Ptr} {u : Unit} {s s' : SvmState} (h : windowRule d s = .ok u s')
    (hsp : 40 ≤ s.stackSp.toNat) :
    (s.readU64 (d + offStart) = 0 ∧ s.readU64 (d + offStop) = 0 ∧ s' = s) ∨
    ((s.readU64 (d + offStart) ≠ 0 ∨ s.readU64 (d + offStop) ≠ 0) ∧
      s'.stackSp.toNat + 40 = s.stackSp.toNat ∧ TookClock s s' ∧
      windowStep (s.readU64 (d + offStart)) (s.readU64 (d + offStop)) s.unixTimestamp s'
        = .ok () s') := by
  unfold windowRule at h
  obtain ⟨start, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨stop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  by_cases hc : (s.readU64 (d + offStart) != 0 || s.readU64 (d + offStop) != 0) = true
  · rw [ite_eq_left hc] at h
    obtain ⟨clock, s1, ha, h⟩ := bind_ok h
    obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 40) ha (by decide) rfl hsp
    have C1 := stackAlloc_clock ha
    clear ha
    have hlt := s.stackSp.toNat_lt
    obtain ⟨rc, s2, hclk, h⟩ := bind_ok h
    obtain ⟨T, C2, hnow⟩ := getClock_run hclk (by omega)
    clear hclk
    obtain ⟨_, s3, hreq, h⟩ := bind_ok h
    obtain ⟨hrc, rfl⟩ := require_ok' hreq
    obtain ⟨now, s3, hl, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := loadU64_ok hl
    clear hl hreq
    rw [hnow (by simpa using hrc), C1.time] at h
    have hsame := (windowStep_ok _ _ _ _ _ h).2.2.2
    subst hsame
    refine Or.inr ⟨by simpa using hc, by rw [T.sp, hsp1]; exact hb, ?_, h⟩
    exact ⟨by rw [T.sp, hsp1]; omega, by rw [T.sp, hsp1]; omega, T.handler.trans hh1, C1.trans C2,
      fun x hx => (T.frame x (by omega)).trans (by rw [hmem1])⟩
  · rw [ite_eq_right hc] at h
    obtain ⟨-, rfl⟩ := pure_ok' h
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
    exact Or.inl ⟨hc.1, hc.2, rfl⟩

/-- **The time, as a claim checks it.** If `windowRule d` passes at a state `s`, then the drop whose
data is at `d` is open at the time of `s`: `start` and `stop` being the two times in its account, and
the time being `s.unixTimestamp`, `LeanDrop.Math.Open` holds of them as unbounded numbers. And one of
two things happened. The drop has no start and no stop, the clock was not asked, and nothing changed.
Or it has one of them, 40 bytes of stack were taken for the clock, and the time is at or after the
start, if there is a start, and before the stop, if there is a stop. Either way nothing changed but
the 40 bytes of stack below the stack pointer (`TookClock`): the stack pointer went down by 40 at
most, and the rest of memory, the clock and the model of the other programs are as they were.

The hypothesis: there are 40 bytes of stack to take. Nothing is assumed of where the drop's account
is: its two times are read before the clock is written. -/
theorem windowRule_ok {d : Ptr} {s s' : SvmState} (h : windowRule d s = .ok () s')
    (hsp : 40 ≤ s.stackSp.toNat) :
    let start := s.readU64 (d + offStart)
    let stop := s.readU64 (d + offStop)
    Math.Open start.toNat stop.toNat s.unixTimestamp.toNat ∧
    ((start = 0 ∧ stop = 0 ∧ s' = s) ∨
      ((start ≠ 0 ∨ stop ≠ 0) ∧ s'.stackSp.toNat + 40 = s.stackSp.toNat ∧
        (start = 0 ∨ start.toNat ≤ s.unixTimestamp.toNat) ∧
        (stop = 0 ∨ s.unixTimestamp.toNat < stop.toNat))) ∧
    TookClock s s' := by
  intro start stop
  rcases windowRule_run h hsp with ⟨h1, h2, hs⟩ | ⟨hne, hsp', T, hstep⟩
  · obtain rfl := hs.symm
    refine ⟨?_, Or.inl ⟨h1, h2, rfl⟩, TookClock.refl _⟩
    show Math.Open (s.readU64 (d + offStart)).toNat (s.readU64 (d + offStop)).toNat _
    rw [h1, h2]
    exact Math.open_always _
  · obtain ⟨hopen, hs1, hs2, -⟩ := windowStep_ok _ _ _ _ _ hstep
    exact ⟨hopen, Or.inr ⟨hne, hsp', hs1, hs2⟩, T⟩

/-! ## The rule, run forward

The theorems above are about a rule that passed. These say what the rule does: on a drop with a start
or a stop it is `windowStep` on the drop's two times and the clock's, so it refuses exactly the claims
that function refuses, with the same errors, and passes the others. They assume more than 40 bytes of
stack: with exactly 40 the clock would be written at address 0, which lean-svm's clock refuses. -/

/-- On a drop with a start or a stop, `windowRule` is `windowStep` on the drop's two times and the
time of the state it began in, run after 40 bytes of stack were taken and the clock written there. -/
theorem windowRule_eq {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hne : s.readU64 (d + offStart) ≠ 0 ∨ s.readU64 (d + offStop) ≠ 0) :
    ∃ t, TookClock s t ∧ windowRule d s =
      windowStep (s.readU64 (d + offStart)) (s.readU64 (d + offStop)) s.unixTimestamp t := by
  have hc : (s.readU64 (d + offStart) != 0 || s.readU64 (d + offStop) != 0) = true := by
    simpa using hne
  obtain ⟨clock, s1, ha⟩ : ∃ p s1, stackAlloc 40 s = .ok p s1 := ⟨_, _, rfl⟩
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 40) ha (by decide) rfl (by omega)
  have C1 := stackAlloc_clock ha
  have hlt := s.stackSp.toNat_lt
  have hclock : (clock == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    rw [h0] at hb
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨s2, hclk⟩ : ∃ s2, getClock clock s1 = .ok 0 s2 := by
    unfold getClock sysGetClock
    rw [hclock]
    exact ⟨_, rfl⟩
  obtain ⟨T, C2, hnow⟩ := getClock_run hclk (by omega)
  refine ⟨s2, ⟨by rw [T.sp, hsp1]; omega, by rw [T.sp, hsp1]; omega, T.handler.trans hh1,
    C1.trans C2, fun x hx => (T.frame x (by omega)).trans (by rw [hmem1])⟩, ?_⟩
  unfold windowRule
  refine ok_bind (show loadU64 d offStart s = .ok (s.readU64 (d + offStart)) s from rfl) ?_
  refine ok_bind (show loadU64 d offStop s = .ok (s.readU64 (d + offStop)) s from rfl) ?_
  rw [ite_eq_left hc]
  refine ok_bind ha ?_
  refine ok_bind hclk ?_
  refine ok_bind (show SolanaM.require ((0 : UInt64) == 0) Err.unsupportedSysvar s2 = .ok () s2
    from rfl) ?_
  refine ok_bind (show loadU64 clock 32 s2 = .ok (s2.readU64 (clock + 32)) s2 from rfl) ?_
  rw [hnow rfl, C1.time]

/-- **A claim before the drop's start is refused**, with `errNotStarted`. -/
theorem windowRule_not_started {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hearly : s.unixTimestamp.toNat < (s.readU64 (d + offStart)).toNat) :
    ∃ t, windowRule d s = .err errNotStarted t := by
  have h0 : s.readU64 (d + offStart) ≠ 0 := fun hz => by
    rw [hz] at hearly; exact Nat.not_lt_zero _ hearly
  obtain ⟨t, -, he⟩ := windowRule_eq hsp (Or.inl h0)
  exact ⟨t, he.trans (windowStep_not_started _ _ _ _ hearly)⟩

/-- **A claim at or after the drop's stop is refused**, with `errStopped`, on a drop that has
started. -/
theorem windowRule_stopped {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hstart : s.readU64 (d + offStart) = 0 ∨
      (s.readU64 (d + offStart)).toNat ≤ s.unixTimestamp.toNat)
    (h0 : s.readU64 (d + offStop) ≠ 0)
    (hlate : (s.readU64 (d + offStop)).toNat ≤ s.unixTimestamp.toNat) :
    ∃ t, windowRule d s = .err errStopped t := by
  obtain ⟨t, -, he⟩ := windowRule_eq hsp (Or.inr h0)
  exact ⟨t, he.trans (windowStep_stopped _ _ _ _ hstart h0 hlate)⟩

/-- **A claim while the drop is open passes the rule**: the converse of `windowRule_ok`. So the rule
passes exactly when the drop is open at the clock's time. -/
theorem windowRule_succeeds {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hopen : Math.Open (s.readU64 (d + offStart)).toNat (s.readU64 (d + offStop)).toNat
      s.unixTimestamp.toNat) :
    ∃ t, windowRule d s = .ok () t ∧ TookClock s t := by
  by_cases hc : (s.readU64 (d + offStart) != 0 || s.readU64 (d + offStop) != 0) = true
  · obtain ⟨t, T, he⟩ := windowRule_eq hsp (by simpa using hc)
    exact ⟨t, he.trans (windowStep_succeeds _ _ _ _ (hopen.1.imp (toNat_eq_zero_iff _).mp id)
      (hopen.2.imp (toNat_eq_zero_iff _).mp id)), T⟩
  · refine ⟨s, ?_, TookClock.refl _⟩
    unfold windowRule
    refine ok_bind (show loadU64 d offStart s = .ok (s.readU64 (d + offStart)) s from rfl) ?_
    refine ok_bind (show loadU64 d offStop s = .ok (s.readU64 (d + offStop)) s from rfl) ?_
    rw [ite_eq_right hc]
    rfl

/-! ## Whether a drop is over

A handing back asks the clock too, and always: `handBackRule` reads the drop's count, its cap and its
stop, takes 40 bytes of stack for the clock, and checks the three and the time with `handBackStep`. -/

/-- `handBackRule`, step by step: 40 bytes of stack were taken, the clock was asked, and
`handBackStep` passed on the drop's count, its cap and its stop and the time of the state the rule
began in. -/
theorem handBackRule_run {d : Ptr} {u : Unit} {s s' : SvmState} (h : handBackRule d s = .ok u s')
    (hsp : 40 ≤ s.stackSp.toNat) :
    s'.stackSp.toNat + 40 = s.stackSp.toNat ∧ TookClock s s' ∧
    handBackStep (s.readU64 (d + offMinted)) (s.readU64 (d + offCap)) (s.readU64 (d + offStop))
      s.unixTimestamp s' = .ok () s' := by
  unfold handBackRule at h
  obtain ⟨minted, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨cap, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  obtain ⟨stop, s1, h1, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok h1
  clear h1
  obtain ⟨clock, s1, ha, h⟩ := bind_ok h
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 40) ha (by decide) rfl hsp
  have C1 := stackAlloc_clock ha
  clear ha
  have hlt := s.stackSp.toNat_lt
  obtain ⟨rc, s2, hclk, h⟩ := bind_ok h
  obtain ⟨T, C2, hnow⟩ := getClock_run hclk (by omega)
  clear hclk
  obtain ⟨_, s3, hreq, h⟩ := bind_ok h
  obtain ⟨hrc, rfl⟩ := require_ok' hreq
  obtain ⟨now, s3, hl, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := loadU64_ok hl
  clear hl hreq
  rw [hnow (by simpa using hrc), C1.time] at h
  have hsame := (handBackStep_ok _ _ _ _ _ _ h).2.2
  subst hsame
  exact ⟨by rw [T.sp, hsp1]; exact hb,
    ⟨by rw [T.sp, hsp1]; omega, by rw [T.sp, hsp1]; omega, T.handler.trans hh1, C1.trans C2,
      fun x hx => (T.frame x (by omega)).trans (by rw [hmem1])⟩, h⟩

/-- **Whether a drop is over, as a handing back checks it.** If `handBackRule d` passes at a state
`s`, then the drop whose data is at `d` is over at the time of `s`: `minted`, `cap` and `stop` being
the count, the cap and the stop in its account, and the time being `s.unixTimestamp`,
`LeanDrop.Math.Over` holds of them as unbounded numbers. That is: the drop is sold out, or it has a
stop and the time is at or past it. And nothing changed but the 40 bytes of stack below the stack
pointer, which were taken for the clock (`TookClock`): the rest of memory, the clock and the model of
the other programs are as they were.

The hypothesis: there are 40 bytes of stack to take. Nothing is assumed of where the drop's account
is: its count, its cap and its stop are read before the clock is written. -/
theorem handBackRule_ok {d : Ptr} {s s' : SvmState} (h : handBackRule d s = .ok () s')
    (hsp : 40 ≤ s.stackSp.toNat) :
    let minted := s.readU64 (d + offMinted)
    let cap := s.readU64 (d + offCap)
    let stop := s.readU64 (d + offStop)
    Math.Over minted.toNat cap.toNat stop.toNat s.unixTimestamp.toNat ∧
    (minted = cap ∨ (stop ≠ 0 ∧ stop.toNat ≤ s.unixTimestamp.toNat)) ∧
    s'.stackSp.toNat + 40 = s.stackSp.toNat ∧ TookClock s s' := by
  intro minted cap stop
  obtain ⟨hsp', T, hstep⟩ := handBackRule_run h hsp
  obtain ⟨hover, hcond, -⟩ := handBackStep_ok _ _ _ _ _ _ hstep
  exact ⟨hover, hcond, hsp', T⟩

/-- `handBackRule` is `handBackStep` on the drop's count, its cap and its stop and the time of the
state it began in, run after 40 bytes of stack were taken and the clock written there. -/
theorem handBackRule_eq {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat) :
    ∃ t, TookClock s t ∧ handBackRule d s =
      handBackStep (s.readU64 (d + offMinted)) (s.readU64 (d + offCap)) (s.readU64 (d + offStop))
        s.unixTimestamp t := by
  obtain ⟨clock, s1, ha⟩ : ∃ p s1, stackAlloc 40 s = .ok p s1 := ⟨_, _, rfl⟩
  obtain ⟨hb, hsp1, hmem1, hh1⟩ := stackAlloc_ok (k := 40) ha (by decide) rfl (by omega)
  have C1 := stackAlloc_clock ha
  have hlt := s.stackSp.toNat_lt
  have hclock : (clock == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    rw [h0] at hb
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨s2, hclk⟩ : ∃ s2, getClock clock s1 = .ok 0 s2 := by
    unfold getClock sysGetClock
    rw [hclock]
    exact ⟨_, rfl⟩
  obtain ⟨T, C2, hnow⟩ := getClock_run hclk (by omega)
  refine ⟨s2, ⟨by rw [T.sp, hsp1]; omega, by rw [T.sp, hsp1]; omega, T.handler.trans hh1,
    C1.trans C2, fun x hx => (T.frame x (by omega)).trans (by rw [hmem1])⟩, ?_⟩
  unfold handBackRule
  refine ok_bind (show loadU64 d offMinted s = .ok (s.readU64 (d + offMinted)) s from rfl) ?_
  refine ok_bind (show loadU64 d offCap s = .ok (s.readU64 (d + offCap)) s from rfl) ?_
  refine ok_bind (show loadU64 d offStop s = .ok (s.readU64 (d + offStop)) s from rfl) ?_
  refine ok_bind ha ?_
  refine ok_bind hclk ?_
  refine ok_bind (show SolanaM.require ((0 : UInt64) == 0) Err.unsupportedSysvar s2 = .ok () s2
    from rfl) ?_
  refine ok_bind (show loadU64 clock 32 s2 = .ok (s2.readU64 (clock + 32)) s2 from rfl) ?_
  rw [hnow rfl, C1.time]

/-- **A handing back of a drop that is not over is refused**, with `errNotOver`: one that is not
sold out, and has no stop or has not reached it. -/
theorem handBackRule_not_over {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hm : s.readU64 (d + offMinted) ≠ s.readU64 (d + offCap))
    (hs : s.readU64 (d + offStop) = 0 ∨
      s.unixTimestamp.toNat < (s.readU64 (d + offStop)).toNat) :
    ∃ t, handBackRule d s = .err errNotOver t := by
  obtain ⟨t, -, he⟩ := handBackRule_eq (d := d) hsp
  exact ⟨t, he.trans (handBackStep_not_over _ _ _ _ _ hm hs)⟩

/-- **A handing back of a drop that is over passes the rule**: the converse of `handBackRule_ok`. So
the rule passes exactly when the drop is over at the clock's time. -/
theorem handBackRule_succeeds {d : Ptr} {s : SvmState} (hsp : 40 < s.stackSp.toNat)
    (hover : Math.Over (s.readU64 (d + offMinted)).toNat (s.readU64 (d + offCap)).toNat
      (s.readU64 (d + offStop)).toNat s.unixTimestamp.toNat) :
    ∃ t, handBackRule d s = .ok () t ∧ TookClock s t := by
  obtain ⟨t, T, he⟩ := handBackRule_eq (d := d) hsp
  exact ⟨t, he.trans ((handBackStep_succeeds_iff _ _ _ _ _).mpr hover), T⟩

/-! ## What is read after the clock is written

A claim checks the time before it reads the limit per wallet and checks the buyer's receipt, so those
are read from a state in which 40 bytes of stack have changed. What follows carries what is read then
back to the state the claim began in, given that it is not in the stack. (Between the two a claim now
checks its allowlist, which takes stack of its own; `LeanDrop.VerifyAllowlist` has what follows for
any number of bytes, and that is what the theorems about a claim use.) -/

/-- The `k` bytes at `p` do not wrap around `2^64`, and are none of the `n` bytes of stack below the
stack pointer. (`OffStack` is this with `n = 112`.) -/
def OffStackOf (s : SvmState) (n : Nat) (p : Ptr) (k : Nat) : Prop :=
  p.toNat + k ≤ 2 ^ 64 ∧ (p.toNat + k ≤ s.stackSp.toNat - n ∨ s.stackSp.toNat ≤ p.toNat)

theorem offStack_iff (s : SvmState) (p : Ptr) (k : Nat) : OffStack s p k ↔ OffStackOf s 112 p k :=
  Iff.rfl

/-- Fewer bytes of stack, and fewer bytes off it. -/
theorem OffStackOf.mono {s : SvmState} {n m : Nat} {p : Ptr} {k j : Nat} (h : OffStackOf s n p k)
    (hm : m ≤ n) (hj : j ≤ k) : OffStackOf s m p j := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, by omega⟩

/-- The same, of part of the `k` bytes: the `j` bytes at `p + i`. -/
theorem OffStackOf.part {s : SvmState} {n : Nat} {p : Ptr} {k : Nat} (h : OffStackOf s n p k)
    (i : UInt64) (j : Nat) (hij : i.toNat + j ≤ k) (hj : 0 < j := by decide) :
    OffStackOf s n (p + i) j := by
  obtain ⟨h1, h2⟩ := h
  have e : (p + i).toNat = p.toNat + i.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by omega⟩

/-- What is off the 152 bytes of stack that the clock (40) and the check of a receipt's address (112)
take between them is off those 112, wherever in the 152 they are. -/
theorem OffStackOf.after_clock {s t : SvmState} {p : Ptr} {k : Nat} (h : OffStackOf s 152 p k)
    (T : TookClock s t) : OffStack t p k := by
  obtain ⟨h1, h2⟩ := h
  have := T.sp_le
  have := T.sp_ge
  exact ⟨h1, by omega⟩

/-- Bytes off the 40 bytes of stack the clock is written to are the same after. -/
theorem TookClock.mem {s t : SvmState} (T : TookClock s t) {n : Nat} {p : Ptr} {k : Nat}
    (h : OffStackOf s n p k) (hn : 40 ≤ n) (x : UInt64) (h1 : p.toNat ≤ x.toNat)
    (h2 : x.toNat < p.toNat + k) : t.mem x = s.mem x :=
  T.frame x (by have := h.2; omega)

theorem TookClock.readU8 {s t : SvmState} (T : TookClock s t) {n : Nat} {p : Ptr}
    (h : OffStackOf s n p 1) (hn : 40 ≤ n) : t.readU8 p = s.readU8 p :=
  T.mem h hn p (Nat.le_refl _) (by omega)

theorem TookClock.readU32 {s t : SvmState} (T : TookClock s t) {n : Nat} {p : Ptr}
    (h : OffStackOf s n p 4) (hn : 40 ≤ n) : t.readU32 p = s.readU32 p :=
  readU32_congr h.1 fun x h1 h2 => T.mem h hn x h1 h2

theorem TookClock.readU64 {s t : SvmState} (T : TookClock s t) {n : Nat} {p : Ptr}
    (h : OffStackOf s n p 8) (hn : 40 ≤ n) : t.readU64 p = s.readU64 p :=
  readU64_congr h.1 fun x h1 h2 => T.mem h hn x h1 h2

theorem TookClock.readBytes {s t : SvmState} (T : TookClock s t) {n : Nat} {p : Ptr} {k : Nat}
    (h : OffStackOf s n p k) (hn : 40 ≤ n) : t.readBytes p k = s.readBytes p k :=
  readBytes_eq_of_mem_eq h.1 fun x h1 h2 => T.mem h hn x h1 h2

/-- Two addresses that are the same after the clock is written were the same before. -/
theorem TookClock.sameKey {s t : SvmState} (T : TookClock s t) {n : Nat} {p q : Ptr}
    (hp : OffStackOf s n p 32) (hq : OffStackOf s n q 32) (hn : 40 ≤ n) (h : SameKey t p q) :
    SameKey s p q := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have p0 := T.readU64 (hp.mono (Nat.le_refl _) (by omega : 8 ≤ 32)) hn
  have q0 := T.readU64 (hq.mono (Nat.le_refl _) (by omega : 8 ≤ 32)) hn
  have p1 := T.readU64 (hp.part 8 8 (by decide)) hn
  have q1 := T.readU64 (hq.part 8 8 (by decide)) hn
  have p2 := T.readU64 (hp.part 16 8 (by decide)) hn
  have q2 := T.readU64 (hq.part 16 8 (by decide)) hn
  have p3 := T.readU64 (hp.part 24 8 (by decide)) hn
  have q3 := T.readU64 (hq.part 24 8 (by decide)) hn
  exact ⟨by rw [← p0, ← q0]; exact h0, by rw [← p1, ← q1]; exact h1, by rw [← p2, ← q2]; exact h2,
    by rw [← p3, ← q3]; exact h3⟩

/-- The entry that follows `A` is found from `A`'s own 88 bytes, so it is the same one after the
clock is written. -/
theorem TookClock.follows {s t : SvmState} (T : TookClock s t) {n : Nat} {A N : AccountView}
    (hA : OffStackOf s n A 88) (hn : 40 ≤ n) : Follows t A N ↔ Follows s A N := by
  have e0 : t.mem A = s.mem A := T.mem hA hn A (Nat.le_refl _) (by omega)
  have e1 : t.readU64 (A + ABI.accDataLenOffset) = s.readU64 (A + ABI.accDataLenOffset) :=
    T.readU64 (hA.part 80 8 (by decide)) hn
  unfold Follows
  rw [AccountView.nextCursor_exact, AccountView.nextCursor_exact, e0, e1]
  constructor
  · intro h
    injection h with h1 _
    rw [h1]
  · intro h
    injection h with h1 _
    rw [h1]

/-- A receipt that passes its checks after the clock is written is one that would have passed them
before: its entry (88 bytes and the 8 of its data), the buyer's address, the drop's and the program's
are none of them in the stack. -/
theorem ReceiptChecked.before_clock {s t : SvmState} (T : TookClock s t) {n : Nat}
    {receipt buyer drop : AccountView} {progId : Ptr} {count : UInt64}
    (hr : OffStackOf s n receipt 96) (hb : OffStackOf s n (AccountView.keyPtr buyer) 32)
    (hd : OffStackOf s n (AccountView.keyPtr drop) 16) (hp : OffStackOf s n progId 32)
    (hn : 40 ≤ n) (h : ReceiptChecked t receipt buyer drop progId count) :
    ReceiptChecked s receipt buyer drop progId count := by
  obtain ⟨hw, ho, hsz, hc, ha⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e := T.readU8 (hr.part ABI.accIsWritableOffset 1 (by decide)) hn
    unfold Writable at hw ⊢
    rwa [e] at hw
  · exact T.sameKey (hr.part ABI.accOwnerOffset 32 (by decide)) hp hn ho
  · rw [← T.readU64 (hr.part ABI.accDataLenOffset 8 (by decide)) hn]; exact hsz
  · have e : t.readU64 (AccountView.dataPtr receipt) = s.readU64 (AccountView.dataPtr receipt) :=
      T.readU64 (hr.part ABI.accDataOffset 8 (by decide)) hn
    rw [← e]; exact hc
  · have e : t.readBytes (AccountView.keyPtr receipt) 32 = s.readBytes (AccountView.keyPtr receipt) 32 :=
      T.readBytes (hr.part ABI.accKeyOffset 32 (by decide)) hn
    rw [← e, ← T.readBytes hb hn, ← T.readBytes hd hn, ← T.readBytes hp hn]
    exact ha

end LeanDrop.VerifyWindow
