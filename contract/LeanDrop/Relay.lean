import LeanSVM

/-!
# A relay, for the tests only

A claim on a drop of pictures refuses to be called by another program: it reads the Instructions
sysvar and goes through only if the instruction running is the transaction's own, of the drop's
program. To see that refusal the tests need another program that calls the drop's. This is one: it
calls the program given as its first account with the accounts after it, each as writable and as
signing as the transaction has it, and with its own instruction data, unchanged.

It is no part of the drop's program and nothing is proven of it. `make test` builds it
(`build/relay.so`), and it is never deployed. It takes no account named twice and at most 20.
-/

namespace LeanDrop.Relay

open LeanSVM LeanSVM.CPI

/-- The accounts from the entry at `acc` on, `fuel` of them, each written as an account of the call:
its meta at `metas` and its info at `infos`, with the flags the transaction gave it. -/
def relayLoop (acc metas infos : Ptr) (fuel : UInt64) : SolanaM Unit := do
  if h : fuel = 0 then
    return ()
  else
    AccountView.requireNonDup acc
    let w ← rawLoadU8 (acc + ABI.accIsWritableOffset)
    let sgn ← rawLoadU8 (acc + ABI.accIsSignerOffset)
    writeMeta metas acc w sgn
    writeAccountInfo infos acc
    let next ← AccountView.nextCursor acc
    relayLoop next (metas + 16) (infos + 56) (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← Input.parseIxOnly input
  SolanaM.require (n >= 1 && n <= 21) Err.notEnoughAccountKeys
  -- 40B instruction + 20 × 16B metas + 20 × 56B infos
  let buf ← stackAlloc 1480
  let metas := buf + 40
  let infos := buf + 360
  let first ← AccountView.nextCursor a0
  relayLoop first metas infos (n - 1)
  writeInstruction buf (AccountView.keyPtr a0) metas (n - 1) ix.ptr ix.len
  let rc ← sysInvokeSignedC buf infos (n - 1) 0 0
  SolanaM.require (rc == 0) rc

end LeanDrop.Relay
