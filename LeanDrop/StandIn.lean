import LeanSVM

/-!
# A stand-in for Metaplex Core, for the tests only

A claim does not take Core's word for the NFT it asked for: it reads the account back
(`LeanDrop.checkMinted`). The real Core always makes the NFT it was asked for, so beside the real Core
that check never refuses anything, and whether the compiled program refuses what it should cannot be
seen. This is a program to put at Core's address in the tests' runtime in its place: it says yes to
whatever it is asked and makes, at the first account it is given, an account of its own holding
whatever bytes the test left for it in the second account's data. With no bytes left for it, it says
yes and does nothing.

It is no part of the drop's program and nothing is proven of it. `make test` builds it
(`build/core_stand_in.so`), and it is never deployed.

Given the accounts a claim hands Core (the new asset, the collection, the authority, the payer, …):
the bytes to put in the asset's account are the collection account's data, all of it. The payer pays
for the account, generously, since what is tried here is the claim's check and not the rent.
-/

namespace LeanDrop.StandIn

open LeanSVM LeanSVM.CPI

/-- The System program's `CreateAccount`: `to` becomes an account of `space` bytes of the program at
`owner`, with `lamports` from `payer`. Both sign, which a claim's buyer and new asset do. -/
@[noinline] def createAccount (sysProg payer to : AccountView) (lamports space : UInt64) (owner : Ptr) :
    SolanaM Unit := do
  let buf ← stackAlloc 240
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) owner
  writeMeta metas        payer 1 1
  writeMeta (metas + 16) to    1 1
  writeAccountInfo infos        payer
  writeAccountInfo (infos + 56) to
  writeInstruction buf (AccountView.keyPtr sysProg) metas 2 data 52
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, _, progId) ← Input.parseIxOnly input
  SolanaM.require (n == 8) Err.notEnoughAccountKeys
  -- as a claim names them to Core: the asset, the collection, the authority, the payer, the payer
  -- again (eight bytes), Core, the System program
  let asset := a0
  let collection ← AccountView.nextCursor asset
  let auth ← AccountView.nextCursor collection
  let payer ← AccountView.nextCursor auth
  let again ← AccountView.nextCursor payer
  let core ← AccountView.nextCursor again
  let sysProg ← AccountView.nextCursor core
  let space ← AccountView.dataLen collection
  if space != 0 then
    createAccount sysProg payer asset ((space + 128) * 10000) space progId
    memcpy (AccountView.dataPtr asset) (AccountView.dataPtr collection) space

end LeanDrop.StandIn
