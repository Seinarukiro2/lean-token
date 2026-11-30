/-
  InitializeMultisig (2) and InitializeMultisig2 (19)

  InitializeMultisig: multisig, rent sysvar, signers. InitializeMultisig2: multisig,
  signers. Data: `m : u8`, the number of signatures required.
-/
import LeanToken.State

open LeanSVM

namespace LeanToken.InitializeMultisig

open Layout

abbrev discriminator  : UInt8 := 2
abbrev discriminator2 : UInt8 := 19

/-- Copy the keys of the `count` entries from `cursor` on into consecutive slots
    from `slot` on. `first` is the first serialized account, from which duplicate
    entries are resolved. -/
def copySigners (first : AccountView) (cursor slot : Ptr) (count : UInt64) : SolanaM Unit := do
  if h : count = 0 then
    return
  else
    let marker ← loadU8 cursor ABI.accDupOffset
    let signer ←
      if marker == ABI.nonDupMarker then pure cursor
      else skipEntries first marker.toUInt64
    copyKey slot (AccountView.keyPtr signer)
    copySigners first (← nextEntry cursor) (slot + ABI.pubkeySize) (count - 1)
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- `skipped` accounts precede the signers; the caller has checked there are that
    many, and that the data holds `m`. -/
@[inline] def process (input : Ptr) (ix : Ptr) (rent : RentSource) (skipped : UInt64) :
    SolanaM Unit := do
  let multisig := Input.firstAccount input
  let dataLen ← AccountView.dataLen multisig
  let minimum ← rentExemptMinimum dataLen rent
  SolanaM.require (dataLen == Multisig.size) Err.invalidAccountData
  let initialized ← loadU8 (fieldPtr multisig Multisig.isInitialized) 0
  if initialized != 0 then
    SolanaM.require (initialized == 1) Err.invalidAccountData
    SolanaM.fail TokenError.alreadyInUse
  SolanaM.require ((← AccountView.lamports multisig) >= minimum) TokenError.notRentExempt
  let required ← loadU8 ix 9
  let count := (← Input.numAccounts input) - skipped
  SolanaM.require (1 <= count && count <= Multisig.maxSigners)
    TokenError.invalidNumberOfProvidedSigners
  SolanaM.require (1 <= required && required.toUInt64 <= Multisig.maxSigners)
    TokenError.invalidNumberOfRequiredSigners
  storeU8 (fieldPtr multisig Multisig.required) 0 required
  storeU8 (fieldPtr multisig Multisig.count) 0 count.toUInt8
  let cursor ← skipEntries multisig skipped
  copySigners multisig cursor (fieldPtr multisig Multisig.signers) count
  storeU8 (fieldPtr multisig Multisig.isInitialized) 0 1

end LeanToken.InitializeMultisig
