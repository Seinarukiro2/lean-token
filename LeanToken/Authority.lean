import LeanToken.Core

open LeanSVM

namespace LeanToken.Authority

open Layout

/-- The entries after the authority: candidate multisig signers. -/
structure Signers where
  /-- First serialized account, from which duplicate entries are resolved. -/
  first  : AccountView
  cursor : Ptr
  count  : UInt64

@[inline] def ownedByToken2022 (acc : AccountView) : SolanaM Bool := do
  let owner := AccountView.ownerPtr acc
  if (← loadU64 owner 0)  != Token2022Id.limb0 then return false
  if (← loadU64 owner 8)  != Token2022Id.limb1 then return false
  if (← loadU64 owner 16) != Token2022Id.limb2 then return false
  return (← loadU64 owner 24) == Token2022Id.limb3

/-- Mark in `matched` every unmatched registered key equal to the signer's, starting
    at `slot` (guarded by `bit`). A signer that matches must have signed. -/
def matchSigner (signer : AccountView) (slot : Ptr) (bit count matched : UInt64) :
    SolanaM UInt64 := do
  if h : count = 0 then
    return matched
  else
    let mut matched := matched
    if matched &&& bit == 0 then
      if ← keyEq slot (AccountView.keyPtr signer) then
        SolanaM.require (← AccountView.isSigner signer) Err.missingRequiredSignature
        matched := matched ||| bit
    matchSigner signer (slot + ABI.pubkeySize) (bit <<< 1) (count - 1) matched
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

def matchSigners (multisig : AccountView) (slots : UInt64) (first : AccountView)
    (cursor : Ptr) (count matched : UInt64) : SolanaM UInt64 := do
  if h : count = 0 then
    return matched
  else
    let marker ← loadU8 cursor ABI.accDupOffset
    let signer ←
      if marker == ABI.nonDupMarker then pure cursor
      else skipEntries first marker.toUInt64
    let matched ← matchSigner signer (fieldPtr multisig Multisig.signers) 1 slots matched
    matchSigners multisig slots first (← nextEntry cursor) (count - 1) matched
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- Population count, clearing the lowest set bit per step. -/
def countBits (bits fuel acc : UInt64) : SolanaM UInt64 := do
  if h : fuel = 0 then
    return acc
  else if bits == 0 then
    return acc
  else
    countBits (bits &&& (bits - 1)) (fuel - 1) (acc + 1)
termination_by fuel.toNat
decreasing_by exact UInt64.toNat_pred_lt h

@[noinline] def requireMultisig (multisig : AccountView) (signers : Signers) : SolanaM Unit := do
  let initialized ← loadU8 (fieldPtr multisig Multisig.isInitialized) 0
  SolanaM.require (initialized <= 1) Err.invalidAccountData
  SolanaM.require (initialized == 1) Err.uninitializedAccount
  let slots := (← loadU8 (fieldPtr multisig Multisig.count) 0).toUInt64
  SolanaM.require (slots <= Multisig.maxSigners) Err.invalidAccountData
  let matched ← matchSigners multisig slots signers.first signers.cursor signers.count 0
  let approvals ← countBits matched Multisig.maxSigners 0
  let required := (← loadU8 (fieldPtr multisig Multisig.required) 0).toUInt64
  SolanaM.require (approvals >= required) Err.missingRequiredSignature

@[inline] def isMultisig (authority : AccountView) (programId : Ptr) : SolanaM Bool := do
  if (← AccountView.dataLen authority) != Multisig.size then return false
  if ← keyEq (AccountView.ownerPtr authority) programId then return true
  ownedByToken2022 authority

/-- Require the signature of `authority`, or of enough of its signers if it is a
    multisig. `direct` asserts it is not `Multisig`-sized. Does not check which key
    `authority` is. -/
@[inline] def requireApproval (authority : AccountView) (programId : Ptr) (signers : Signers)
    (direct : Bool) : SolanaM Unit := do
  if direct then
    SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  else if ← isMultisig authority programId then
    requireMultisig authority signers
  else
    SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature

end LeanToken.Authority
