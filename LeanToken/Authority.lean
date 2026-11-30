import LeanToken.State

open LeanSVM

namespace LeanToken.Authority

open Layout

/-- Where to find the candidate multisig signers: the entries from `cursor` on,
    which follow the first `skipped` accounts of `input`. -/
structure Signers where
  input   : Ptr
  cursor  : Ptr
  skipped : UInt64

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
  let count := (← Input.numAccounts signers.input) - signers.skipped
  let first := Input.firstAccount signers.input
  let matched ← matchSigners multisig slots first signers.cursor count 0
  let approvals ← countBits matched Multisig.maxSigners 0
  let required := (← loadU8 (fieldPtr multisig Multisig.required) 0).toUInt64
  SolanaM.require (approvals >= required) Err.missingRequiredSignature

@[inline] def isMultisig (authority : AccountView) (ix : Ptr) : SolanaM Bool := do
  if (← AccountView.dataLen authority) != Multisig.size then return false
  if ← keyEq (AccountView.ownerPtr authority) (← programIdAfter ix) then return true
  keyIs (AccountView.ownerPtr authority)
    Token2022Id.limb0 Token2022Id.limb1 Token2022Id.limb2 Token2022Id.limb3

/-- Require the signature of `authority`, or of enough of its signers if it is a
    multisig. `direct` asserts it is not `Multisig`-sized. Does not check which key
    `authority` is. `ix` is the address of the instruction-data length. -/
@[inline] def requireApproval (authority : AccountView) (ix : Ptr) (signers : Signers)
    (direct : Bool) : SolanaM Unit := do
  if direct then
    SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  else if ← isMultisig authority ix then
    requireMultisig authority signers
  else
    SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature

/-- Authorize `amount` leaving the token account `src`: by its delegate, within the
    delegated allowance, or else by its owner. `consume` draws the allowance down. -/
@[inline] def requireSpend (src authority : AccountView) (ix : Ptr) (signers : Signers)
    (amount : UInt64) (consume direct : Bool) : SolanaM Unit := do
  let authorityKey := AccountView.keyPtr authority
  let mut byDelegate := false
  if (← loadU8 (fieldPtr src TokenAccount.delegateTag) 0) == 1 then
    byDelegate ← keyEq (fieldPtr src TokenAccount.delegate) authorityKey
  if byDelegate then
    requireApproval authority ix signers direct
    let allowance ← loadU64 (fieldPtr src TokenAccount.delegatedAmount) 0
    SolanaM.require (allowance >= amount) TokenError.insufficientFunds
    if consume then
      storeU64 (fieldPtr src TokenAccount.delegatedAmount) 0 (allowance - amount)
      if allowance == amount then
        storeU8 (fieldPtr src TokenAccount.delegateTag) 0 0
  else
    requireKeyEq (fieldPtr src TokenAccount.owner) authorityKey TokenError.ownerMismatch
    requireApproval authority ix signers direct

end LeanToken.Authority
