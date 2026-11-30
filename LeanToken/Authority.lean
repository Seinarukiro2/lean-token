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

/-- Set in the result of `matchSigners` when a registered signer was passed
    without having signed. -/
abbrev unsignedBit : UInt64 := 0x8000000000000000

/-- Mark in `matched` every unmatched registered key equal to the signer's, starting
    at `slot` (guarded by `bit`). A match that did not sign sets `unsignedBit`. -/
def matchSigner (signer : AccountView) (slot : Ptr) (bit count matched : UInt64) :
    SolanaM UInt64 := do
  if h : count = 0 then
    return matched
  else
    let mut matched := matched
    if matched &&& bit == 0 then
      if ← keyEq slot (AccountView.keyPtr signer) then
        matched := matched ||| (if ← AccountView.isSigner signer then bit else unsignedBit)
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

/-- Whether `authority` is a multisig: `Multisig`-sized and owned by a token program. -/
@[inline] def isMultisig (authority : AccountView) (ix : Ptr) : SolanaM Bool := do
  if (← AccountView.dataLen authority) != Multisig.size then return false
  if ← keyEq (AccountView.ownerPtr authority) (← programIdAfter ix) then return true
  keyIs (AccountView.ownerPtr authority)
    Token2022Id.limb0 Token2022Id.limb1 Token2022Id.limb2 Token2022Id.limb3

/-- Whether `authority` approved: `0`, or the error to fail with. It signed, or it is
    a multisig and enough of its signers did. Reads only, so an instruction can ask
    up front, before it writes anything, and stay free of calls itself. `ix` is the
    address of the instruction-data length. -/
@[noinline] def verdict (authority : AccountView) (ix : Ptr) (signers : Signers) :
    SolanaM UInt64 := do
  if !(← isMultisig authority ix) then
    return if ← AccountView.isSigner authority then 0 else Err.missingRequiredSignature
  let initialized ← loadU8 (fieldPtr authority Multisig.isInitialized) 0
  if initialized == 0 then return Err.uninitializedAccount
  if initialized != 1 then return Err.invalidAccountData
  let slots := (← loadU8 (fieldPtr authority Multisig.count) 0).toUInt64
  if slots > Multisig.maxSigners then return Err.invalidAccountData
  let count := (← Input.numAccounts signers.input) - signers.skipped
  let first := Input.firstAccount signers.input
  let matched ← matchSigners authority slots first signers.cursor count 0
  if matched >= unsignedBit then return Err.missingRequiredSignature
  let approvals ← countBits matched Multisig.maxSigners 0
  let required := (← loadU8 (fieldPtr authority Multisig.required) 0).toUInt64
  return if approvals >= required then 0 else Err.missingRequiredSignature

/-- Require the approval of `authority`. With `none` it must have signed, which is
    all there is to check when it is not `Multisig`-sized; otherwise the given
    `verdict` decides. Does not check which key `authority` is. -/
@[inline] def requireApproval (authority : AccountView) (verdict? : Option UInt64) :
    SolanaM Unit := do
  match verdict? with
  | none   => SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  | some v => if v != 0 then SolanaM.fail v

/-- Authorize `amount` leaving the token account `src`: by its delegate, within the
    delegated allowance, or else by its owner. `consume` draws the allowance down. -/
@[inline] def requireSpend (src authority : AccountView) (verdict? : Option UInt64)
    (amount : UInt64) (consume : Bool) : SolanaM Unit := do
  let authorityKey := AccountView.keyPtr authority
  let mut byDelegate := false
  if (← loadU8 (fieldPtr src TokenAccount.delegateTag) 0) == 1 then
    byDelegate ← keyEq (fieldPtr src TokenAccount.delegate) authorityKey
  if byDelegate then
    requireApproval authority verdict?
    let allowance ← loadU64 (fieldPtr src TokenAccount.delegatedAmount) 0
    SolanaM.require (allowance >= amount) TokenError.insufficientFunds
    if consume then
      storeU64 (fieldPtr src TokenAccount.delegatedAmount) 0 (allowance - amount)
      if allowance == amount then
        storeU8 (fieldPtr src TokenAccount.delegateTag) 0 0
  else
    requireKeyEq (fieldPtr src TokenAccount.owner) authorityKey TokenError.ownerMismatch
    requireApproval authority verdict?

end LeanToken.Authority
