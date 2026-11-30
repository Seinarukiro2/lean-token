import LeanToken.State

open LeanSVM

namespace LeanToken.Authority

open Layout

/-- The candidate multisig signers: the accounts of `input` after its first
    `skipped`. `rest` is the entry after the third account. -/
structure Signers where
  input   : Ptr
  rest    : Ptr
  skipped : UInt64

/-- The result of matching signers packs a set of matched slots in its low bits, the
    number of approvals above them, and a flag for a registered signer that was
    passed without having signed. -/
abbrev approval    : UInt64 := 0x0000000100000000
abbrev unsignedBit : UInt64 := 0x8000000000000000

/-- Match one signer against the `count` registered keys from `slot` on, the first
    guarded by `bit`. Each unmatched slot holding its key counts once. -/
def matchSigner (signer : AccountView) (slot : Ptr) (bit count matched : UInt64) :
    SolanaM UInt64 := do
  if h : count = 0 then
    return matched
  else
    let mut matched := matched
    if ← keyEq slot (AccountView.keyPtr signer) then
      if matched &&& bit == 0 then
        matched ←
          if ← AccountView.isSigner signer then pure ((matched ||| bit) + approval)
          else pure (matched ||| unsignedBit)
    matchSigner signer (slot + ABI.pubkeySize) (bit <<< 1) (count - 1) matched
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- Match each of the `count` entries from `cursor` on against the multisig's
    registered keys. `first` is the first serialized account, from which duplicate
    entries are resolved. -/
def matchSigners (multisig first : AccountView) (cursor : Ptr) (count matched : UInt64) :
    SolanaM UInt64 := do
  if h : count = 0 then
    return matched
  else
    let marker ← loadU8 cursor ABI.accDupOffset
    let signer ←
      if marker == ABI.nonDupMarker then pure cursor
      else skipEntries first marker.toUInt64
    let slots := (← loadU8 (fieldPtr multisig Multisig.count) 0).toUInt64
    let matched ← matchSigner signer (fieldPtr multisig Multisig.signers) 1 slots matched
    matchSigners multisig first (← nextEntry cursor) (count - 1) matched
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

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
  let cursor ←
    if signers.skipped == 3 then pure signers.rest
    else if signers.skipped == 4 then nextEntry signers.rest
    else skipEntries first signers.skipped
  let matched ← matchSigners authority first cursor count 0
  if matched >= unsignedBit then return Err.missingRequiredSignature
  let required := (← loadU8 (fieldPtr authority Multisig.required) 0).toUInt64
  return if matched >>> 32 >= required then 0 else Err.missingRequiredSignature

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

/-- Require that the key at `expected` is `authority` and that it approved. -/
@[inline] def requireOwner (expected : Ptr) (authority : AccountView) (verdict? : Option UInt64) :
    SolanaM Unit := do
  requireKeyEq expected (AccountView.keyPtr authority) TokenError.ownerMismatch
  requireApproval authority verdict?

end LeanToken.Authority
