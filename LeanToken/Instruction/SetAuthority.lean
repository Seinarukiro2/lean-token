/-
  SetAuthority (6)

  Accounts: mint or token account, current authority, multisig signers.
  Data: `authority_type : u8`, `new_authority : COption<Pubkey>` (a one-byte tag).
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.SetAuthority

open Layout

abbrev discriminator : UInt8 := 6

namespace AuthorityType
  abbrev mintTokens    : UInt8 := 0
  abbrev freezeAccount : UInt8 := 1
  abbrev accountOwner  : UInt8 := 2
  abbrev closeAccount  : UInt8 := 3
end AuthorityType

/- Offsets from the address of the instruction-data length. -/
namespace Data
  abbrev authorityType : UInt64 := 9
  abbrev newTag        : UInt64 := 10
  abbrev newAuthority  : UInt64 := 11
end Data

/-- Reject malformed data. Split from `process` because too few accounts is
    reported only after this. -/
@[inline] def requireData (ix : Ptr) : SolanaM Unit := do
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 3) TokenError.invalidInstruction
  SolanaM.require ((← loadU8 ix Data.authorityType) <= AuthorityType.closeAccount)
    TokenError.invalidInstruction
  let newTag ← loadU8 ix Data.newTag
  if newTag != 0 then
    SolanaM.require (newTag == 1 && ixLen >= 35) TokenError.invalidInstruction

/-- Store the new authority in the `COption<Pubkey>` at `tag`, `key`, or clear it. -/
@[inline] def setOption (tag key : Ptr) (ix : Ptr) (present : Bool) : SolanaM Unit := do
  if present then
    storeU8 tag 0 1
    copyKey key (ix + Data.newAuthority)
  else
    storeU8 tag 0 0

@[inline] def processAccount (account authority : AccountView) (ix : Ptr)
    (verdict : Option UInt64) (authorityType : UInt8) (present : Bool) : SolanaM Unit := do
  let state ← loadU8 (fieldPtr account TokenAccount.state) 0
  if state != AccountState.initialized then
    requireValidState state
    SolanaM.fail TokenError.accountFrozen
  let owner := fieldPtr account TokenAccount.owner
  let closeAuthTag := fieldPtr account TokenAccount.closeAuthTag
  if authorityType == AuthorityType.accountOwner then
    Authority.requireOwner owner authority verdict
    SolanaM.require present TokenError.invalidInstruction
    copyKey owner (ix + Data.newAuthority)
    -- A new owner does not inherit the old owner's delegation.
    storeU8 (fieldPtr account TokenAccount.delegateTag) 0 0
    storeU64 (fieldPtr account TokenAccount.delegatedAmount) 0 0
    if (← loadU8 (fieldPtr account TokenAccount.nativeTag) 0) == 1 then
      storeU8 closeAuthTag 0 0
  else if authorityType == AuthorityType.closeAccount then
    let closeAuth := fieldPtr account TokenAccount.closeAuth
    let current := if (← loadU8 closeAuthTag 0) == 1 then closeAuth else owner
    Authority.requireOwner current authority verdict
    setOption closeAuthTag closeAuth ix present
  else
    SolanaM.fail TokenError.authorityTypeNotSupported

@[inline] def processMint (mint authority : AccountView) (ix : Ptr)
    (verdict : Option UInt64) (authorityType : UInt8) (present : Bool) : SolanaM Unit := do
  requireMint mint true
  if authorityType == AuthorityType.mintTokens then
    let tag := fieldPtr mint Mint.authorityTag
    let key := fieldPtr mint Mint.authority
    SolanaM.require ((← loadU8 tag 0) == 1) TokenError.fixedSupply
    Authority.requireOwner key authority verdict
    setOption tag key ix present
  else if authorityType == AuthorityType.freezeAccount then
    let tag := fieldPtr mint Mint.freezeAuthTag
    let key := fieldPtr mint Mint.freezeAuth
    SolanaM.require ((← loadU8 tag 0) == 1) TokenError.mintCannotFreeze
    Authority.requireOwner key authority verdict
    setOption tag key ix present
  else
    SolanaM.fail TokenError.authorityTypeNotSupported

/-- The kind of account is told by its size alone. -/
@[inline] def process (account authority : AccountView) (ix : Ptr) (verdict : Option UInt64) :
    SolanaM Unit := do
  requireData ix
  let authorityType ← loadU8 ix Data.authorityType
  let present := (← loadU8 ix Data.newTag) != 0
  let dataLen ← AccountView.dataLen account
  if dataLen == TokenAccount.size then
    processAccount account authority ix verdict authorityType present
  else if dataLen == Mint.size then
    processMint account authority ix verdict authorityType present
  else
    SolanaM.fail Err.invalidArgument

end LeanToken.SetAuthority
