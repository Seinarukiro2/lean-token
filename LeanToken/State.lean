import LeanToken.Core

open LeanSVM

namespace LeanToken

open Layout

/-- State byte of the token account `acc`; `sized` asserts its length is already known. -/
@[inline] def loadState (acc : AccountView) (sized : Bool) : SolanaM UInt8 := do
  if !sized then
    SolanaM.require ((← AccountView.dataLen acc) == TokenAccount.size) Err.invalidAccountData
  loadU8 (fieldPtr acc TokenAccount.state) 0

/-- The state byte of the token account `acc` together with the first byte of its
    wrapped-SOL tag. See `plainStateWord`. -/
@[inline] def loadStateWord (acc : AccountView) (sized : Bool) : SolanaM UInt16 := do
  if !sized then
    SolanaM.require ((← AccountView.dataLen acc) == TokenAccount.size) Err.invalidAccountData
  loadU16 (fieldPtr acc TokenAccount.state) 0

@[inline] def requireValidState (state : UInt8) : SolanaM Unit := do
  SolanaM.require (state != AccountState.uninitialized) Err.uninitializedAccount
  SolanaM.require (state <= AccountState.frozen) Err.invalidAccountData

/-- Require an initialized token account that is not frozen. -/
@[inline] def requireUsable (acc : AccountView) : SolanaM Unit := do
  let state ← loadState acc false
  if state != AccountState.initialized then
    requireValidState state
    SolanaM.fail TokenError.accountFrozen

@[inline] def requireMint (mint : AccountView) (sized : Bool) : SolanaM Unit := do
  if !sized then
    SolanaM.require ((← AccountView.dataLen mint) == Mint.size) Err.invalidAccountData
  let initialized ← loadU8 (fieldPtr mint Mint.isInitialized) 0
  if initialized != 1 then
    SolanaM.require (initialized == 0) Err.invalidAccountData
    SolanaM.fail Err.uninitializedAccount

/-- Require an initialized mint, reporting anything else as an invalid mint. -/
@[inline] def requireValidMint (mint : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.dataLen mint) == Mint.size) TokenError.invalidMint
  SolanaM.require ((← loadU8 (fieldPtr mint Mint.isInitialized) 0) == 1) TokenError.invalidMint

/-- Require an initialized, unfrozen token account that is not wrapped SOL. The
    usual account takes one comparison. -/
@[inline] def requirePlain (acc : AccountView) : SolanaM Unit := do
  let word ← loadStateWord acc false
  if word != plainStateWord then
    let state := word.toUInt8
    if state != AccountState.initialized then
      requireValidState state
      SolanaM.fail TokenError.accountFrozen
    SolanaM.require (word != nativeStateWord) TokenError.nativeNotSupported

/-- Require an initialized mint with the given `decimals`. The two bytes are
    adjacent and read as one word, so the usual mint takes one comparison. -/
@[inline] def requireMintWithDecimals (mint : AccountView) (decimals : UInt8) (sized : Bool) :
    SolanaM Unit := do
  if !sized then
    SolanaM.require ((← AccountView.dataLen mint) == Mint.size) Err.invalidAccountData
  let word := (← loadU16 (fieldPtr mint Mint.decimals) 0).toUInt64
  if word != (decimals.toUInt64 ||| 0x100) then
    let initialized ← loadU8 (fieldPtr mint Mint.isInitialized) 0
    if initialized != 1 then
      SolanaM.require (initialized == 0) Err.invalidAccountData
      SolanaM.fail Err.uninitializedAccount
    SolanaM.fail TokenError.mintDecimalsMismatch

/-- The mint and decimals a checked instruction must agree with. -/
structure MintCheck where
  mint     : AccountView
  decimals : UInt8

/-- Require that `check.mint` is the mint of the token account `acc`, is
    initialized, and has `check.decimals`. -/
@[inline] def requireMintMatches (acc : AccountView) (check : MintCheck) (sized : Bool) :
    SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr check.mint) (fieldPtr acc TokenAccount.mint)
    TokenError.mintMismatch
  requireMintWithDecimals check.mint check.decimals sized

/-- The runtime checks ownership only on write, so paths that write nothing check it here. -/
@[inline] def requireOwnedByProgram (acc : AccountView) (programId : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr acc) programId Err.incorrectProgramId

/-- Where an instruction takes the rent parameters from: the sysvar account it was
    passed, or with `none` the syscall. -/
abbrev RentSource := Option AccountView

/-- Lamports an account of `dataLen` bytes needs to be rent exempt. The sysvar
    carries the exemption threshold as an `f64`; only its two values in use, 2.0 and
    1.0, are supported. An account passed as the sysvar must be the sysvar. -/
@[inline] def rentExemptMinimum (dataLen : UInt64) (source : RentSource := none) :
    SolanaM UInt64 := do
  let rent ← match source with
    | none => do
      let buffer ← stackAlloc Rent.size
      let _ ← getRent buffer
      pure buffer
    | some account => do
      SolanaM.require
        (← keyIs (AccountView.keyPtr account) RentId.limb0 RentId.limb1 RentId.limb2 RentId.limb3)
        Err.invalidArgument
      pure (AccountView.dataPtr account)
  let base := (Rent.storageOverhead + dataLen) * (← loadU64 rent Rent.lamportsPerByte)
  let threshold ← loadU64 rent Rent.threshold
  if threshold == Rent.thresholdTwo then return base * 2
  SolanaM.require (threshold == Rent.thresholdOne) Err.unsupportedSysvar
  return base

@[inline] def isIncinerator (key : Ptr) : SolanaM Bool :=
  keyIs key IncineratorId.limb0 IncineratorId.limb1 IncineratorId.limb2 IncineratorId.limb3

/-- Whether the token account's owner field is the system program or the incinerator.
    Such accounts can be burned from and closed by anyone. -/
@[inline] def ownerIsSystemOrIncinerator (acc : AccountView) : SolanaM Bool := do
  let owner := fieldPtr acc TokenAccount.owner
  let limb0 ← loadU64 owner 0
  let mut ownerless := false
  if limb0 == 0 then
    ownerless ← keyIs owner 0 0 0 0
  else if limb0 == IncineratorId.limb0 then
    ownerless ← isIncinerator owner
  return ownerless

end LeanToken
