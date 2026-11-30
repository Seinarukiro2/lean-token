/-
  InitializeAccount (1), InitializeAccount2 (16) and InitializeAccount3 (18)

  InitializeAccount: account, mint, owner, rent sysvar. No data.
  InitializeAccount2: account, mint, rent sysvar. Data: `owner : Pubkey`.
  InitializeAccount3: account, mint. Data: `owner : Pubkey`.

  Also InitializeImmutableOwner (22): account. No data. Token accounts here always
  have an immutable owner, so it only checks that the account is still uninitialized.
-/
import LeanToken.State

open LeanSVM

namespace LeanToken.InitializeAccount

open Layout

abbrev discriminator  : UInt8 := 1
abbrev discriminator2 : UInt8 := 16
abbrev discriminator3 : UInt8 := 18

/-- Offset of the owner from the address of the instruction-data length, and the
    least data that holds it. -/
abbrev Data.owner     : UInt64 := 9
abbrev Data.minLength : UInt64 := 33

/-- Require a 165-byte account that no token account has been initialized in. -/
@[inline] def requireUninitialized (account : AccountView) (dataLen : UInt64) : SolanaM Unit := do
  SolanaM.require (dataLen == TokenAccount.size) Err.invalidAccountData
  let state ← loadU8 (fieldPtr account TokenAccount.state) 0
  if state != AccountState.uninitialized then
    SolanaM.require (state <= AccountState.frozen) Err.invalidAccountData
    SolanaM.fail TokenError.alreadyInUse

/-- `owner` is the address of the new owner's key; `ix`, of the instruction-data
    length. The caller has checked the data length and the number of accounts. -/
@[inline] def process (account mint : AccountView) (owner ix : Ptr) (rent : RentSource) :
    SolanaM Unit := do
  let dataLen ← AccountView.dataLen account
  let minimum ← rentExemptMinimum dataLen rent
  requireUninitialized account dataLen
  let lamports ← AccountView.lamports account
  SolanaM.require (lamports >= minimum) TokenError.notRentExempt
  let mintKey := AccountView.keyPtr mint
  let native ← keyIs mintKey
    NativeMintId.limb0 NativeMintId.limb1 NativeMintId.limb2 NativeMintId.limb3
  if native then
    storeU8 (fieldPtr account TokenAccount.nativeTag) 0 1
    storeU64 (fieldPtr account TokenAccount.nativeReserve) 0 minimum
    storeU64 (fieldPtr account TokenAccount.amount) 0 (lamports - minimum)
  else
    requireOwnedByProgram mint ix
    SolanaM.require ((← AccountView.dataLen mint) == Mint.size) TokenError.invalidMint
    SolanaM.require ((← loadU8 (fieldPtr mint Mint.isInitialized) 0) == 1) TokenError.invalidMint
  storeU8 (fieldPtr account TokenAccount.state) 0 AccountState.initialized
  copyKey (fieldPtr account TokenAccount.mint) mintKey
  copyKey (fieldPtr account TokenAccount.owner) owner

end LeanToken.InitializeAccount

namespace LeanToken.InitializeImmutableOwner

abbrev discriminator : UInt8 := 22

@[inline] def process (account : AccountView) : SolanaM Unit := do
  InitializeAccount.requireUninitialized account (← AccountView.dataLen account)

end LeanToken.InitializeImmutableOwner
