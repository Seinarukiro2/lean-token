/-
  InitializeAccount3 (18)

  Accounts: account, mint. Data: `owner : Pubkey`.
-/
import LeanToken.State

open LeanSVM

namespace LeanToken.InitializeAccount

open Layout

abbrev discriminator : UInt8 := 18

/-- Offset of the owner from the address of the instruction-data length. -/
abbrev Data.owner : UInt64 := 9

/-- `enough` is whether the instruction was given both accounts; too few accounts
    is reported only after malformed data. -/
@[inline] def process (account mint : AccountView) (ix : Ptr) (enough : Bool) : SolanaM Unit := do
  SolanaM.require ((← loadU64 ix 0) >= 33) TokenError.invalidInstruction
  SolanaM.require enough Err.notEnoughAccountKeys
  let dataLen ← AccountView.dataLen account
  let minimum ← rentExemptMinimum dataLen
  SolanaM.require (dataLen == TokenAccount.size) Err.invalidAccountData
  let state ← loadU8 (fieldPtr account TokenAccount.state) 0
  if state != AccountState.uninitialized then
    SolanaM.require (state <= AccountState.frozen) Err.invalidAccountData
    SolanaM.fail TokenError.alreadyInUse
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
  copyKey (fieldPtr account TokenAccount.owner) (ix + Data.owner)

end LeanToken.InitializeAccount
