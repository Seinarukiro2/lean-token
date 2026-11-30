/-
  InitializeMint2 (20)

  Accounts: mint. Data: `decimals : u8`, `mint_authority : Pubkey`,
  `freeze_authority : COption<Pubkey>` (a one-byte tag here, not four).
-/
import LeanToken.State

open LeanSVM

namespace LeanToken.InitializeMint

open Layout

abbrev discriminator : UInt8 := 20

/- Offsets from the address of the instruction-data length. -/
namespace Data
  abbrev decimals   : UInt64 := 9
  abbrev authority  : UInt64 := 10
  abbrev freezeTag  : UInt64 := 42
  abbrev freezeAuth : UInt64 := 43
end Data

/-- `enough` is whether the instruction was given its account; too few accounts is
    reported only after malformed data. -/
@[inline] def process (mint : AccountView) (ix : Ptr) (enough : Bool) : SolanaM Unit := do
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 35) TokenError.invalidInstruction
  let freezeTag ← loadU8 ix Data.freezeTag
  if freezeTag != 0 then
    SolanaM.require (freezeTag == 1 && ixLen >= 67) TokenError.invalidInstruction
  SolanaM.require enough Err.notEnoughAccountKeys
  let dataLen ← AccountView.dataLen mint
  let minimum ← rentExemptMinimum dataLen
  SolanaM.require (dataLen == Mint.size) Err.invalidAccountData
  let initialized ← loadU8 (fieldPtr mint Mint.isInitialized) 0
  if initialized != 0 then
    SolanaM.require (initialized == 1) Err.invalidAccountData
    SolanaM.fail TokenError.alreadyInUse
  SolanaM.require ((← AccountView.lamports mint) >= minimum) TokenError.notRentExempt
  storeU8 (fieldPtr mint Mint.isInitialized) 0 1
  storeU8 (fieldPtr mint Mint.authorityTag) 0 1
  copyKey (fieldPtr mint Mint.authority) (ix + Data.authority)
  storeU8 (fieldPtr mint Mint.decimals) 0 (← loadU8 ix Data.decimals)
  if freezeTag != 0 then
    storeU8 (fieldPtr mint Mint.freezeAuthTag) 0 1
    copyKey (fieldPtr mint Mint.freezeAuth) (ix + Data.freezeAuth)

end LeanToken.InitializeMint
