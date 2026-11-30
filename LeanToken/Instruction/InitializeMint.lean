/-
  InitializeMint (0) and InitializeMint2 (20)

  InitializeMint: mint, rent sysvar. InitializeMint2: mint.
  Data: `decimals : u8`, `mint_authority : Pubkey`,
  `freeze_authority : COption<Pubkey>` (a one-byte tag here, not four).
-/
import LeanToken.State

open LeanSVM

namespace LeanToken.InitializeMint

open Layout

abbrev discriminator  : UInt8 := 0
abbrev discriminator2 : UInt8 := 20

/- Offsets from the address of the instruction-data length. -/
namespace Data
  abbrev decimals   : UInt64 := 9
  abbrev authority  : UInt64 := 10
  abbrev freezeTag  : UInt64 := 42
  abbrev freezeAuth : UInt64 := 43
end Data

/-- Reject malformed data. Split from `process` because too few accounts is
    reported only after this. -/
@[inline] def requireData (ix : Ptr) : SolanaM Unit := do
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 35) TokenError.invalidInstruction
  let freezeTag ← loadU8 ix Data.freezeTag
  if freezeTag != 0 then
    SolanaM.require (freezeTag == 1 && ixLen >= 67) TokenError.invalidInstruction

/-- The caller has checked the number of accounts. -/
@[inline] def process (mint : AccountView) (ix : Ptr) (rent : RentSource) : SolanaM Unit := do
  requireData ix
  let dataLen ← AccountView.dataLen mint
  let minimum ← rentExemptMinimum dataLen rent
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
  if (← loadU8 ix Data.freezeTag) != 0 then
    storeU8 (fieldPtr mint Mint.freezeAuthTag) 0 1
    copyKey (fieldPtr mint Mint.freezeAuth) (ix + Data.freezeAuth)

end LeanToken.InitializeMint
