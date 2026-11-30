import LeanToken.Instruction.Transfer
import LeanToken.Instruction.MintTo
import LeanToken.Instruction.Burn
import LeanToken.Instruction.CloseAccount

open LeanSVM

namespace LeanToken

open Layout

/-- An input buffer holding at least three accounts, after one walk. -/
structure Parsed where
  input  : Ptr
  /-- Second and third accounts, with duplicate markers already resolved. -/
  second : AccountView
  third  : AccountView
  /-- The entry after the third: more accounts, or the instruction data. -/
  rest   : Ptr
  /-- Address of the instruction-data length. -/
  ix     : Ptr

namespace Parsed

@[inline] def first (p : Parsed) : AccountView := Input.firstAccount p.input

/-- The entries after the first three, as multisig signers. -/
@[inline] def signers (p : Parsed) : Authority.Signers :=
  { input := p.input, cursor := p.rest, skipped := 3 }

/-- The `u64` following the discriminator. -/
@[inline] def amount (p : Parsed) : SolanaM UInt64 := do
  SolanaM.require ((← loadU64 p.ix 0) >= 9) TokenError.invalidInstruction
  loadU64 p.ix 9

end Parsed

/-- The account at `entry`: itself, or the earlier account whose index it carries.
    A duplicate marker always names a non-duplicate entry, so the resolved
    `second` and `third` are the right targets. -/
@[inline] def resolve (entry : Ptr) (first second third : AccountView) : SolanaM AccountView := do
  let marker ← loadU8 entry ABI.accDupOffset
  if marker == ABI.nonDupMarker then return entry
  if marker == 0 then return first
  if marker == 1 then return second
  return third

/-! Each instruction is compiled twice. The `direct` instance assumes the authority
    is not `Multisig`-sized, so it contains no call and keeps everything in
    registers; the other handles multisigs. Nothing is written before the authority
    is checked, so choosing the instance by the authority's size up front is sound. -/

@[inline] def isMultisigSized (authority : AccountView) : SolanaM Bool :=
  return (← AccountView.dataLen authority) == Multisig.size

@[inline] def transfer (p : Parsed) (direct : Bool) : SolanaM Unit := do
  Transfer.process {
    amount      := ← p.amount
    source      := p.first
    destination := p.second
    authority   := p.third
    signers     := p.signers
    ix          := p.ix
  } { selfTransfer := p.second == p.first, sized := false, direct }

@[inline] def transferChecked (p : Parsed) (authority : AccountView) (direct : Bool) :
    SolanaM Unit := do
  Transfer.process {
    amount      := ← loadU64 p.ix 9
    source      := p.first
    destination := p.third
    authority
    signers     := { input := p.input, cursor := ← nextEntry p.rest, skipped := 4 }
    ix          := p.ix
  } { selfTransfer := p.third == p.first, sized := false, direct }
    (some { mint := p.second, decimals := ← loadU8 p.ix 17 })

@[inline] def mintTo (p : Parsed) (direct : Bool) : SolanaM Unit := do
  MintTo.process {
    amount      := ← p.amount
    mint        := p.first
    destination := p.second
    authority   := p.third
    signers     := p.signers
    ix          := p.ix } direct

@[inline] def burn (p : Parsed) (direct : Bool) : SolanaM Unit := do
  Burn.process {
    amount    := ← p.amount
    source    := p.first
    mint      := p.second
    authority := p.third
    signers   := p.signers
    ix        := p.ix } direct

@[inline] def closeAccount (p : Parsed) (direct : Bool) : SolanaM Unit := do
  CloseAccount.process {
    source      := p.first
    destination := p.second
    authority   := p.third
    signers     := p.signers
    ix          := p.ix } direct

@[noinline] def processTransferMultisig (p : Parsed) : SolanaM Unit := transfer p false
@[noinline] def processMintToMultisig (p : Parsed) : SolanaM Unit := mintTo p false
@[noinline] def processBurnMultisig (p : Parsed) : SolanaM Unit := burn p false
@[noinline] def processCloseAccountMultisig (p : Parsed) : SolanaM Unit := closeAccount p false

@[noinline] def processTransferCheckedMultisig (p : Parsed) : SolanaM Unit := do
  transferChecked p (← resolve p.rest p.first p.second p.third) false

@[noinline] def processTransfer (p : Parsed) : SolanaM Unit := do
  if ← isMultisigSized p.third then processTransferMultisig p else transfer p true

@[noinline] def processTransferChecked (p : Parsed) : SolanaM Unit := do
  SolanaM.require ((← loadU64 p.ix 0) >= 10) TokenError.invalidInstruction
  SolanaM.require ((← Input.numAccounts p.input) >= 4) Err.notEnoughAccountKeys
  let authority ← resolve p.rest p.first p.second p.third
  if ← isMultisigSized authority then processTransferCheckedMultisig p
  else transferChecked p authority true

@[noinline] def processMintTo (p : Parsed) : SolanaM Unit := do
  if ← isMultisigSized p.third then processMintToMultisig p else mintTo p true

@[noinline] def processBurn (p : Parsed) : SolanaM Unit := do
  if ← isMultisigSized p.third then processBurnMultisig p else burn p true

@[noinline] def processCloseAccount (p : Parsed) : SolanaM Unit := do
  if ← isMultisigSized p.third then processCloseAccountMultisig p else closeAccount p true

@[inline] def dispatch (p : Parsed) : SolanaM Unit := do
  SolanaM.require ((← loadU64 p.ix 0) >= 1) TokenError.invalidInstruction
  let discriminator ← loadU8 p.ix 8
  if discriminator == Transfer.discriminator then processTransfer p
  else if discriminator == Transfer.checkedDiscriminator then processTransferChecked p
  else if discriminator == MintTo.discriminator then processMintTo p
  else if discriminator == Burn.discriminator then processBurn p
  else if discriminator == CloseAccount.discriminator then processCloseAccount p
  else SolanaM.fail TokenError.invalidInstruction

/-- Exactly three accounts, none a duplicate: every position follows from the data
    lengths, with no loop. -/
@[inline] def parseDistinct (input : Ptr) : SolanaM (Option Parsed) := do
  if (← Input.numAccounts input) != 3 then return none
  let first := Input.firstAccount input
  let second := first + accountStride (← AccountView.dataLen first)
  if (← loadU8 second ABI.accDupOffset) != ABI.nonDupMarker then return none
  let third := second + accountStride (← AccountView.dataLen second)
  if (← loadU8 third ABI.accDupOffset) != ABI.nonDupMarker then return none
  let ix := third + accountStride (← AccountView.dataLen third)
  return some { input, second, third, rest := ix, ix }

/-- Fewer than three accounts cannot succeed, but malformed data is reported first. -/
@[inline] def processFewAccounts (input : Ptr) (numAccounts : UInt64) : SolanaM Unit := do
  let ix ← skipEntries (Input.firstAccount input) numAccounts
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 1) TokenError.invalidInstruction
  let discriminator ← loadU8 ix 8
  if discriminator == Transfer.discriminator || discriminator == MintTo.discriminator
      || discriminator == Burn.discriminator then
    SolanaM.require (ixLen >= 9) TokenError.invalidInstruction
  else if discriminator == Transfer.checkedDiscriminator then
    SolanaM.require (ixLen >= 10) TokenError.invalidInstruction
  else
    SolanaM.require (discriminator == CloseAccount.discriminator) TokenError.invalidInstruction
  SolanaM.fail Err.notEnoughAccountKeys

@[noinline] def processGeneral (input : Ptr) : SolanaM Unit := do
  let numAccounts ← Input.numAccounts input
  if numAccounts < 3 then
    processFewAccounts input numAccounts
  else
    let first := Input.firstAccount input
    -- The first entry is never a duplicate.
    let second := first + accountStride (← AccountView.dataLen first)
    let third ← nextEntry second
    let rest ← nextEntry third
    let ix ← skipEntries rest (numAccounts - 3)
    let second ← resolve second first second second
    dispatch { input, second, third := ← resolve third first second third, rest, ix }

def entrypoint (input : Ptr) : SolanaM Unit := do
  if let some ctx ← Transfer.parseFrame input then
    return ← Transfer.process ctx Transfer.frameKnown
  if let some (ctx, check) ← Transfer.parseCheckedFrame input then
    return ← Transfer.process ctx Transfer.frameKnown (some check)
  if let some parsed ← parseDistinct input then
    return ← dispatch parsed
  processGeneral input

end LeanToken
