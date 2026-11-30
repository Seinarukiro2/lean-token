import LeanToken.Instruction.Transfer
import LeanToken.Instruction.MintTo
import LeanToken.Instruction.Burn
import LeanToken.Instruction.CloseAccount
import LeanToken.Instruction.InitializeAccount
import LeanToken.Instruction.InitializeMint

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

/-! Each instruction is compiled twice. The general instance asks
    `Authority.verdict` first, the only call it returns from. The other is given the
    verdict by the entrypoint, which has seen the authority sign and is inlined
    there: it contains no call and keeps everything in registers. -/

@[inline] def isMultisigSized (authority : AccountView) : SolanaM Bool :=
  return (← AccountView.dataLen authority) == Multisig.size

@[inline] def transfer (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  Transfer.process {
    amount      := ← p.amount
    source      := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    verdict
  } { selfTransfer := p.second == p.first, sized := false }

@[inline] def mintTo (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  MintTo.process {
    amount      := ← p.amount
    mint        := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    verdict }

@[inline] def burn (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  Burn.process {
    amount    := ← p.amount
    source    := p.first
    mint      := p.second
    authority := p.third
    ix        := p.ix
    verdict }

@[inline] def closeAccount (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  CloseAccount.process {
    source      := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    verdict }

@[noinline] def processTransfer (p : Parsed) : SolanaM Unit := do
  transfer p (some (← Authority.verdict p.third p.ix p.signers))

@[noinline] def processMintTo (p : Parsed) : SolanaM Unit := do
  mintTo p (some (← Authority.verdict p.third p.ix p.signers))

@[noinline] def processBurn (p : Parsed) : SolanaM Unit := do
  burn p (some (← Authority.verdict p.third p.ix p.signers))

@[noinline] def processCloseAccount (p : Parsed) : SolanaM Unit := do
  closeAccount p (some (← Authority.verdict p.third p.ix p.signers))

@[noinline] def processTransferChecked (p : Parsed) : SolanaM Unit := do
  SolanaM.require ((← loadU64 p.ix 0) >= 10) TokenError.invalidInstruction
  SolanaM.require ((← Input.numAccounts p.input) >= 4) Err.notEnoughAccountKeys
  let authority ← resolve p.rest p.first p.second p.third
  let signers := { input := p.input, cursor := ← nextEntry p.rest, skipped := 4 }
  Transfer.process {
    amount      := ← loadU64 p.ix 9
    source      := p.first
    destination := p.third
    authority
    ix          := p.ix
    verdict     := some (← Authority.verdict authority p.ix signers)
  } { selfTransfer := p.third == p.first, sized := false }
    (some { mint := p.second, decimals := ← loadU8 p.ix 17 })

@[noinline] def processInitializeMint (mint : AccountView) (ix : Ptr) : SolanaM Unit :=
  InitializeMint.process mint ix true

@[noinline] def processInitializeAccount (account mint : AccountView) (ix : Ptr) : SolanaM Unit :=
  InitializeAccount.process account mint ix true

/-- Dispatch to the general instance of each instruction. -/
@[inline] def dispatch (p : Parsed) : SolanaM Unit := do
  SolanaM.require ((← loadU64 p.ix 0) >= 1) TokenError.invalidInstruction
  let discriminator ← loadU8 p.ix 8
  if discriminator == Transfer.discriminator then processTransfer p
  else if discriminator == Transfer.checkedDiscriminator then processTransferChecked p
  else if discriminator == MintTo.discriminator then processMintTo p
  else if discriminator == Burn.discriminator then processBurn p
  else if discriminator == CloseAccount.discriminator then processCloseAccount p
  else if discriminator == InitializeAccount.discriminator then
    processInitializeAccount p.first p.second p.ix
  else if discriminator == InitializeMint.discriminator then processInitializeMint p.first p.ix
  else SolanaM.fail TokenError.invalidInstruction

/-- Dispatch exactly three distinct accounts, the third of which signed, to the
    inlined call-free instances. A signer that is not `Multisig`-sized has approved.
    Falls back to `dispatch` for a `Multisig`-sized authority and everything
    uncommon. -/
@[inline] def dispatchDirect (p : Parsed) : SolanaM Unit := do
  let discriminator ← if (← loadU64 p.ix 0) >= 1 then loadU8 p.ix 8 else pure 0
  if ← isMultisigSized p.third then dispatch p
  else if discriminator == MintTo.discriminator then mintTo p (some 0)
  else if discriminator == Burn.discriminator then burn p (some 0)
  else if discriminator == CloseAccount.discriminator then closeAccount p (some 0)
  else dispatch p

/-- Exactly three accounts, none a duplicate, the third a signer: every position
    follows from the data lengths, with no loop. -/
@[inline] def parseDistinct (input : Ptr) : SolanaM (Option Parsed) := do
  let first := Input.firstAccount input
  let second := first + accountStride (← AccountView.dataLen first)
  if (← loadU8 second ABI.accDupOffset) != ABI.nonDupMarker then return none
  let third := second + accountStride (← AccountView.dataLen second)
  if (← loadU16 third ABI.accDupOffset) != signedNonDupHeader then return none
  let ix := third + accountStride (← AccountView.dataLen third)
  return some { input, second, third, rest := ix, ix }

/-- Fewer than three accounts: enough only for the initialize instructions. Every
    other instruction fails, but reports malformed data first. -/
@[inline] def processFewAccounts (input : Ptr) (numAccounts : UInt64) : SolanaM Unit := do
  let first := Input.firstAccount input
  let ix ← skipEntries first numAccounts
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 1) TokenError.invalidInstruction
  let discriminator ← loadU8 ix 8
  if discriminator == InitializeMint.discriminator then
    InitializeMint.process first ix (numAccounts >= 1)
  else if discriminator == InitializeAccount.discriminator then
    let second ← if numAccounts == 2 then nextEntry first else pure first
    let mint ← resolve second first first first
    InitializeAccount.process first mint ix (numAccounts == 2)
  else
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

/-- The common shapes are recognized by the number of accounts and handled inline.
    Anything else goes to `processGeneral`, which accepts every input. The inline
    part makes no call it returns from, which is what keeps it free of spills. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let numAccounts ← Input.numAccounts input
  let first := Input.firstAccount input
  if numAccounts == 3 then
    if let some ctx ← Transfer.parseFrame input then
      return ← Transfer.process ctx Transfer.frameKnown
    if let some parsed ← parseDistinct input then
      return ← dispatchDirect parsed
  else if numAccounts == 4 then
    if let some (ctx, check) ← Transfer.parseCheckedFrame input then
      return ← Transfer.process ctx Transfer.frameKnown (some check)
  else if numAccounts == 2 then
    let second := first + accountStride (← AccountView.dataLen first)
    if (← loadU8 second ABI.accDupOffset) == ABI.nonDupMarker then
      let ix := second + accountStride (← AccountView.dataLen second)
      if (← loadU64 ix 0) >= 1 then
        if (← loadU8 ix 8) == InitializeAccount.discriminator then
          return ← InitializeAccount.process first second ix true
  else if numAccounts == 1 then
    let ix := first + accountStride (← AccountView.dataLen first)
    if (← loadU64 ix 0) >= 1 then
      if (← loadU8 ix 8) == InitializeMint.discriminator then
        return ← InitializeMint.process first ix true
  processGeneral input

end LeanToken
