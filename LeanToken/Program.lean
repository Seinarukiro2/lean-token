import LeanToken.Instruction.Transfer
import LeanToken.Instruction.MintTo
import LeanToken.Instruction.Burn
import LeanToken.Instruction.CloseAccount
import LeanToken.Instruction.Approve
import LeanToken.Instruction.ToggleState
import LeanToken.Instruction.SetAuthority
import LeanToken.Instruction.InitializeAccount
import LeanToken.Instruction.InitializeMint

open LeanSVM

namespace LeanToken

open Layout

/-- An input buffer after one walk. Accounts the input does not have stand in as the
    first; an instruction checks the count before it reads them. -/
structure Parsed where
  input  : Ptr
  /-- Second and third accounts, with duplicate markers already resolved. -/
  second : AccountView
  third  : AccountView
  /-- The entry after the third: more accounts, or the instruction data. -/
  rest   : Ptr
  /-- Address of the instruction-data length. -/
  ix     : Ptr

/-- The account at `entry`: itself, or the earlier account whose index it carries.
    A duplicate marker always names a non-duplicate entry, so the resolved
    `second` and `third` are the right targets. -/
@[inline] def resolve (entry : Ptr) (first second third : AccountView) : SolanaM AccountView := do
  let marker ← loadU8 entry ABI.accDupOffset
  if marker == ABI.nonDupMarker then return entry
  if marker == 0 then return first
  if marker == 1 then return second
  return third

namespace Parsed

@[inline] def first (p : Parsed) : AccountView := Input.firstAccount p.input

@[inline] def signers (p : Parsed) (skipped : UInt64) : Authority.Signers :=
  { input := p.input, rest := p.rest, skipped }

@[inline] def requireAccounts (p : Parsed) (count : UInt64) : SolanaM Unit := do
  SolanaM.require ((← Input.numAccounts p.input) >= count) Err.notEnoughAccountKeys

/-- Reject instruction data shorter than `length` bytes, discriminator included.
    Malformed data is reported before too few accounts. -/
@[inline] def requireData (p : Parsed) (length : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 p.ix 0) >= length) TokenError.invalidInstruction

/-- The `u64` following the discriminator. -/
@[inline] def amount (p : Parsed) : SolanaM UInt64 := loadU64 p.ix 9

/-- The `u8` following the amount. -/
@[inline] def decimals (p : Parsed) : SolanaM UInt8 := loadU8 p.ix 17

/-- The fourth account, where the checked instructions keep their authority. -/
@[inline] def fourth (p : Parsed) : SolanaM AccountView := resolve p.rest p.first p.second p.third

/-- Ask whether the authority approved, with the signers after `skipped` accounts. -/
@[inline] def verdict (p : Parsed) (authority : AccountView) (skipped : UInt64) :
    SolanaM (Option UInt64) :=
  return some (← Authority.verdict authority p.ix (p.signers skipped))

end Parsed

/-! Each instruction below takes a verdict on its authority. The entrypoint passes
    `some 0` once it has seen the authority sign: that instance is inlined there,
    contains no call and keeps everything in registers. The general instances ask
    `Authority.verdict` first, the only call they return from. -/

@[inline] def transfer (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  Transfer.process {
    amount      := ← p.amount
    source      := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    verdict
  } { selfTransfer := p.second == p.first, sized := false }

@[inline] def mintTo (p : Parsed) (verdict : Option UInt64) (decimals : Option UInt8) :
    SolanaM Unit := do
  MintTo.process {
    amount      := ← p.amount
    mint        := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    verdict } decimals

@[inline] def burn (p : Parsed) (verdict : Option UInt64) (decimals : Option UInt8) :
    SolanaM Unit := do
  Burn.process {
    amount    := ← p.amount
    source    := p.first
    mint      := p.second
    authority := p.third
    ix        := p.ix
    verdict } decimals

@[inline] def closeAccount (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  CloseAccount.process {
    source      := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    verdict }

@[inline] def approve (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  Approve.process {
    amount    := ← p.amount
    source    := p.first
    delegate  := p.second
    authority := p.third
    verdict }

@[inline] def toggleState (p : Parsed) (verdict : Option UInt64) (freeze : Bool) : SolanaM Unit :=
  ToggleState.process
    { account := p.first, mint := p.second, authority := p.third, verdict } freeze

@[noinline] def processTransfer (p : Parsed) : SolanaM Unit := do
  p.requireData 9
  p.requireAccounts 3
  transfer p (← p.verdict p.third 3)

@[noinline] def processTransferChecked (p : Parsed) : SolanaM Unit := do
  p.requireData 10
  p.requireAccounts 4
  let authority ← p.fourth
  Transfer.process {
    amount      := ← p.amount
    source      := p.first
    destination := p.third
    authority
    ix          := p.ix
    verdict     := ← p.verdict authority 4
  } { selfTransfer := p.third == p.first, sized := false }
    (some { mint := p.second, decimals := ← p.decimals })

@[noinline] def processMintTo (p : Parsed) : SolanaM Unit := do
  p.requireData 9
  p.requireAccounts 3
  mintTo p (← p.verdict p.third 3) none

@[noinline] def processMintToChecked (p : Parsed) : SolanaM Unit := do
  p.requireData 10
  p.requireAccounts 3
  mintTo p (← p.verdict p.third 3) (some (← p.decimals))

@[noinline] def processBurn (p : Parsed) : SolanaM Unit := do
  p.requireData 9
  p.requireAccounts 3
  burn p (← p.verdict p.third 3) none

@[noinline] def processBurnChecked (p : Parsed) : SolanaM Unit := do
  p.requireData 10
  p.requireAccounts 3
  burn p (← p.verdict p.third 3) (some (← p.decimals))

@[noinline] def processCloseAccount (p : Parsed) : SolanaM Unit := do
  p.requireAccounts 3
  closeAccount p (← p.verdict p.third 3)

@[noinline] def processApprove (p : Parsed) : SolanaM Unit := do
  p.requireData 9
  p.requireAccounts 3
  approve p (← p.verdict p.third 3)

@[noinline] def processApproveChecked (p : Parsed) : SolanaM Unit := do
  p.requireData 10
  p.requireAccounts 4
  let authority ← p.fourth
  Approve.process {
    amount    := ← p.amount
    source    := p.first
    delegate  := p.third
    authority
    verdict   := ← p.verdict authority 4
  } (some { mint := p.second, decimals := ← p.decimals })

@[noinline] def processRevoke (p : Parsed) : SolanaM Unit := do
  p.requireAccounts 1
  -- The source is examined before a missing authority is reported.
  let _ ← Revoke.loadSource p.first
  p.requireAccounts 2
  Revoke.process p.first p.second (← p.verdict p.second 2)

@[noinline] def processSetAuthority (p : Parsed) : SolanaM Unit := do
  SetAuthority.requireData p.ix
  p.requireAccounts 2
  SetAuthority.process p.first p.second p.ix (← p.verdict p.second 2)

@[noinline] def processFreeze (p : Parsed) : SolanaM Unit := do
  p.requireAccounts 3
  toggleState p (← p.verdict p.third 3) true

@[noinline] def processThaw (p : Parsed) : SolanaM Unit := do
  p.requireAccounts 3
  toggleState p (← p.verdict p.third 3) false

@[noinline] def processInitializeMint (p : Parsed) : SolanaM Unit := do
  InitializeMint.process p.first p.ix ((← Input.numAccounts p.input) >= 1)

@[noinline] def processInitializeAccount (p : Parsed) : SolanaM Unit := do
  InitializeAccount.process p.first p.second p.ix ((← Input.numAccounts p.input) >= 2)

/-- Dispatch to the general instance of each instruction. -/
@[inline] def dispatch (p : Parsed) : SolanaM Unit := do
  p.requireData 1
  let discriminator ← loadU8 p.ix 8
  if discriminator == Transfer.discriminator then processTransfer p
  else if discriminator == Transfer.checkedDiscriminator then processTransferChecked p
  else if discriminator == MintTo.discriminator then processMintTo p
  else if discriminator == Burn.discriminator then processBurn p
  else if discriminator == CloseAccount.discriminator then processCloseAccount p
  else if discriminator == InitializeAccount.discriminator then processInitializeAccount p
  else if discriminator == InitializeMint.discriminator then processInitializeMint p
  else if discriminator == Approve.discriminator then processApprove p
  else if discriminator == Approve.checkedDiscriminator then processApproveChecked p
  else if discriminator == Revoke.discriminator then processRevoke p
  else if discriminator == SetAuthority.discriminator then processSetAuthority p
  else if discriminator == MintTo.checkedDiscriminator then processMintToChecked p
  else if discriminator == Burn.checkedDiscriminator then processBurnChecked p
  else if discriminator == ToggleState.freezeDiscriminator then processFreeze p
  else if discriminator == ToggleState.thawDiscriminator then processThaw p
  else SolanaM.fail TokenError.invalidInstruction

/-- Walk an input with at least three accounts and dispatch. -/
@[noinline] def processMany (input : Ptr) : SolanaM Unit := do
  let first := Input.firstAccount input
  -- The first entry is never a duplicate.
  let second := first + accountStride (← AccountView.dataLen first)
  let third ← nextEntry second
  let rest ← nextEntry third
  let ix ← skipEntries rest ((← Input.numAccounts input) - 3)
  let second ← resolve second first second second
  dispatch { input, second, third := ← resolve third first second third, rest, ix }

/-- Walk an input with fewer than three accounts and dispatch. -/
@[noinline] def processFew (input : Ptr) : SolanaM Unit := do
  let first := Input.firstAccount input
  let numAccounts ← Input.numAccounts input
  let ix ← skipEntries first numAccounts
  let second ←
    if numAccounts == 2 then
      resolve (first + accountStride (← AccountView.dataLen first)) first first first
    else pure first
  dispatch { input, second, third := first, rest := first, ix }

/-- Walk any input and dispatch. -/
@[inline] def processGeneral (input : Ptr) : SolanaM Unit := do
  if (← Input.numAccounts input) < 3 then processFew input else processMany input

/-- The discriminator at `ix`, or one no instruction has when the data is empty. -/
@[inline] def discriminatorAt (ix : Ptr) : SolanaM UInt8 := do
  if (← loadU64 ix 0) >= 1 then loadU8 ix 8 else pure 255

/-- Exactly three accounts, none a duplicate, the third not `Multisig`-sized: the
    accounts, and whether the third signed. Every position follows from the data
    lengths, with no loop. -/
@[inline] def parseThree (input : Ptr) : SolanaM (Option (Parsed × Bool)) := do
  let first := Input.firstAccount input
  let second := first + accountStride (← AccountView.dataLen first)
  if (← loadU8 second ABI.accDupOffset) != ABI.nonDupMarker then return none
  let third := second + accountStride (← AccountView.dataLen second)
  -- A duplicate entry is only eight bytes long: nothing past its marker may be
  -- read before the header shows that this is a full account.
  let header ← loadU16 third ABI.accDupOffset
  if header == signedNonDupHeader then return (← finish second third).map (·, true)
  if header == unsignedNonDupHeader then return (← finish second third).map (·, false)
  return none
where
  @[inline] finish (second third : AccountView) : SolanaM (Option Parsed) := do
    let thirdLen ← AccountView.dataLen third
    if thirdLen == Multisig.size then return none
    let ix := third + accountStride thirdLen
    return some { input, second, third, rest := ix, ix }

/-- `BurnChecked` for an authority that has approved. Outlined: inlined next to
    `Burn`, the two instances share loads and spill them. -/
@[noinline] def processBurnCheckedSigned (p : Parsed) : SolanaM Unit := do
  burn p (some 0) (some (← p.decimals))

/-- Three accounts whose third signed, and so approved: the inlined instances, by
    discriminator. `none` if the instruction is not one of them or its data is too
    short. -/
@[inline] def dispatchThree (p : Parsed) : SolanaM (Option Unit) := do
  let ixLen ← loadU64 p.ix 0
  let discriminator ← discriminatorAt p.ix
  let approved : Option UInt64 := some 0
  -- Ordered by how common the instruction is; each test costs one compute unit.
  if discriminator == CloseAccount.discriminator then
    return some (← closeAccount p approved)
  if ixLen >= 9 then
    if discriminator == MintTo.discriminator then return some (← mintTo p approved none)
    if discriminator == Burn.discriminator then return some (← burn p approved none)
    if discriminator == Approve.discriminator then return some (← approve p approved)
    if ixLen >= 10 then
      if discriminator == MintTo.checkedDiscriminator then
        return some (← mintTo p approved (some (← p.decimals)))
      if discriminator == Burn.checkedDiscriminator then
        return some (← processBurnCheckedSigned p)
  if discriminator == ToggleState.freezeDiscriminator then
    return some (← toggleState p approved true)
  if discriminator == ToggleState.thawDiscriminator then
    return some (← toggleState p approved false)
  return none

/-- Exactly four accounts, none a duplicate: the accounts, with the fourth as
    `rest`, and the header of the fourth. -/
@[inline] def parseFour (input : Ptr) : SolanaM (Option (Parsed × UInt16)) := do
  let first := Input.firstAccount input
  let second := first + accountStride (← AccountView.dataLen first)
  if (← loadU8 second ABI.accDupOffset) != ABI.nonDupMarker then return none
  let third := second + accountStride (← AccountView.dataLen second)
  if (← loadU8 third ABI.accDupOffset) != ABI.nonDupMarker then return none
  let fourth := third + accountStride (← AccountView.dataLen third)
  let header ← loadU16 fourth ABI.accDupOffset
  if header.toUInt8 != ABI.nonDupMarker then return none
  let ix := fourth + accountStride (← AccountView.dataLen fourth)
  return some ({ input, second, third, rest := fourth, ix }, header)

/-- Exactly two accounts, the second not a duplicate: the address of the second
    and of the instruction-data length. -/
@[inline] def parseTwo (input : Ptr) : SolanaM (Option (AccountView × Ptr)) := do
  let first := Input.firstAccount input
  let second := first + accountStride (← AccountView.dataLen first)
  if (← loadU8 second ABI.accDupOffset) != ABI.nonDupMarker then return none
  return some (second, second + accountStride (← AccountView.dataLen second))

/-- Two accounts: `InitializeAccount3`, or an instruction whose authority is the
    second account and has approved. -/
@[inline] def dispatchTwo (first second : AccountView) (ix : Ptr) : SolanaM (Option Unit) := do
  let discriminator ← discriminatorAt ix
  if discriminator == InitializeAccount.discriminator then
    InitializeAccount.process first second ix true
    return some ()
  if (← loadU16 second ABI.accDupOffset) != signedNonDupHeader then return none
  if (← AccountView.dataLen second) == Multisig.size then return none
  if discriminator == Revoke.discriminator then Revoke.process first second (some 0)
  else if discriminator == SetAuthority.discriminator then
    SetAuthority.process first second ix (some 0)
  else return none
  return some ()

/-! Uncommon shapes that are still worth a loop-free path. Each is outlined and
    ends in a tail call, falling back to `processGeneral` itself: the entrypoint
    must stay small and must not make a call it returns from, or the register
    allocation of the common instances degrades. -/

/-- `Burn` and `CloseAccount` among three distinct accounts whose third did not
    sign. That is still enough for a token account owned by the system program or
    the incinerator. -/
@[noinline] def processThreeUnsigned (p : Parsed) : SolanaM Unit := do
  let discriminator ← discriminatorAt p.ix
  if discriminator == CloseAccount.discriminator then closeAccount p none
  else if discriminator == Burn.discriminator && (← loadU64 p.ix 0) >= 9 then burn p none none
  else processGeneral p.input

/-- A transfer to the source itself. -/
@[noinline] def processSelfTransfer (input : Ptr) : SolanaM Unit := do
  if let some ctx ← Transfer.parseSelfFrame input then
    return ← Transfer.process ctx Transfer.selfFrameKnown
  processGeneral input

/-- The general instances for accounts already located, reached without walking the
    input again. Outlined so that its callers end in a single tail call. -/
@[noinline] def dispatchParsed (p : Parsed) : SolanaM Unit := dispatch p

/-- A checked transfer to the source itself. -/
@[noinline] def processCheckedSelfTransfer (input : Ptr) : SolanaM Unit := do
  if let some (ctx, check) ← Transfer.parseCheckedSelfFrame input then
    return ← Transfer.process ctx Transfer.selfFrameKnown (some check)
  processGeneral input

/-- Four accounts that are not the usual `TransferChecked`. If they are distinct:
    `ApproveChecked` with a signing authority, inlined here as the one common case,
    or else the general instances, reached without walking the input again. -/
@[noinline] def processFour (input : Ptr) : SolanaM Unit := do
  if let some (p, header) ← parseFour input then
    if header == signedNonDupHeader then
      if (← AccountView.dataLen p.rest) != Multisig.size then
        if (← discriminatorAt p.ix) == Approve.checkedDiscriminator then
          if (← loadU64 p.ix 0) >= 10 then
            return ← Approve.process {
              amount    := ← p.amount
              source    := p.first
              delegate  := p.third
              authority := p.rest
              verdict   := some 0
            } (some { mint := p.second, decimals := ← p.decimals })
    return ← dispatchParsed p
  processCheckedSelfTransfer input

/-- The common shapes are recognized by the number of accounts and handled inline;
    everything else is passed on by a tail call. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let numAccounts ← Input.numAccounts input
  if numAccounts == 3 then
    if let some ctx ← Transfer.parseFrame input then
      return ← Transfer.process ctx Transfer.frameKnown
    if let some (parsed, signed) ← parseThree input then
      if !signed then
        return ← processThreeUnsigned parsed
      if let some () ← dispatchThree parsed then return
      dispatchParsed parsed
    else
      processSelfTransfer input
  else if numAccounts == 4 then
    if let some (ctx, check) ← Transfer.parseCheckedFrame input then
      return ← Transfer.process ctx Transfer.frameKnown (some check)
    processFour input
  else if numAccounts == 2 then
    if let some (second, ix) ← parseTwo input then
      if let some () ← dispatchTwo (Input.firstAccount input) second ix then return
    processGeneral input
  else if numAccounts == 1 then
    let first := Input.firstAccount input
    let ix := first + accountStride (← AccountView.dataLen first)
    if (← discriminatorAt ix) == InitializeMint.discriminator then
      return ← InitializeMint.process first ix true
    processGeneral input
  else
    processGeneral input

end LeanToken
