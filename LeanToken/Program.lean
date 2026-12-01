import LeanToken.Dispatch

/-
  The entrypoint. It recognizes the common shapes of input by the number of
  accounts and runs them inline; `Dispatch` takes everything else.
-/

open LeanSVM

namespace LeanToken

open Layout

/-- The byte where the discriminator is. With no data it is the first byte of the
    program id, which always follows: the read is safe, but the byte means nothing
    until the length of the data has been checked. -/
@[inline] def discriminatorByte (ix : Ptr) : SolanaM UInt8 := loadU8 ix 8

/-- The discriminator at `ix`, or with no data 255, which no caller looks for. -/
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
    -- A wallet holds no data: the usual authority, and one constant away.
    let ix ←
      if thirdLen == 0 then pure (third + accountStride 0)
      else if thirdLen == Multisig.size then return none
      else pure (third + accountStride thirdLen)
    return some { first := Input.firstAccount input, second, third, rest := ix, ix }

/-- `BurnChecked` for an authority that has approved. Outlined: inlined next to
    `Burn`, the two instances share loads and spill them. -/
@[noinline] def processBurnCheckedSigned (p : Parsed) : SolanaM Unit := do
  burn p (some 0) (some (← p.decimals)) (some p.programId)

/-! Instances for accounts already located and an authority that has approved.
    Outlined: they are less common, and the entrypoint must stay small. -/

@[noinline] def processUnwrapLamportsSigned (p : Parsed) : SolanaM Unit :=
  unwrapLamports p (some 0)

@[noinline] def processWithdrawExcessLamportsSigned (p : Parsed) : SolanaM Unit :=
  withdrawExcessLamports p (some 0)

/-- Three accounts whose third signed, and so approved: the inlined instances, by
    discriminator. `none` if the instruction is not one of them or its data is too
    short. -/
@[inline] def dispatchThree (p : Parsed) : SolanaM (Option Unit) := do
  let ixLen ← loadU64 p.ix 0
  let discriminator ← discriminatorByte p.ix
  let approved : Option UInt64 := some 0
  -- The length is tested once per group, before the byte is trusted. Within a
  -- group the order is by how common the instruction is.
  if ixLen >= 9 then
    if discriminator == MintTo.discriminator then
      return some (← mintTo p approved none (some p.programId))
    if discriminator == Burn.discriminator then
      return some (← burn p approved none (some p.programId))
    if discriminator == Approve.discriminator then return some (← approve p approved)
    if ixLen >= 10 then
      if discriminator == MintTo.checkedDiscriminator then
        return some (← mintTo p approved (some (← p.decimals)) (some p.programId))
      if discriminator == Burn.checkedDiscriminator then
        return some (← processBurnCheckedSigned p)
  if ixLen >= 1 then
    if discriminator == CloseAccount.discriminator then
      return some (← closeAccount p approved)
    if discriminator == ToggleState.freezeDiscriminator then
      return some (← toggleState p approved true)
    if discriminator == ToggleState.thawDiscriminator then
      return some (← toggleState p approved false)
    if discriminator == UnwrapLamports.discriminator then
      return some (← processUnwrapLamportsSigned p)
    if discriminator == WithdrawExcessLamports.discriminator then
      return some (← processWithdrawExcessLamportsSigned p)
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
  return some ({ first, second, third, rest := fourth, ix }, header)

/-- Exactly two accounts, the second not a duplicate: the address of the second
    and of the instruction-data length. -/
@[inline] def parseTwo (input : Ptr) : SolanaM (Option (AccountView × Ptr)) := do
  let first := Input.firstAccount input
  let second := first + accountStride (← AccountView.dataLen first)
  if (← loadU8 second ABI.accDupOffset) != ABI.nonDupMarker then return none
  return some (second, second + accountStride (← AccountView.dataLen second))

@[noinline] def processSyncNativeAlone (account : AccountView) (ix : Ptr) : SolanaM Unit := do
  SyncNative.process account (← programIdAfter ix) none

/-- One account and a discriminator past the common ones: the instructions that
    read a mint, or else the general instances. -/
@[noinline] def processOneUncommon (input ix : Ptr) : SolanaM Unit := do
  let mint := Input.firstAccount input
  let discriminator ← loadU8 ix 8
  let programId ← programIdAfter ix
  if discriminator == GetAccountDataSize.discriminator then
    getAccountDataSize mint programId
  else if discriminator == AmountToUiAmount.discriminator && (← loadU64 ix 0) >= 9 then
    amountToUiAmount mint ix programId
  else if discriminator == UiAmountToAmount.discriminator then do
    UiAmountToAmount.requireText ix
    uiAmountToAmount mint ix programId
  else processGeneral input

/-- Whether the account signed, is not a duplicate and is not `Multisig`-sized: as an
    authority, it has then approved. -/
@[inline] def hasApproved (authority : AccountView) : SolanaM Bool := do
  if (← loadU16 authority ABI.accDupOffset) != signedNonDupHeader then return false
  return (← AccountView.dataLen authority) != Multisig.size

/-- Two accounts: the initialize instructions that take two, or an instruction whose
    authority is the second account and has approved. -/
@[inline] def dispatchTwo (first second : AccountView) (ix : Ptr) : SolanaM (Option Unit) := do
  let discriminator ← discriminatorByte ix
  -- Each branch checks the length of the data before trusting the byte, itself or
  -- in the instruction it runs.
  if discriminator == InitializeAccount.discriminator3 then
    if (← loadU64 ix 0) < InitializeAccount.Data.minLength then return none
    InitializeAccount.process first second (ix + InitializeAccount.Data.owner)
      (programIdAfter ix) none
    return some ()
  if discriminator == Revoke.discriminator then
    if (← loadU64 ix 0) < 1 then return none
    if !(← hasApproved second) then return none
    Revoke.process first second (some 0)
    return some ()
  if discriminator == SetAuthority.discriminator then
    if !(← hasApproved second) then return none
    SetAuthority.process first second ix (some 0)
    return some ()
  if discriminator == InitializeMint.discriminator then
    InitializeMint.process first ix (some second)
    return some ()
  if discriminator == SyncNative.discriminator then
    if (← loadU64 ix 0) < 1 then return none
    SyncNative.process first (← programIdAfter ix) (some second)
    return some ()
  return none

/-! Uncommon shapes that are still worth a loop-free path. Each is outlined and
    ends in a tail call, falling back to `processGeneral` or `dispatchParsed`: the
    entrypoint must stay small and must not make a call it returns from, or the
    register allocation of the common instances degrades. -/

/-- A checked transfer to the source itself. -/
@[noinline] def processCheckedSelfTransfer (input : Ptr) : SolanaM Unit := do
  if let some (ctx, check) ← Transfer.parseCheckedSelfFrame input then
    return ← Transfer.process ctx Transfer.selfFrameKnown (some check)
  processGeneral input

/-- `Burn` and `CloseAccount` among three distinct accounts whose third did not
    sign. That is still enough for a token account owned by the system program or
    the incinerator. -/
@[noinline] def processThreeUnsigned (p : Parsed) : SolanaM Unit := do
  let discriminator ← discriminatorAt p.ix
  if discriminator == CloseAccount.discriminator then closeAccount p none
  else if discriminator == Burn.discriminator && (← loadU64 p.ix 0) >= 9 then
    burn p none none (some p.programId)
  else if discriminator == InitializeAccount.discriminator2
      && (← loadU64 p.ix 0) >= InitializeAccount.Data.minLength then
    -- The third account is the rent sysvar, which never signs.
    InitializeAccount.process p.first p.second (p.ix + InitializeAccount.Data.owner)
      p.programId (some p.third)
  else dispatchParsed p

/-- A transfer to the source itself. -/
@[noinline] def processSelfTransfer (input : Ptr) : SolanaM Unit := do
  if let some ctx ← Transfer.parseSelfFrame input then
    return ← Transfer.process ctx Transfer.selfFrameKnown
  processGeneral input

/-- `InitializeAccount` among four distinct accounts: account, mint, owner and, as
    `p.rest`, the rent sysvar. -/
@[noinline] def processInitializeAccountDistinct (p : Parsed) : SolanaM Unit :=
  InitializeAccount.process p.first p.second (AccountView.keyPtr p.third) p.programId
    (some p.rest)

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
    if (← discriminatorAt p.ix) == InitializeAccount.discriminator then
      return ← processInitializeAccountDistinct p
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
    let discriminator ← discriminatorByte ix
    if discriminator == InitializeMint.discriminator2 then
      return ← InitializeMint.process first ix none
    if (← loadU64 ix 0) >= 1 then
      if discriminator == InitializeImmutableOwner.discriminator then
        return ← InitializeImmutableOwner.process first
      if discriminator == SyncNative.discriminator then
        return ← processSyncNativeAlone first ix
      if discriminator >= GetAccountDataSize.discriminator then
        return ← processOneUncommon input ix
    processGeneral input
  else
    processGeneral input

end LeanToken
