/-
  Transfer (3) and TransferChecked (12)

  Transfer: source, destination, authority, multisig signers. Data: `amount : u64`.
  TransferChecked: source, mint, destination, authority, multisig signers.
  Data: `amount : u64`, `decimals : u8`.

  `process` is the only definition of both. It runs on the frames that `parseFrame`,
  `parseCheckedFrame` and their self-transfer forms recognize, and on the accounts of
  the general instance `transfer` in `Dispatch`; `Known` lets the frame instances
  compile without the checks a frame implies.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.Transfer

open Layout

abbrev discriminator        : UInt8 := 3
abbrev checkedDiscriminator : UInt8 := 12

structure Context where
  source      : AccountView
  destination : AccountView
  authority   : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict     : Option UInt64
  /-- Yields the address of the executing program's id. A computation rather than
      an address: only uncommon paths need it, and the common one should not pay to
      have it at hand. With `none`, the caller sees to the one thing it is for: that
      the program owns the accounts of a transfer that writes nothing. -/
  programId   : Option (SolanaM Ptr)
  amount      : UInt64

/-- What the builder of a `Context` has already established. -/
structure Known where
  selfTransfer : Bool
  /-- Source, destination and mint hold exactly the bytes of their record. -/
  sized        : Bool

abbrev frameKnown     : Known := { selfTransfer := false, sized := true }
abbrev selfFrameKnown : Known := { selfTransfer := true, sized := true }

/-- The address of the instruction-data length behind `authority`, where `base` is
    that address if the authority holds no data. -/
@[inline] def ixBehind (authority : AccountView) (base : Ptr) : SolanaM Ptr :=
  return base + (((← AccountView.dataLen authority) + 7) &&& ABI.align8Mask)

/-- The address of the program id behind the instruction data that `ixBehind` finds. -/
@[inline] def programIdBehind (authority : AccountView) (base : Ptr) : SolanaM Ptr := do
  programIdAfter (← ixBehind authority base)

/-- Read the instruction data behind an authority holding `authorityLen` bytes with
    `read`, given the address of the data length. `base` is that address if the
    authority holds no data. `none` if the authority is `Multisig`-sized, or the
    data does not start with `discriminator` or is shorter than `minLength`.

    A wallet holds no data, which makes every address here a constant. -/
@[inline] def parseData {α : Type} (base : Ptr) (authorityLen : UInt64) (discriminator : UInt8)
    (minLength : UInt64) (read : Ptr → SolanaM α) : SolanaM (Option α) := do
  if authorityLen == 0 then
    if (← loadU64 base 0) < minLength then return none
    if (← loadU8 base 8) != discriminator then return none
    return some (← read base)
  if authorityLen == Multisig.size then return none
  let ix := base + ((authorityLen + 7) &&& ABI.align8Mask)
  if (← loadU64 ix 0) < minLength then return none
  if (← loadU8 ix 8) != discriminator then return none
  return some (← read ix)

/-- Given exactly three accounts: the first two are distinct 165-byte token accounts,
    the authority is not a duplicate, signed and is not `Multisig`-sized, and the
    data is a `Transfer`. An authority like that has approved, whoever it is. -/
@[inline] def parseFrame (input : Ptr) : SolanaM (Option Context) := do
  let source      := input + TransferFrame.source
  let destination := input + TransferFrame.destination
  let authority   := input + TransferFrame.authority
  if (← AccountView.dataLen source) != TokenAccount.size then return none
  if (← loadU8 destination ABI.accDupOffset) != ABI.nonDupMarker then return none
  if (← AccountView.dataLen destination) != TokenAccount.size then return none
  if (← loadU16 authority ABI.accDupOffset) != signedNonDupHeader then return none
  let base := input + TransferFrame.ixLenBase
  let some amount ←
    parseData base (← AccountView.dataLen authority) discriminator 9 (loadU64 · 9)
    | return none
  return some {
    source, destination, authority, amount, verdict := some 0,
    programId := some (programIdBehind authority base) }

/-- Given exactly four accounts: they are laid out as source, mint, destination and
    a non-duplicate authority that signed and is not `Multisig`-sized, and the data
    is a `TransferChecked`. -/
@[inline] def parseCheckedFrame (input : Ptr) : SolanaM (Option (Context × MintCheck)) := do
  let source      := input + TransferCheckedFrame.source
  let mint        := input + TransferCheckedFrame.mint
  let destination := input + TransferCheckedFrame.destination
  let authority   := input + TransferCheckedFrame.authority
  if (← AccountView.dataLen source) != TokenAccount.size then return none
  if (← loadU8 mint ABI.accDupOffset) != ABI.nonDupMarker then return none
  if (← AccountView.dataLen mint) != Mint.size then return none
  if (← loadU8 destination ABI.accDupOffset) != ABI.nonDupMarker then return none
  if (← AccountView.dataLen destination) != TokenAccount.size then return none
  if (← loadU16 authority ABI.accDupOffset) != signedNonDupHeader then return none
  -- Unlike in `parseFrame`, a wallet as the authority is not singled out: the data
  -- lies too far into the buffer for an instruction to address it at a constant
  -- offset, so there is nothing to gain.
  let authorityLen ← AccountView.dataLen authority
  if authorityLen == Multisig.size then return none
  let ix := input + TransferCheckedFrame.ixLenBase + ((authorityLen + 7) &&& ABI.align8Mask)
  if (← loadU64 ix 0) < 10 then return none
  if (← loadU8 ix 8) != checkedDiscriminator then return none
  return some ({
    source, destination, authority, amount := ← loadU64 ix 9, verdict := some 0,
    programId := some (programIdAfter ix) },
    { mint, decimals := ← loadU8 ix 17 })

/-- The authority at `authority` and the instruction data after it, when that
    authority is not a duplicate, signed and is not `Multisig`-sized, and the data
    starts with `discriminator` and holds at least `minLength` bytes. Returns the
    address of the instruction-data length. -/
@[inline] def parseTail (authority : AccountView) (discriminator : UInt8) (minLength : UInt64) :
    SolanaM (Option Ptr) := do
  if (← loadU16 authority ABI.accDupOffset) != signedNonDupHeader then return none
  let authorityLen ← AccountView.dataLen authority
  if authorityLen == Multisig.size then return none
  let ix := authority + accountStride 0 + ((authorityLen + 7) &&& ABI.align8Mask)
  if (← loadU64 ix 0) < minLength then return none
  if (← loadU8 ix 8) != discriminator then return none
  return some ix

/-- Given exactly three accounts: a 165-byte token account, itself again as the
    destination, and an authority as in `parseFrame`, with `Transfer` data. -/
@[inline] def parseSelfFrame (input : Ptr) : SolanaM (Option Context) := do
  let source    := input + TransferFrame.source
  let authority := input + TransferFrame.selfAuthority
  if (← AccountView.dataLen source) != TokenAccount.size then return none
  if (← loadU8 input TransferFrame.destination) != 0 then return none
  let some ix ← parseTail authority discriminator 9 | return none
  return some {
    source, destination := source, authority, programId := some (programIdAfter ix),
    amount := ← loadU64 ix 9,
    verdict := some 0 }

/-- The same for `TransferChecked`: source, mint, the source again, authority. -/
@[inline] def parseCheckedSelfFrame (input : Ptr) : SolanaM (Option (Context × MintCheck)) := do
  let source    := input + TransferCheckedFrame.source
  let mint      := input + TransferCheckedFrame.mint
  let authority := input + TransferCheckedFrame.selfAuthority
  if (← AccountView.dataLen source) != TokenAccount.size then return none
  if (← loadU8 mint ABI.accDupOffset) != ABI.nonDupMarker then return none
  if (← AccountView.dataLen mint) != Mint.size then return none
  if (← loadU8 input TransferCheckedFrame.destination) != 0 then return none
  let some ix ← parseTail authority checkedDiscriminator 10 | return none
  return some ({
    source, destination := source, authority, programId := some (programIdAfter ix),
    amount := ← loadU64 ix 9,
    verdict := some 0 },
    { mint, decimals := ← loadU8 ix 17 })

/-- Whether the state word is one of the two an initialized account normally has. -/
@[inline] def isUsual (word : UInt16) : Bool := word == plainStateWord || word == nativeStateWord

/-- Fail unless a source state word and a destination state, which are not a usual
    pair, still belong to two initialized accounts. Such a source has a byte other
    than 0 or 1 in its wrapped-SOL tag, which reads as not wrapped. -/
@[inline] def requireInitialized (srcWord : UInt16) (dstState : UInt8) : SolanaM Unit := do
  let srcState := srcWord.toUInt8
  if srcState != AccountState.initialized || dstState != AccountState.initialized then
    requireValidState srcState
    requireValidState dstState
    SolanaM.fail TokenError.accountFrozen

/-- Move the lamports that back wrapped SOL. -/
@[inline] def moveLamports (ctx : Context) : SolanaM Unit := do
  let srcLamports ← checkedSub64 (← AccountView.lamports ctx.source) ctx.amount
  let dstLamports ← checkedAdd64 (← AccountView.lamports ctx.destination) ctx.amount
  AccountView.setLamports ctx.source srcLamports
  AccountView.setLamports ctx.destination dstLamports

@[inline] def process (ctx : Context) (known : Known) (check : Option MintCheck := none) :
    SolanaM Unit := do
  let src := ctx.source
  let dst := ctx.destination
  let initialized := AccountState.initialized
  let srcWord ← loadStateWord src known.sized
  let srcAmount ← loadU64 (fieldPtr src TokenAccount.amount) 0
  -- The state and the wrapped-SOL tag of the source are read as one word, so that
  -- the usual accounts take a single comparison.
  if known.selfTransfer then
    if !isUsual srcWord then requireInitialized srcWord initialized
    SolanaM.require (srcAmount >= ctx.amount) TokenError.insufficientFunds
  else
    -- As in spl-token, the source is refused for its state before the destination
    -- for its size.
    if !known.sized && !isUsual srcWord then requireValidState srcWord.toUInt8
    let dstState ← loadState dst known.sized
    if !isUsual srcWord || dstState != initialized then
      requireInitialized srcWord dstState
    SolanaM.require (srcAmount >= ctx.amount) TokenError.insufficientFunds
    requireKeyEq (fieldPtr src TokenAccount.mint) (fieldPtr dst TokenAccount.mint)
      TokenError.mintMismatch
  if let some check := check then requireMintMatches src check known.sized
  -- A self-transfer checks a delegate's allowance without consuming it.
  Authority.requireSpend src ctx.authority ctx.verdict ctx.amount
    (consume := !known.selfTransfer)
  if known.selfTransfer then
    if let some programId := ctx.programId then requireOwnedByProgram src (← programId)
  else
    let dstAmount ← loadU64 (fieldPtr dst TokenAccount.amount) 0
    let dstAmount' := dstAmount + ctx.amount
    if dstAmount' <= dstAmount then
      -- The balance did not grow: the amount is zero, or the sum wrapped around.
      -- One comparison on the common path covers both.
      SolanaM.require (ctx.amount == 0) Err.arithmeticOverflow
      if let some programId := ctx.programId then
        let programId ← programId
        requireOwnedByProgram src programId
        requireOwnedByProgram dst programId
    else
      storeU64 (fieldPtr src TokenAccount.amount) 0 (srcAmount - ctx.amount)
      storeU64 (fieldPtr dst TokenAccount.amount) 0 dstAmount'
      -- The frame instances keep the state word at hand. The general one is short
      -- of registers and reads it again.
      let word ← if known.sized then pure srcWord else loadStateWord src true
      if word == nativeStateWord then moveLamports ctx

end LeanToken.Transfer
