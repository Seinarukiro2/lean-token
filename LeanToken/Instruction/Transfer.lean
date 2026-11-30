/-
  Transfer (3) and TransferChecked (12)

  Transfer: source, destination, authority, multisig signers. Data: `amount : u64`.
  TransferChecked: source, mint, destination, authority, multisig signers.
  Data: `amount : u64`, `decimals : u8`.

  `process` is the only definition of both. It runs on the static frames recognized
  by `parseFrame` and `parseCheckedFrame`, and on the general parse in `Program`;
  `Known` lets the frame instances compile without the checks a frame implies.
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
  /-- Address of the instruction-data length; data and program id follow. -/
  ix          : Ptr
  amount      : UInt64

/-- The mint and decimals a `TransferChecked` must agree with. -/
structure MintCheck where
  mint     : AccountView
  decimals : UInt8

/-- What the builder of a `Context` has already established. -/
structure Known where
  selfTransfer : Bool
  /-- Source, destination and mint hold exactly the bytes of their record. -/
  sized        : Bool

abbrev frameKnown : Known := { selfTransfer := false, sized := true }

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
  let authorityLen ← AccountView.dataLen authority
  if authorityLen == Multisig.size then return none
  let ix := input + TransferFrame.ixLenBase + ((authorityLen + 7) &&& ABI.align8Mask)
  let ixLen ← loadU64 ix 0
  if ixLen < 9 then return none
  if (← loadU8 ix 8) != discriminator then return none
  let amount ← loadU64 ix 9
  return some {
    source, destination, authority, ix, amount, verdict := some 0 }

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
  let authorityLen ← AccountView.dataLen authority
  if authorityLen == Multisig.size then return none
  let ix := input + TransferCheckedFrame.ixLenBase + ((authorityLen + 7) &&& ABI.align8Mask)
  let ixLen ← loadU64 ix 0
  if ixLen < 10 then return none
  if (← loadU8 ix 8) != checkedDiscriminator then return none
  let amount ← loadU64 ix 9
  let decimals ← loadU8 ix 17
  return some ({
    source, destination, authority, ix, amount, verdict := some 0 }, { mint, decimals })

/-- Fail with the reason two states, not both `initialized`, rule out a transfer. -/
@[inline] def rejectStates (srcState dstState : UInt8) : SolanaM Unit := do
  requireValidState srcState
  requireValidState dstState
  SolanaM.fail TokenError.accountFrozen

@[inline] def requireMintMatches (src : AccountView) (check : MintCheck) (sized : Bool) :
    SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr check.mint) (fieldPtr src TokenAccount.mint)
    TokenError.mintMismatch
  requireMint check.mint sized
  SolanaM.require ((← loadU8 (fieldPtr check.mint Mint.decimals) 0) == check.decimals)
    TokenError.mintDecimalsMismatch

/-- Move the tokens and, for wrapped SOL, the lamports backing them. -/
@[inline] def move (ctx : Context) (srcAmount : UInt64) : SolanaM Unit := do
  let src := ctx.source
  let dst := ctx.destination
  let dstAmount ← loadU64 (fieldPtr dst TokenAccount.amount) 0
  let dstAmount' ← checkedAdd64 dstAmount ctx.amount
  let nativeTag ← loadU8 (fieldPtr src TokenAccount.nativeTag) 0
  storeU64 (fieldPtr src TokenAccount.amount) 0 (srcAmount - ctx.amount)
  storeU64 (fieldPtr dst TokenAccount.amount) 0 dstAmount'
  if nativeTag == 1 then
    let srcLamports ← checkedSub64 (← AccountView.lamports src) ctx.amount
    let dstLamports ← checkedAdd64 (← AccountView.lamports dst) ctx.amount
    AccountView.setLamports src srcLamports
    AccountView.setLamports dst dstLamports

@[inline] def process (ctx : Context) (known : Known) (check : Option MintCheck := none) :
    SolanaM Unit := do
  let src := ctx.source
  let dst := ctx.destination
  let initialized := AccountState.initialized
  let srcState ← loadState src known.sized
  let srcAmount ← loadU64 (fieldPtr src TokenAccount.amount) 0
  if known.selfTransfer then
    if srcState != initialized then rejectStates srcState srcState
    SolanaM.require (srcAmount >= ctx.amount) TokenError.insufficientFunds
  else
    let dstState ← loadState dst known.sized
    if srcState != initialized || dstState != initialized then rejectStates srcState dstState
    SolanaM.require (srcAmount >= ctx.amount) TokenError.insufficientFunds
    requireKeyEq (fieldPtr src TokenAccount.mint) (fieldPtr dst TokenAccount.mint)
      TokenError.mintMismatch
  if let some check := check then requireMintMatches src check known.sized
  -- A self-transfer checks a delegate's allowance without consuming it.
  Authority.requireSpend src ctx.authority ctx.verdict ctx.amount
    (consume := !known.selfTransfer)
  if known.selfTransfer || ctx.amount == 0 then
    requireOwnedByProgram src ctx.ix
    requireOwnedByProgram dst ctx.ix
  else
    move ctx srcAmount

end LeanToken.Transfer
