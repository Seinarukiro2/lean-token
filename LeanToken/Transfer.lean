/-
  Transfer (discriminator 3)

  Accounts: source (writable), destination (writable), authority, then multisig
  signers if the authority is a multisig. Data: `3 : u8`, `amount : u64`.

  `process` is the only definition of the instruction. It runs on the static frame
  recognized by `parseFrame` and on the general parse in `Program`; `Known` lets
  the frame instance compile without the checks the frame already implies.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.Transfer

open Layout

abbrev discriminator : UInt8 := 3

structure Context where
  source      : AccountView
  destination : AccountView
  authority   : AccountView
  signers     : Authority.Signers
  /-- Address of the instruction-data length; data and program id follow. -/
  ix          : Ptr
  ixLen       : UInt64
  amount      : UInt64

@[inline] def Context.programId (ctx : Context) : Ptr := ctx.ix + ctx.ixLen + 8

/-- What the builder of a `Context` has already established. -/
structure Known where
  selfTransfer : Bool
  /-- Source and destination hold exactly `TokenAccount.size` bytes. -/
  sized        : Bool
  /-- The authority is not `Multisig`-sized. -/
  direct       : Bool

abbrev frameKnown : Known := { selfTransfer := false, sized := true, direct := true }

/-- Three accounts, the first two distinct 165-byte token accounts, a non-duplicate
    authority that is not `Multisig`-sized, and `Transfer` data. -/
@[inline] def parseFrame (input : Ptr) : SolanaM (Option Context) := do
  let source      := input + TransferFrame.source
  let destination := input + TransferFrame.destination
  let authority   := input + TransferFrame.authority
  if (← loadU64 input TransferFrame.numAccounts) != 3 then return none
  if (← AccountView.dataLen source) != TokenAccount.size then return none
  if (← loadU8 destination ABI.accDupOffset) != ABI.nonDupMarker then return none
  if (← AccountView.dataLen destination) != TokenAccount.size then return none
  if (← loadU8 authority ABI.accDupOffset) != ABI.nonDupMarker then return none
  let authorityLen ← AccountView.dataLen authority
  if authorityLen == Multisig.size then return none
  let ix := input + TransferFrame.ixLenBase + ((authorityLen + 7) &&& ABI.align8Mask)
  let ixLen ← loadU64 ix 0
  if ixLen < 9 then return none
  if (← loadU8 ix 8) != discriminator then return none
  let amount ← loadU64 ix 9
  return some {
    source, destination, authority, ix, ixLen, amount
    signers := { first := source, cursor := ix, count := 0 } }

@[inline] def loadState (acc : AccountView) (sized : Bool) : SolanaM UInt8 := do
  if !sized then
    SolanaM.require ((← AccountView.dataLen acc) == TokenAccount.size) Err.invalidAccountData
  loadU8 (fieldPtr acc TokenAccount.state) 0

@[inline] def requireValidState (state : UInt8) : SolanaM Unit := do
  SolanaM.require (state != AccountState.uninitialized) Err.uninitializedAccount
  SolanaM.require (state <= AccountState.frozen) Err.invalidAccountData

/-- Fail with the reason two states, not both `initialized`, rule out a transfer. -/
@[inline] def rejectStates (srcState dstState : UInt8) : SolanaM Unit := do
  requireValidState srcState
  requireValidState dstState
  SolanaM.fail TokenError.accountFrozen

/-- The runtime checks ownership only on write, so paths that write nothing check it here. -/
@[inline] def requireOwnedByProgram (acc : AccountView) (programId : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyEq (AccountView.ownerPtr acc) programId) Err.incorrectProgramId

/-- By the delegate, drawing down its allowance, or else by the owner. A
    self-transfer checks the allowance without consuming it. -/
@[inline] def authorize (ctx : Context) (known : Known) : SolanaM Unit := do
  let src := ctx.source
  let authorityKey := AccountView.keyPtr ctx.authority
  let mut byDelegate := false
  if (← loadU8 (fieldPtr src TokenAccount.delegateTag) 0) == 1 then
    byDelegate ← keyEq (fieldPtr src TokenAccount.delegate) authorityKey
  if byDelegate then
    Authority.requireApproval ctx.authority ctx.programId ctx.signers known.direct
    let allowance ← loadU64 (fieldPtr src TokenAccount.delegatedAmount) 0
    SolanaM.require (allowance >= ctx.amount) TokenError.insufficientFunds
    if !known.selfTransfer then
      storeU64 (fieldPtr src TokenAccount.delegatedAmount) 0 (allowance - ctx.amount)
      if allowance == ctx.amount then
        storeU8 (fieldPtr src TokenAccount.delegateTag) 0 0
  else
    SolanaM.require (← keyEq (fieldPtr src TokenAccount.owner) authorityKey)
      TokenError.ownerMismatch
    Authority.requireApproval ctx.authority ctx.programId ctx.signers known.direct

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

@[inline] def process (ctx : Context) (known : Known) : SolanaM Unit := do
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
    SolanaM.require
      (← keyEq (fieldPtr src TokenAccount.mint) (fieldPtr dst TokenAccount.mint))
      TokenError.mintMismatch
  authorize ctx known
  if known.selfTransfer || ctx.amount == 0 then
    requireOwnedByProgram src ctx.programId
    requireOwnedByProgram dst ctx.programId
  else
    move ctx srcAmount

end LeanToken.Transfer
