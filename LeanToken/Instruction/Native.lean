/-
  Wrapped SOL and lamports.

  SyncNative (17): account, optionally the rent sysvar. No data.
  UnwrapLamports (45): source, destination, authority, multisig signers.
  Data: `COption<u64>` with a one-byte tag, the amount; all of it if absent.
  WithdrawExcessLamports (38): source, destination, authority, multisig signers.
  No data.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken

open Layout in
/-- Require a wrapped-SOL token account, frozen or not. The usual one takes one
    comparison of its state word. -/
@[inline] def requireWrapped (acc : AccountView) : SolanaM Unit := do
  let word ← loadStateWord acc false
  if word != nativeStateWord then
    if word.toUInt8 != AccountState.initialized then requireValidState word.toUInt8
    SolanaM.require (word.toUInt64 >>> 8 == 1) TokenError.nonNativeNotSupported

end LeanToken

namespace LeanToken.SyncNative

open Layout

abbrev discriminator : UInt8 := 17

/-- Set a wrapped-SOL account's balance to its lamports above the rent reserve. -/
@[inline] def process (account : AccountView) (programId : Ptr) (rent : RentSource) :
    SolanaM Unit := do
  requireOwnedByProgram account programId
  let minimum ← rentExemptMinimum (← AccountView.dataLen account) rent
  requireWrapped account
  let lamports ← AccountView.lamports account
  SolanaM.require (lamports >= minimum) TokenError.overflow
  storeU64 (fieldPtr account TokenAccount.nativeReserve) 0 minimum
  storeU64 (fieldPtr account TokenAccount.amount) 0 (lamports - minimum)

end LeanToken.SyncNative

namespace LeanToken.UnwrapLamports

open Layout

abbrev discriminator : UInt8 := 45

structure Context where
  source      : AccountView
  destination : AccountView
  authority   : AccountView
  ix          : Ptr
  /-- Yields the address of the executing program's id. -/
  programId   : SolanaM Ptr
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict     : Option UInt64

/-- Reject malformed data. Split from `process` because too few accounts is
    reported only after this. -/
@[inline] def requireData (ix : Ptr) : SolanaM Unit := do
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 2) TokenError.invalidInstruction
  let tag ← loadU8 ix 9
  if tag != 0 then
    SolanaM.require (tag == 1 && ixLen >= 10) TokenError.invalidInstruction

/-- Move lamports out of a wrapped-SOL account, reducing its balance to match. -/
@[inline] def process (ctx : Context) : SolanaM Unit := do
  let src := ctx.source
  let dst := ctx.destination
  requireData ctx.ix
  requireWrapped src
  let balance ← loadU64 (fieldPtr src TokenAccount.amount) 0
  let mut amount := balance
  if (← loadU8 ctx.ix 9) != 0 then
    amount ← loadU64 ctx.ix 10
    SolanaM.require (balance >= amount) TokenError.insufficientFunds
  Authority.requireSpend src ctx.authority ctx.verdict amount (consume := true)
  if amount == 0 then
    requireOwnedByProgram src (← ctx.programId)
  else
    storeU64 (fieldPtr src TokenAccount.amount) 0 (balance - amount)
    if src != dst then
      let srcLamports ← checkedSub64 (← AccountView.lamports src) amount
      AccountView.setLamports src srcLamports
      let dstLamports ← checkedAdd64 (← AccountView.lamports dst) amount
      AccountView.setLamports dst dstLamports

end LeanToken.UnwrapLamports

namespace LeanToken.WithdrawExcessLamports

open Layout

abbrev discriminator : UInt8 := 38

structure Context where
  source      : AccountView
  destination : AccountView
  authority   : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict     : Option UInt64

/-- Who may withdraw depends on what the source is, which its size tells: the owner
    of a token account, the authority of a mint, or the signers of a multisig. A
    mint without an authority may withdraw as itself. -/
@[inline] def authorize (ctx : Context) (dataLen : UInt64) : SolanaM Unit := do
  let src := ctx.source
  if dataLen == TokenAccount.size then
    let word ← loadStateWord src true
    if word != plainStateWord then
      if word.toUInt8 != AccountState.initialized then requireValidState word.toUInt8
      SolanaM.require (word.toUInt64 >>> 8 != 1) TokenError.nativeNotSupported
    Authority.requireOwner (fieldPtr src TokenAccount.owner) ctx.authority ctx.verdict
  else if dataLen == Mint.size then
    requireMint src true
    if (← loadU8 (fieldPtr src Mint.authorityTag) 0) == 1 then
      Authority.requireOwner (fieldPtr src Mint.authority) ctx.authority ctx.verdict
    else
      SolanaM.require (src == ctx.authority) TokenError.authorityTypeNotSupported
      SolanaM.require (← AccountView.isSigner ctx.authority) Err.missingRequiredSignature
  else if dataLen == Multisig.size then
    Authority.requireOwner (AccountView.keyPtr src) ctx.authority ctx.verdict
  else
    SolanaM.fail TokenError.invalidState

/-- Move the lamports above the rent reserve out of an account of this program. -/
@[inline] def process (ctx : Context) : SolanaM Unit := do
  let src := ctx.source
  let dataLen ← AccountView.dataLen src
  authorize ctx dataLen
  let minimum ← rentExemptMinimum dataLen
  let lamports ← AccountView.lamports src
  SolanaM.require (lamports >= minimum) TokenError.notRentExempt
  AccountView.setLamports src minimum
  -- Read only now: the destination may be the source.
  let dstLamports ← checkedAdd64 (← AccountView.lamports ctx.destination) (lamports - minimum)
  AccountView.setLamports ctx.destination dstLamports

end LeanToken.WithdrawExcessLamports
