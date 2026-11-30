/-
  Approve (4), ApproveChecked (13) and Revoke (5)

  Approve: source, delegate, owner, multisig signers. Data: `amount : u64`.
  ApproveChecked: source, mint, delegate, owner, multisig signers.
  Data: `amount : u64`, `decimals : u8`.
  Revoke: source, owner or delegate, multisig signers. No data.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.Approve

open Layout

abbrev discriminator        : UInt8 := 4
abbrev checkedDiscriminator : UInt8 := 13

structure Context where
  source    : AccountView
  delegate  : AccountView
  authority : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict   : Option UInt64
  amount    : UInt64

@[inline] def process (ctx : Context) (check : Option MintCheck := none) : SolanaM Unit := do
  let src := ctx.source
  requireUsable src
  if let some check := check then requireMintMatches src check false
  Authority.requireOwner (fieldPtr src TokenAccount.owner) ctx.authority ctx.verdict
  storeU8 (fieldPtr src TokenAccount.delegateTag) 0 1
  copyKey (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr ctx.delegate)
  storeU64 (fieldPtr src TokenAccount.delegatedAmount) 0 ctx.amount

end LeanToken.Approve

namespace LeanToken.Revoke

open Layout

abbrev discriminator : UInt8 := 5

/-- The source's state, rejecting what is not a token account. Split from `process`
    because a missing authority is reported only after this. -/
@[inline] def loadSource (src : AccountView) : SolanaM UInt8 := do
  let state ← loadState src false
  if state != AccountState.initialized then requireValidState state
  return state

/-- The delegate may revoke its own delegation; otherwise only the owner may. -/
@[inline] def process (src authority : AccountView) (verdict : Option UInt64) : SolanaM Unit := do
  let state ← loadSource src
  SolanaM.require (state == AccountState.initialized) TokenError.accountFrozen
  let authorityKey := AccountView.keyPtr authority
  let mut byDelegate := false
  if (← loadU8 (fieldPtr src TokenAccount.delegateTag) 0) == 1 then
    byDelegate ← keyEq (fieldPtr src TokenAccount.delegate) authorityKey
  if !byDelegate then
    requireKeyEq (fieldPtr src TokenAccount.owner) authorityKey TokenError.ownerMismatch
  Authority.requireApproval authority verdict
  storeU8 (fieldPtr src TokenAccount.delegateTag) 0 0
  storeU64 (fieldPtr src TokenAccount.delegatedAmount) 0 0

end LeanToken.Revoke
