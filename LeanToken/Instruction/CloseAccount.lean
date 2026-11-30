/-
  CloseAccount (9)

  Accounts: source, destination, authority, multisig signers. No data.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.CloseAccount

open Layout

abbrev discriminator : UInt8 := 9

structure Context where
  source      : AccountView
  destination : AccountView
  authority   : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict     : Option UInt64
  ix          : Ptr

/-- Hand the account back to the system program: no owner, no lamports, no data. -/
@[inline] def close (acc : AccountView) : SolanaM Unit := do
  let owner := AccountView.ownerPtr acc
  storeU64 owner 0 0
  storeU64 owner 8 0
  storeU64 owner 16 0
  storeU64 owner 24 0
  AccountView.setLamports acc 0
  storeU64 acc ABI.accDataLenOffset 0

@[inline] def process (ctx : Context) : SolanaM Unit := do
  let src := ctx.source
  let dst := ctx.destination
  SolanaM.require (src != dst) Err.invalidAccountData
  -- Only wrapped SOL may be closed with a balance. The usual account, initialized
  -- and not wrapped, is told by one comparison of its state word.
  let word ← loadStateWord src false
  let mut mustBeEmpty := true
  if word != plainStateWord then
    if word.toUInt8 != AccountState.initialized then requireValidState word.toUInt8
    mustBeEmpty := word.toUInt64 >>> 8 != 1
  if mustBeEmpty then
    SolanaM.require ((← loadU64 (fieldPtr src TokenAccount.amount) 0) == 0)
      TokenError.nonNativeHasBalance
  if ← ownerIsSystemOrIncinerator src then
    SolanaM.require (← isIncinerator (AccountView.keyPtr dst)) Err.invalidAccountData
  else
    let closer :=
      if (← loadU8 (fieldPtr src TokenAccount.closeAuthTag) 0) == 1
      then fieldPtr src TokenAccount.closeAuth
      else fieldPtr src TokenAccount.owner
    requireKeyEq closer (AccountView.keyPtr ctx.authority) TokenError.ownerMismatch
    Authority.requireApproval ctx.authority ctx.verdict
  let lamports ← checkedAdd64 (← AccountView.lamports dst) (← AccountView.lamports src)
  AccountView.setLamports dst lamports
  close src

end LeanToken.CloseAccount
