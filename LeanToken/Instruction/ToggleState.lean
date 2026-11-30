/-
  FreezeAccount (10) and ThawAccount (11)

  Accounts: account, mint, freeze authority, multisig signers. No data.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.ToggleState

open Layout

abbrev freezeDiscriminator : UInt8 := 10
abbrev thawDiscriminator   : UInt8 := 11

structure Context where
  account   : AccountView
  mint      : AccountView
  authority : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict   : Option UInt64

@[inline] def process (ctx : Context) (freeze : Bool) : SolanaM Unit := do
  let account := ctx.account
  let mint := ctx.mint
  let (expected, target) :=
    if freeze then (AccountState.initialized, AccountState.frozen)
    else (AccountState.frozen, AccountState.initialized)
  -- The state together with the wrapped-SOL tag: one comparison for the usual
  -- account, which is in the expected state and not wrapped SOL.
  let word ← loadStateWord account false
  if word.toUInt64 != expected.toUInt64 then
    let state := word.toUInt8
    if state != expected then
      requireValidState state
      SolanaM.fail TokenError.invalidState
    SolanaM.require (word.toUInt64 != expected.toUInt64 + 0x100) TokenError.nativeNotSupported
  requireKeyEq (AccountView.keyPtr mint) (fieldPtr account TokenAccount.mint)
    TokenError.mintMismatch
  -- Likewise the mint's initialized flag and freeze-authority tag are adjacent.
  SolanaM.require ((← AccountView.dataLen mint) == Mint.size) Err.invalidAccountData
  if (← loadU16 (fieldPtr mint Mint.isInitialized) 0) != initializedWithFreezeAuthority then
    requireMint mint true
    SolanaM.require ((← loadU8 (fieldPtr mint Mint.freezeAuthTag) 0) == 1)
      TokenError.mintCannotFreeze
  Authority.requireOwner (fieldPtr mint Mint.freezeAuth) ctx.authority ctx.verdict
  storeU8 (fieldPtr account TokenAccount.state) 0 target

end LeanToken.ToggleState
