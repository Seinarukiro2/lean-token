/-
  Burn (8) and BurnChecked (15)

  Accounts: source, mint, authority, multisig signers. Data: `amount : u64`, and for the
  checked form `decimals : u8`.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.Burn

open Layout

abbrev discriminator        : UInt8 := 8
abbrev checkedDiscriminator : UInt8 := 15

structure Context where
  source    : AccountView
  mint      : AccountView
  authority : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict   : Option UInt64
  ix        : Ptr
  amount    : UInt64

@[inline] def process (ctx : Context) (decimals : Option UInt8 := none) : SolanaM Unit := do
  let src := ctx.source
  let mint := ctx.mint
  let srcState ← loadState src false
  if srcState != AccountState.initialized then requireValidState srcState
  requireMint mint false
  SolanaM.require (srcState == AccountState.initialized) TokenError.accountFrozen
  SolanaM.require ((← loadU8 (fieldPtr src TokenAccount.nativeTag) 0) != 1)
    TokenError.nativeNotSupported
  let srcAmount ← loadU64 (fieldPtr src TokenAccount.amount) 0
  SolanaM.require (srcAmount >= ctx.amount) TokenError.insufficientFunds
  requireKeyEq (AccountView.keyPtr mint) (fieldPtr src TokenAccount.mint)
    TokenError.mintMismatch
  if let some decimals := decimals then
    SolanaM.require ((← loadU8 (fieldPtr mint Mint.decimals) 0) == decimals)
      TokenError.mintDecimalsMismatch
  if !(← ownerIsSystemOrIncinerator src) then
    Authority.requireSpend src ctx.authority ctx.verdict ctx.amount (consume := true)
  if ctx.amount == 0 then
    requireOwnedByProgram src ctx.ix
    requireOwnedByProgram mint ctx.ix
  else
    let supply ← loadU64 (fieldPtr mint Mint.supply) 0
    SolanaM.require (supply >= ctx.amount) TokenError.overflow
    storeU64 (fieldPtr src TokenAccount.amount) 0 (srcAmount - ctx.amount)
    storeU64 (fieldPtr mint Mint.supply) 0 (supply - ctx.amount)

end LeanToken.Burn
