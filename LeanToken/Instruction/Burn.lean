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
  /-- Yields the address of the executing program's id. With `none`, the caller
      sees to the one thing it is for: that the program owns the accounts when
      nothing is burned. -/
  programId : Option (SolanaM Ptr)
  amount    : UInt64

@[inline] def process (ctx : Context) (decimals : Option UInt8 := none) : SolanaM Unit := do
  let src := ctx.source
  let mint := ctx.mint
  -- An invalid source is reported before an invalid mint, and a frozen or
  -- wrapped-SOL one only after it; the usual source skips both with one
  -- comparison each.
  let srcWord ← loadStateWord src false
  if srcWord != plainStateWord then
    if srcWord.toUInt8 != AccountState.initialized then requireValidState srcWord.toUInt8
  requireMint mint false
  if srcWord != plainStateWord then
    SolanaM.require (srcWord.toUInt8 == AccountState.initialized) TokenError.accountFrozen
    SolanaM.require (srcWord != nativeStateWord) TokenError.nativeNotSupported
  let srcAmount ← loadU64 (fieldPtr src TokenAccount.amount) 0
  SolanaM.require (srcAmount >= ctx.amount) TokenError.insufficientFunds
  requireKeyEq (AccountView.keyPtr mint) (fieldPtr src TokenAccount.mint)
    TokenError.mintMismatch
  if let some decimals := decimals then
    SolanaM.require ((← loadU8 (fieldPtr mint Mint.decimals) 0) == decimals)
      TokenError.mintDecimalsMismatch
  if !(← ownerIsSystemOrIncinerator src) then
    Authority.requireSpend src ctx.authority ctx.verdict ctx.amount (consume := true)
  let supply ← loadU64 (fieldPtr mint Mint.supply) 0
  let supply' := supply - ctx.amount
  if supply' >= supply then
    -- The supply did not shrink: the amount is zero, or it exceeds the supply and
    -- the difference wrapped around. One comparison on the common path covers both.
    SolanaM.require (ctx.amount == 0) TokenError.overflow
    if let some programId := ctx.programId then
      let programId ← programId
      requireOwnedByProgram src programId
      requireOwnedByProgram mint programId
  else
    storeU64 (fieldPtr src TokenAccount.amount) 0 (srcAmount - ctx.amount)
    storeU64 (fieldPtr mint Mint.supply) 0 supply'

end LeanToken.Burn
