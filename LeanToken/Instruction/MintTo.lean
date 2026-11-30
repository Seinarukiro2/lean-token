/-
  MintTo (7) and MintToChecked (14)

  Accounts: mint, destination, mint authority, multisig signers. Data: `amount : u64`,
  and for the checked form `decimals : u8`.
-/
import LeanToken.Authority

open LeanSVM

namespace LeanToken.MintTo

open Layout

abbrev discriminator        : UInt8 := 7
abbrev checkedDiscriminator : UInt8 := 14

structure Context where
  mint        : AccountView
  destination : AccountView
  authority   : AccountView
  /-- The outcome of `Authority.verdict` if already known; `none` if the authority
      is not `Multisig`-sized and its signature is still to be checked. -/
  verdict     : Option UInt64
  /-- Yields the address of the executing program's id. With `none`, the caller
      sees to the one thing it is for: that the program owns the accounts when
      nothing is minted. -/
  programId   : Option (SolanaM Ptr)
  amount      : UInt64

@[inline] def process (ctx : Context) (decimals : Option UInt8 := none) : SolanaM Unit := do
  let mint := ctx.mint
  let dst := ctx.destination
  requirePlain dst
  requireKeyEq (AccountView.keyPtr mint) (fieldPtr dst TokenAccount.mint)
    TokenError.mintMismatch
  match decimals with
  | none          => requireMint mint false
  | some decimals => requireMintWithDecimals mint decimals false
  SolanaM.require ((← loadU8 (fieldPtr mint Mint.authorityTag) 0) == 1) TokenError.fixedSupply
  requireKeyEq (fieldPtr mint Mint.authority) (AccountView.keyPtr ctx.authority)
    TokenError.ownerMismatch
  Authority.requireApproval ctx.authority ctx.verdict
  let supply ← loadU64 (fieldPtr mint Mint.supply) 0
  let supply' := supply + ctx.amount
  if supply' <= supply then
    -- The supply did not grow: the amount is zero, or the sum wrapped around. One
    -- comparison on the common path covers both.
    SolanaM.require (ctx.amount == 0) TokenError.overflow
    if let some programId := ctx.programId then
      let programId ← programId
      requireOwnedByProgram mint programId
      requireOwnedByProgram dst programId
  else
    let dstAmount ← loadU64 (fieldPtr dst TokenAccount.amount) 0
    let dstAmount' := dstAmount + ctx.amount
    SolanaM.require (dstAmount' >= dstAmount) TokenError.overflow
    storeU64 (fieldPtr mint Mint.supply) 0 supply'
    storeU64 (fieldPtr dst TokenAccount.amount) 0 dstAmount'

end LeanToken.MintTo
