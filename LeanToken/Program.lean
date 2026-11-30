import LeanToken.Transfer

open LeanSVM

namespace LeanToken

open Layout

/-- An input buffer with at least three accounts, walked once. -/
structure Parsed where
  numAccounts : UInt64
  first       : AccountView
  /-- Second and third entries; either may be a duplicate marker. -/
  second      : Ptr
  third       : Ptr
  /-- The entry after the third: more accounts, or the instruction data. -/
  rest        : Ptr
  ix          : Ptr
  ixLen       : UInt64

/-- The account at `entry`, one of the first three entries: itself, or the one of
    the first two it duplicates. -/
@[inline] def Parsed.resolve (p : Parsed) (entry : Ptr) : SolanaM AccountView := do
  let marker ← loadU8 entry ABI.accDupOffset
  if marker == ABI.nonDupMarker then return entry
  if marker == 0 then return p.first
  return p.second

@[inline] def processTransfer (p : Parsed) : SolanaM Unit := do
  SolanaM.require (p.ixLen >= 9) TokenError.invalidInstruction
  let destination ← p.resolve p.second
  Transfer.process {
    source      := p.first
    destination
    authority   := ← p.resolve p.third
    signers     := { first := p.first, cursor := p.rest, count := p.numAccounts - 3 }
    ix          := p.ix
    ixLen       := p.ixLen
    amount      := ← loadU64 p.ix 9
  } { selfTransfer := destination == p.first, sized := false, direct := false }

/-- Fewer than three accounts cannot succeed, but malformed data is reported first. -/
@[inline] def processFewAccounts (input : Ptr) (numAccounts : UInt64) : SolanaM Unit := do
  let ix ← skipEntries (Input.firstAccount input) numAccounts
  let ixLen ← loadU64 ix 0
  SolanaM.require (ixLen >= 1) TokenError.invalidInstruction
  SolanaM.require ((← loadU8 ix 8) == Transfer.discriminator) TokenError.invalidInstruction
  SolanaM.require (ixLen >= 9) TokenError.invalidInstruction
  SolanaM.fail Err.notEnoughAccountKeys

@[noinline] def processGeneral (input : Ptr) : SolanaM Unit := do
  let numAccounts ← Input.numAccounts input
  if numAccounts < 3 then
    processFewAccounts input numAccounts
  else
    let first := Input.firstAccount input
    -- The first entry is never a duplicate.
    let second := first + accountStride (← AccountView.dataLen first)
    let third ← nextEntry second
    let rest ← nextEntry third
    let ix ← if numAccounts == 3 then pure rest else skipEntries rest (numAccounts - 3)
    let ixLen ← loadU64 ix 0
    SolanaM.require (ixLen >= 1) TokenError.invalidInstruction
    if (← loadU8 ix 8) == Transfer.discriminator then
      processTransfer { numAccounts, first, second, third, rest, ix, ixLen }
    else
      SolanaM.fail TokenError.invalidInstruction

def entrypoint (input : Ptr) : SolanaM Unit := do
  match ← Transfer.parseFrame input with
  | some ctx => Transfer.process ctx Transfer.frameKnown
  | none     => processGeneral input

end LeanToken
