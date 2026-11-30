/-
  The instructions that change nothing and answer through the return data.

  GetAccountDataSize (21): mint. No data. Returns the size of a token account.
  AmountToUiAmount (23): mint. Data: `amount : u64`. Returns the amount as decimal
  text, with the mint's decimals behind a point and no trailing zeros.
  UiAmountToAmount (24): mint. Data: such a text. Returns the amount as a `u64`.
-/
import LeanToken.State

open LeanSVM

namespace LeanToken

/-- Require a mint of this program, as the instructions that only read one do. -/
@[inline] def requireReadableMint (mint : AccountView) (programId : Ptr) : SolanaM Unit := do
  requireOwnedByProgram mint programId
  requireValidMint mint

/-- Return a `u64` to the caller. -/
@[inline] def returnU64 (value : UInt64) : SolanaM Unit := do
  let buffer ← stackAlloc 8
  storeU64 buffer 0 value
  setReturnData buffer 8

namespace Ascii
  abbrev zero  : UInt8 := 0x30
  abbrev point : UInt8 := 0x2E
  abbrev plus  : UInt8 := 0x2B
end Ascii

/-- How many of the `count` bytes ending before `stop` are left once the zeros at
    their end are dropped. -/
def trimmedLength (stop : Ptr) (count : UInt64) : SolanaM UInt64 := do
  if h : count = 0 then
    return 0
  else
    if (← loadU8 (stop - 1) 0) != Ascii.zero then return count
    trimmedLength (stop - 1) (count - 1)
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

end LeanToken

namespace LeanToken.GetAccountDataSize

open Layout

abbrev discriminator : UInt8 := 21

/-- The caller has checked the number of accounts. -/
@[inline] def process (mint : AccountView) (programId : Ptr) : SolanaM Unit := do
  requireReadableMint mint programId
  returnU64 TokenAccount.size

end LeanToken.GetAccountDataSize

namespace LeanToken.AmountToUiAmount

open Layout

abbrev discriminator : UInt8 := 23

/-- The longest text: a zero, the point and 255 decimals. -/
abbrev capacity : UInt64 := 257

@[inline] def digit (value : UInt64) : UInt8 := (value % 10).toUInt8 + Ascii.zero

/-- Write the `count` lowest decimal digits of `value` so that they end before
    `stop`, over zeros already there: once only zeros are left to write, it stops.
    What is left of `value`. -/
def writeFraction (stop : Ptr) (count value : UInt64) : SolanaM UInt64 := do
  if h : count = 0 then
    return value
  else
    if value == 0 then return 0
    storeU8 (stop - 1) 0 (digit value)
    writeFraction (stop - 1) (count - 1) (value / 10)
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- Write `value` in decimal so that it ends before `stop`; where it starts. -/
def writeWhole (stop : Ptr) (value : UInt64) : SolanaM Ptr := do
  storeU8 (stop - 1) 0 (digit value)
  if h : value < 10 then
    return stop - 1
  else
    writeWhole (stop - 1) (value / 10)
termination_by value.toNat
decreasing_by
  have hge : ¬ value.toNat < 10 := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  rw [UInt64.toNat_div]
  exact Nat.div_lt_self (by omega) (by decide)

/-- The caller has checked the data length and the number of accounts. -/
@[inline] def process (mint : AccountView) (ix programId : Ptr) : SolanaM Unit := do
  requireReadableMint mint programId
  let decimals := (← loadU8 (fieldPtr mint Mint.decimals) 0).toUInt64
  let buffer ← stackAlloc capacity
  let stop := buffer + capacity
  let amount ← loadU64 ix 9
  let point := stop - decimals - 1
  -- The text is written from its end: the decimals, the point, the whole part.
  -- Zero has no decimals to show, and neither has a mint without any.
  let mut whole := amount
  let mut kept := 0
  if amount != 0 && decimals != 0 then
    memset (point + 1) Ascii.zero.toUInt64 decimals
    whole ← writeFraction stop decimals amount
    kept ← trimmedLength stop decimals
  -- With no decimal left to show there is no point either.
  let start ←
    if kept == 0 then writeWhole (point + 1) whole
    else do
      storeU8 point 0 Ascii.point
      writeWhole point whole
  setReturnData start (point + 1 + kept - start)

end LeanToken.AmountToUiAmount

namespace LeanToken.UiAmountToAmount

open Layout

abbrev discriminator : UInt8 := 24

/-- Whether the `count` bytes from `cursor` on are UTF-8. A decoder is waiting for
    `pending` more bytes of a character, the next of them within `low` to `high`:
    the narrower ranges rule out overlong forms, surrogates and code points past
    U+10FFFF. -/
def isUtf8 (cursor : Ptr) (count pending low high : UInt64) : SolanaM Bool := do
  if h : count = 0 then
    return pending == 0
  else
    let byte := (← loadU8 cursor 0).toUInt64
    if pending != 0 then
      if byte < low || byte > high then return false
      isUtf8 (cursor + 1) (count - 1) (pending - 1) 0x80 0xBF
    else if byte < 0x80 then isUtf8 (cursor + 1) (count - 1) 0 0 0
    else if byte < 0xC2 then return false
    else if byte < 0xE0 then isUtf8 (cursor + 1) (count - 1) 1 0x80 0xBF
    else if byte == 0xE0 then isUtf8 (cursor + 1) (count - 1) 2 0xA0 0xBF
    else if byte == 0xED then isUtf8 (cursor + 1) (count - 1) 2 0x80 0x9F
    else if byte < 0xF0 then isUtf8 (cursor + 1) (count - 1) 2 0x80 0xBF
    else if byte == 0xF0 then isUtf8 (cursor + 1) (count - 1) 3 0x90 0xBF
    else if byte < 0xF4 then isUtf8 (cursor + 1) (count - 1) 3 0x80 0xBF
    else if byte == 0xF4 then isUtf8 (cursor + 1) (count - 1) 3 0x80 0x8F
    else return false
termination_by count.toNat
decreasing_by all_goals exact UInt64.toNat_pred_lt h

/-- The top bit of each byte of a word: clear in all of them if they are ASCII. -/
abbrev highBits : UInt64 := 0x8080808080808080

/-- Whether the `count` bytes from `cursor` on are ASCII, taken a word at a time.
    The last word may reach up to seven bytes past them: the input always holds
    more there, the program id if nothing else. -/
def isAscii (cursor : Ptr) (count : UInt64) : SolanaM Bool := do
  if h : count < 8 then
    let within := (1 <<< (count * 8)) - 1
    return (← loadU64 cursor 0) &&& within &&& highBits == 0
  else
    if (← loadU64 cursor 0) &&& highBits != 0 then return false
    isAscii (cursor + 8) (count - 8)
termination_by count.toNat
decreasing_by exact UInt64.toNat_sub_lt (by decide) h

/-- Reject text that is not UTF-8. Split from `process` because too few accounts is
    reported only after this. The caller has checked that there is a discriminator. -/
@[inline] def requireText (ix : Ptr) : SolanaM Unit := do
  let text := ix + 9
  let length := (← loadU64 ix 0) - 1
  if !(← isAscii text length) then
    SolanaM.require (← isUtf8 text length 0 0 0) TokenError.invalidInstruction

/-- How many of the `count` bytes from `cursor` on come before the first point. -/
def lengthToPoint (cursor : Ptr) (count : UInt64) (length : UInt64 := 0) : SolanaM UInt64 := do
  if h : count = 0 then
    return length
  else
    if (← loadU8 cursor 0) == Ascii.point then return length
    lengthToPoint (cursor + 1) (count - 1) (length + 1)
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- The largest value that a further digit can still be appended to. -/
abbrev maxBeforeDigit : UInt64 := 1844674407370955161

/-- Append the `count` decimal digits from `cursor` on to `value`. -/
def readDigits (cursor : Ptr) (count value : UInt64) : SolanaM UInt64 := do
  if h : count = 0 then
    return value
  else
    -- A byte below the digits wraps around to a large number.
    let digit := (← loadU8 cursor 0).toUInt64 - Ascii.zero.toUInt64
    SolanaM.require (digit <= 9 && value <= maxBeforeDigit) Err.invalidArgument
    let value := value * 10 + digit
    SolanaM.require (value >= digit) Err.invalidArgument
    readDigits (cursor + 1) (count - 1) value
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- Append `count` zeros to `value`. -/
def appendZeros (count value : UInt64) : SolanaM UInt64 := do
  if h : count = 0 then
    return value
  else
    if value == 0 then return 0
    SolanaM.require (value <= maxBeforeDigit) Err.invalidArgument
    appendZeros (count - 1) (value * 10)
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

/-- The text is a whole part and, behind a point, a fraction of at most the mint's
    decimals; either may be empty, but not both. The amount is the digits of both,
    the fraction padded with zeros to the decimals, and may carry a leading plus.
    The caller has checked the text with `requireText` and the number of accounts. -/
@[inline] def process (mint : AccountView) (ix programId : Ptr) : SolanaM Unit := do
  requireReadableMint mint programId
  let decimals := (← loadU8 (fieldPtr mint Mint.decimals) 0).toUInt64
  let text := ix + 9
  let length := (← loadU64 ix 0) - 1
  let wholeLength ← lengthToPoint text length
  let mut fraction := text + length
  let mut fractionLength := 0
  if wholeLength != length then
    fraction := text + wholeLength + 1
    let behindPoint := length - wholeLength - 1
    -- A second point is one too many.
    SolanaM.require ((← lengthToPoint fraction behindPoint) == behindPoint) Err.invalidArgument
    fractionLength ← trimmedLength (fraction + behindPoint) behindPoint
  SolanaM.require (wholeLength + fractionLength != 0) Err.invalidArgument
  SolanaM.require (fractionLength <= decimals) Err.invalidArgument
  SolanaM.require (wholeLength + decimals <= AmountToUiAmount.capacity) Err.invalidArgument
  -- A plus may lead the digits, in whichever part comes first, but not stand alone.
  let mut whole := text
  let mut wholeDigits := wholeLength
  let mut fractionDigits := fractionLength
  let first := if wholeLength != 0 then text else fraction
  if (← loadU8 first 0) == Ascii.plus then
    SolanaM.require (wholeLength + decimals >= 2) Err.invalidArgument
    if wholeLength != 0 then
      whole := text + 1
      wholeDigits := wholeLength - 1
    else
      fraction := fraction + 1
      fractionDigits := fractionLength - 1
  let amount ← readDigits whole wholeDigits 0
  let amount ← readDigits fraction fractionDigits amount
  returnU64 (← appendZeros (decimals - fractionLength) amount)

end LeanToken.UiAmountToAmount
