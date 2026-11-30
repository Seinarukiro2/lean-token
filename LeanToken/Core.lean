import LeanToken.Layout

open LeanSVM

namespace LeanToken

/- `TokenError` codes, numbered as in `spl-token`. -/
namespace TokenError
  /-- `Custom(0)`, which the runtime encodes as `1 << 32` because `0` means success. -/
  abbrev notRentExempt        : UInt64 := 0x100000000
  abbrev insufficientFunds    : UInt64 := 1
  abbrev invalidMint          : UInt64 := 2
  abbrev mintMismatch         : UInt64 := 3
  abbrev ownerMismatch        : UInt64 := 4
  abbrev fixedSupply          : UInt64 := 5
  abbrev alreadyInUse         : UInt64 := 6
  abbrev invalidNumberOfProvidedSigners : UInt64 := 7
  abbrev invalidNumberOfRequiredSigners : UInt64 := 8
  abbrev nativeNotSupported   : UInt64 := 10
  abbrev nonNativeHasBalance  : UInt64 := 11
  abbrev invalidInstruction   : UInt64 := 12
  abbrev invalidState         : UInt64 := 13
  abbrev overflow             : UInt64 := 14
  abbrev authorityTypeNotSupported : UInt64 := 15
  abbrev mintCannotFreeze     : UInt64 := 16
  abbrev accountFrozen        : UInt64 := 17
  abbrev mintDecimalsMismatch : UInt64 := 18
  abbrev nonNativeNotSupported : UInt64 := 19
end TokenError

@[inline] def fieldPtr (acc : AccountView) (field : UInt64) : Ptr :=
  acc + (ABI.accDataOffset + field)

@[inline] def keyEq (a b : Ptr) : SolanaM Bool := do
  if (← loadU64 a 0)  != (← loadU64 b 0)  then return false
  if (← loadU64 a 8)  != (← loadU64 b 8)  then return false
  if (← loadU64 a 16) != (← loadU64 b 16) then return false
  return (← loadU64 a 24) == (← loadU64 b 24)

@[inline] def requireKeyEq (a b : Ptr) (error : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 a 0)  == (← loadU64 b 0))  error
  SolanaM.require ((← loadU64 a 8)  == (← loadU64 b 8))  error
  SolanaM.require ((← loadU64 a 16) == (← loadU64 b 16)) error
  SolanaM.require ((← loadU64 a 24) == (← loadU64 b 24)) error

@[inline] def copyKey (dst src : Ptr) : SolanaM Unit := do
  storeU64 dst 0  (← loadU64 src 0)
  storeU64 dst 8  (← loadU64 src 8)
  storeU64 dst 16 (← loadU64 src 16)
  storeU64 dst 24 (← loadU64 src 24)

/-- Address of the executing program's id, given the address of the
    instruction-data length that precedes the data and the id. -/
@[inline] def programIdAfter (ix : Ptr) : SolanaM Ptr := return ix + (← loadU64 ix 0) + 8

/-- Whether the key at `a` consists of the given little-endian limbs. -/
@[inline] def keyIs (a : Ptr) (l0 l1 l2 l3 : UInt64) : SolanaM Bool := do
  if (← loadU64 a 0)  != l0 then return false
  if (← loadU64 a 8)  != l1 then return false
  if (← loadU64 a 16) != l2 then return false
  return (← loadU64 a 24) == l3

theorem UInt64.toNat_pred_lt {n : UInt64} (h : ¬ n = 0) : (n - 1).toNat < n.toNat := by
  have hpos : 0 < n.toNat := by
    have : n.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
  omega

/-- The serialized entry after `entry`; a duplicate entry is a bare 8-byte marker. -/
@[inline] def nextEntry (entry : Ptr) : SolanaM Ptr := do
  if (← loadU8 entry ABI.accDupOffset) == ABI.nonDupMarker then
    return entry + Layout.accountStride (← AccountView.dataLen entry)
  else
    return entry + 8

def skipEntries (entry : Ptr) (count : UInt64) : SolanaM Ptr := do
  if h : count = 0 then
    return entry
  else
    skipEntries (← nextEntry entry) (count - 1)
termination_by count.toNat
decreasing_by exact UInt64.toNat_pred_lt h

end LeanToken
