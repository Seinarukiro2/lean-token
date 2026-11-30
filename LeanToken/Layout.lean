import LeanSVM

open LeanSVM

namespace LeanToken.Layout

/-- Distance between consecutive serialized accounts, the first holding `dataLen` bytes. -/
@[inline] def accountStride (dataLen : UInt64) : UInt64 :=
  (dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask

namespace TokenAccount
  abbrev size            : UInt64 := 165
  abbrev mint            : UInt64 := 0
  abbrev owner           : UInt64 := 32
  abbrev amount          : UInt64 := 64
  abbrev delegateTag     : UInt64 := 72
  abbrev delegate        : UInt64 := 76
  abbrev state           : UInt64 := 108
  abbrev nativeTag       : UInt64 := 109
  abbrev nativeReserve   : UInt64 := 113
  abbrev delegatedAmount : UInt64 := 121
  abbrev closeAuthTag    : UInt64 := 129
  abbrev closeAuth       : UInt64 := 133
end TokenAccount

namespace AccountState
  abbrev uninitialized : UInt8 := 0
  abbrev initialized   : UInt8 := 1
  abbrev frozen        : UInt8 := 2
end AccountState

namespace Multisig
  abbrev size          : UInt64 := 355
  abbrev required      : UInt64 := 0
  abbrev count         : UInt64 := 1
  abbrev isInitialized : UInt64 := 2
  abbrev signers       : UInt64 := 3
  abbrev maxSigners    : UInt64 := 11
end Multisig

/- `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb` as little-endian limbs. -/
namespace Token2022Id
  abbrev limb0 : UInt64 := 0xde8f75eee1f6dd06
  abbrev limb1 : UInt64 := 0xdacd6ce4bc5d4218
  abbrev limb2 : UInt64 := 0x270db9834dfc1ab6
  abbrev limb3 : UInt64 := 0xfc8ba1d828f9bdfe
end Token2022Id

/- Input-buffer offsets that are fixed once the first two accounts are distinct
    165-byte token accounts. -/
namespace TransferFrame
  abbrev numAccounts : UInt64 := 0
  abbrev source      : UInt64 := 0x0008
  abbrev destination : UInt64 := 0x2910
  abbrev authority   : UInt64 := 0x5218
  /-- Instruction-data length, before adding the aligned authority data length. -/
  abbrev ixLenBase   : UInt64 := 0x7a78

  theorem destination_eq : destination = source + accountStride TokenAccount.size := by decide
  theorem authority_eq : authority = destination + accountStride TokenAccount.size := by decide
  theorem ixLenBase_eq : ixLenBase = authority + accountStride 0 := by decide
end TransferFrame

end LeanToken.Layout
