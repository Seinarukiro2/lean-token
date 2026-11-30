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

namespace Mint
  abbrev size          : UInt64 := 82
  abbrev authorityTag  : UInt64 := 0
  abbrev authority     : UInt64 := 4
  abbrev supply        : UInt64 := 36
  abbrev decimals      : UInt64 := 44
  abbrev isInitialized : UInt64 := 45
  abbrev freezeAuthTag : UInt64 := 46
  abbrev freezeAuth    : UInt64 := 50
end Mint

/-- The state byte and the byte after it, the first of the wrapped-SOL tag, read
    together as a `u16`: this value for an initialized account that is not wrapped
    SOL, which lets one comparison stand for two. -/
abbrev plainStateWord  : UInt16 := 0x0001
/-- The same for an initialized account that is wrapped SOL. -/
abbrev nativeStateWord : UInt16 := 0x0101

/-- A mint's initialized flag and the first byte of its freeze-authority tag, read
    together as a `u16`, when both are set. -/
abbrev initializedWithFreezeAuthority : UInt16 := 0x0101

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

/- `So11111111111111111111111111111111111111112`, the wrapped-SOL mint. -/
namespace NativeMintId
  abbrev limb0 : UInt64 := 0x8481abfe57889b06
  abbrev limb1 : UInt64 := 0x35c01846637f68fb
  abbrev limb2 : UInt64 := 0x553beb1adc39c4da
  abbrev limb3 : UInt64 := 0x0100000000f0a098
end NativeMintId

/- `SysvarRent111111111111111111111111111111111` as little-endian limbs. -/
namespace RentId
  abbrev limb0 : UInt64 := 0x515c2c1917d5a706
  abbrev limb1 : UInt64 := 0x7ff14a3d4cc98c21
  abbrev limb2 : UInt64 := 0x44fda19b08eeda58
  abbrev limb3 : UInt64 := 0x000000008ad9dbe3
end RentId

/- The `Rent` sysvar as `sol_get_rent_sysvar` writes it. -/
namespace Rent
  abbrev size             : UInt64 := 24
  abbrev lamportsPerByte  : UInt64 := 0
  /-- An `f64`, compared here only as a bit pattern. -/
  abbrev threshold        : UInt64 := 8
  abbrev thresholdTwo     : UInt64 := 0x4000000000000000
  abbrev thresholdOne     : UInt64 := 0x3FF0000000000000
  /-- Bytes of account metadata that rent is charged for besides the data. -/
  abbrev storageOverhead  : UInt64 := 128
end Rent

/- `1nc1nerator11111111111111111111111111111111` as little-endian limbs. -/
namespace IncineratorId
  abbrev limb0 : UInt64 := 0x6011348d72903300
  abbrev limb1 : UInt64 := 0xdb00ffbf11c9bd79
  abbrev limb2 : UInt64 := 0xa69cf7cccd2e4dd4
  abbrev limb3 : UInt64 := 0x00000000e13800e1
end IncineratorId

/-- The first two header bytes of a serialized account, read as a `u16`, when it is
    not a duplicate (`0xFF`) and signed the transaction (`1`). -/
abbrev signedNonDupHeader   : UInt16 := 0x01FF
/-- The same for an account that did not sign. -/
abbrev unsignedNonDupHeader : UInt16 := 0x00FF

/- Input-buffer offsets that are fixed once the first two accounts are distinct
    165-byte token accounts. -/
namespace TransferFrame
  abbrev numAccounts : UInt64 := 0
  abbrev source      : UInt64 := 0x0008
  abbrev destination : UInt64 := 0x2910
  abbrev authority   : UInt64 := 0x5218
  /-- Instruction-data length, before adding the aligned authority data length. -/
  abbrev ixLenBase   : UInt64 := 0x7a78

  /-- A transfer to the source itself: the destination entry is an 8-byte duplicate
      marker, so the authority follows it directly. -/
  abbrev selfAuthority : UInt64 := 0x2918
  abbrev selfIxLenBase : UInt64 := 0x5178

  theorem destination_eq : destination = source + accountStride TokenAccount.size := by decide
  theorem authority_eq : authority = destination + accountStride TokenAccount.size := by decide
  theorem ixLenBase_eq : ixLenBase = authority + accountStride 0 := by decide
  theorem selfAuthority_eq : selfAuthority = destination + 8 := by decide
  theorem selfIxLenBase_eq : selfIxLenBase = selfAuthority + accountStride 0 := by decide
end TransferFrame

/- The same for `TransferChecked`: source, mint, destination, authority. -/
namespace TransferCheckedFrame
  abbrev source      : UInt64 := 0x0008
  abbrev mint        : UInt64 := 0x2910
  abbrev destination : UInt64 := 0x51c8
  abbrev authority   : UInt64 := 0x7ad0
  abbrev ixLenBase   : UInt64 := 0xa330

  abbrev selfAuthority : UInt64 := 0x51d0
  abbrev selfIxLenBase : UInt64 := 0x7a30

  theorem selfAuthority_eq : selfAuthority = destination + 8 := by decide
  theorem selfIxLenBase_eq : selfIxLenBase = selfAuthority + accountStride 0 := by decide
  theorem mint_eq : mint = source + accountStride TokenAccount.size := by decide
  theorem destination_eq : destination = mint + accountStride Mint.size := by decide
  theorem authority_eq : authority = destination + accountStride TokenAccount.size := by decide
  theorem ixLenBase_eq : ixLenBase = authority + accountStride 0 := by decide
end TransferCheckedFrame

end LeanToken.Layout
