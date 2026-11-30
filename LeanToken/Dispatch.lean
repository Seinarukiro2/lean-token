import LeanToken.Instruction.Transfer
import LeanToken.Instruction.MintTo
import LeanToken.Instruction.Burn
import LeanToken.Instruction.CloseAccount
import LeanToken.Instruction.Approve
import LeanToken.Instruction.ToggleState
import LeanToken.Instruction.SetAuthority
import LeanToken.Instruction.InitializeAccount
import LeanToken.Instruction.InitializeMint
import LeanToken.Instruction.InitializeMultisig
import LeanToken.Instruction.Native
import LeanToken.Instruction.Query

/-
  The general instance of every instruction, for any accounts, and `Batch` (255),
  which runs several instructions on consecutive runs of its accounts.
-/

open LeanSVM

namespace LeanToken

open Layout

/-- Three accounts and the instruction data, located in the input. -/
structure Parsed where
  first  : AccountView
  second : AccountView
  third  : AccountView
  /-- What follows the third account: a fourth, or the instruction data. -/
  rest   : Ptr
  /-- Address of the instruction-data length, which the data follows. -/
  ix     : Ptr

namespace Parsed

/-- The `u64` following the discriminator. -/
@[inline] def amount (p : Parsed) : SolanaM UInt64 := loadU64 p.ix 9

/-- The `u8` following the amount. -/
@[inline] def decimals (p : Parsed) : SolanaM UInt8 := loadU8 p.ix 17

/-- The program id, where the runtime puts it: behind the instruction data. -/
@[inline] def programId (p : Parsed) : SolanaM Ptr := programIdAfter p.ix

end Parsed

/-! Each instruction below takes a verdict on its authority. The entrypoint passes
    `some 0` once it has seen the authority sign: that instance is inlined there,
    contains no call and keeps everything in registers. The general instances ask
    `Authority.verdict` first, the only call they return from, and say where the
    program id is, which inside a batch is not behind the data. -/

@[inline] def mintTo (p : Parsed) (verdict : Option UInt64) (decimals : Option UInt8)
    (programId : Option (SolanaM Ptr) := some p.programId) : SolanaM Unit := do
  MintTo.process {
    amount      := ← p.amount
    mint        := p.first
    destination := p.second
    authority   := p.third
    programId
    verdict } decimals

@[inline] def burn (p : Parsed) (verdict : Option UInt64) (decimals : Option UInt8)
    (programId : Option (SolanaM Ptr) := some p.programId) : SolanaM Unit := do
  Burn.process {
    amount    := ← p.amount
    source    := p.first
    mint      := p.second
    authority := p.third
    programId
    verdict } decimals

@[inline] def closeAccount (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  CloseAccount.process {
    source      := p.first
    destination := p.second
    authority   := p.third
    verdict }

@[inline] def approve (p : Parsed) (verdict : Option UInt64) : SolanaM Unit := do
  Approve.process {
    amount    := ← p.amount
    source    := p.first
    delegate  := p.second
    authority := p.third
    verdict }

@[inline] def toggleState (p : Parsed) (verdict : Option UInt64) (freeze : Bool) : SolanaM Unit :=
  ToggleState.process
    { account := p.first, mint := p.second, authority := p.third, verdict } freeze

@[inline] def unwrapLamports (p : Parsed) (verdict : Option UInt64)
    (programId : SolanaM Ptr := p.programId) : SolanaM Unit :=
  UnwrapLamports.process {
    source      := p.first
    destination := p.second
    authority   := p.third
    ix          := p.ix
    programId
    verdict }

@[inline] def withdrawExcessLamports (p : Parsed) (verdict : Option UInt64) : SolanaM Unit :=
  WithdrawExcessLamports.process {
    source      := p.first
    destination := p.second
    authority   := p.third
    verdict }

/-! The instructions that read one mint. Each has a single instance, reached from
    the general dispatch and, for an input of one account, from the entrypoint. -/

@[noinline] def getAccountDataSize (mint : AccountView) (programId : Ptr) : SolanaM Unit :=
  GetAccountDataSize.process mint programId

@[noinline] def amountToUiAmount (mint : AccountView) (ix programId : Ptr) : SolanaM Unit :=
  AmountToUiAmount.process mint ix programId

@[noinline] def uiAmountToAmount (mint : AccountView) (ix programId : Ptr) : SolanaM Unit :=
  UiAmountToAmount.process mint ix programId

/-- An instruction as the general instances take it. Its accounts are a table of
    addresses with every duplicate resolved, so that a run of the table is as good
    as a whole one: this is what lets `Batch` hand out its accounts in runs. -/
structure Request where
  accounts  : Ptr
  count     : UInt64
  /-- Address of the instruction-data length, which the data follows. -/
  ix        : Ptr
  programId : Ptr

namespace Request

@[inline] def account (r : Request) (index : UInt64) : SolanaM AccountView :=
  loadU64 r.accounts (index * 8)

@[inline] def requireAccounts (r : Request) (count : UInt64) : SolanaM Unit := do
  SolanaM.require (r.count >= count) Err.notEnoughAccountKeys

/-- Reject instruction data shorter than `length` bytes, discriminator included.
    Malformed data is reported before too few accounts. -/
@[inline] def requireData (r : Request) (length : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU64 r.ix 0) >= length) TokenError.invalidInstruction

/-- The first three accounts. The caller has checked that there are that many. -/
@[inline] def three (r : Request) : SolanaM Parsed := do
  return {
    first  := ← r.account 0
    second := ← r.account 1
    third  := ← r.account 2
    rest   := r.ix
    ix     := r.ix }

/-- Whether the account at `index` approved as an authority: `0`, or the error to
    fail with. The accounts after it are its candidate signers. Only a
    `Multisig`-sized authority takes the call: any other approved if it signed. -/
@[inline] def verdict (r : Request) (index : UInt64) : SolanaM UInt64 := do
  let authority ← r.account index
  if (← AccountView.dataLen authority) != Multisig.size then
    if ← AccountView.isSigner authority then return 0
    return Err.missingRequiredSignature
  let signers := index + 1
  Authority.verdict authority r.programId (r.accounts + signers * 8) (r.count - signers)

@[inline] def programIdThunk (r : Request) : SolanaM Ptr := pure r.programId

/-- Require `count` accounts and that the program owns those at `first` and
    `second`. The runtime checks that the program owns what it wrote to only once
    a whole batch is done, so an instruction inside one checks the accounts it
    would write to before anything else. -/
@[inline] def requireOwned (r : Request) (count first second : UInt64) : SolanaM Unit := do
  r.requireAccounts count
  requireOwnedByProgram (← r.account first) r.programId
  if second != first then requireOwnedByProgram (← r.account second) r.programId

end Request

/-- A transfer among the accounts listed from `accounts` on, given the verdict on
    its authority: checked against the mint or not, to the source itself or not.
    It does not check that the program owns the accounts of a transfer that writes
    nothing; `requireTransferOwned` does.

    Each combination is an instance of its own, and takes no more than it reads
    from: anything else it was handed would sit in a register to its end. -/
@[inline] def transfer (accounts ix : Ptr) (verdict : UInt64) (checked selfTransfer : Bool) :
    SolanaM Unit := do
  let authority : UInt64 := if checked then 3 else 2
  let check ←
    if checked then
      pure (some { mint := ← loadU64 accounts 8, decimals := ← loadU8 ix 17 : MintCheck })
    else pure none
  Transfer.process {
    amount      := ← loadU64 ix 9
    source      := ← loadU64 accounts 0
    destination := ← loadU64 accounts ((authority - 1) * 8)
    authority   := ← loadU64 accounts (authority * 8)
    programId   := none
    verdict     := some verdict
  } { selfTransfer, sized := false } check

@[noinline] def runTransfer (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit :=
  transfer accounts ix verdict false false

@[noinline] def runTransferToSelf (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit :=
  transfer accounts ix verdict false true

@[noinline] def runTransferChecked (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit :=
  transfer accounts ix verdict true false

@[noinline] def runTransferCheckedToSelf (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit :=
  transfer accounts ix verdict true true

/-- Run the instance of a transfer that fits the accounts of `r`, the destination
    being the account at `destination`. -/
@[inline] def runTransferFor (r : Request) (destination : UInt64) (checked : Bool) :
    SolanaM Unit := do
  let verdict ← r.verdict (destination + 1)
  let toSelf := (← r.account destination) == (← r.account 0)
  match checked, toSelf with
  | false, false => runTransfer r.accounts r.ix verdict
  | false, true  => runTransferToSelf r.accounts r.ix verdict
  | true,  false => runTransferChecked r.accounts r.ix verdict
  | true,  true  => runTransferCheckedToSelf r.accounts r.ix verdict

/-- After a transfer that wrote nothing, to the source itself or of no tokens,
    require what the runtime then has no occasion to: that the program owns the
    source and the destination. -/
@[inline] def requireTransferOwned (r : Request) (destination : UInt64) : SolanaM Unit := do
  let source ← r.account 0
  let destination ← r.account destination
  if destination == source then
    requireOwnedByProgram source r.programId
  else if (← loadU64 r.ix 9) == 0 then
    requireOwnedByProgram source r.programId
    requireOwnedByProgram destination r.programId

/-! Inside a batch the accounts of a transfer are checked first, as for any
    instruction there; the instance is then reached by a tail call and nothing is
    left to check after it. -/

@[noinline] def processNestedTransfer (r : Request) : SolanaM Unit := do
  r.requireOwned 2 0 1
  r.requireData 9
  r.requireAccounts 3
  runTransferFor r 1 false

@[noinline] def processNestedTransferChecked (r : Request) : SolanaM Unit := do
  r.requireOwned 3 0 2
  r.requireData 10
  r.requireAccounts 4
  runTransferFor r 2 true

@[noinline] def processTransfer (r : Request) : SolanaM Unit := do
  r.requireData 9
  r.requireAccounts 3
  runTransferFor r 1 false
  requireTransferOwned r 1

@[noinline] def processTransferChecked (r : Request) : SolanaM Unit := do
  r.requireData 10
  r.requireAccounts 4
  runTransferFor r 2 true
  requireTransferOwned r 2

/-- The first three accounts listed from `accounts` on, with the data at `ix`. -/
@[inline] def threeAt (accounts ix : Ptr) : SolanaM Parsed := do
  return {
    first  := ← loadU64 accounts 0
    second := ← loadU64 accounts 8
    third  := ← loadU64 accounts 16
    rest   := ix
    ix }

/-! Like a transfer, minting and burning leave it to `requireFirstTwoOwned` to check
    that the program owns the accounts when the amount is zero, and their instances
    take no more than they read from. -/

@[noinline] def runMintTo (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit := do
  mintTo (← threeAt accounts ix) (some verdict) none none

@[noinline] def runMintToChecked (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit := do
  mintTo (← threeAt accounts ix) (some verdict) (some (← loadU8 ix 17)) none

@[noinline] def runBurn (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit := do
  burn (← threeAt accounts ix) (some verdict) none none

@[noinline] def runBurnChecked (accounts ix : Ptr) (verdict : UInt64) : SolanaM Unit := do
  burn (← threeAt accounts ix) (some verdict) (some (← loadU8 ix 17)) none

/-- After minting or burning nothing, require what the runtime then has no occasion
    to: that the program owns the first two accounts. -/
@[inline] def requireFirstTwoOwned (r : Request) : SolanaM Unit := do
  if (← loadU64 r.ix 9) == 0 then
    requireOwnedByProgram (← r.account 0) r.programId
    requireOwnedByProgram (← r.account 1) r.programId

@[noinline] def processMintTo (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 2 0 1
  r.requireData 9
  r.requireAccounts 3
  runMintTo r.accounts r.ix (← r.verdict 2)
  requireFirstTwoOwned r

@[noinline] def processMintToChecked (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 2 0 1
  r.requireData 10
  r.requireAccounts 3
  runMintToChecked r.accounts r.ix (← r.verdict 2)
  requireFirstTwoOwned r

@[noinline] def processBurn (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 2 0 1
  r.requireData 9
  r.requireAccounts 3
  runBurn r.accounts r.ix (← r.verdict 2)
  requireFirstTwoOwned r

@[noinline] def processBurnChecked (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 2 0 1
  r.requireData 10
  r.requireAccounts 3
  runBurnChecked r.accounts r.ix (← r.verdict 2)
  requireFirstTwoOwned r

@[noinline] def processCloseAccount (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireAccounts 3
  let verdict ← r.verdict 2
  closeAccount (← r.three) (some verdict)

@[noinline] def processApprove (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireData 9
  r.requireAccounts 3
  let verdict ← r.verdict 2
  approve (← r.three) (some verdict)

@[noinline] def processApproveChecked (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireData 10
  r.requireAccounts 4
  let verdict ← r.verdict 3
  Approve.process {
    amount    := ← loadU64 r.ix 9
    source    := ← r.account 0
    delegate  := ← r.account 2
    authority := ← r.account 3
    verdict   := some verdict
  } (some { mint := ← r.account 1, decimals := ← loadU8 r.ix 17 })

@[noinline] def processRevoke (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireAccounts 1
  -- The source is examined before a missing authority is reported.
  let _ ← Revoke.loadSource (← r.account 0)
  r.requireAccounts 2
  let verdict ← r.verdict 1
  Revoke.process (← r.account 0) (← r.account 1) (some verdict)

@[noinline] def processSetAuthority (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  SetAuthority.requireData r.ix
  r.requireAccounts 2
  let verdict ← r.verdict 1
  SetAuthority.process (← r.account 0) (← r.account 1) r.ix (some verdict)

@[noinline] def processFreeze (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireAccounts 3
  let verdict ← r.verdict 2
  toggleState (← r.three) (some verdict) true

@[noinline] def processThaw (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireAccounts 3
  let verdict ← r.verdict 2
  toggleState (← r.three) (some verdict) false

@[noinline] def processInitializeMint (r : Request) (_nested : Bool) : SolanaM Unit := do
  InitializeMint.requireData r.ix
  r.requireAccounts 2
  InitializeMint.process (← r.account 0) r.ix (some (← r.account 1))

@[noinline] def processInitializeMint2 (r : Request) (_nested : Bool) : SolanaM Unit := do
  InitializeMint.requireData r.ix
  r.requireAccounts 1
  InitializeMint.process (← r.account 0) r.ix none

@[noinline] def processInitializeAccount (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireAccounts 4
  InitializeAccount.process (← r.account 0) (← r.account 1)
    (AccountView.keyPtr (← r.account 2)) r.programIdThunk (some (← r.account 3))

@[noinline] def processInitializeAccount2 (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireData InitializeAccount.Data.minLength
  r.requireAccounts 3
  InitializeAccount.process (← r.account 0) (← r.account 1)
    (r.ix + InitializeAccount.Data.owner) r.programIdThunk (some (← r.account 2))

@[noinline] def processInitializeAccount3 (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireData InitializeAccount.Data.minLength
  r.requireAccounts 2
  InitializeAccount.process (← r.account 0) (← r.account 1)
    (r.ix + InitializeAccount.Data.owner) r.programIdThunk none

@[noinline] def processInitializeImmutableOwner (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireAccounts 1
  InitializeImmutableOwner.process (← r.account 0)

@[noinline] def processInitializeMultisig (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireData 2
  r.requireAccounts 2
  InitializeMultisig.process (← r.account 0) r.ix (some (← r.account 1))
    (r.accounts + 16) (r.count - 2)

@[noinline] def processInitializeMultisig2 (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireData 2
  r.requireAccounts 1
  InitializeMultisig.process (← r.account 0) r.ix none (r.accounts + 8) (r.count - 1)

@[noinline] def processSyncNative (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireAccounts 1
  let rent ← if r.count >= 2 then pure (some (← r.account 1)) else pure none
  SyncNative.process (← r.account 0) r.programId rent

@[noinline] def processUnwrapLamports (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  UnwrapLamports.requireData r.ix
  r.requireAccounts 3
  let verdict ← r.verdict 2
  unwrapLamports (← r.three) (some verdict) r.programIdThunk

@[noinline] def processWithdrawExcessLamports (r : Request) (nested : Bool) : SolanaM Unit := do
  if nested then r.requireOwned 1 0 0
  r.requireAccounts 3
  let verdict ← r.verdict 2
  withdrawExcessLamports (← r.three) (some verdict)

@[noinline] def processGetAccountDataSize (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireAccounts 1
  getAccountDataSize (← r.account 0) r.programId

@[noinline] def processAmountToUiAmount (r : Request) (_nested : Bool) : SolanaM Unit := do
  r.requireData 9
  r.requireAccounts 1
  amountToUiAmount (← r.account 0) r.ix r.programId

@[noinline] def processUiAmountToAmount (r : Request) (_nested : Bool) : SolanaM Unit := do
  UiAmountToAmount.requireText r.ix
  r.requireAccounts 1
  uiAmountToAmount (← r.account 0) r.ix r.programId

/-- Route a request to the general instance of its instruction; the data is known
    to hold a discriminator. `nested` says that the request is part of a batch.
    Splits the discriminators into ranges first, so that none takes more than a
    few comparisons. -/
@[inline] def route (r : Request) (nested : Bool) : SolanaM Unit := do
  let d ← loadU8 r.ix 8
  if d <= 9 then
    if d == Transfer.discriminator then
      if nested then processNestedTransfer r else processTransfer r
    else if d == MintTo.discriminator then processMintTo r nested
    else if d == Burn.discriminator then processBurn r nested
    else if d == CloseAccount.discriminator then processCloseAccount r nested
    else if d == Approve.discriminator then processApprove r nested
    else if d == Revoke.discriminator then processRevoke r nested
    else if d == SetAuthority.discriminator then processSetAuthority r nested
    else if d == InitializeAccount.discriminator then processInitializeAccount r nested
    else if d == InitializeMint.discriminator then processInitializeMint r nested
    else processInitializeMultisig r nested -- 2, the only one left of 0 to 9
  else if d <= 16 then
    if d == Transfer.checkedDiscriminator then
      if nested then processNestedTransferChecked r else processTransferChecked r
    else if d == Approve.checkedDiscriminator then processApproveChecked r nested
    else if d == MintTo.checkedDiscriminator then processMintToChecked r nested
    else if d == Burn.checkedDiscriminator then processBurnChecked r nested
    else if d == ToggleState.freezeDiscriminator then processFreeze r nested
    else if d == ToggleState.thawDiscriminator then processThaw r nested
    else processInitializeAccount2 r nested -- 16, the only one left of 10 to 16
  else if d == InitializeAccount.discriminator3 then processInitializeAccount3 r nested
  else if d == InitializeMint.discriminator2 then processInitializeMint2 r nested
  else if d == SyncNative.discriminator then processSyncNative r nested
  else if d == InitializeMultisig.discriminator2 then processInitializeMultisig2 r nested
  else if d == InitializeImmutableOwner.discriminator then processInitializeImmutableOwner r nested
  else if d == GetAccountDataSize.discriminator then processGetAccountDataSize r nested
  else if d == AmountToUiAmount.discriminator then processAmountToUiAmount r nested
  else if d == UiAmountToAmount.discriminator then processUiAmountToAmount r nested
  else if d == UnwrapLamports.discriminator then processUnwrapLamports r nested
  else if d == WithdrawExcessLamports.discriminator then processWithdrawExcessLamports r nested
  else SolanaM.fail TokenError.invalidInstruction

/-- Dispatch a request that is not part of a batch. -/
@[noinline] def dispatch (r : Request) : SolanaM Unit := route r false

namespace Batch

abbrev discriminator : UInt8 := 255

/-- Each instruction in a batch has a header of two bytes: how many of the accounts
    it takes, and how long its data is. -/
abbrev headerSize : UInt64 := 2

/-- One instruction of a batch. Apart from `run`, so that the loop there has little
    to keep across its only call. -/
@[noinline] def step (r : Request) : SolanaM Unit := route r true

/-- Run the instructions packed from `cursor` up to `stop`, each on as many of the
    accounts listed from `accounts` up to `accountsStop` as it asks for. The data
    of a batch is the last of its input, so `stop` is also where the program id is. -/
def run (stop accountsStop accounts cursor : Ptr) : SolanaM Unit := do
  let length := stop - cursor
  SolanaM.require (length >= headerSize) TokenError.invalidInstruction
  let taken := (← loadU8 cursor 0).toUInt64
  let dataLength := (← loadU8 cursor 1).toUInt64
  let size := dataLength + headerSize
  if _h : length < size then
    SolanaM.fail TokenError.invalidInstruction
  else
    SolanaM.require (dataLength != 0) TokenError.invalidInstruction
    let rest := accounts + taken * 8
    SolanaM.require (rest <= accountsStop) Err.notEnoughAccountKeys
    -- The eight bytes before the data are spent: the header, and before it the
    -- batch's own discriminator and length or the instruction before. Writing the
    -- length of the data there frames it as the runtime frames an instruction's.
    let ix := cursor + headerSize - 8
    storeU64 ix 0 dataLength
    step { accounts, count := taken, ix, programId := stop }
    let next := cursor + size
    if next == stop then return
    run stop accountsStop rest next
termination_by (stop - cursor).toNat
decreasing_by
  have hsize : 0 < size.toNat := by
    have hlt : dataLength.toNat < 256 := by
      simp only [dataLength, UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
    have htwo : (2 : UInt64).toNat = 2 := rfl
    simp only [size, headerSize, UInt64.toNat_add, htwo]
    omega
  have hsub : stop - (cursor + size) = length - size := by
    simp only [length]; exact UInt64.sub_add_eq _ _ _
  rw [hsub]
  exact UInt64.toNat_sub_lt hsize (by assumption)

end Batch

/-- Serve a request from outside any batch. -/
@[inline] def serve (r : Request) : SolanaM Unit := do
  r.requireData 1
  if (← loadU8 r.ix 8) == Batch.discriminator then
    Batch.run r.programId (r.accounts + r.count * 8) r.accounts (r.ix + 9)
  else
    dispatch r

/-- Bytes for a table of as many accounts as an instruction can be given. -/
abbrev tableSize : UInt64 := 2040

/-- Write the addresses of the `count` accounts serialized from `entry` on, at least
    one, into the table from `slot` on, and return the address behind the last. A
    duplicate entry is a bare 8-byte marker naming an earlier account, whose
    address `table` already holds. -/
def tabulate (table entry slot : Ptr) (count : UInt64) : SolanaM Ptr := do
  let marker ← loadU8 entry ABI.accDupOffset
  let mut next := entry + 8
  if marker == ABI.nonDupMarker then
    storeU64 slot 0 entry
    next := entry + accountStride (← AccountView.dataLen entry)
  else
    storeU64 slot 0 (← loadU64 table (marker.toUInt64 * 8))
  if h : count <= 1 then
    return next
  else
    tabulate table next (slot + 8) (count - 1)
termination_by count.toNat
decreasing_by
  have hne : ¬ count = 0 := fun h0 => h (by rw [h0]; decide)
  exact UInt64.toNat_pred_lt hne

/-- Walk any input and serve it. -/
@[noinline] def processGeneral (input : Ptr) : SolanaM Unit := do
  let table ← stackAlloc tableSize
  let first := Input.firstAccount input
  let count ← Input.numAccounts input
  let ix ← if count == 0 then pure first else tabulate table first table count
  serve {
    accounts  := table
    count     := ← Input.numAccounts input
    ix
    programId := ← programIdAfter ix }

/-- Serve three or four accounts already located, none of them a duplicate, without
    walking the input again. -/
@[noinline] def dispatchParsed (p : Parsed) : SolanaM Unit := do
  let table ← stackAlloc 32
  storeU64 table 0 p.first
  storeU64 table 8 p.second
  storeU64 table 16 p.third
  storeU64 table 24 p.rest
  serve {
    accounts  := table
    count     := if p.rest == p.ix then 3 else 4
    ix        := p.ix
    programId := ← p.programId }

end LeanToken
