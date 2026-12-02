import LeanToken.Proofs.Two
import LeanToken.Proofs.Unsigned
import LeanToken.Proofs.Four
import LeanToken.Proofs.Rent

open LeanSVM

namespace LeanToken.InitializeAccount

open Layout

/-! ## Specification -/

namespace Spec

/-- The mint is the wrapped-SOL mint, by its address. -/
def IsNativeMint (s : SvmState) (mint : AccountView) : Prop :=
  KeyIs s (AccountView.keyPtr mint)
    NativeMintId.limb0 NativeMintId.limb1 NativeMintId.limb2 NativeMintId.limb3

instance (s : SvmState) (mint : AccountView) : Decidable (IsNativeMint s mint) := by
  unfold IsNativeMint; infer_instance

/-- The account once it is initialized: its state, its mint and its owner, the key
    at `owner`. -/
def written (account mint : AccountView) (owner : Ptr) (t : SvmState) : SvmState :=
  keyCopied (fieldPtr account TokenAccount.owner) owner
    (keyCopied (fieldPtr account TokenAccount.mint) (AccountView.keyPtr mint)
      (t.writeU8 (fieldPtr account TokenAccount.state + 0) AccountState.initialized))

/-- What initializing an account does once the rent-exempt `minimum` for its `len`
    bytes is known, in the state `t` that finding it left. `programId` is the address
    of the executing program's id.

    It is refused, with the first of these in the order `spl-token` reports them:

    - the account is not the size of a token account;
    - a token account is initialized in it already, or its state is none there is;
    - it holds fewer lamports than the minimum;
    - the mint is not the wrapped-SOL mint and is not the program's, is not the size
      of a mint, or no mint is initialized in it.

    Otherwise the account is `written`; for the wrapped-SOL mint it is first marked
    wrapped, with the minimum as its reserve and the lamports above it as its
    balance. -/
def settle (account mint : AccountView) (owner programId : Ptr) (len minimum : UInt64)
    (t : SvmState) : SvmStep Unit :=
  let state := t.readU8 (fieldPtr account TokenAccount.state + 0)
  let lamports := t.readU64 (account + ABI.accLamportsOffset)
  if len ≠ TokenAccount.size then .err Err.invalidAccountData t
  else if state ≠ AccountState.uninitialized then
    .err (if state ≤ AccountState.frozen then TokenError.alreadyInUse
      else Err.invalidAccountData) t
  else if lamports < minimum then .err TokenError.notRentExempt t
  else if IsNativeMint t mint then
    .ok () (written account mint owner
      (((t.writeU8 (fieldPtr account TokenAccount.nativeTag + 0) 1).writeU64
        (fieldPtr account TokenAccount.nativeReserve + 0) minimum).writeU64
        (fieldPtr account TokenAccount.amount + 0) (lamports - minimum)))
  else if ¬ KeyEq t (AccountView.ownerPtr mint) programId then .err Err.incorrectProgramId t
  else if t.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then .err TokenError.invalidMint t
  else if t.readU8 (fieldPtr mint Mint.isInitialized + 0) ≠ 1 then .err TokenError.invalidMint t
  else .ok () (written account mint owner t)

/-- What an `InitializeAccount3` does: the rent comes from the syscall, which writes
    the stack, so the rest is read from `rentRead s`; the owner is in the data and
    the program's id behind it. -/
def outcome3 (account mint : AccountView) (ix : Ptr) (s : SvmState) : SvmStep Unit :=
  let t := rentRead s
  let len := s.readU64 (account + ABI.accDataLenOffset)
  match rentMinimum len s with
  | none => .err Err.unsupportedSysvar t
  | some minimum => settle account mint (ix + Data.owner) (ix + t.readU64 ix + 8) len minimum t

/-- What initializing an account does when the rent comes from `rent`, an account
    passed as the rent sysvar: it must be the sysvar, and nothing is written before
    the account is. The owner is the key at `owner`, the program's id behind the
    data at `ix`. -/
def outcomeSysvar (account mint rent : AccountView) (owner ix : Ptr) (s : SvmState) :
    SvmStep Unit :=
  let len := s.readU64 (account + ABI.accDataLenOffset)
  if ¬ IsRent s rent then .err Err.invalidArgument s
  else match sysvarMinimum len rent s with
    | none => .err Err.unsupportedSysvar s
    | some minimum => settle account mint owner (ix + s.readU64 ix + 8) len minimum s

end Spec

open Spec

/-! ## Theorems -/

/-- Close the goal that the rest of `process`, from the rent on, is `settle`. -/
syntax "settle_cases" term:max term:max term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| settle_cases $account $mint $pid $len $minimum $t) => `(tactic|
    (by_cases hsize : $len = TokenAccount.size <;>
     by_cases h0 : SvmState.readU8 $t (fieldPtr $account TokenAccount.state) =
       AccountState.uninitialized <;>
     by_cases hle : SvmState.readU8 $t (fieldPtr $account TokenAccount.state) ≤
       AccountState.frozen <;>
     by_cases hlam : SvmState.readU64 $t ($account + ABI.accLamportsOffset) < $minimum <;>
     by_cases hnative : IsNativeMint $t $mint <;>
     by_cases hown : KeyEq $t (AccountView.ownerPtr $mint) $pid <;>
     by_cases hmlen : SvmState.readU64 $t ($mint + ABI.accDataLenOffset) = Mint.size <;>
     by_cases hinit : SvmState.readU8 $t (fieldPtr $mint Mint.isInitialized) = 1 <;>
     simp +decide [hsize, h0, hle, hlam, hnative, hown, hmlen, hinit, UInt64.not_le.mpr,
       UInt64.not_lt.mp]))

/-- Initializing an account with the rent from the syscall, the owner in the data
    and the program's id behind it does what `outcome3` says. -/
theorem process3_eq (account mint : AccountView) (ix : Ptr) (s : SvmState)
    (hsp : 24 < s.stackSp) :
    process account mint (ix + Data.owner) (programIdAfter ix) none s =
      outcome3 account mint ix s := by
  unfold process requireUninitialized requireOwnedByProgram requireValidMint programIdAfter
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU64, storeU8, storeU64, rawLoadU64, rawLoadU8, rawStoreU8, rawStoreU64,
    AccountView.dataLen, AccountView.lamports, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
    ite_run, copyKey_eq, requireKeyEq_eq, keyIs_eq, decide_eq_true_eq, ge_iff_le]
  unfold outcome3
  rw [rentExemptMinimum_eq _ s hsp]
  cases hmin : rentMinimum (s.readU64 (account + ABI.accDataLenOffset)) s with
  | none => simp only [hmin]
  | some minimum =>
    simp only [hmin]
    unfold settle written IsNativeMint
    simp only [UInt64.add_zero]
    generalize rentRead s = t
    generalize s.readU64 (account + ABI.accDataLenOffset) = len
    settle_cases account mint (ix + t.readU64 ix + 8) len minimum t

/-- Initializing an account with the rent from an account and the program's id
    behind the data does what `outcomeSysvar` says. -/
theorem processSysvar_eq (account mint rent : AccountView) (owner ix : Ptr) (s : SvmState) :
    process account mint owner (programIdAfter ix) (some rent) s =
      outcomeSysvar account mint rent owner ix s := by
  unfold process requireUninitialized requireOwnedByProgram requireValidMint programIdAfter
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU64, storeU8, storeU64, rawLoadU64, rawLoadU8, rawStoreU8, rawStoreU64,
    AccountView.dataLen, AccountView.lamports, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
    ite_run, copyKey_eq, requireKeyEq_eq, keyIs_eq, decide_eq_true_eq, ge_iff_le]
  unfold outcomeSysvar
  rw [rentExemptMinimum_sysvar]
  by_cases hrent : IsRent s rent
  rotate_left
  · simp [hrent]
  cases hmin : sysvarMinimum (s.readU64 (account + ABI.accDataLenOffset)) rent s with
  | none => simp only [hmin, hrent, not_true_eq_false, ↓reduceIte]
  | some minimum =>
    simp only [hmin, hrent, not_true_eq_false, ↓reduceIte]
    unfold settle written IsNativeMint
    simp only [UInt64.add_zero]
    generalize s.readU64 (account + ABI.accDataLenOffset) = len
    settle_cases account mint (ix + s.readU64 ix + 8) len minimum s

/-- An `InitializeAccount2`: three accounts, the last two not duplicates and the
    third, the rent sysvar, not a signer; its discriminator, and data that holds an
    owner. It does what `outcomeSysvar` says, whatever the accounts are. -/
theorem entrypoint_three (input : Ptr) (s : SvmState) (h : Three.Unsigned input s)
    (hdisc : s.readU8 (Three.ix input s + 8) = discriminator2)
    (hdata : ¬ s.readU64 (Three.ix input s) < Data.minLength) :
    entrypoint input s =
      outcomeSysvar (Three.first input) (Three.second input s) (Three.third input s)
        (Three.ix input s + Data.owner) (Three.ix input s) s := by
  have hproc := processSysvar_eq (Three.first input) (Three.second input s)
    (Three.third input s) (Three.ix input s + Data.owner) (Three.ix input s) s
  have hlen : Data.minLength ≤ s.readU64 (Three.ix input s) := UInt64.not_lt.mp hdata
  have hone : (1 : UInt64) ≤ s.readU64 (Three.ix input s) :=
    UInt64.le_trans (by decide) hlen
  unfold entrypoint processThreeUnsigned discriminatorAt
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, rawLoadU8,
    loadU64, loadU8, h.threeAccounts, Transfer.parseFrame_eq, h.notTransfer,
    Three.parseThree_unsigned input s h, Three.parsed, ge_iff_le, hone, hdisc, ↓reduceIte,
    UInt64.add_zero, Parsed.programId]
  have hburn : (discriminator2 == Burn.discriminator) = false := by decide
  have hself : (discriminator2 == discriminator2) = true := by decide
  simp only [hburn, hself, Bool.false_and, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte, SolanaM.bind, rawLoadU64, decide_eq_true_eq, hlen]
  exact hproc

/-- Four accounts, located like three with one more behind them. -/
def fourth (input : Ptr) (s : SvmState) : AccountView := Three.ix input s

/-- Address of the instruction-data length, behind the fourth account. -/
def ix4 (input : Ptr) (s : SvmState) : Ptr :=
  fourth input s + accountStride (s.readU64 (fourth input s + ABI.accDataLenOffset))

/-- An `InitializeAccount`: four accounts, none a duplicate and the fourth, the rent
    sysvar, not a signer; not the usual `TransferChecked`; and its discriminator. It
    does what `outcomeSysvar` says with the third account's address as the owner,
    whatever the accounts are. -/
theorem entrypoint_four (input : Ptr) (s : SvmState) (hfour : s.readU64 input = 4)
    (hframe : ¬ Transfer.Spec.Checked.FrameOk input s)
    (hsecond : s.readU8 (Three.second input s + ABI.accDupOffset) = ABI.nonDupMarker)
    (hthird : s.readU8 (Three.third input s + ABI.accDupOffset) = ABI.nonDupMarker)
    (hrent : s.readU16 (fourth input s + ABI.accDupOffset) = unsignedNonDupHeader)
    (hdata : ¬ s.readU64 (ix4 input s) < 1)
    (hdisc : s.readU8 (ix4 input s + 8) = discriminator) :
    entrypoint input s =
      outcomeSysvar (Three.first input) (Three.second input s) (fourth input s)
        (AccountView.keyPtr (Three.third input s)) (ix4 input s) s := by
  have hproc := processSysvar_eq (Three.first input) (Three.second input s) (fourth input s)
    (AccountView.keyPtr (Three.third input s)) (ix4 input s) s
  have hone : (1 : UInt64) ≤ s.readU64 (ix4 input s) := UInt64.not_lt.mp hdata
  simp only [ix4, fourth, Three.ix, Three.third, Three.second, Three.first, ABI.accDupOffset,
    UInt64.add_zero] at hsecond hthird hrent hone hdisc hproc ⊢
  unfold entrypoint processFour parseFour processInitializeAccountDistinct discriminatorAt
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, rawLoadU16, loadU64, loadU8, loadU16, AccountView.dataLen, hfour,
    Transfer.parseCheckedFrame_eq, hframe, hsecond, hthird, hrent, ge_iff_le, hone, hdisc,
    ↓reduceIte, UInt64.add_zero, ABI.accDupOffset, bne_iff_ne, ne_eq, Parsed.programId]
  exact hproc

/-- An `InitializeAccount3`, two accounts of which the second is not a duplicate,
    its discriminator and data that holds an owner, on a stack with room for the
    rent, does what `outcome3` says, whatever the accounts are. -/
theorem entrypoint_two (input : Ptr) (s : SvmState) (htwo : s.readU64 input = 2)
    (hdistinct : s.readU8 (Two.second input s + ABI.accDupOffset) = ABI.nonDupMarker)
    (hdisc : s.readU8 (Two.ix input s + 8) = discriminator3)
    (hdata : ¬ s.readU64 (Two.ix input s) < Data.minLength) (hsp : 24 < s.stackSp) :
    entrypoint input s =
      outcome3 (Two.first input) (Two.second input s) (Two.ix input s) s := by
  have hproc := process3_eq (Two.first input) (Two.second input s) (Two.ix input s) s hsp
  simp only [Two.first, Two.second, Two.ix, ABI.accDupOffset, UInt64.add_zero]
    at hdistinct hdisc hdata hproc ⊢
  unfold entrypoint parseTwo dispatchTwo discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, AccountView.dataLen, htwo, hdistinct, hdisc, hdata,
    ↓reduceIte, UInt64.add_zero, ABI.accDupOffset, bne_iff_ne, ne_eq]
  rw [hproc]
  cases outcome3 (Input.firstAccount input) _ _ s <;> rfl

end LeanToken.InitializeAccount
