import LeanToken.Proofs.One
import LeanToken.Proofs.Two
import LeanToken.Proofs.Rent

open LeanSVM

namespace LeanToken.InitializeMint

open Layout

/-! ## Specification -/

namespace Spec

/-- The data is not that of the instruction: it is shorter than the decimals, an
    authority and a tag, or the tag is neither 0 nor 1, or it is 1 and no freeze
    authority follows. -/
def Malformed (ix : Ptr) (s : SvmState) : Prop :=
  s.readU64 ix < 35 ∨
    (s.readU8 (ix + Data.freezeTag) ≠ 0 ∧
      ¬ (s.readU8 (ix + Data.freezeTag) = 1 ∧ ¬ s.readU64 ix < 67))

instance (ix : Ptr) (s : SvmState) : Decidable (Malformed ix s) := by
  unfold Malformed; infer_instance

/-- The mint once it is initialized from the data at `ix`: marked so, with the
    authority, the decimals and, if the data names one, the freeze authority. Each
    step reads the state the one before it left, as the program does. -/
def written (mint : AccountView) (ix : Ptr) (t : SvmState) : SvmState :=
  let t := t.writeU8 (fieldPtr mint Mint.isInitialized + 0) 1
  let t := t.writeU8 (fieldPtr mint Mint.authorityTag + 0) 1
  let t := keyCopied (fieldPtr mint Mint.authority) (ix + Data.authority) t
  let t := t.writeU8 (fieldPtr mint Mint.decimals + 0) (t.readU8 (ix + Data.decimals))
  if t.readU8 (ix + Data.freezeTag) ≠ 0 then
    keyCopied (fieldPtr mint Mint.freezeAuth) (ix + Data.freezeAuth)
      (t.writeU8 (fieldPtr mint Mint.freezeAuthTag + 0) 1)
  else t

/-- What initializing the mint from the data at `ix` does when the rent comes from
    the syscall. Asking for the rent writes the stack, so what is read after that is
    read from `rentRead s`.

    It is refused, with the first of these in the order `spl-token` reports them:

    - the data is `Malformed`;
    - the rent's exemption threshold is neither 1.0 nor 2.0;
    - the account is not the size of a mint;
    - a mint is initialized in it already, or the byte that says so is neither 0 nor 1;
    - it holds fewer lamports than the rent-exempt minimum.

    Otherwise the mint is `written`. -/
def outcome (mint : AccountView) (ix : Ptr) (s : SvmState) : SvmStep Unit :=
  let t := rentRead s
  if Malformed ix s then .err TokenError.invalidInstruction s
  else match rentMinimum (s.readU64 (mint + ABI.accDataLenOffset)) s with
    | none => .err Err.unsupportedSysvar t
    | some minimum =>
      let initialized := t.readU8 (fieldPtr mint Mint.isInitialized + 0)
      if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then .err Err.invalidAccountData t
      else if initialized ≠ 0 then
        .err (if initialized = 1 then TokenError.alreadyInUse else Err.invalidAccountData) t
      else if t.readU64 (mint + ABI.accLamportsOffset) < minimum then
        .err TokenError.notRentExempt t
      else .ok () (written mint ix t)

/-- The same when the rent comes from `rent`, an account passed as the rent sysvar.
    Nothing is written before the mint is, and the refusals are those of `outcome`
    with one more after the data's: the account is not the rent sysvar. -/
def outcomeSysvar (mint rent : AccountView) (ix : Ptr) (s : SvmState) : SvmStep Unit :=
  if Malformed ix s then .err TokenError.invalidInstruction s
  else if ¬ IsRent s rent then .err Err.invalidArgument s
  else match sysvarMinimum (s.readU64 (mint + ABI.accDataLenOffset)) rent s with
    | none => .err Err.unsupportedSysvar s
    | some minimum =>
      let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
      if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then .err Err.invalidAccountData s
      else if initialized ≠ 0 then
        .err (if initialized = 1 then TokenError.alreadyInUse else Err.invalidAccountData) s
      else if s.readU64 (mint + ABI.accLamportsOffset) < minimum then
        .err TokenError.notRentExempt s
      else .ok () (written mint ix s)

end Spec

open Spec

/-! ## Theorems -/

/-- Data is refused exactly if it is `Malformed`, and nothing is written. -/
theorem requireData_eq (ix : Ptr) (s : SvmState) :
    requireData ix s =
      if Malformed ix s then .err TokenError.invalidInstruction s else .ok () s := by
  unfold requireData Malformed
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU64, rawLoadU64, rawLoadU8, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
    ite_run, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  by_cases hlen : s.readU64 ix < 35 <;>
  by_cases htag : s.readU8 (ix + Data.freezeTag) = 0 <;>
  by_cases hone : s.readU8 (ix + Data.freezeTag) = 1 <;>
  by_cases hfull : s.readU64 ix < 67 <;>
  simp +decide [hlen, htag, hone, hfull, UInt64.not_le.mpr, UInt64.not_lt.mp]

/-- Initializing a mint with the rent from the syscall does what `outcome` says. -/
theorem process_eq (mint : AccountView) (ix : Ptr) (s : SvmState) (hsp : 24 < s.stackSp) :
    process mint ix none s = outcome mint ix s := by
  unfold process outcome written
  simp only [Bind.bind, SolanaM.bind, requireData_eq]
  by_cases hbad : Malformed ix s
  · simp [hbad]
  simp only [hbad, ↓reduceIte, Pure.pure, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, storeU8, rawLoadU64, rawLoadU8, rawStoreU8, AccountView.dataLen,
    AccountView.lamports, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run, copyKey_eq,
    decide_eq_true_eq, ge_iff_le, SolanaM.bind]
  rw [rentExemptMinimum_eq _ s hsp]
  cases hmin : rentMinimum (s.readU64 (mint + ABI.accDataLenOffset)) s with
  | none => rfl
  | some minimum =>
    simp only []
    generalize rentRead s = t
    by_cases hsize : s.readU64 (mint + ABI.accDataLenOffset) = Mint.size <;>
    by_cases h0 : t.readU8 (fieldPtr mint Mint.isInitialized) = 0 <;>
    by_cases h1 : t.readU8 (fieldPtr mint Mint.isInitialized) = 1 <;>
    by_cases hlam : t.readU64 (mint + ABI.accLamportsOffset) < minimum <;>
    (simp +decide [hsize, h0, h1, hlam, UInt64.not_le.mpr, UInt64.not_lt.mp] <;>
      try (split <;> rfl))

/-- An `InitializeMint2`, one account and its discriminator, on a stack with room
    for the rent, does what `outcome` says, whatever the account and the rest of the
    data are. The entrypoint looks at the discriminator before the length of the
    data, so nothing is asked of the length here: data too short is `Malformed`. -/
theorem entrypoint_one (input : Ptr) (s : SvmState) (hone : s.readU64 input = 1)
    (hdisc : s.readU8 (One.ix input s + 8) = discriminator2) (hsp : 24 < s.stackSp) :
    entrypoint input s = outcome (One.account input) (One.ix input s) s := by
  have hproc := process_eq (One.account input) (One.ix input s) s hsp
  simp only [One.account, One.ix] at hdisc hproc ⊢
  unfold entrypoint discriminatorByte
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, rawLoadU8,
    loadU64, loadU8, AccountView.dataLen, hone, hdisc, ↓reduceIte, UInt64.add_zero]
  exact hproc

/-- Initializing a mint with the rent from an account does what `outcomeSysvar` says. -/
theorem process_sysvar (mint rent : AccountView) (ix : Ptr) (s : SvmState) :
    process mint ix (some rent) s = outcomeSysvar mint rent ix s := by
  unfold process outcomeSysvar written
  simp only [Bind.bind, SolanaM.bind, requireData_eq]
  by_cases hbad : Malformed ix s
  · simp [hbad]
  simp only [hbad, ↓reduceIte, Pure.pure, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, storeU8, rawLoadU64, rawLoadU8, rawStoreU8, AccountView.dataLen,
    AccountView.lamports, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run, copyKey_eq,
    decide_eq_true_eq, ge_iff_le, SolanaM.bind]
  rw [rentExemptMinimum_sysvar]
  by_cases hrent : IsRent s rent
  rotate_left
  · simp [hrent]
  simp only [hrent, not_true_eq_false, ↓reduceIte]
  cases hmin : sysvarMinimum (s.readU64 (mint + ABI.accDataLenOffset)) rent s with
  | none => rfl
  | some minimum =>
    simp only []
    by_cases hsize : s.readU64 (mint + ABI.accDataLenOffset) = Mint.size <;>
    by_cases h0 : s.readU8 (fieldPtr mint Mint.isInitialized) = 0 <;>
    by_cases h1 : s.readU8 (fieldPtr mint Mint.isInitialized) = 1 <;>
    by_cases hlam : s.readU64 (mint + ABI.accLamportsOffset) < minimum <;>
    (simp +decide [hsize, h0, h1, hlam, UInt64.not_le.mpr, UInt64.not_lt.mp] <;>
      try (split <;> rfl))

/-- An `InitializeMint`, two accounts of which the second is not a duplicate and its
    discriminator, does what `outcomeSysvar` says, whatever the accounts and the rest
    of the data are. -/
theorem entrypoint_two (input : Ptr) (s : SvmState) (htwo : s.readU64 input = 2)
    (hdistinct : s.readU8 (Two.second input s + ABI.accDupOffset) = ABI.nonDupMarker)
    (hdisc : s.readU8 (Two.ix input s + 8) = discriminator) :
    entrypoint input s =
      outcomeSysvar (Two.first input) (Two.second input s) (Two.ix input s) s := by
  have hproc := process_sysvar (Two.first input) (Two.second input s) (Two.ix input s) s
  simp only [Two.first, Two.second, Two.ix, ABI.accDupOffset, UInt64.add_zero]
    at hdistinct hdisc hproc ⊢
  unfold entrypoint parseTwo dispatchTwo discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, AccountView.dataLen, htwo, hdistinct, hdisc,
    ↓reduceIte, UInt64.add_zero, ABI.accDupOffset, bne_iff_ne, ne_eq]
  rw [hproc]
  cases outcomeSysvar (Input.firstAccount input) _ _ s <;> rfl

end LeanToken.InitializeMint
