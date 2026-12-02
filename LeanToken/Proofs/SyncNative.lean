import LeanToken.Proofs.One
import LeanToken.Proofs.Rent

open LeanSVM

namespace LeanToken.SyncNative

open Layout

/-! ## Specification -/

namespace Spec

def account (input : Ptr) : AccountView := One.account input

/-- Address of the executing program's id, behind the instruction data. -/
def programId (input : Ptr) (s : SvmState) : Ptr :=
  One.ix input s + s.readU64 (One.ix input s) + 8

/-- Why an account is not wrapped SOL, by its length and the word that holds its
    state and the tag of its reserve. -/
def notWrapped (len : UInt64) (word : UInt16) : Option UInt64 :=
  if len ≠ TokenAccount.size then some Err.invalidAccountData
  else if word = nativeStateWord then none
  else if word.toUInt8 ≠ AccountState.initialized ∧ (invalidState word.toUInt8).isSome then
    invalidState word.toUInt8
  else if word.toUInt64 >>> 8 ≠ 1 then some TokenError.nonNativeNotSupported
  else none

/-- What a `SyncNative` with one account does. Asking for the rent writes the stack,
    so what is read after that is read from `rentRead s`: the account lies above the
    stack, where `rentRead_spared` says nothing changed.

    It is refused, with the first of these in the order `spl-token` reports them:

    - the account is not the program's;
    - the rent's exemption threshold is neither 1.0 nor 2.0;
    - the account is not a token account, not initialized, or not wrapped SOL;
    - it holds fewer lamports than its rent reserve.

    Otherwise its reserve becomes the rent-exempt minimum and its balance the
    lamports above it. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let acc := account input
  let t := rentRead s
  if ¬ KeyEq s (AccountView.ownerPtr acc) (programId input s) then .err Err.incorrectProgramId s
  else match rentMinimum (s.readU64 (acc + ABI.accDataLenOffset)) s with
    | none => .err Err.unsupportedSysvar t
    | some reserve =>
      match notWrapped (t.readU64 (acc + ABI.accDataLenOffset))
          (t.readU16 (fieldPtr acc TokenAccount.state + 0)) with
      | some e => .err e t
      | none =>
        let lamports := t.readU64 (acc + ABI.accLamportsOffset)
        if lamports < reserve then .err TokenError.overflow t
        else .ok () ((t.writeU64 (fieldPtr acc TokenAccount.nativeReserve + 0) reserve).writeU64
          (fieldPtr acc TokenAccount.amount + 0) (lamports - reserve))

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on an account and the program's id does what `outcome` says. -/
theorem process_eq (input : Ptr) (s : SvmState) (hsp : 24 < s.stackSp) :
    process (account input) (programId input s) none s = outcome input s := by
  unfold process requireOwnedByProgram requireWrapped loadStateWord requireValidState
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU16, storeU64, rawLoadU64, rawLoadU16, rawStoreU64, AccountView.dataLen,
    AccountView.lamports, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run,
    requireKeyEq_eq, Bool.not_false, ↓reduceIte]
  unfold outcome
  by_cases hown : KeyEq s (AccountView.ownerPtr (account input)) (programId input s)
  rotate_left
  · simp [hown]
  simp only [hown, not_true_eq_false, ↓reduceIte]
  rw [rentExemptMinimum_eq _ s hsp]
  cases hmin : rentMinimum (s.readU64 (account input + ABI.accDataLenOffset)) s with
  | none => rfl
  | some reserve =>
    simp only [UInt64.add_zero]
    unfold notWrapped invalidState
    generalize rentRead s = t
    by_cases hlen : t.readU64 (account input + ABI.accDataLenOffset) = TokenAccount.size <;>
    by_cases hw : t.readU16 (fieldPtr (account input) TokenAccount.state) = nativeStateWord <;>
    by_cases hinit : (t.readU16 (fieldPtr (account input) TokenAccount.state)).toUInt8 =
        AccountState.initialized <;>
    by_cases h0 : (t.readU16 (fieldPtr (account input) TokenAccount.state)).toUInt8 =
        AccountState.uninitialized <;>
    by_cases hle : (t.readU16 (fieldPtr (account input) TokenAccount.state)).toUInt8 ≤
        AccountState.frozen <;>
    by_cases hhi : (t.readU16 (fieldPtr (account input) TokenAccount.state)).toUInt64 >>> 8 = 1 <;>
    by_cases hlam : t.readU64 (account input + ABI.accLamportsOffset) < reserve <;>
    simp +decide [hlen, hw, hinit, h0, hle, hhi, hlam, UInt64.not_le.mpr, UInt64.not_lt.mp]

/-- A `SyncNative` with one account, on a stack with room for the rent, does what
    `outcome` says, whatever the account is. The form with the rent sysvar as a
    second account is another path and is not covered. -/
theorem entrypoint_one (input : Ptr) (s : SvmState) (h : One.Shape discriminator input s)
    (hsp : 24 < s.stackSp) : entrypoint input s = outcome input s := by
  have hdata := h.data
  have hdisc := h.discriminator
  have hproc := process_eq input s hsp
  simp only [Spec.account, Spec.programId, One.account, One.ix] at hdata hdisc hproc
  unfold entrypoint discriminatorByte
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, rawLoadU8,
    loadU64, loadU8, AccountView.dataLen, h.oneAccount, hdisc, ↓reduceIte, UInt64.add_zero]
  rw [ite_run, ite_eq_left (UInt64.not_lt.mp hdata)]
  unfold processSyncNativeAlone programIdAfter
  simp only [Bind.bind, SolanaM.bind, SolanaM.pure, Pure.pure, rawLoadU64, loadU64,
    UInt64.add_zero]
  exact hproc

end LeanToken.SyncNative
