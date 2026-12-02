import LeanToken.Proofs.One
import LeanToken.Proofs.Frame

open LeanSVM

namespace LeanToken.SyncNative

open Layout

/-! ## Specification -/

namespace Spec

def account (input : Ptr) : AccountView := One.account input

/-- Address of the executing program's id, behind the instruction data. -/
def programId (input : Ptr) (s : SvmState) : Ptr :=
  One.ix input s + s.readU64 (One.ix input s) + 8

/-- The state once the rent has been asked for: three words of stack hold it. -/
def rentRead (s : SvmState) : SvmState :=
  let buffer := s.stackSp - 24
  (({ s with stackSp := buffer }.writeU64 buffer s.rentLamportsPerByte).writeU64 (buffer + 8)
    s.rentExemptionThreshold).writeU64 (buffer + 16) s.rentBurnPercent.toUInt64

/-- Lamports an account of `len` bytes needs to be rent exempt, if the exemption
    threshold is one of the two in use. -/
def minimum (len : UInt64) (s : SvmState) : Option UInt64 :=
  let base := (Rent.storageOverhead + len) * s.rentLamportsPerByte
  if s.rentExemptionThreshold = Rent.thresholdTwo then some (base * 2)
  else if s.rentExemptionThreshold = Rent.thresholdOne then some base
  else none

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
  else match minimum (s.readU64 (acc + ABI.accDataLenOffset)) s with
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

/-- Asking for the rent writes only the three words of stack below the stack pointer. -/
theorem rentRead_spared (s : SvmState) (hsp : 24 ≤ s.stackSp) :
    Spared (s.stackSp - 24) s.stackSp s (rentRead s) := by
  have hw : ∀ (u : SvmState) (k v : UInt64), k ≤ 16 →
      Spared (s.stackSp - 24) s.stackSp u (u.writeU64 (s.stackSp - 24 + k) v) := by
    intro u k v hk
    exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
  unfold rentRead
  refine Spared.trans ?_ (hw _ 16 _ (by decide))
  refine Spared.trans ?_ (hw _ 8 _ (by decide))
  have h0 := hw { s with stackSp := s.stackSp - 24 } 0 s.rentLamportsPerByte (by decide)
  rw [UInt64.add_zero] at h0
  exact Spared.trans (fun _ _ => rfl) h0

/-- The rent-exempt minimum as the syscall gives it, on a stack with room for it. -/
theorem rentExemptMinimum_eq (len : UInt64) (s : SvmState) (hsp : 24 < s.stackSp) :
    rentExemptMinimum len none s =
      match minimum len s with
      | some reserve => .ok reserve (rentRead s)
      | none => .err Err.unsupportedSysvar (rentRead s) := by
  have hz : (s.stackSp - 24 == 0) = false := by rw [beq_eq_false_iff_ne]; bv_decide
  have hper : (rentRead s).readU64 (s.stackSp - 24) = s.rentLamportsPerByte := by
    unfold rentRead
    rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_same]
  have hthr : (rentRead s).readU64 (s.stackSp - 24 + 8) = s.rentExemptionThreshold := by
    unfold rentRead
    rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_same]
  unfold rentExemptMinimum stackAlloc rawStackAlloc getRent sysGetRent
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
    SolanaM.require, SolanaM.fail, ite_run, beq_iff_eq,
    show ((Rent.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 24 by decide, hz,
    Bool.false_eq_true, ↓reduceIte]
  have hper' := hper
  have hthr' := hthr
  unfold rentRead at hper' hthr'
  simp only [Rent.lamportsPerByte, Rent.threshold, UInt64.add_zero, hper', hthr']
  unfold minimum
  by_cases h2 : s.rentExemptionThreshold = Rent.thresholdTwo
  · simp +decide [h2, rentRead]
  · by_cases h1 : s.rentExemptionThreshold = Rent.thresholdOne <;>
      simp +decide [h2, h1, rentRead]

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
  cases hmin : minimum (s.readU64 (account input + ABI.accDataLenOffset)) s with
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
