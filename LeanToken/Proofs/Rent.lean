import LeanToken.Proofs.Frame

/-
  The rent-exempt minimum as the syscall gives it: what it is, and what asking for
  it writes.
-/

open LeanSVM

namespace LeanToken

open Layout

/-- The state once the rent has been asked for: three words of stack hold it. -/
def rentRead (s : SvmState) : SvmState :=
  let buffer := s.stackSp - 24
  (({ s with stackSp := buffer }.writeU64 buffer s.rentLamportsPerByte).writeU64 (buffer + 8)
    s.rentExemptionThreshold).writeU64 (buffer + 16) s.rentBurnPercent.toUInt64

/-- Lamports an account of `len` bytes needs to be rent exempt, if the exemption
    threshold is one of the two in use. -/
def rentMinimum (len : UInt64) (s : SvmState) : Option UInt64 :=
  let base := (Rent.storageOverhead + len) * s.rentLamportsPerByte
  if s.rentExemptionThreshold = Rent.thresholdTwo then some (base * 2)
  else if s.rentExemptionThreshold = Rent.thresholdOne then some base
  else none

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
      match rentMinimum len s with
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
  unfold rentMinimum
  by_cases h2 : s.rentExemptionThreshold = Rent.thresholdTwo
  · simp +decide [h2, rentRead]
  · by_cases h1 : s.rentExemptionThreshold = Rent.thresholdOne <;>
      simp +decide [h2, h1, rentRead]

/-- The account is the rent sysvar, by its address. -/
def IsRent (s : SvmState) (account : AccountView) : Prop :=
  KeyIs s (AccountView.keyPtr account) RentId.limb0 RentId.limb1 RentId.limb2 RentId.limb3

instance (s : SvmState) (account : AccountView) : Decidable (IsRent s account) := by
  unfold IsRent; infer_instance

/-- Lamports an account of `len` bytes needs to be rent exempt by the rent sysvar
    in `account`, if its exemption threshold is one of the two in use. -/
def sysvarMinimum (len : UInt64) (account : AccountView) (s : SvmState) : Option UInt64 :=
  let base := (Rent.storageOverhead + len) * s.readU64 (AccountView.dataPtr account)
  let threshold := s.readU64 (AccountView.dataPtr account + Rent.threshold)
  if threshold = Rent.thresholdTwo then some (base * 2)
  else if threshold = Rent.thresholdOne then some base
  else none

/-- The rent-exempt minimum from an account passed as the rent sysvar: it must be
    the sysvar, and nothing is written. -/
theorem rentExemptMinimum_sysvar (len : UInt64) (account : AccountView) (s : SvmState) :
    rentExemptMinimum len (some account) s =
      if ¬ IsRent s account then .err Err.invalidArgument s
      else match sysvarMinimum len account s with
        | some reserve => .ok reserve s
        | none => .err Err.unsupportedSysvar s := by
  unfold rentExemptMinimum sysvarMinimum IsRent
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
    SolanaM.require, SolanaM.fail, ite_run, beq_iff_eq, keyIs_eq, Rent.lamportsPerByte,
    UInt64.add_zero, decide_eq_true_eq]
  by_cases hk : KeyIs s (AccountView.keyPtr account) RentId.limb0 RentId.limb1 RentId.limb2
      RentId.limb3 <;>
  by_cases h2 : s.readU64 (AccountView.dataPtr account + Rent.threshold) = Rent.thresholdTwo <;>
  by_cases h1 : s.readU64 (AccountView.dataPtr account + Rent.threshold) = Rent.thresholdOne <;>
  simp +decide [hk, h2, h1]

end LeanToken
