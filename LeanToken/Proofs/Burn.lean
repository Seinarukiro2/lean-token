import LeanToken.Proofs.Three
import LeanToken.Proofs.TransferUsual
import Std.Tactic.BVDecide

open LeanSVM

namespace LeanToken.Burn

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instruction takes them. -/
def source (input : Ptr) : AccountView := Three.first input
def mint (input : Ptr) (s : SvmState) : AccountView := Three.second input s
def authority (input : Ptr) (s : SvmState) : AccountView := Three.third input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Three.ix input s

def amount (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (ix input s + 9)

/-- The executing program's id, which follows the instruction data. -/
def programId (input : Ptr) (s : SvmState) : Ptr := ix input s + s.readU64 (ix input s + 0) + 8

def supplyPtr (input : Ptr) (s : SvmState) : Ptr := fieldPtr (mint input s) Mint.supply
def supply (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (supplyPtr input s)

def balancePtr (input : Ptr) : Ptr := fieldPtr (source input) TokenAccount.amount
def balance (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (balancePtr input)

/-- The usual shape of a `Burn`, or with `checked` of a `BurnChecked`: three
    accounts whose authority signed, and the data of the instruction. -/
structure Usual (checked : Bool) (input : Ptr) (s : SvmState) : Prop where
  signed        : Three.Signed input s
  data          : ¬ s.readU64 (ix input s + 0) < if checked then 10 else 9
  discriminator :
    s.readU8 (ix input s + 8) = if checked then checkedDiscriminator else discriminator

/-- The decimals a `BurnChecked` states, which the mint must have. -/
def stated (checked : Bool) (input : Ptr) (s : SvmState) : Option UInt8 :=
  if checked then some (s.readU8 (ix input s + 17)) else none

/-- The authority is the delegate of the source, and so spends its allowance. -/
def ByDelegate (input : Ptr) (s : SvmState) : Prop :=
  s.readU8 (fieldPtr (source input) TokenAccount.delegateTag + 0) = 1 ∧
  KeyEq s (fieldPtr (source input) TokenAccount.delegate) (AccountView.keyPtr (authority input s))

instance (input : Ptr) (s : SvmState) : Decidable (ByDelegate input s) := by
  unfold ByDelegate; infer_instance

/-- Why burning is refused, if it is: the first of these, in the order `spl-token`
    reports them.

    - The source is not a token account, or not one in any valid state.
    - The mint is not an initialized mint.
    - The source is frozen, or is wrapped SOL.
    - The source holds less than the amount.
    - The source is of another mint.
    - The mint does not have the decimals stated, if any were.
    - Unless the source is ownerless: the authority is the delegate and its
      allowance is too small, or it is neither the delegate nor the owner. -/
def refusal (decimals : Option UInt8) (input : Ptr) (s : SvmState) : Option UInt64 :=
  let src := source input
  let mint := mint input s
  let state := s.readU8 (fieldPtr src TokenAccount.state + 0)
  let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
  if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized ∧ (invalidState state).isSome then invalidState state
  else if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then some Err.invalidAccountData
  else if initialized ≠ 1 then
    some (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData)
  else if state ≠ AccountState.initialized then some TokenError.accountFrozen
  else if s.readU16 (fieldPtr src TokenAccount.state + 0) = nativeStateWord then
    some TokenError.nativeNotSupported
  else if balance input s < amount input s then some TokenError.insufficientFunds
  else if ¬ KeyEq s (AccountView.keyPtr mint) (fieldPtr src TokenAccount.mint) then
    some TokenError.mintMismatch
  else if decimals ≠ none ∧ decimals ≠ some (s.readU8 (fieldPtr mint Mint.decimals + 0)) then
    some TokenError.mintDecimalsMismatch
  else if Ownerless src s then none
  else if ByDelegate input s then
    if Transfer.Spec.allowance src s < amount input s then some TokenError.insufficientFunds
    else none
  else if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr (authority input s)) then
    some TokenError.ownerMismatch
  else none

/-- The state once whoever authorized the burn has been charged for it: the
    delegate its allowance, anyone else nothing. -/
def charged (input : Ptr) (s : SvmState) : SvmState :=
  if ¬ Ownerless (source input) s ∧ ByDelegate input s then
    Transfer.Spec.spent (source input) (amount input s) s
  else s

/-- The program owns the account. -/
def Owned (input : Ptr) (s t : SvmState) (acc : AccountView) : Prop :=
  KeyEq t (AccountView.ownerPtr acc) (ix input s + t.readU64 (ix input s + 0) + 8)

instance (input : Ptr) (s t : SvmState) (acc : AccountView) :
    Decidable (Owned input s t acc) := by
  unfold Owned; infer_instance

/-- What a burn that nothing refuses does, where `s` is the state it began in and
    `t` the state once it has been paid for.

    If the supply does not shrink, the amount is zero or exceeds the supply. The
    latter is an overflow. Burning nothing writes no more, and so checks what the
    runtime then would not: that the program owns both accounts.

    Otherwise the amount leaves the balance and the supply. -/
def settled (input : Ptr) (s t : SvmState) : SvmStep Unit :=
  let supply := t.readU64 (supplyPtr input s)
  if supply ≤ supply - amount input s then
    if amount input s ≠ 0 then .err TokenError.overflow t
    else if ¬ Owned input s t (source input) then .err Err.incorrectProgramId t
    else if ¬ Owned input s t (mint input s) then .err Err.incorrectProgramId t
    else .ok () t
  else
    .ok () ((t.writeU64 (balancePtr input) (balance input s - amount input s)).writeU64
      (supplyPtr input s) (supply - amount input s))

/-- What a `Burn` in the usual shape does. -/
def outcome (decimals : Option UInt8) (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal decimals input s with
  | some e => .err e s
  | none => settled input s (charged input s)

end Spec

open Spec

/-! ## Lemmas -/

set_option maxHeartbeats 1600000 in
-- The walk covers both forms, and the source and the mint each in every state.
/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (decimals : Option UInt8) (input : Ptr) (s : SvmState) :
    process {
      source := source input, mint := mint input s, authority := authority input s,
      verdict := some 0, programId := some (programIdAfter (ix input s)),
      amount := amount input s } decimals s = outcome decimals input s := by
  unfold process loadStateWord requireValidState requireMint requireOwnedByProgram
    programIdAfter
  unfold outcome refusal invalidState settled charged Owned ByDelegate Transfer.Spec.allowance
    supplyPtr balance balancePtr
  -- The walk below serves both forms; `d` stands for the decimals stated, if any.
  rcases decimals with _ | d
  all_goals
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
      AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
      ite_run, requireKeyEq_eq, ownerless_eq, Transfer.requireSpend_eq,
      Transfer.Spec.allowance]
    -- Both sides test the same conditions in the same order: one at a time, the
    -- failing case is closed and the passing one carried on.
    by_cases hlen : s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size
    rotate_left
    · simp +decide [hlen]
    by_cases hmlen : s.readU64 (mint input s + ABI.accDataLenOffset) = Mint.size <;>
    by_cases hinit : s.readU8 (fieldPtr (mint input s) Mint.isInitialized) = 1 <;>
    by_cases hinit0 : s.readU8 (fieldPtr (mint input s) Mint.isInitialized) = 0
    all_goals
      by_cases hstate :
          s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.initialized
      rotate_left
      · have hword : ¬ s.readU16 (fieldPtr (source input) TokenAccount.state) =
            plainStateWord := by
          intro hw; rw [← readU16_toUInt8, hw] at hstate; exact hstate (by decide)
        by_cases h0 : s.readU8 (fieldPtr (source input) TokenAccount.state) =
            AccountState.uninitialized <;>
        by_cases hle : s.readU8 (fieldPtr (source input) TokenAccount.state) ≤
            AccountState.frozen <;>
        simp +decide [readU16_toUInt8, hlen, hstate, hword, h0, hle, hmlen, hinit, hinit0]
    all_goals first
      | (simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hinit0]; done)
      | (rw [hinit] at hinit0; exact absurd hinit0 (by decide))
      | skip
    -- What is left has a valid source and mint.
    by_cases hnative :
        s.readU16 (fieldPtr (source input) TokenAccount.state) = nativeStateWord
    · simp +decide [hlen, hstate, hmlen, hinit, hnative]
    have hfunds : s.readU64 (fieldPtr (source input) TokenAccount.amount) < amount input s ↔
        ¬ amount input s ≤ s.readU64 (fieldPtr (source input) TokenAccount.amount) :=
      UInt64.not_le.symm
    by_cases hcov : amount input s ≤ s.readU64 (fieldPtr (source input) TokenAccount.amount)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov]
    by_cases hmint : KeyEq s (AccountView.keyPtr (mint input s))
        (fieldPtr (source input) TokenAccount.mint)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov, hmint]
    -- Only the checked form has decimals to compare.
    first
      | (by_cases hdec : s.readU8 (fieldPtr (mint input s) Mint.decimals) = d
         rotate_left
         · have hdec' : ¬ d = s.readU8 (fieldPtr (mint input s) Mint.decimals) :=
             fun h => hdec h.symm
           simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov,
             hmint, hdec, hdec'])
      | have hdec : True := trivial
    have hallow : s.readU64 (fieldPtr (source input) TokenAccount.delegatedAmount) <
          amount input s ↔
        ¬ amount input s ≤ s.readU64 (fieldPtr (source input) TokenAccount.delegatedAmount) :=
      UInt64.not_le.symm
    by_cases hnobody : Ownerless (source input) s <;>
    by_cases hd : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag) = 1 ∧
        KeyEq s (fieldPtr (source input) TokenAccount.delegate)
          (AccountView.keyPtr (authority input s)) <;>
    by_cases hle : amount input s ≤
        s.readU64 (fieldPtr (source input) TokenAccount.delegatedAmount) <;>
    by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
        (AccountView.keyPtr (authority input s)) <;>
    simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov, hmint, hdec,
      hallow, hnobody, hd, hle, hown]
    all_goals (repeat' split) <;> simp_all

/-! ## Theorems -/

/-- A `Burn` or a `BurnChecked` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (checked : Bool) (input : Ptr) (s : SvmState)
    (h : Usual checked input s) :
    entrypoint input s = outcome (stated checked input s) input s := by
  have hdata := h.data
  have hdisc := h.discriminator
  have hproc := process_usual (stated checked input s) input s
  simp only [Spec.amount, Spec.source, Spec.mint, Spec.authority, Spec.ix, stated,
    UInt64.add_zero] at hdata hdisc hproc
  unfold entrypoint dispatchThree processBurnCheckedSigned burn discriminatorByte
  cases checked
  · have hnine : (9 : UInt64) ≤ s.readU64 (Three.ix input s) := UInt64.not_lt.mp hdata
    simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
      rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.threeAccounts,
      Transfer.parseFrame_eq, h.signed.notTransfer, Three.parseThree_signed input s h.signed,
      Three.parsed, Parsed.amount, Parsed.programId, stated, ge_iff_le, hnine, hdisc,
      ↓reduceIte, UInt64.add_zero] at hproc ⊢
    rw [hproc]
    cases outcome _ input s <;> rfl
  · have hten : (10 : UInt64) ≤ s.readU64 (Three.ix input s) := UInt64.not_lt.mp hdata
    have hnine : (9 : UInt64) ≤ s.readU64 (Three.ix input s) :=
      UInt64.le_trans (by decide) hten
    simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
      rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.threeAccounts,
      Transfer.parseFrame_eq, h.signed.notTransfer, Three.parseThree_signed input s h.signed,
      Three.parsed, Parsed.amount, Parsed.programId, Parsed.decimals, stated, Spec.ix,
      ge_iff_le, hnine, hten, hdisc, ↓reduceIte,
      UInt64.add_zero] at hproc ⊢
    rw [hproc]
    cases outcome _ input s <;> rfl

/-- Nothing refuses a burn from what is not a 165-byte account holding the amount. -/
theorem source_of_not_refused (decimals : Option UInt8) (input : Ptr) (s : SvmState)
    (h : refusal decimals input s = none) :
    s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size ∧
    amount input s ≤ balance input s := by
  unfold refusal at h
  simp only [] at h
  -- The refusals are passed one at a time, each a test that did not fire.
  by_cases hlen : s.readU64 (source input + ABI.accDataLenOffset) ≠ TokenAccount.size
  · rw [ite_eq_left hlen] at h; cases h
  rw [ite_eq_right hlen] at h
  by_cases hinvalid :
      s.readU8 (fieldPtr (source input) TokenAccount.state + 0) ≠ AccountState.initialized ∧
        (invalidState (s.readU8 (fieldPtr (source input) TokenAccount.state + 0))).isSome = true
  · rw [ite_eq_left hinvalid] at h; rw [h] at hinvalid; exact absurd hinvalid.2 (by decide)
  rw [ite_eq_right hinvalid] at h
  by_cases hmlen : s.readU64 (mint input s + ABI.accDataLenOffset) ≠ Mint.size
  · rw [ite_eq_left hmlen] at h; cases h
  rw [ite_eq_right hmlen] at h
  by_cases hinit : s.readU8 (fieldPtr (mint input s) Mint.isInitialized + 0) ≠ 1
  · rw [ite_eq_left hinit] at h; cases h
  rw [ite_eq_right hinit] at h
  by_cases hstate :
      s.readU8 (fieldPtr (source input) TokenAccount.state + 0) ≠ AccountState.initialized
  · rw [ite_eq_left hstate] at h; cases h
  rw [ite_eq_right hstate] at h
  by_cases hnative :
      s.readU16 (fieldPtr (source input) TokenAccount.state + 0) = nativeStateWord
  · rw [ite_eq_left hnative] at h; cases h
  rw [ite_eq_right hnative] at h
  by_cases hcov : balance input s < amount input s
  · rw [ite_eq_left hcov] at h; cases h
  exact ⟨Decidable.not_not.mp hlen, UInt64.not_lt.mp hcov⟩

/-- A difference that came out below what it was taken from did not wrap around. -/
theorem toNat_sub_of_not_le (x a : UInt64) (h : ¬ x ≤ x - a) :
    (x - a).toNat + a.toNat = x.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub] at h
  rw [UInt64.toNat_sub]
  have := x.toNat_lt; have := a.toNat_lt
  omega

/-- A `Burn` or a `BurnChecked` in the usual shape that succeeds, and that no delegate
    paid for, takes
    the amount off the supply and off the source balance, as natural numbers:
    neither wraps around, and so the supply keeps pace with the tokens in existence.
    `hin` rules out an input buffer that wraps around the address space. -/
theorem entrypoint_usual_burns (checked : Bool) (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (h : Usual checked input s)
    (hpaid : ¬ (¬ Ownerless (source input) s ∧ ByDelegate input s))
    (hok : entrypoint input s = .ok () s') :
    (s'.readU64 (supplyPtr input s)).toNat + (amount input s).toNat = (supply input s).toNat ∧
    (s'.readU64 (balancePtr input)).toNat + (amount input s).toNat =
      (balance input s).toNat := by
  rw [entrypoint_usual checked input s h] at hok
  unfold outcome at hok
  cases hr : refusal (stated checked input s) input s with
  | some e => simp [hr] at hok
  | none =>
    obtain ⟨hsize, hcov⟩ := source_of_not_refused _ input s hr
    have hcharged : charged input s = s := by unfold charged; simp only [hpaid, ↓reduceIte]
    simp only [hr, hcharged, settled] at hok
    by_cases hwrap :
        s.readU64 (supplyPtr input s) ≤ s.readU64 (supplyPtr input s) - amount input s
    · by_cases hzero : amount input s = 0
      · have hs : s' = s := by
          simp only [hwrap, ↓reduceIte] at hok
          simp only [hzero, ↓reduceIte, ne_eq, not_true_eq_false] at hok
          repeat' (split at hok)
          all_goals first
            | contradiction
            | (injection hok with _ hs; exact hs.symm)
        subst hs
        simp [supply, balance, hzero]
      · simp [hwrap, hzero] at hok
    · simp only [hwrap, ↓reduceIte] at hok
      injection hok with _ hs
      subst hs
      have hsupply : ((s.writeU64 (balancePtr input) (balance input s - amount input s)).writeU64
            (supplyPtr input s) (s.readU64 (supplyPtr input s) - amount input s)).readU64
              (supplyPtr input s) = supply input s - amount input s := by
        rw [SvmState.readU64_writeU64_same]; rfl
      have hbalance : ((s.writeU64 (balancePtr input) (balance input s - amount input s)).writeU64
            (supplyPtr input s) (s.readU64 (supplyPtr input s) - amount input s)).readU64
              (balancePtr input) = balance input s - amount input s := by
        unfold balancePtr supplyPtr Spec.mint Three.second fieldPtr Spec.source Three.first
          Input.firstAccount accountStride
        unfold Spec.source Three.first Input.firstAccount at hsize
        rw [hsize]
        rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by right; bv_decide) (by bv_decide)
          (by bv_decide), SvmState.readU64_writeU64_same]
      rw [hsupply, hbalance]
      refine ⟨toNat_sub_of_not_le _ _ hwrap, ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ hcov]
      have := UInt64.le_iff_toNat_le.mp hcov
      omega

end LeanToken.Burn

/-- info: 'LeanToken.Burn.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Burn.entrypoint_usual
