import LeanToken.Proofs.Transfer

open LeanSVM

namespace LeanToken.Transfer

open Layout

/-! ## Specification -/

namespace Spec

def state (acc : AccountView) (s : SvmState) : UInt8 :=
  s.readU8 (fieldPtr acc TokenAccount.state + 0)

/-- What a state byte is refused with if no token account has it. -/
def invalidState (state : UInt8) : Option UInt64 :=
  if state = AccountState.uninitialized then some Err.uninitializedAccount
  else if state ≤ AccountState.frozen then none
  else some Err.invalidAccountData

def allowance (acc : AccountView) (s : SvmState) : UInt64 :=
  s.readU64 (fieldPtr acc TokenAccount.delegatedAmount + 0)

/-- The authority is the delegate of the source, and so spends its allowance. -/
def ByDelegate (input : Ptr) (s : SvmState) : Prop :=
  s.readU8 (fieldPtr (source input) TokenAccount.delegateTag + 0) = 1 ∧
  KeyEq s (fieldPtr (source input) TokenAccount.delegate) (AccountView.keyPtr (authority input))

instance (input : Ptr) (s : SvmState) : Decidable (ByDelegate input s) := by
  unfold ByDelegate; infer_instance

/-- Why a transfer is refused before anything is written, if it is: the first of
    these, in the order `spl-token` reports them.

    - The source or the destination is not an initialized token account.
    - The source holds less than the amount.
    - The two accounts are of different mints.
    - The authority is the delegate, and its allowance is less than the amount.
    - The authority is neither the delegate nor the owner of the source. -/
def refusal (input : Ptr) (s : SvmState) : Option UInt64 :=
  let src := source input
  let dst := destination input
  if ¬ (state src s = AccountState.initialized ∧ state dst s = AccountState.initialized) then
    some ((invalidState (state src s) <|> invalidState (state dst s)).getD
      TokenError.accountFrozen)
  else if balance src s < amount input s then some TokenError.insufficientFunds
  else if ¬ KeyEq s (fieldPtr src TokenAccount.mint) (fieldPtr dst TokenAccount.mint) then
    some TokenError.mintMismatch
  else if ByDelegate input s then
    if allowance src s < amount input s then some TokenError.insufficientFunds else none
  else if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr (authority input)) then
    some TokenError.ownerMismatch
  else none

end Spec

open Spec

/-! ## Lemmas -/

/-- The low byte of a 16-bit read is the byte at its address. -/
theorem readU16_toUInt8 (s : SvmState) (p : Ptr) : (s.readU16 p).toUInt8 = s.readU8 p := by
  unfold SvmState.readU16 SvmState.readU8
  apply UInt8.toBitVec_inj.mp
  simp

/-! ## Theorems -/

/-- Comparing two keys never writes or fails, and tells whether they are equal. -/
theorem keyEq_eq (a b : Ptr) (s : SvmState) : keyEq a b s = .ok (decide (KeyEq s a b)) s := by
  unfold keyEq KeyEq
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64, ite_run,
    bne_iff_ne, ne_eq]
  by_cases h0 : s.readU64 a = s.readU64 b <;>
  by_cases h1 : s.readU64 (a + 8) = s.readU64 (b + 8) <;>
  by_cases h2 : s.readU64 (a + 16) = s.readU64 (b + 16) <;>
  by_cases h3 : s.readU64 (a + 24) = s.readU64 (b + 24) <;>
  simp [h0, h1, h2, h3]

/-- Requiring two keys to be equal never writes, and fails exactly if they differ. -/
theorem requireKeyEq_eq (a b : Ptr) (e : UInt64) (s : SvmState) :
    requireKeyEq a b e s = if KeyEq s a b then .ok () s else .err e s := by
  unfold requireKeyEq KeyEq
  simp only [Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU64, rawLoadU64, ite_run, beq_iff_eq]
  by_cases h0 : s.readU64 a = s.readU64 b <;>
  by_cases h1 : s.readU64 (a + 8) = s.readU64 (b + 8) <;>
  by_cases h2 : s.readU64 (a + 16) = s.readU64 (b + 16) <;>
  by_cases h3 : s.readU64 (a + 24) = s.readU64 (b + 24) <;>
  simp [h0, h1, h2, h3]

/-- Unfold the instruction on a frame and decide its tests with the given facts. -/
syntax "run_process" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run_process [$hs,*]) => `(tactic| (
      unfold process Authority.requireSpend loadStateWord loadState isUsual requireInitialized
        requireValidState Authority.requireApproval frameKnown frameContext
      simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
        loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
        bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, readU16_toUInt8, ite_run,
        keyEq_eq, requireKeyEq_eq,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_or, Bool.false_or,
        Bool.or_true, Bool.or_false, Bool.or_self, ↓reduceIte, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, ge_iff_le, beq_self_eq_true, bne_self_eq_false,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', $hs,*]
      try simp +decide [$hs,*]))

/-- A state word whose low byte is not `initialized` is not one of the usual two. -/
theorem word_ne_of_state_ne (s : SvmState) (p : Ptr)
    (h : s.readU8 p ≠ AccountState.initialized) :
    s.readU16 p ≠ plainStateWord ∧ s.readU16 p ≠ nativeStateWord := by
  rw [← readU16_toUInt8] at h
  constructor <;> (intro hw; rw [hw] at h; exact h (by decide))

/-- A transfer refused by `refusal` fails with that error and writes nothing. -/
theorem process_refused (input : Ptr) (s : SvmState) (e : UInt64)
    (h : refusal input s = some e) :
    process (frameContext input s) frameKnown none s = .err e s := by
  unfold refusal Spec.state invalidState ByDelegate allowance balance balancePtr at h
  simp only [UInt64.add_zero] at h
  by_cases hsrc : s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.initialized
  · by_cases hdst :
        s.readU8 (fieldPtr (destination input) TokenAccount.state) = AccountState.initialized
    · simp +decide only [hsrc, hdst, and_self, not_true_eq_false, ↓reduceIte] at h
      by_cases hfunds :
          s.readU64 (fieldPtr (source input) TokenAccount.amount) < amount input s
      · simp only [hfunds, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hfunds' := UInt64.not_le.mpr hfunds
        run_process [hsrc, hdst, hfunds']
      · have hfunds' := UInt64.not_lt.mp hfunds
        simp only [hfunds, ↓reduceIte] at h
        by_cases hmint : KeyEq s (fieldPtr (source input) TokenAccount.mint)
            (fieldPtr (destination input) TokenAccount.mint)
        · simp only [hmint, not_true_eq_false, ↓reduceIte] at h
          by_cases htag : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag) = 1
          · by_cases hkey : KeyEq s (fieldPtr (source input) TokenAccount.delegate)
                (AccountView.keyPtr (authority input))
            · simp only [htag, hkey, and_self, ↓reduceIte] at h
              by_cases hallow :
                  s.readU64 (fieldPtr (source input) TokenAccount.delegatedAmount) < amount input s
              · simp only [hallow, ↓reduceIte, Option.some.injEq] at h
                subst h
                have hallow' := UInt64.not_le.mpr hallow
                run_process [hsrc, hdst, hfunds', hmint, htag, hkey, hallow']
              · simp [hallow] at h
            · simp only [htag, hkey, and_false, ↓reduceIte] at h
              by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
                  (AccountView.keyPtr (authority input))
              · simp [hown] at h
              · simp only [hown, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                run_process [hsrc, hdst, hfunds', hmint, htag, hkey, hown]
          · simp only [htag, false_and, ↓reduceIte] at h
            by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
                (AccountView.keyPtr (authority input))
            · simp [hown] at h
            · simp only [hown, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              run_process [hsrc, hdst, hfunds', hmint, htag, hown]
        · simp only [hmint, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          run_process [hsrc, hdst, hfunds', hmint]
    · simp +decide only [hsrc, hdst, and_false, not_false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      by_cases d0 :
          s.readU8 (fieldPtr (destination input) TokenAccount.state) = AccountState.uninitialized
      · simp +decide [d0] at h
        subst h
        run_process [hsrc, hdst, d0]
      · by_cases dle :
            s.readU8 (fieldPtr (destination input) TokenAccount.state) ≤ AccountState.frozen
        · simp +decide [d0, dle] at h
          subst h
          run_process [hsrc, hdst, d0, dle]
        · simp +decide [d0, dle] at h
          subst h
          run_process [hsrc, hdst, d0, dle]
  · obtain ⟨hw1, hw2⟩ := word_ne_of_state_ne s _ hsrc
    simp only [hsrc, false_and, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
    by_cases h0 : s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.uninitialized
    · simp +decide [h0] at h
      subst h
      run_process [hsrc, hw1, hw2, h0]
    · by_cases hle : s.readU8 (fieldPtr (source input) TokenAccount.state) ≤ AccountState.frozen
      · by_cases d0 : s.readU8 (fieldPtr (destination input) TokenAccount.state) =
            AccountState.uninitialized
        · simp +decide [h0, hle, d0] at h
          subst h
          run_process [hsrc, hw1, hw2, h0, hle, d0]
        · by_cases dle :
              s.readU8 (fieldPtr (destination input) TokenAccount.state) ≤ AccountState.frozen
          · simp +decide [h0, hle, d0, dle] at h
            subst h
            run_process [hsrc, hw1, hw2, h0, hle, d0, dle]
          · simp +decide [h0, hle, d0, dle] at h
            subst h
            run_process [hsrc, hw1, hw2, h0, hle, d0, dle]
      · simp +decide [h0, hle] at h
        subst h
        run_process [hsrc, hw1, hw2, h0, hle]

/-- A transfer in the usual shape that `refusal` refuses fails with that error and
    writes nothing. -/
theorem entrypoint_refused (input : Ptr) (s : SvmState) (e : UInt64)
    (hthree : s.readU64 input = 3) (hframe : FrameOk input s)
    (h : refusal input s = some e) :
    entrypoint input s = .err e s := by
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hthree,
    beq_self_eq_true, ite_true, parseFrame_eq, hframe]
  exact process_refused input s e h

/-- A transfer that nothing refuses, by the owner, of an amount that would wrap the
    destination balance around, fails with an overflow and writes nothing. -/
theorem process_overflow (input : Ptr) (s : SvmState)
    (hok : refusal input s = none) (howner : ¬ ByDelegate input s)
    (hnz : amount input s ≠ 0)
    (hwrap : balance (destination input) s + amount input s ≤ balance (destination input) s) :
    process (frameContext input s) frameKnown none s = .err Err.arithmeticOverflow s := by
  unfold refusal Spec.state invalidState allowance balance balancePtr at hok
  unfold ByDelegate at howner hok
  unfold balance balancePtr at hwrap
  simp only [UInt64.add_zero] at hok howner
  by_cases hsrc : s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.initialized
  · by_cases hdst :
        s.readU8 (fieldPtr (destination input) TokenAccount.state) = AccountState.initialized
    · simp +decide only [hsrc, hdst, and_self, not_true_eq_false, ↓reduceIte] at hok
      by_cases hfunds :
          s.readU64 (fieldPtr (source input) TokenAccount.amount) < amount input s
      · simp [hfunds] at hok
      · have hfunds' := UInt64.not_lt.mp hfunds
        simp only [hfunds, ↓reduceIte] at hok
        by_cases hmint : KeyEq s (fieldPtr (source input) TokenAccount.mint)
            (fieldPtr (destination input) TokenAccount.mint)
        · simp only [hmint, not_true_eq_false, ↓reduceIte, howner] at hok
          by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
              (AccountView.keyPtr (authority input))
          · by_cases htag : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag) = 1
            · have hkey : ¬ KeyEq s (fieldPtr (source input) TokenAccount.delegate)
                  (AccountView.keyPtr (authority input)) := fun hk => howner ⟨htag, hk⟩
              run_process [hsrc, hdst, hfunds', hmint, htag, hkey, hown, hwrap, hnz]
            · run_process [hsrc, hdst, hfunds', hmint, htag, hown, hwrap, hnz]
          · simp [hown] at hok
        · simp [hmint] at hok
    · simp +decide [hsrc, hdst] at hok
  · simp +decide [hsrc] at hok

/-- The same for the entrypoint. -/
theorem entrypoint_overflow (input : Ptr) (s : SvmState)
    (hthree : s.readU64 input = 3) (hframe : FrameOk input s)
    (hok : refusal input s = none) (howner : ¬ ByDelegate input s)
    (hnz : amount input s ≠ 0)
    (hwrap : balance (destination input) s + amount input s ≤ balance (destination input) s) :
    entrypoint input s = .err Err.arithmeticOverflow s := by
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hthree,
    beq_self_eq_true, ite_true, parseFrame_eq, hframe]
  exact process_overflow input s hok howner hnz hwrap

/-- A transfer that nothing refuses, by the owner, of tokens that are not wrapped SOL
    and of an amount that the destination balance can take, succeeds and changes
    exactly the two balances. -/
theorem process_accepted (input : Ptr) (s : SvmState)
    (hok : refusal input s = none) (howner : ¬ ByDelegate input s)
    (hnz : amount input s ≠ 0)
    (hplain : s.readU16 (fieldPtr (source input) TokenAccount.state) ≠ nativeStateWord)
    (hfits : ¬ balance (destination input) s + amount input s ≤ balance (destination input) s) :
    process (frameContext input s) frameKnown none s = .ok () (applied input s) := by
  unfold refusal Spec.state invalidState allowance balance balancePtr at hok
  unfold ByDelegate at howner hok
  unfold balance balancePtr at hfits
  simp only [UInt64.add_zero] at hok howner
  by_cases hsrc : s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.initialized
  · by_cases hdst :
        s.readU8 (fieldPtr (destination input) TokenAccount.state) = AccountState.initialized
    · simp +decide only [hsrc, hdst, and_self, not_true_eq_false, ↓reduceIte] at hok
      by_cases hfunds :
          s.readU64 (fieldPtr (source input) TokenAccount.amount) < amount input s
      · simp [hfunds] at hok
      · have hfunds' := UInt64.not_lt.mp hfunds
        simp only [hfunds, ↓reduceIte] at hok
        by_cases hmint : KeyEq s (fieldPtr (source input) TokenAccount.mint)
            (fieldPtr (destination input) TokenAccount.mint)
        · simp only [hmint, not_true_eq_false, ↓reduceIte, howner] at hok
          by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
              (AccountView.keyPtr (authority input))
          · by_cases htag : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag) = 1
            · have hkey : ¬ KeyEq s (fieldPtr (source input) TokenAccount.delegate)
                  (AccountView.keyPtr (authority input)) := fun hk => howner ⟨htag, hk⟩
              run_process [hsrc, hdst, hfunds', hmint, htag, hkey, hown, hfits, hnz, hplain,
                applied, balance, balancePtr]
            · run_process [hsrc, hdst, hfunds', hmint, htag, hown, hfits, hnz, hplain,
                applied, balance, balancePtr]
          · simp [hown] at hok
        · simp [hmint] at hok
    · simp +decide [hsrc, hdst] at hok
  · simp +decide [hsrc] at hok

/-- What a transfer in the usual shape does when the owner of the source signed it,
    the tokens are not wrapped SOL and the amount is not zero: it is refused, or
    fails because the destination balance would wrap around, or moves the amount.
    In the first two cases nothing is written. -/
theorem entrypoint_by_owner (input : Ptr) (s : SvmState)
    (hthree : s.readU64 input = 3) (hframe : FrameOk input s)
    (howner : ¬ ByDelegate input s) (hnz : amount input s ≠ 0)
    (hplain : s.readU16 (fieldPtr (source input) TokenAccount.state) ≠ nativeStateWord) :
    entrypoint input s =
      match refusal input s with
      | some e => .err e s
      | none =>
        if balance (destination input) s + amount input s ≤ balance (destination input) s
        then .err Err.arithmeticOverflow s
        else .ok () (applied input s) := by
  cases hr : refusal input s with
  | some e => exact entrypoint_refused input s e hthree hframe hr
  | none =>
    by_cases hwrap :
        balance (destination input) s + amount input s ≤ balance (destination input) s
    · simp only [hwrap, ↓reduceIte]
      exact entrypoint_overflow input s hthree hframe hr howner hnz hwrap
    · simp only [hwrap, ↓reduceIte]
      unfold entrypoint
      simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hthree,
        beq_self_eq_true, ite_true, parseFrame_eq, hframe]
      exact process_accepted input s hr howner hnz hplain hwrap

/-- Nothing refuses a plain transfer. -/
theorem refusal_of_plain (input : Ptr) (s : SvmState) (h : Plain input s) :
    refusal input s = none := by
  obtain ⟨_, _, _, hsrc, hdst, hdel, hcov, _, hmint, hown⟩ := h
  have hstate : s.readU8 (fieldPtr (source input) TokenAccount.state + 0) =
      AccountState.initialized := by
    rw [← readU16_toUInt8, hsrc]; decide
  have hcov' : ¬ balance (source input) s < amount input s := UInt64.not_lt.mpr hcov
  have hdel' : ¬ ByDelegate input s := fun hd => hdel hd.1
  unfold refusal
  simp only [Spec.state, hstate, hdst, and_self, not_true_eq_false, ↓reduceIte, hcov', hmint,
    hdel', hown]

end LeanToken.Transfer

/-- info: 'LeanToken.Transfer.entrypoint_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.entrypoint_refused

/-- info: 'LeanToken.Transfer.entrypoint_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.entrypoint_overflow

/-- info: 'LeanToken.Transfer.entrypoint_by_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.entrypoint_by_owner
