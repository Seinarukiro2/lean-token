import LeanToken.Proofs.Three
import LeanToken.Proofs.Four

open LeanSVM

namespace LeanToken.Approve

open Layout

/-! ## Specification -/

namespace Spec

/-- Why an approval on `src`, signed by `owner`, is refused, if it is: the first of
    these, in the order `spl-token` reports them.

    - The source is not a token account, is not initialized or is frozen.
    - The mint and decimals stated, if any were, are not the source's.
    - The account that signed is not the owner of the source. -/
def refusal (s : SvmState) (src owner : AccountView) (check : Option MintCheck) :
    Option UInt64 :=
  let state := s.readU8 (fieldPtr src TokenAccount.state + 0)
  if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized then
    some ((invalidState state).getD TokenError.accountFrozen)
  else match check.bind (mintRefusal s src) with
    | some e => some e
    | none =>
      if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr owner) then
        some TokenError.ownerMismatch
      else none

/-- The state with `delegate` set on `src` and allowed `amount`. -/
def approved (s : SvmState) (src delegate : AccountView) (amount : UInt64) : SvmState :=
  let tagged := s.writeU8 (fieldPtr src TokenAccount.delegateTag + 0) 1
  let named := keyCopied (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr delegate) tagged
  named.writeU64 (fieldPtr src TokenAccount.delegatedAmount + 0) amount

/-- What an approval does: it is refused, or it sets the delegate and its
    allowance, replacing any there were. -/
def outcome (s : SvmState) (src delegate owner : AccountView) (amount : UInt64)
    (check : Option MintCheck) : SvmStep Unit :=
  match refusal s src owner check with
  | some e => .err e s
  | none => .ok () (approved s src delegate amount)

/-- The usual shape of an `Approve`: source, delegate and an owner that signed,
    with the data of an `Approve`. -/
structure Usual (input : Ptr) (s : SvmState) : Prop where
  signed        : Three.Signed input s
  data          : ¬ s.readU64 (Three.ix input s + 0) < 9
  discriminator : s.readU8 (Three.ix input s + 8) = discriminator

/-- The usual shape of an `ApproveChecked`: source, mint, delegate and an owner
    that signed, with the data of an `ApproveChecked`. -/
structure UsualChecked (input : Ptr) (s : SvmState) : Prop where
  signed        : Four.Signed input s
  data          : ¬ s.readU64 (Four.ix input s + 0) < 10
  discriminator : s.readU8 (Four.ix input s + 8) = checkedDiscriminator

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction, for an owner that has approved, does what `outcome` says. -/
theorem process_eq (src delegate owner : AccountView) (amount : UInt64)
    (check : Option MintCheck) (s : SvmState) :
    process { source := src, delegate, authority := owner, verdict := some 0, amount } check s =
      outcome s src delegate owner amount check := by
  unfold process requireUsable loadState requireValidState Authority.requireOwner
    Authority.requireApproval
  unfold outcome refusal invalidState approved
  rcases check with _ | check
  all_goals
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      loadU8, storeU64, storeU8, rawLoadU64, rawLoadU8, rawStoreU64, rawStoreU8,
      AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run,
      requireKeyEq_eq, copyKey_eq, requireMintMatches_eq, Option.bind]
    by_cases hlen : s.readU64 (src + ABI.accDataLenOffset) = TokenAccount.size
    rotate_left
    · simp +decide [hlen]
    by_cases hstate : s.readU8 (fieldPtr src TokenAccount.state) = AccountState.initialized
    rotate_left
    · by_cases h0 : s.readU8 (fieldPtr src TokenAccount.state) = AccountState.uninitialized <;>
      by_cases hle : s.readU8 (fieldPtr src TokenAccount.state) ≤ AccountState.frozen <;>
      simp +decide [hlen, hstate, h0, hle]
    by_cases hown : KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr owner) <;>
    simp +decide [hlen, hstate, hown]
  -- The checked form is left with what its mint check says.
  all_goals cases mintRefusal s src check <;> simp [*]

/-- An `Approve` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (input : Ptr) (s : SvmState) (h : Usual input s) :
    entrypoint input s =
      outcome s (Three.first input) (Three.second input s) (Three.third input s)
        (s.readU64 (Three.ix input s + 9)) none := by
  have hdata : (9 : UInt64) ≤ s.readU64 (Three.ix input s) := by
    have := h.data; rw [UInt64.add_zero] at this; exact UInt64.not_lt.mp this
  have hdisc := h.discriminator
  unfold entrypoint dispatchThree approve discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.threeAccounts,
    Transfer.parseFrame_eq, h.signed.notTransfer, Three.parseThree_signed input s h.signed,
    Three.parsed, Parsed.amount, ge_iff_le,
    hdata, hdisc, ↓reduceIte, UInt64.add_zero, process_eq]
  cases outcome s _ _ _ _ none <;> rfl

/-- An `ApproveChecked` in the usual shape does what `outcome` says, with the mint
    and decimals it states. -/
theorem entrypoint_usual_checked (input : Ptr) (s : SvmState) (h : UsualChecked input s) :
    entrypoint input s =
      outcome s (Four.first input) (Four.third input s) (Four.fourth input s)
        (s.readU64 (Four.ix input s + 9))
        (some { mint := Four.second input s, decimals := s.readU8 (Four.ix input s + 17) }) := by
  have hten : (10 : UInt64) ≤ s.readU64 (Four.ix input s) := by
    have := h.data; rw [UInt64.add_zero] at this; exact UInt64.not_lt.mp this
  have hone : (1 : UInt64) ≤ s.readU64 (Four.ix input s) := UInt64.le_trans (by decide) hten
  have hdisc := h.discriminator
  have hms := h.signed.notMultisig
  unfold entrypoint processFour discriminatorAt
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.fourAccounts,
    Transfer.parseCheckedFrame_eq, h.signed.notTransfer, Four.parseFour_signed input s h.signed,
    Four.parsed, Parsed.amount, Parsed.decimals, AccountView.dataLen, ge_iff_le,
    bne_iff_ne, ne_eq, hten, hone, hdisc, hms,
    not_false_eq_true, ↓reduceIte, UInt64.add_zero, process_eq]

end LeanToken.Approve

/-- info: 'LeanToken.Approve.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Approve.entrypoint_usual

/-- info: 'LeanToken.Approve.entrypoint_usual_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Approve.entrypoint_usual_checked
