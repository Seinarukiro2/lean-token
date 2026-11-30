import LeanToken.Proofs.Two

open LeanSVM

namespace LeanToken.Revoke

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instruction takes them. -/
def source (input : Ptr) : AccountView := Two.first input
def authority (input : Ptr) (s : SvmState) : AccountView := Two.second input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Two.ix input s

/-- The usual shape of a `Revoke`: two accounts whose authority signed, and the
    discriminator of the instruction. -/
structure Usual (input : Ptr) (s : SvmState) : Prop where
  signed        : Two.Signed input s
  data          : ¬ s.readU64 (ix input s + 0) < 1
  discriminator : s.readU8 (ix input s + 8) = discriminator

/-- The authority is the delegate of the source: it may give up its own delegation. -/
def ByDelegate (input : Ptr) (s : SvmState) : Prop :=
  s.readU8 (fieldPtr (source input) TokenAccount.delegateTag + 0) = 1 ∧
  KeyEq s (fieldPtr (source input) TokenAccount.delegate) (AccountView.keyPtr (authority input s))

instance (input : Ptr) (s : SvmState) : Decidable (ByDelegate input s) := by
  unfold ByDelegate; infer_instance

/-- Why revoking is refused, if it is: the first of these, in the order `spl-token`
    reports them.

    - The source is not a token account, is not initialized or is frozen.
    - The account that signed is neither the delegate nor the owner of the source. -/
def refusal (input : Ptr) (s : SvmState) : Option UInt64 :=
  let src := source input
  let state := s.readU8 (fieldPtr src TokenAccount.state + 0)
  if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized then
    some ((invalidState state).getD TokenError.accountFrozen)
  else if ¬ ByDelegate input s ∧
      ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr (authority input s)) then
    some TokenError.ownerMismatch
  else none

/-- What a `Revoke` in the usual shape does: it is refused, or it removes the
    delegate and its allowance. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal input s with
  | some e => .err e s
  | none =>
    .ok () ((s.writeU8 (fieldPtr (source input) TokenAccount.delegateTag + 0) 0).writeU64
      (fieldPtr (source input) TokenAccount.delegatedAmount + 0) 0)

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (input : Ptr) (s : SvmState) :
    process (source input) (authority input s) (some 0) s = outcome input s := by
  unfold process loadSource loadState requireValidState Authority.requireApproval
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, storeU64, storeU8, rawLoadU64, rawLoadU8, rawStoreU64, rawStoreU8,
    AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run,
    requireKeyEq_eq, keyEq_eq]
  unfold outcome refusal invalidState ByDelegate
  simp only [UInt64.add_zero]
  by_cases hlen : s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size
  rotate_left
  · simp +decide [hlen]
  by_cases hstate :
      s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.initialized
  rotate_left
  · by_cases h0 : s.readU8 (fieldPtr (source input) TokenAccount.state) =
        AccountState.uninitialized <;>
    by_cases hle : s.readU8 (fieldPtr (source input) TokenAccount.state) ≤
        AccountState.frozen <;>
    simp +decide [hlen, hstate, h0, hle]
  by_cases htag : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag) = 1 <;>
  by_cases hkey : KeyEq s (fieldPtr (source input) TokenAccount.delegate)
      (AccountView.keyPtr (authority input s)) <;>
  by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
      (AccountView.keyPtr (authority input s)) <;>
  simp +decide [hlen, hstate, htag, hkey, hown]

/-- A `Revoke` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (input : Ptr) (s : SvmState) (h : Usual input s) :
    entrypoint input s = outcome input s := by
  have hdata : ¬ s.readU64 (Two.ix input s) < 1 := by
    have := h.data; rwa [UInt64.add_zero] at this
  have hdisc := h.discriminator
  have hproc := process_usual input s
  simp only [Spec.source, Spec.authority, Spec.ix] at hdisc hproc
  unfold entrypoint dispatchTwo discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.twoAccounts, Two.parseTwo_signed input s
    h.signed, Two.hasApproved_signed input s h.signed, hdata, hdisc,
    ↓reduceIte, UInt64.add_zero]
  unfold Two.first at hproc
  rw [hproc]
  cases outcome input s <;> rfl

end LeanToken.Revoke

/-- info: 'LeanToken.Revoke.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Revoke.entrypoint_usual
