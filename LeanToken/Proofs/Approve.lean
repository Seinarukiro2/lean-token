import LeanToken.Proofs.Three

open LeanSVM

namespace LeanToken.Approve

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instruction takes them. -/
def source (input : Ptr) : AccountView := Three.first input
def delegate (input : Ptr) (s : SvmState) : AccountView := Three.second input s
def owner (input : Ptr) (s : SvmState) : AccountView := Three.third input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Three.ix input s

def amount (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (ix input s + 9)

/-- The usual shape of an `Approve`: three accounts whose owner signed, and the
    data of an `Approve`. -/
structure Usual (input : Ptr) (s : SvmState) : Prop where
  signed        : Three.Signed input s
  data          : ¬ s.readU64 (ix input s + 0) < 9
  discriminator : s.readU8 (ix input s + 8) = discriminator

/-- Why an approval is refused, if it is: the first of these, in the order
    `spl-token` reports them.

    - The source is not a token account, is not initialized or is frozen.
    - The account that signed is not the owner of the source. -/
def refusal (input : Ptr) (s : SvmState) : Option UInt64 :=
  let src := source input
  let state := s.readU8 (fieldPtr src TokenAccount.state + 0)
  if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized then
    some ((invalidState state).getD TokenError.accountFrozen)
  else if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr (owner input s)) then
    some TokenError.ownerMismatch
  else none

/-- The state with the delegate set on the source and allowed the amount. -/
def approved (input : Ptr) (s : SvmState) : SvmState :=
  let src := source input
  let tagged := s.writeU8 (fieldPtr src TokenAccount.delegateTag + 0) 1
  let named := keyCopied (fieldPtr src TokenAccount.delegate)
    (AccountView.keyPtr (delegate input s)) tagged
  named.writeU64 (fieldPtr src TokenAccount.delegatedAmount + 0) (amount input s)

/-- What an `Approve` in the usual shape does: it is refused, or it sets the
    delegate and its allowance, replacing any there were. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal input s with
  | some e => .err e s
  | none => .ok () (approved input s)

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (input : Ptr) (s : SvmState) :
    process {
      source := source input, delegate := delegate input s, authority := owner input s,
      verdict := some 0, amount := amount input s } none s = outcome input s := by
  unfold process requireUsable loadState requireValidState Authority.requireOwner
    Authority.requireApproval
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, storeU64, storeU8, rawLoadU64, rawLoadU8, rawStoreU64, rawStoreU8,
    AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run,
    requireKeyEq_eq, copyKey_eq]
  unfold outcome refusal invalidState approved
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
  by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
      (AccountView.keyPtr (owner input s)) <;>
  simp +decide [hlen, hstate, hown]

/-- An `Approve` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (input : Ptr) (s : SvmState) (h : Usual input s) :
    entrypoint input s = outcome input s := by
  have hdata : (9 : UInt64) ≤ s.readU64 (ix input s) := by
    have := h.data; rw [UInt64.add_zero] at this; exact UInt64.not_lt.mp this
  have hdisc := h.discriminator
  have hproc := process_usual input s
  simp only [Spec.amount, Spec.source, Spec.delegate, Spec.owner, Spec.ix]
    at hdata hdisc hproc
  unfold entrypoint dispatchThree approve discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.threeAccounts,
    Transfer.parseFrame_eq, h.signed.notTransfer, Three.parseThree_signed input s h.signed,
    Three.parsed, Parsed.amount, ge_iff_le,
    hdata, hdisc, ↓reduceIte, UInt64.add_zero]
  rw [hproc]
  cases outcome input s <;> rfl

end LeanToken.Approve

/-- info: 'LeanToken.Approve.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Approve.entrypoint_usual
