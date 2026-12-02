import LeanToken.Proofs.One

open LeanSVM

namespace LeanToken.InitializeImmutableOwner

open Layout

/-! ## Specification -/

namespace Spec

def account (input : Ptr) : AccountView := One.account input

/-- Why the instruction is refused, if it is: the first of these, in the order
    `spl-token` reports them.

    - The account is not the size of a token account.
    - A token account has been initialized in it, or its state is none there is. -/
def refusal (input : Ptr) (s : SvmState) : Option UInt64 :=
  let state := s.readU8 (fieldPtr (account input) TokenAccount.state + 0)
  if s.readU64 (account input + ABI.accDataLenOffset) ≠ TokenAccount.size then
    some Err.invalidAccountData
  else if state = AccountState.uninitialized then none
  else if state ≤ AccountState.frozen then some TokenError.alreadyInUse
  else some Err.invalidAccountData

/-- What an `InitializeImmutableOwner` does: it is refused, or it does nothing.
    SPL Token has no extensions, so there is nothing to record. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal input s with
  | some e => .err e s
  | none => .ok () s

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on its account does what `outcome` says. -/
theorem process_eq (input : Ptr) (s : SvmState) :
    process (account input) s = outcome input s := by
  unfold process InitializeAccount.requireUninitialized
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, rawLoadU64, rawLoadU8, AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq,
    UInt64.add_zero, ite_run]
  unfold outcome refusal
  simp only [UInt64.add_zero]
  by_cases hlen : s.readU64 (account input + ABI.accDataLenOffset) = TokenAccount.size <;>
  by_cases h0 : s.readU8 (fieldPtr (account input) TokenAccount.state) =
      AccountState.uninitialized <;>
  by_cases hle : s.readU8 (fieldPtr (account input) TokenAccount.state) ≤
      AccountState.frozen <;>
  simp +decide [hlen, h0, hle]

/-- An `InitializeImmutableOwner` with one account does what `outcome` says, whatever
    the account is. -/
theorem entrypoint_one (input : Ptr) (s : SvmState) (h : One.Shape discriminator input s) :
    entrypoint input s = outcome input s := by
  have hdata := h.data
  have hdisc := h.discriminator
  have hproc := process_eq input s
  simp only [Spec.account, One.account, One.ix] at hdata hdisc hproc
  unfold entrypoint discriminatorByte
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, rawLoadU8,
    loadU64, loadU8, AccountView.dataLen, h.oneAccount, hdisc, ↓reduceIte, UInt64.add_zero]
  rw [ite_run, ite_eq_left (UInt64.not_lt.mp hdata), hproc]

end LeanToken.InitializeImmutableOwner

/-- info: 'LeanToken.InitializeImmutableOwner.entrypoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.InitializeImmutableOwner.entrypoint_one
