import LeanToken.Proofs.Three

open LeanSVM

namespace LeanToken.CloseAccount

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instruction takes them. -/
def source (input : Ptr) : AccountView := Three.first input
def destination (input : Ptr) (s : SvmState) : AccountView := Three.second input s
def authority (input : Ptr) (s : SvmState) : AccountView := Three.third input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Three.ix input s

def lamportsPtr (acc : AccountView) : Ptr := acc + ABI.accLamportsOffset
def lamports (acc : AccountView) (s : SvmState) : UInt64 := s.readU64 (lamportsPtr acc)

/-- The usual shape of a `CloseAccount`: three accounts whose authority signed, and
    the discriminator of the instruction. -/
structure Usual (input : Ptr) (s : SvmState) : Prop where
  signed        : Three.Signed input s
  data          : ¬ s.readU64 (ix input s + 0) < 1
  discriminator : s.readU8 (ix input s + 8) = discriminator

/-- Who may close the account: its close authority if it has one, else its owner. -/
def closer (input : Ptr) (s : SvmState) : Ptr :=
  if s.readU8 (fieldPtr (source input) TokenAccount.closeAuthTag + 0) = 1
  then fieldPtr (source input) TokenAccount.closeAuth
  else fieldPtr (source input) TokenAccount.owner

/-- Why closing is refused, if it is: the first of these, in the order `spl-token`
    reports them.

    - The account is to be closed into itself.
    - The account is not a token account, or not one in any valid state.
    - The account still holds tokens, and they are not wrapped SOL.
    - The account is ownerless, and not being closed into the incinerator.
    - Otherwise: the account that signed may not close it.
    - The lamports of the destination would wrap around. -/
def refusal (input : Ptr) (s : SvmState) : Option UInt64 :=
  let src := source input
  let dst := destination input s
  let state := s.readU8 (fieldPtr src TokenAccount.state + 0)
  if src = dst then some Err.invalidAccountData
  else if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then
    some Err.invalidAccountData
  else if (invalidState state).isSome then invalidState state
  else if s.readU8 (fieldPtr src TokenAccount.nativeTag + 0) ≠ 1 ∧
      s.readU64 (fieldPtr src TokenAccount.amount + 0) ≠ 0 then
    some TokenError.nonNativeHasBalance
  else if Ownerless src s ∧ ¬ IsIncinerator s (AccountView.keyPtr dst) then
    some Err.invalidAccountData
  else if ¬ Ownerless src s ∧
      ¬ KeyEq s (closer input s) (AccountView.keyPtr (authority input s)) then
    some TokenError.ownerMismatch
  else if lamports dst s + lamports src s < lamports dst s then some Err.arithmeticOverflow
  else none

/-- The state with the lamports of the source moved to the destination and the
    source handed back to the system program: no owner, no lamports, no data. -/
def closed (input : Ptr) (s : SvmState) : SvmState :=
  let src := source input
  let dst := destination input s
  let paid := s.writeU64 (lamportsPtr dst) (lamports dst s + lamports src s)
  let owner := AccountView.ownerPtr src
  let disowned := (((paid.writeU64 (owner + 0) 0).writeU64 (owner + 8) 0).writeU64
    (owner + 16) 0).writeU64 (owner + 24) 0
  (disowned.writeU64 (lamportsPtr src) 0).writeU64 (src + ABI.accDataLenOffset) 0

/-- What a `CloseAccount` in the usual shape does: it is refused, or it moves the
    lamports and hands the account back. A frozen account can be closed. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal input s with
  | some e => .err e s
  | none => .ok () (closed input s)

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (input : Ptr) (s : SvmState) :
    process {
      source := source input, destination := destination input s,
      authority := authority input s, verdict := some 0 } s = outcome input s := by
  have hnativeTag : fieldPtr (source input) TokenAccount.nativeTag =
      fieldPtr (source input) TokenAccount.state + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  have hplain : plainStateWord = wordOf 1 0 := by decide
  have hover : s.readU64 (destination input s + ABI.accLamportsOffset) +
        s.readU64 (source input + ABI.accLamportsOffset) <
        s.readU64 (destination input s + ABI.accLamportsOffset) ↔
      ¬ s.readU64 (destination input s + ABI.accLamportsOffset) ≤
        s.readU64 (destination input s + ABI.accLamportsOffset) +
        s.readU64 (source input + ABI.accLamportsOffset) := UInt64.not_le.symm
  unfold process close loadStateWord requireValidState Authority.requireApproval checkedAdd64
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU16, loadU64, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
    AccountView.dataLen, AccountView.lamports, AccountView.setLamports, bne_iff_ne, ne_eq,
    beq_iff_eq, UInt64.add_zero, ite_run, requireKeyEq_eq, ownerless_eq, isIncinerator_eq]
  unfold outcome refusal invalidState closed closer lamports lamportsPtr
  simp only [UInt64.add_zero, hnativeTag]
  -- Both sides test the same conditions in the same order: one at a time, the
  -- failing case is closed and the passing one carried on.
  by_cases hself : source input = destination input s
  · simp +decide [hself]
  by_cases hlen : s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size
  rotate_left
  · simp +decide [hself, hlen]
  by_cases h1 : s.readU8 (fieldPtr (source input) TokenAccount.state) =
      AccountState.initialized <;>
  by_cases h0 : s.readU8 (fieldPtr (source input) TokenAccount.state) =
      AccountState.uninitialized <;>
  by_cases hle : s.readU8 (fieldPtr (source input) TokenAccount.state) ≤ AccountState.frozen
  all_goals first
    | (simp +decide [readU16_toUInt8, readU16_eq_iff, hplain, hself, hlen, h1, h0, hle]; done)
    | (rw [h1] at h0; exact absurd h0 (by decide))
    | (rw [h1] at hle; exact absurd hle (by decide))
    | skip
  -- What is left has the account in a valid state.
  all_goals
    by_cases hnat : s.readU8 (fieldPtr (source input) TokenAccount.state + 1) = 1 <;>
    by_cases hbal : s.readU64 (fieldPtr (source input) TokenAccount.amount) = 0
  all_goals first
    | (simp +decide [readU16_toUInt8, readU16_eq_iff, readU16_high_eq_one, hplain, hself, hlen,
        h1, h0, hle, hnat, hbal]; done)
    | skip
  all_goals
    by_cases hnobody : Ownerless (source input) s <;>
    by_cases hinc : IsIncinerator s (AccountView.keyPtr (destination input s)) <;>
    by_cases htag : s.readU8 (fieldPtr (source input) TokenAccount.closeAuthTag) = 1 <;>
    by_cases hauth : KeyEq s (fieldPtr (source input) TokenAccount.closeAuth)
        (AccountView.keyPtr (authority input s)) <;>
    by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
        (AccountView.keyPtr (authority input s)) <;>
    by_cases hfits : s.readU64 (destination input s + ABI.accLamportsOffset) ≤
        s.readU64 (destination input s + ABI.accLamportsOffset) +
        s.readU64 (source input + ABI.accLamportsOffset) <;>
    simp +decide [readU16_toUInt8, readU16_eq_iff, readU16_high_eq_one, hplain, hself, hlen,
      h1, h0, hle, hnat, hbal, hnobody, hinc, htag, hauth, hown, hover, hfits]

/-- A `CloseAccount` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (input : Ptr) (s : SvmState) (h : Usual input s) :
    entrypoint input s = outcome input s := by
  have hdata : (1 : UInt64) ≤ s.readU64 (ix input s) := by
    have := h.data; rw [UInt64.add_zero] at this; exact UInt64.not_lt.mp this
  have hdisc := h.discriminator
  have hproc := process_usual input s
  simp only [Spec.source, Spec.destination, Spec.authority, Spec.ix] at hdata hdisc hproc
  unfold entrypoint dispatchThree closeAccount discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.threeAccounts,
    Transfer.parseFrame_eq, h.signed.notTransfer,
    Three.parseThree_signed input s h.signed, Three.parsed, ge_iff_le,
    hdata, hdisc, ↓reduceIte,
    UInt64.add_zero, ite_self]
  rw [hproc]
  cases outcome input s <;> rfl

end LeanToken.CloseAccount

/-- info: 'LeanToken.CloseAccount.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.CloseAccount.entrypoint_usual
