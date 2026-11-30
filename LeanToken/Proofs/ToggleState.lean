import LeanToken.Proofs.Three

open LeanSVM

namespace LeanToken.ToggleState

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instructions take them. -/
def account (input : Ptr) : AccountView := Three.first input
def mint (input : Ptr) (s : SvmState) : AccountView := Three.second input s
def authority (input : Ptr) (s : SvmState) : AccountView := Three.third input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Three.ix input s

/-- The state an account must be in to be frozen, or else to be thawed. -/
def expected (freeze : Bool) : UInt8 :=
  if freeze then AccountState.initialized else AccountState.frozen

/-- The state freezing, or else thawing, leaves an account in. -/
def target (freeze : Bool) : UInt8 :=
  if freeze then AccountState.frozen else AccountState.initialized

/-- The usual shape of a `FreezeAccount` or a `ThawAccount`: three accounts whose
    authority signed, and the discriminator of the instruction. -/
structure Usual (freeze : Bool) (input : Ptr) (s : SvmState) : Prop where
  signed        : Three.Signed input s
  data          : ¬ s.readU64 (ix input s + 0) < 1
  discriminator :
    s.readU8 (ix input s + 8) = if freeze then freezeDiscriminator else thawDiscriminator

/-- Why freezing or thawing is refused, if it is: the first of these, in the order
    `spl-token` reports them.

    - The account is not a token account, or not in the state to leave.
    - The account is wrapped SOL.
    - The account is of another mint.
    - The mint is not an initialized mint, or has no freeze authority.
    - The account that signed is not the freeze authority. -/
def refusal (freeze : Bool) (input : Ptr) (s : SvmState) : Option UInt64 :=
  let acc := account input
  let mint := mint input s
  let state := s.readU8 (fieldPtr acc TokenAccount.state + 0)
  let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
  if s.readU64 (acc + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ expected freeze then
    some ((invalidState state).getD TokenError.invalidState)
  else if s.readU8 (fieldPtr acc TokenAccount.nativeTag + 0) = 1 then
    some TokenError.nativeNotSupported
  else if ¬ KeyEq s (AccountView.keyPtr mint) (fieldPtr acc TokenAccount.mint) then
    some TokenError.mintMismatch
  else if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then some Err.invalidAccountData
  else if initialized ≠ 1 then
    some (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData)
  else if s.readU8 (fieldPtr mint Mint.freezeAuthTag + 0) ≠ 1 then
    some TokenError.mintCannotFreeze
  else if ¬ KeyEq s (fieldPtr mint Mint.freezeAuth) (AccountView.keyPtr (authority input s)) then
    some TokenError.ownerMismatch
  else none

/-- What a `FreezeAccount` or a `ThawAccount` in the usual shape does: it is
    refused, or it changes the state of the account and nothing else. -/
def outcome (freeze : Bool) (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal freeze input s with
  | some e => .err e s
  | none => .ok () (s.writeU8 (fieldPtr (account input) TokenAccount.state + 0) (target freeze))

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (freeze : Bool) (input : Ptr) (s : SvmState) :
    process {
      account := account input, mint := mint input s, authority := authority input s,
      verdict := some 0 } freeze s = outcome freeze input s := by
  have hnativeTag : fieldPtr (account input) TokenAccount.nativeTag =
      fieldPtr (account input) TokenAccount.state + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  have hfreezeTag : fieldPtr (mint input s) Mint.freezeAuthTag =
      fieldPtr (mint input s) Mint.isInitialized + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  have hplain (w : UInt16) (e : UInt8) (he : e = 1 ∨ e = 2) :
      (w.toUInt64 = e.toUInt64) = (w = wordOf e 0) := by
    rcases he with rfl | rfl
    · rw [show (1 : UInt8).toUInt64 = (wordOf 1 0).toUInt64 by decide]
      exact propext (toUInt64_eq_iff _ _)
    · rw [show (2 : UInt8).toUInt64 = (wordOf 2 0).toUInt64 by decide]
      exact propext (toUInt64_eq_iff _ _)
  have hnative (w : UInt16) (e : UInt8) (he : e = 1 ∨ e = 2) :
      (w.toUInt64 = e.toUInt64 + 0x100) = (w = wordOf e 1) := by
    rcases he with rfl | rfl
    · rw [show (1 : UInt8).toUInt64 + 0x100 = (wordOf 1 1).toUInt64 by decide]
      exact propext (toUInt64_eq_iff _ _)
    · rw [show (2 : UInt8).toUInt64 + 0x100 = (wordOf 2 1).toUInt64 by decide]
      exact propext (toUInt64_eq_iff _ _)
  have hmintWord : initializedWithFreezeAuthority = wordOf 1 1 := by decide
  unfold process loadStateWord requireValidState requireMint Authority.requireOwner
    Authority.requireApproval
  unfold outcome refusal invalidState expected target
  cases freeze <;> (
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      loadU8, loadU16, storeU8, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU8,
      AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run,
      requireKeyEq_eq, hnativeTag, hfreezeTag, hmintWord, readU16_eq_iff,
      hplain _ _ (Or.inl rfl), hplain _ _ (Or.inr rfl), hnative _ _ (Or.inl rfl),
      hnative _ _ (Or.inr rfl), Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : s.readU64 (account input + ABI.accDataLenOffset) = TokenAccount.size
    rotate_left
    · simp +decide [hlen]
    by_cases h1 : s.readU8 (fieldPtr (account input) TokenAccount.state) =
        AccountState.initialized <;>
    by_cases h2 : s.readU8 (fieldPtr (account input) TokenAccount.state) =
        AccountState.frozen <;>
    by_cases h0 : s.readU8 (fieldPtr (account input) TokenAccount.state) =
        AccountState.uninitialized <;>
    by_cases hle : s.readU8 (fieldPtr (account input) TokenAccount.state) ≤
        AccountState.frozen
    all_goals first
      | (simp +decide [readU16_toUInt8, readU16_eq_iff, hlen, h0, h1, h2, hle]; done)
      | (rw [h1] at h2; exact absurd h2 (by decide))
      | (rw [h1] at h0; exact absurd h0 (by decide))
      | (rw [h2] at h0; exact absurd h0 (by decide))
      | (rw [h1] at hle; exact absurd hle (by decide))
      | (rw [h2] at hle; exact absurd hle (by decide))
      | skip
    -- What is left has the account in the state to leave.
    all_goals
      by_cases hnat : s.readU8 (fieldPtr (account input) TokenAccount.state + 1) = 1
      · simp +decide [readU16_toUInt8, readU16_eq_iff, hlen, h1, h2, hnat]
      by_cases hmint : KeyEq s (AccountView.keyPtr (mint input s))
          (fieldPtr (account input) TokenAccount.mint)
      rotate_left
      · simp +decide [readU16_toUInt8, readU16_eq_iff, hlen, h1, h2, hnat, hmint]
      by_cases hmlen : s.readU64 (mint input s + ABI.accDataLenOffset) = Mint.size
      rotate_left
      · simp +decide [readU16_toUInt8, readU16_eq_iff, hlen, h1, h2, hnat, hmint,
          hmlen]
      by_cases hinit : s.readU8 (fieldPtr (mint input s) Mint.isInitialized) = 1
      rotate_left
      · by_cases hinit0 : s.readU8 (fieldPtr (mint input s) Mint.isInitialized) = 0 <;>
        simp +decide [readU16_toUInt8, readU16_eq_iff, hlen, h1, h2, hnat, hmint,
          hmlen, hinit, hinit0]
      by_cases htag : s.readU8 (fieldPtr (mint input s) Mint.isInitialized + 1) = 1 <;>
      by_cases hauth : KeyEq s (fieldPtr (mint input s) Mint.freezeAuth)
          (AccountView.keyPtr (authority input s)) <;>
      simp +decide [readU16_toUInt8, readU16_eq_iff, hlen, h1, h2, hnat, hmint,
        hmlen, hinit, htag, hauth])

/-- A `FreezeAccount` or a `ThawAccount` in the usual shape does what `outcome`
    says. -/
theorem entrypoint_usual (freeze : Bool) (input : Ptr) (s : SvmState)
    (h : Usual freeze input s) : entrypoint input s = outcome freeze input s := by
  have hdata : (1 : UInt64) ≤ s.readU64 (ix input s) := by
    have := h.data; rw [UInt64.add_zero] at this; exact UInt64.not_lt.mp this
  have hdisc := h.discriminator
  have hproc := process_usual freeze input s
  simp only [Spec.account, Spec.mint, Spec.authority, Spec.ix] at hdata hdisc hproc
  unfold entrypoint dispatchThree toggleState discriminatorByte
  cases freeze <;> (
    simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
      rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.threeAccounts,
      Transfer.parseFrame_eq, h.signed.notTransfer,
      Three.parseThree_signed input s h.signed, Three.parsed, ge_iff_le,
      hdata, hdisc, ↓reduceIte,
      UInt64.add_zero, ite_self]
    rw [hproc]
    cases outcome _ input s <;> rfl)

end LeanToken.ToggleState

/-- info: 'LeanToken.ToggleState.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.ToggleState.entrypoint_usual
