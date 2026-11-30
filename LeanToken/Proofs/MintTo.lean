import LeanToken.Proofs.Three
import Std.Tactic.BVDecide

open LeanSVM

namespace LeanToken.MintTo

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instruction takes them. -/
def mint (input : Ptr) : AccountView := Three.first input
def destination (input : Ptr) (s : SvmState) : AccountView := Three.second input s
def authority (input : Ptr) (s : SvmState) : AccountView := Three.third input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Three.ix input s

def amount (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (ix input s + 9)

/-- The executing program's id, which follows the instruction data. -/
def programId (input : Ptr) (s : SvmState) : Ptr := ix input s + s.readU64 (ix input s + 0) + 8

def supplyPtr (input : Ptr) : Ptr := fieldPtr (mint input) Mint.supply
def supply (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (supplyPtr input)

def balancePtr (input : Ptr) (s : SvmState) : Ptr :=
  fieldPtr (destination input s) TokenAccount.amount
def balance (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (balancePtr input s)

/-- The usual shape of a `MintTo`, or with `checked` of a `MintToChecked`: three
    accounts whose authority signed, and the data of the instruction. -/
structure Usual (checked : Bool) (input : Ptr) (s : SvmState) : Prop where
  signed        : Three.Signed input s
  data          : ¬ s.readU64 (ix input s + 0) < if checked then 10 else 9
  discriminator :
    s.readU8 (ix input s + 8) = if checked then checkedDiscriminator else discriminator

/-- The decimals a `MintToChecked` states, which the mint must have. -/
def stated (checked : Bool) (input : Ptr) (s : SvmState) : Option UInt8 :=
  if checked then some (s.readU8 (ix input s + 17)) else none

/-- Why minting is refused, if it is: the first of these, in the order `spl-token`
    reports them.

    - The destination is not a token account, is not initialized or is frozen, or
      is wrapped SOL.
    - The destination is of another mint.
    - The mint is not an initialized mint.
    - The mint does not have the decimals stated, if any were.
    - The mint has no authority, or another than the one that signed. -/
def refusal (decimals : Option UInt8) (input : Ptr) (s : SvmState) : Option UInt64 :=
  let mint := mint input
  let dst := destination input s
  let state := s.readU8 (fieldPtr dst TokenAccount.state + 0)
  let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
  if s.readU64 (dst + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized then
    some ((invalidState state).getD TokenError.accountFrozen)
  else if s.readU16 (fieldPtr dst TokenAccount.state + 0) = nativeStateWord then
    some TokenError.nativeNotSupported
  else if ¬ KeyEq s (AccountView.keyPtr mint) (fieldPtr dst TokenAccount.mint) then
    some TokenError.mintMismatch
  else if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then some Err.invalidAccountData
  else if initialized ≠ 1 then
    some (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData)
  else if decimals ≠ none ∧ decimals ≠ some (s.readU8 (fieldPtr mint Mint.decimals + 0)) then
    some TokenError.mintDecimalsMismatch
  else if s.readU8 (fieldPtr mint Mint.authorityTag + 0) ≠ 1 then some TokenError.fixedSupply
  else if ¬ KeyEq s (fieldPtr mint Mint.authority) (AccountView.keyPtr (authority input s)) then
    some TokenError.ownerMismatch
  else none

/-- The program owns the account. -/
def Owned (input : Ptr) (s : SvmState) (acc : AccountView) : Prop :=
  KeyEq s (AccountView.ownerPtr acc) (programId input s)

instance (input : Ptr) (s : SvmState) (acc : AccountView) : Decidable (Owned input s acc) := by
  unfold Owned; infer_instance

/-- The state with `amount` added to the supply and to the destination balance. -/
def minted (input : Ptr) (s : SvmState) : SvmState :=
  (s.writeU64 (supplyPtr input) (supply input s + amount input s)).writeU64
    (balancePtr input s) (balance input s + amount input s)

/-- What a `MintTo` in the usual shape does, given the decimals it states if it is
    a `MintToChecked`. It is refused, or:

    - if the supply does not grow, the amount is zero or the sum wrapped around.
      The latter is an overflow. Minting nothing writes nothing, and so checks
      what the runtime then would not: that the program owns both accounts;
    - if the destination balance would wrap around, that is an overflow too;
    - otherwise the supply and the balance both grow by the amount. -/
def outcome (decimals : Option UInt8) (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal decimals input s with
  | some e => .err e s
  | none =>
    if supply input s + amount input s ≤ supply input s then
      if amount input s ≠ 0 then .err TokenError.overflow s
      else if ¬ Owned input s (mint input) then .err Err.incorrectProgramId s
      else if ¬ Owned input s (destination input s) then .err Err.incorrectProgramId s
      else .ok () s
    else if balance input s + amount input s < balance input s then .err TokenError.overflow s
    else .ok () (minted input s)

end Spec

open Spec

/-! ## Lemmas -/

/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (decimals : Option UInt8) (input : Ptr) (s : SvmState) :
    process {
      mint := mint input, destination := destination input s, authority := authority input s,
      verdict := some 0, programId := some (programIdAfter (ix input s)),
      amount := amount input s } decimals s = outcome decimals input s := by
  have hflag : fieldPtr (mint input) Mint.isInitialized =
      fieldPtr (mint input) Mint.decimals + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  unfold process requirePlain loadStateWord requireValidState requireMint
    requireMintWithDecimals Authority.requireApproval requireOwnedByProgram programIdAfter
  unfold outcome refusal invalidState Owned Spec.programId minted supply supplyPtr balance
    balancePtr
  -- The walk below serves both forms; `d` stands for the decimals stated, if any.
  rcases decimals with _ | d
  all_goals
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
      AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
      ite_run, requireKeyEq_eq, readU16_eq_flagged, hflag]
    -- Both sides test the same conditions in the same order: one at a time, the
    -- failing case is closed and the passing one carried on.
    by_cases hlen : s.readU64 (destination input s + ABI.accDataLenOffset) = TokenAccount.size
    rotate_left
    · simp +decide [hlen]
    by_cases hstate :
        s.readU8 (fieldPtr (destination input s) TokenAccount.state) = AccountState.initialized
    rotate_left
    · have hword : ¬ s.readU16 (fieldPtr (destination input s) TokenAccount.state) =
          plainStateWord := by
        intro hw; rw [← readU16_toUInt8, hw] at hstate; exact hstate (by decide)
      by_cases h0 : s.readU8 (fieldPtr (destination input s) TokenAccount.state) =
          AccountState.uninitialized <;>
      by_cases hle : s.readU8 (fieldPtr (destination input s) TokenAccount.state) ≤
          AccountState.frozen <;>
      simp +decide [readU16_toUInt8, hlen, hstate, hword, h0, hle]
    by_cases hnative :
        s.readU16 (fieldPtr (destination input s) TokenAccount.state) = nativeStateWord
    · simp +decide [hlen, hstate, hnative]
    by_cases hmint : KeyEq s (AccountView.keyPtr (mint input))
        (fieldPtr (destination input s) TokenAccount.mint)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint]
    by_cases hmlen : s.readU64 (mint input + ABI.accDataLenOffset) = Mint.size
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen]
    by_cases hinit : s.readU8 (fieldPtr (mint input) Mint.decimals + 1) = 1
    rotate_left
    · by_cases hinit0 : s.readU8 (fieldPtr (mint input) Mint.decimals + 1) = 0 <;>
      simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hinit0]
    -- Only the checked form has decimals to compare.
    first
      | (by_cases hdec : s.readU8 (fieldPtr (mint input) Mint.decimals) = d
         rotate_left
         · have hdec' : ¬ d = s.readU8 (fieldPtr (mint input) Mint.decimals) :=
             fun h => hdec h.symm
           simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec,
             hdec'])
      | have hdec : True := trivial
    by_cases htag : s.readU8 (fieldPtr (mint input) Mint.authorityTag) = 1
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag]
    by_cases hauth : KeyEq s (fieldPtr (mint input) Mint.authority)
        (AccountView.keyPtr (authority input s))
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag, hauth]
    have hgrow : s.readU64 (fieldPtr (destination input s) TokenAccount.amount) + amount input s <
          s.readU64 (fieldPtr (destination input s) TokenAccount.amount) ↔
        ¬ s.readU64 (fieldPtr (destination input s) TokenAccount.amount) ≤
          s.readU64 (fieldPtr (destination input s) TokenAccount.amount) + amount input s :=
      UInt64.not_le.symm
    by_cases hwrap : s.readU64 (fieldPtr (mint input) Mint.supply) + amount input s ≤
        s.readU64 (fieldPtr (mint input) Mint.supply) <;>
    by_cases hzero : amount input s = 0 <;>
    by_cases hfits : s.readU64 (fieldPtr (destination input s) TokenAccount.amount) ≤
        s.readU64 (fieldPtr (destination input s) TokenAccount.amount) + amount input s <;>
    simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag, hauth, hgrow,
      hwrap, hzero, hfits]
    all_goals (repeat' split) <;> simp_all

/-! ## Theorems -/

/-- A `MintTo` or a `MintToChecked` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (checked : Bool) (input : Ptr) (s : SvmState)
    (h : Usual checked input s) :
    entrypoint input s = outcome (stated checked input s) input s := by
  have hdata := h.data
  have hdisc := h.discriminator
  have hproc := process_usual (stated checked input s) input s
  simp only [Spec.amount, Spec.mint, Spec.destination, Spec.authority, Spec.ix, stated,
    UInt64.add_zero] at hdata hdisc hproc
  unfold entrypoint dispatchThree mintTo discriminatorByte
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
      Three.parsed, Parsed.amount, Parsed.programId, Parsed.decimals, stated, Spec.ix, ge_iff_le,
      hnine, hten,
      hdisc, ↓reduceIte, UInt64.add_zero] at hproc ⊢
    rw [hproc]
    cases outcome _ input s <;> rfl

/-- Nothing refuses a mint that is not an 82-byte mint. -/
theorem mint_size_of_not_refused (decimals : Option UInt8) (input : Ptr) (s : SvmState)
    (h : refusal decimals input s = none) :
    s.readU64 (mint input + ABI.accDataLenOffset) = Mint.size := by
  unfold refusal at h
  simp only [] at h
  repeat' (split at h)
  all_goals first
    | contradiction
    | simp_all

/-- A sum that did not come out at or below one of its terms did not wrap around. -/
theorem toNat_add_of_not_le (x a : UInt64) (h : ¬ x + a ≤ x) :
    (x + a).toNat = x.toNat + a.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at h
  rw [UInt64.toNat_add]
  have := x.toNat_lt; have := a.toNat_lt
  omega

theorem toNat_add_of_not_lt (x a : UInt64) (h : ¬ x + a < x) :
    (x + a).toNat = x.toNat + a.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
  rw [UInt64.toNat_add]
  have := x.toNat_lt; have := a.toNat_lt
  omega

/-- A `MintTo` or a `MintToChecked` in the usual shape that succeeds adds the amount to the supply and
    to the destination balance, as natural numbers: neither wraps around, and so
    the supply keeps pace with the tokens in existence. `hin` rules out an input
    buffer that wraps around the address space. -/
theorem entrypoint_usual_mints (checked : Bool) (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (h : Usual checked input s)
    (hok : entrypoint input s = .ok () s') :
    (s'.readU64 (supplyPtr input)).toNat = (supply input s).toNat + (amount input s).toNat ∧
    (s'.readU64 (balancePtr input s)).toNat =
      (balance input s).toNat + (amount input s).toNat := by
  rw [entrypoint_usual checked input s h] at hok
  unfold outcome at hok
  cases hr : refusal (stated checked input s) input s with
  | some e => simp [hr] at hok
  | none =>
    have hsize := mint_size_of_not_refused _ input s hr
    simp only [hr] at hok
    by_cases hwrap : supply input s + amount input s ≤ supply input s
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
    · by_cases hover : balance input s + amount input s < balance input s
      · simp [hwrap, hover] at hok
      · simp only [hwrap, hover, ↓reduceIte] at hok
        injection hok with _ hs
        subst hs
        have hsupply : (minted input s).readU64 (supplyPtr input) =
            supply input s + amount input s := by
          unfold minted balancePtr supplyPtr Spec.destination Three.second fieldPtr Spec.mint
            Three.first Input.firstAccount accountStride
          unfold Spec.mint Three.first Input.firstAccount at hsize
          rw [hsize]
          rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by right; bv_decide) (by bv_decide)
            (by bv_decide), SvmState.readU64_writeU64_same]
        have hbalance : (minted input s).readU64 (balancePtr input s) =
            balance input s + amount input s := by
          unfold minted
          rw [SvmState.readU64_writeU64_same]
        rw [hsupply, hbalance]
        exact ⟨toNat_add_of_not_le _ _ hwrap, toNat_add_of_not_lt _ _ hover⟩

end LeanToken.MintTo

/-- info: 'LeanToken.MintTo.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.MintTo.entrypoint_usual
