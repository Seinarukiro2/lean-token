import LeanToken.Program
import Std.Tactic.BVDecide

open LeanSVM

namespace LeanToken.Transfer

open Layout

/-! ## Specification -/

namespace Spec

def source (input : Ptr) : AccountView := input + TransferFrame.source
def destination (input : Ptr) : AccountView := input + TransferFrame.destination
def authority (input : Ptr) : AccountView := input + TransferFrame.authority

def ix (input : Ptr) (s : SvmState) : Ptr :=
  input + TransferFrame.ixLenBase +
    ((s.readU64 (authority input + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask)

def amount (input : Ptr) (s : SvmState) : UInt64 := s.readU64 (ix input s + 9)

def balancePtr (acc : AccountView) : Ptr := fieldPtr acc TokenAccount.amount
def balance (acc : AccountView) (s : SvmState) : UInt64 := s.readU64 (balancePtr acc)

def KeyEq (s : SvmState) (a b : Ptr) : Prop :=
  s.readU64 (a + 0) = s.readU64 (b + 0) ∧ s.readU64 (a + 8) = s.readU64 (b + 8) ∧
  s.readU64 (a + 16) = s.readU64 (b + 16) ∧ s.readU64 (a + 24) = s.readU64 (b + 24)

instance (s : SvmState) (a b : Ptr) : Decidable (KeyEq s a b) := by
  unfold KeyEq; infer_instance

/-- The input has the shape `parseFrame` recognizes. -/
def FrameOk (input : Ptr) (s : SvmState) : Prop :=
  s.readU64 (input + TransferFrame.numAccounts) = 3 ∧
  s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size ∧
  s.readU8 (destination input + ABI.accDupOffset) = ABI.nonDupMarker ∧
  s.readU64 (destination input + ABI.accDataLenOffset) = TokenAccount.size ∧
  s.readU8 (authority input + ABI.accDupOffset) = ABI.nonDupMarker ∧
  s.readU64 (authority input + ABI.accDataLenOffset) ≠ Multisig.size ∧
  ¬ s.readU64 (ix input s + 0) < 9 ∧
  s.readU8 (ix input s + 8) = discriminator

instance (input : Ptr) (s : SvmState) : Decidable (FrameOk input s) := by
  unfold FrameOk; infer_instance

def frameContext (input : Ptr) (s : SvmState) : Context :=
  { source := source input, destination := destination input, authority := authority input,
    signers := { first := source input, cursor := ix input s, count := 0 },
    ix := ix input s, ixLen := s.readU64 (ix input s + 0), amount := amount input s }

/-- A non-zero, covered transfer between two initialized accounts of one mint,
    signed by the source's owner, with no delegate and no wrapped SOL. -/
structure Plain (input : Ptr) (s : SvmState) : Prop where
  frame          : FrameOk input s
  nonZero        : amount input s ≠ 0
  srcInitialized :
    s.readU8 (fieldPtr (source input) TokenAccount.state + 0) = AccountState.initialized
  dstInitialized :
    s.readU8 (fieldPtr (destination input) TokenAccount.state + 0) = AccountState.initialized
  noDelegate     : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag + 0) ≠ 1
  notNative      : s.readU8 (fieldPtr (source input) TokenAccount.nativeTag + 0) ≠ 1
  covered        : amount input s ≤ balance (source input) s
  noOverflow     : balance (destination input) s ≤ balance (destination input) s + amount input s
  sameMint       :
    KeyEq s (fieldPtr (source input) TokenAccount.mint)
      (fieldPtr (destination input) TokenAccount.mint)
  ownerIsAuthority :
    KeyEq s (fieldPtr (source input) TokenAccount.owner) (AccountView.keyPtr (authority input))
  signed         : s.readU8 (authority input + ABI.accIsSignerOffset) ≠ 0

/-- The state with `amount` moved from the source balance to the destination balance. -/
def applied (input : Ptr) (s : SvmState) : SvmState :=
  (s.writeU64 (balancePtr (source input)) (balance (source input) s - amount input s)).writeU64
    (balancePtr (destination input)) (balance (destination input) s + amount input s)

end Spec

open Spec

/-! ## Lemmas -/

theorem ite_run {α : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (s : SvmState) :
    (if c then a else b) s = if c then a s else b s := by
  split <;> rfl

theorem keyEq_eq (a b : Ptr) (s : SvmState) :
    keyEq a b s = .ok (decide (KeyEq s a b)) s := by
  unfold keyEq KeyEq
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64, ite_run,
    bne_iff_ne, ne_eq]
  repeat' split
  all_goals simp_all
  exact Bool.eq_iff_iff.mpr (by simp)

theorem toNat_sub_add_conserve (x y a : UInt64) (hx : a ≤ x) (hy : y ≤ y + a) :
    (x - a).toNat + (y + a).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ hx]
  rw [UInt64.le_iff_toNat_le] at hx hy
  rw [UInt64.toNat_add] at hy ⊢
  have := x.toNat_lt; have := y.toNat_lt; have := a.toNat_lt
  omega

/-! ## Theorems -/

/-- `parseFrame` never writes or fails, and succeeds exactly on `FrameOk`. -/
theorem parseFrame_eq (input : Ptr) (s : SvmState) :
    parseFrame input s =
      .ok (if FrameOk input s then some (frameContext input s) else none) s := by
  unfold parseFrame FrameOk frameContext Spec.amount Spec.ix Spec.source Spec.destination
    Spec.authority
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, loadU8, rawLoadU64,
    rawLoadU8, AccountView.dataLen, ite_run, bne_iff_ne, ne_eq, beq_iff_eq]
  repeat' split
  all_goals simp_all

/-- A plain transfer succeeds and changes exactly the two balances. -/
theorem entrypoint_plain (input : Ptr) (s : SvmState) (h : Plain input s) :
    entrypoint input s = .ok () (applied input s) := by
  obtain ⟨hf, hnz, hsrc, hdst, hdel, hnat, hcov, hovf, hmint, hown, hsig⟩ := h
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, parseFrame_eq, hf, ite_true]
  unfold process authorize move loadState rejectStates requireValidState
    Authority.requireApproval checkedAdd64 frameKnown frameContext
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64, loadU8,
    storeU64, rawLoadU64, rawLoadU8, rawStoreU64, AccountView.isSigner, ite_run, keyEq_eq,
    bne_iff_ne, ne_eq, beq_iff_eq, applied, balance, balancePtr] at *
  simp_all

/-- A plain transfer preserves the sum of the two balances as natural numbers.
    `hin` rules out an input buffer that wraps around the address space. -/
theorem entrypoint_plain_conserves (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (hp : Plain input s)
    (h : entrypoint input s = .ok () s') :
    (balance (source input) s').toNat + (balance (destination input) s').toNat =
      (balance (source input) s).toNat + (balance (destination input) s).toNat := by
  rw [entrypoint_plain input s hp] at h
  injection h with _ hs
  subst hs
  have hsrc : balance (source input) (applied input s) =
      balance (source input) s - amount input s := by
    unfold applied balance balancePtr fieldPtr Spec.source Spec.destination
    rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by right; bv_decide) (by bv_decide)
      (by bv_decide), SvmState.readU64_writeU64_same]
  have hdst : balance (destination input) (applied input s) =
      balance (destination input) s + amount input s := by
    unfold applied balance
    rw [SvmState.readU64_writeU64_same]
  rw [hsrc, hdst]
  exact toNat_sub_add_conserve _ _ _ hp.covered hp.noOverflow

end LeanToken.Transfer

/-- info: 'LeanToken.Transfer.entrypoint_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.entrypoint_plain
