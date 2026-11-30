import LeanToken.Program

/-
  What the proofs about every instruction share: the vocabulary of the
  specifications, and what the small steps of the program do.
-/

open LeanSVM

namespace LeanToken

open Layout

/-- The 32-byte keys at `a` and `b` are equal. -/
def KeyEq (s : SvmState) (a b : Ptr) : Prop :=
  s.readU64 (a + 0) = s.readU64 (b + 0) ∧ s.readU64 (a + 8) = s.readU64 (b + 8) ∧
  s.readU64 (a + 16) = s.readU64 (b + 16) ∧ s.readU64 (a + 24) = s.readU64 (b + 24)

instance (s : SvmState) (a b : Ptr) : Decidable (KeyEq s a b) := by
  unfold KeyEq; infer_instance

/-- What a state byte is refused with if no token account has it. -/
def invalidState (state : UInt8) : Option UInt64 :=
  if state = AccountState.uninitialized then some Err.uninitializedAccount
  else if state ≤ AccountState.frozen then none
  else some Err.invalidAccountData

theorem ite_run {α : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (s : SvmState) :
    (if c then a else b) s = if c then a s else b s := by
  split <;> rfl

/-- The low byte of a 16-bit read is the byte at its address. -/
theorem readU16_toUInt8 (s : SvmState) (p : Ptr) : (s.readU16 p).toUInt8 = s.readU8 p := by
  unfold SvmState.readU16 SvmState.readU8
  apply UInt8.toBitVec_inj.mp
  simp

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

end LeanToken
