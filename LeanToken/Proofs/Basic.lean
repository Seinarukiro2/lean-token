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

/-- The 16-bit word a little-endian read makes of two bytes. -/
def wordOf (low high : UInt8) : UInt16 := low.toUInt16 ||| (high.toUInt16 <<< 8)

theorem wordOf_low (low high : UInt8) : (wordOf low high).toUInt8 = low := by
  unfold wordOf; apply UInt8.toBitVec_inj.mp; simp

theorem wordOf_high (low high : UInt8) : (wordOf low high >>> 8).toUInt8 = high := by
  unfold wordOf
  apply UInt8.toBitVec_inj.mp
  simp only [UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight, UInt16.toBitVec_or,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_shiftLeft]
  ext i hi
  have h1 : 8 + i < 16 := by omega
  have h2 : ¬ 8 + i < 8 := by omega
  have h3 : i < 16 := by omega
  simp [h1, h2, h3, BitVec.getLsbD_eq_getElem hi]

theorem wordOf_inj (a b c d : UInt8) : wordOf a b = wordOf c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by rw [← wordOf_low a b, h, wordOf_low], by rw [← wordOf_high a b, h, wordOf_high]⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Widening a 16-bit word loses nothing. -/
theorem toUInt64_eq_iff (w c : UInt16) : w.toUInt64 = c.toUInt64 ↔ w = c := by
  constructor
  · intro h; have := congrArg UInt64.toUInt16 h; simpa using this
  · rintro rfl; rfl

theorem wordOf_shift (low high : UInt8) : wordOf low high >>> 8 = high.toUInt16 := by
  unfold wordOf
  apply UInt16.toBitVec_inj.mp
  simp only [UInt16.toBitVec_shiftRight, UInt16.toBitVec_or, UInt8.toBitVec_toUInt16,
    UInt16.toBitVec_shiftLeft]
  ext i hi
  by_cases h : i < 8
  · have h1 : 8 + i < 16 := by omega
    have h2 : ¬ 8 + i < 8 := by omega
    simp [h, h1, h2]
  · have h1 : ¬ 8 + i < 16 := by omega
    simp [h1]
    exact BitVec.getLsbD_of_ge high.toBitVec i (by omega)

/-- The high byte of a widened word, as the program tests it. -/
theorem wordOf_high_eq_one (low high : UInt8) :
    (wordOf low high).toUInt64 >>> 8 = 1 ↔ high = 1 := by
  have hs : (wordOf low high).toUInt64 >>> 8 = (wordOf low high >>> 8).toUInt64 := by
    apply UInt64.toBitVec_inj.mp; simp
  rw [hs, wordOf_shift]
  constructor
  · intro h; have := congrArg UInt64.toUInt8 h; simpa using this
  · rintro rfl; rfl

/-- A 16-bit read is the word of the two bytes at its address. -/
theorem readU16_eq_iff (s : SvmState) (p : Ptr) (low high : UInt8) :
    s.readU16 p = wordOf low high ↔ s.readU8 p = low ∧ s.readU8 (p + 1) = high :=
  wordOf_inj _ _ _ _

/-- A 16-bit read compared with a byte below a set flag, as the program tests a
    mint's decimals and its initialized flag at once. -/
theorem readU16_eq_flagged (s : SvmState) (p : Ptr) (low : UInt8) :
    (s.readU16 p).toUInt64 = low.toUInt64 ||| 0x100 ↔
      s.readU8 p = low ∧ s.readU8 (p + 1) = 1 := by
  have h : low.toUInt64 ||| 0x100 = (wordOf low 1).toUInt64 := by
    unfold wordOf; apply UInt64.toBitVec_inj.mp; simp
  rw [h, toUInt64_eq_iff]
  exact readU16_eq_iff s p low 1

/-- The high byte of a 16-bit read, as the program tests it. -/
theorem readU16_high_eq_one (s : SvmState) (p : Ptr) :
    (s.readU16 p).toUInt64 >>> 8 = 1 ↔ s.readU8 (p + 1) = 1 :=
  wordOf_high_eq_one _ _

/-- The state with the 32-byte key at `src` copied to `dst`, a limb at a time. -/
def keyCopied (dst src : Ptr) (s : SvmState) : SvmState :=
  let s := s.writeU64 (dst + 0) (s.readU64 (src + 0))
  let s := s.writeU64 (dst + 8) (s.readU64 (src + 8))
  let s := s.writeU64 (dst + 16) (s.readU64 (src + 16))
  s.writeU64 (dst + 24) (s.readU64 (src + 24))

theorem copyKey_eq (dst src : Ptr) (s : SvmState) :
    copyKey dst src s = .ok () (keyCopied dst src s) := by
  unfold copyKey keyCopied
  simp only [Bind.bind, SolanaM.bind, loadU64, storeU64, rawLoadU64, rawStoreU64]

/-- The key at `a` consists of the given limbs. -/
def KeyIs (s : SvmState) (a : Ptr) (l0 l1 l2 l3 : UInt64) : Prop :=
  s.readU64 (a + 0) = l0 ∧ s.readU64 (a + 8) = l1 ∧ s.readU64 (a + 16) = l2 ∧
  s.readU64 (a + 24) = l3

instance (s : SvmState) (a : Ptr) (l0 l1 l2 l3 : UInt64) : Decidable (KeyIs s a l0 l1 l2 l3) := by
  unfold KeyIs; infer_instance

/-- The key at `a` is the incinerator's. -/
def IsIncinerator (s : SvmState) (a : Ptr) : Prop :=
  KeyIs s a IncineratorId.limb0 IncineratorId.limb1 IncineratorId.limb2 IncineratorId.limb3

instance (s : SvmState) (a : Ptr) : Decidable (IsIncinerator s a) := by
  unfold IsIncinerator; infer_instance

/-- The token account belongs to the system program or to the incinerator: nobody
    can sign for it, and anybody may burn from it or close it. -/
def Ownerless (acc : AccountView) (s : SvmState) : Prop :=
  KeyIs s (fieldPtr acc TokenAccount.owner) 0 0 0 0 ∨
  IsIncinerator s (fieldPtr acc TokenAccount.owner)

instance (acc : AccountView) (s : SvmState) : Decidable (Ownerless acc s) := by
  unfold Ownerless; infer_instance

/-- Testing a key against given limbs never writes or fails. -/
theorem keyIs_eq (a : Ptr) (l0 l1 l2 l3 : UInt64) (s : SvmState) :
    keyIs a l0 l1 l2 l3 s = .ok (decide (KeyIs s a l0 l1 l2 l3)) s := by
  unfold keyIs KeyIs
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64, ite_run,
    bne_iff_ne, ne_eq]
  by_cases h0 : s.readU64 a = l0 <;>
  by_cases h1 : s.readU64 (a + 8) = l1 <;>
  by_cases h2 : s.readU64 (a + 16) = l2 <;>
  by_cases h3 : s.readU64 (a + 24) = l3 <;>
  simp [h0, h1, h2, h3]

theorem isIncinerator_eq (a : Ptr) (s : SvmState) :
    isIncinerator a s = .ok (decide (IsIncinerator s a)) s := keyIs_eq _ _ _ _ _ _

/-- Asking whether a token account is ownerless never writes or fails. -/
theorem ownerless_eq (acc : AccountView) (s : SvmState) :
    ownerIsSystemOrIncinerator acc s = .ok (decide (Ownerless acc s)) s := by
  unfold ownerIsSystemOrIncinerator Ownerless IsIncinerator
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64, ite_run,
    beq_iff_eq, keyIs_eq, isIncinerator_eq, IsIncinerator, UInt64.add_zero]
  by_cases hsys : s.readU64 (fieldPtr acc TokenAccount.owner) = 0
  · have hinc : ¬ KeyIs s (fieldPtr acc TokenAccount.owner) IncineratorId.limb0
        IncineratorId.limb1 IncineratorId.limb2 IncineratorId.limb3 := by
      intro h; have := h.1; rw [UInt64.add_zero, hsys] at this; exact absurd this (by decide)
    simp [hsys, hinc]
  · have hzero : ¬ KeyIs s (fieldPtr acc TokenAccount.owner) 0 0 0 0 := by
      intro h; have := h.1; rw [UInt64.add_zero] at this; exact hsys this
    by_cases hlimb : s.readU64 (fieldPtr acc TokenAccount.owner) = IncineratorId.limb0
    · simp only [hlimb, hzero]
      simp +decide
    · have hinc : ¬ KeyIs s (fieldPtr acc TokenAccount.owner) IncineratorId.limb0
          IncineratorId.limb1 IncineratorId.limb2 IncineratorId.limb3 := by
        intro h; have := h.1; rw [UInt64.add_zero] at this; exact hlimb this
      simp [hsys, hlimb, hzero, hinc]

/-- Why the mint and decimals a checked instruction states are refused for the
    token account `acc`, if they are: the first of these.

    - The account is of another mint.
    - The mint is not an initialized mint.
    - The mint has other decimals. -/
def mintRefusal (s : SvmState) (acc : AccountView) (check : MintCheck) : Option UInt64 :=
  let initialized := s.readU8 (fieldPtr check.mint Mint.isInitialized + 0)
  if ¬ KeyEq s (AccountView.keyPtr check.mint) (fieldPtr acc TokenAccount.mint) then
    some TokenError.mintMismatch
  else if s.readU64 (check.mint + ABI.accDataLenOffset) ≠ Mint.size then
    some Err.invalidAccountData
  else if initialized ≠ 1 then
    some (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData)
  else if s.readU8 (fieldPtr check.mint Mint.decimals + 0) ≠ check.decimals then
    some TokenError.mintDecimalsMismatch
  else none

/-- Checking the mint and decimals stated never writes, and fails as `mintRefusal`
    says. -/
theorem requireMintMatches_eq (acc : AccountView) (check : MintCheck) (s : SvmState) :
    requireMintMatches acc check false s =
      match mintRefusal s acc check with
      | some e => .err e s
      | none => .ok () s := by
  have hflag : fieldPtr check.mint Mint.isInitialized =
      fieldPtr check.mint Mint.decimals + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  unfold requireMintMatches requireMintWithDecimals mintRefusal
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU16, rawLoadU64, rawLoadU8, rawLoadU16, AccountView.dataLen, bne_iff_ne, ne_eq,
    beq_iff_eq, UInt64.add_zero, ite_run, requireKeyEq_eq, readU16_eq_flagged, hflag]
  by_cases hkey : KeyEq s (AccountView.keyPtr check.mint) (fieldPtr acc TokenAccount.mint) <;>
  by_cases hlen : s.readU64 (check.mint + ABI.accDataLenOffset) = Mint.size <;>
  by_cases hinit : s.readU8 (fieldPtr check.mint Mint.decimals + 1) = 1 <;>
  by_cases hinit0 : s.readU8 (fieldPtr check.mint Mint.decimals + 1) = 0 <;>
  by_cases hdec : s.readU8 (fieldPtr check.mint Mint.decimals) = check.decimals <;>
  simp +decide [hkey, hlen, hinit, hinit0, hdec]

end LeanToken
