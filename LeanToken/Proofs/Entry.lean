import LeanToken.Proofs.Table
import LeanToken.Proofs.Two
import LeanToken.Proofs.Four

/-
  No signature, no write, from the entrypoint, for every shape of input.

  The entrypoint runs the common shapes inline, and every inline path is taken
  only once the authority of the instruction it runs has been seen to sign. An
  input whose authority did not sign falls through them all, to a table of
  accounts and the general instances, where it is refused.
-/

open LeanSVM

namespace LeanToken

open Layout

/-! ## The input, entry by entry -/

/-- An instruction on an input as the runtime serializes it, whose authority is an
    ordinary account that did not sign. -/
structure UnsignedInput (s : SvmState) (input : Ptr) (n : Nat) (index : UInt64) : Prop where
  stack      : 2040 ≤ s.stackSp ∧ s.stackSp ≤ 0xFFFFFFFFFFFF0000
  above      : Above s.stackSp input
  count      : (s.readU64 input).toNat = n
  small      : n ≤ 255
  serialized : Serialized s input n s.stackSp
  names      : authorityIndex (s.readU8 (entryAt s input n + 8)) = some index
  present    : index.toNat < n
  ordinary   : s.readU64 (accountOf s input index.toNat + ABI.accDataLenOffset) ≠ Multisig.size
  unsigned   : s.readU8 (accountOf s input index.toNat + ABI.accIsSignerOffset) = 0
  owned      : actsOnOwnerless (s.readU8 (entryAt s input n + 8)) →
    ¬ Ownerless (accountOf s input 0) s

theorem entryAt_succ (s : SvmState) (input : Ptr) (k : Nat) :
    entryAt s input (k + 1) =
      if s.readU8 (entryAt s input k) = ABI.nonDupMarker
      then entryAt s input k + accountStride (s.readU64 (entryAt s input k + ABI.accDataLenOffset))
      else entryAt s input k + 8 := rfl

theorem accountOf_nondup (s : SvmState) (input : Ptr) (k : Nat)
    (h : s.readU8 (entryAt s input k) = ABI.nonDupMarker) :
    accountOf s input k = entryAt s input k := by
  rw [accountOf]; simp [h]

theorem entryAt_zero_nondup {s : SvmState} {input : Ptr} {n : Nat} {hi : UInt64}
    (h : Serialized s input n hi) (hn : 0 < n) :
    s.readU8 (entryAt s input 0) = ABI.nonDupMarker := by
  by_cases hd : s.readU8 (entryAt s input 0) = ABI.nonDupMarker
  · exact hd
  · exact absurd (h.earlier 0 hn hd) (Nat.not_lt_zero _)

/-- The header of an account that signed and is not a duplicate. -/
theorem signed_of_header (s : SvmState) (a : Ptr)
    (h : s.readU16 (a + ABI.accDupOffset) = signedNonDupHeader) :
    s.readU8 a = ABI.nonDupMarker ∧ s.readU8 (a + ABI.accIsSignerOffset) = 1 := by
  have hw : signedNonDupHeader = wordOf 0xFF 1 := by decide
  rw [ABI.accDupOffset, UInt64.add_zero, hw, readU16_eq_iff] at h
  exact h

theorem nondup_of_header (s : SvmState) (a : Ptr) (h : (s.readU16 a).toUInt8 = ABI.nonDupMarker) :
    s.readU8 a = ABI.nonDupMarker := by
  rw [readU16_toUInt8] at h; exact h

theorem authorityIndex_pos {d : UInt8} {index : UInt64} (h : authorityIndex d = some index) :
    1 ≤ index.toNat ∧ index.toNat ≤ 3 := by
  rcases authorityIndex_cases h with rfl | rfl | rfl <;> decide

/-- The only instructions with their authority second are `Revoke` and
    `SetAuthority`. -/
theorem authorityIndex_one {d : UInt8} (h : authorityIndex d = some 1) :
    d = Revoke.discriminator ∨ d = SetAuthority.discriminator := by
  unfold authorityIndex at h
  by_cases h0 : d = Transfer.discriminator
  · subst h0; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : d = Approve.discriminator
  · subst h1; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : d = Revoke.discriminator
  · subst h2; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : d = SetAuthority.discriminator
  · subst h3; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : d = MintTo.discriminator
  · subst h4; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : d = Burn.discriminator
  · subst h5; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : d = CloseAccount.discriminator
  · subst h6; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : d = ToggleState.freezeDiscriminator
  · subst h7; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : d = ToggleState.thawDiscriminator
  · subst h8; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : d = Transfer.checkedDiscriminator
  · subst h9; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : d = Approve.checkedDiscriminator
  · subst h10; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : d = MintTo.checkedDiscriminator
  · subst h11; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : d = Burn.checkedDiscriminator
  · subst h12; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : d = UnwrapLamports.discriminator
  · subst h13; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h13, ↓reduceIte] at h
  cases h

namespace UnsignedInput

variable {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}

theorem two_le (h : UnsignedInput s input n index) : 2 ≤ n := by
  have := authorityIndex_pos h.names; have := h.present; omega

/-- The general path refuses it. -/
theorem general (h : UnsignedInput s input n index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (processGeneral input s) s := by
  have hn := h.count
  have h2 := h.two_le
  apply processGeneral_refused input s index h.stack.1 h.stack.2 h.above
  all_goals (try rw [hn])
  · exact ⟨by omega, h.small⟩
  · exact h.serialized
  · exact h.names
  · exact h.present
  · exact h.ordinary
  · exact h.unsigned
  · exact h.owned

/-- The number of accounts, as the entrypoint reads it. -/
theorem numAccounts (h : UnsignedInput s input n index) : s.readU64 input = UInt64.ofNat n := by
  rw [← h.count, UInt64.ofNat_toNat]

end UnsignedInput

/-- A refusal that spares a smaller region spares a larger one. -/
theorem RefusedSparing.widen {α : Type} {r : SvmStep α} {s : SvmState} {lo hi lo' hi' : UInt64}
    (h : RefusedSparing lo hi r s) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    RefusedSparing lo' hi' r s := by
  unfold RefusedSparing at h ⊢
  split at h
  · exact h
  · intro a ha
    apply h
    rcases ha with ha | ha
    · left; exact UInt64.lt_of_lt_of_le ha hlo
    · right; exact UInt64.le_trans hhi ha

/-! ## Two accounts -/

theorem parseTwo_eq (input : Ptr) (s : SvmState) :
    parseTwo input s =
      .ok (if s.readU8 (Two.second input s) = ABI.nonDupMarker
        then some (Two.second input s, Two.ix input s) else none) s := by
  unfold parseTwo Two.ix Two.second Two.first
  by_cases h : s.readU8 (Input.firstAccount input +
      accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset))) =
      ABI.nonDupMarker <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, rawLoadU8, rawLoadU64,
    AccountView.dataLen, h]

/-- An account that did not sign has not approved, as the inline paths ask it. -/
theorem hasApproved_unsigned (a : AccountView) (s : SvmState)
    (h : s.readU8 (a + ABI.accIsSignerOffset) = 0) : hasApproved a s = .ok false s := by
  have hheader : s.readU16 (a + ABI.accDupOffset) ≠ signedNonDupHeader := by
    intro hs; have := (signed_of_header s a hs).2; rw [h] at this; exact absurd this (by decide)
  unfold hasApproved
  simp only [ABI.accDupOffset, UInt64.add_zero] at hheader
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU16, rawLoadU16, hheader]

/-- `Revoke` and `SetAuthority` whose authority did not sign are not run inline. -/
theorem dispatchTwo_unsigned (first second ix : Ptr) (s : SvmState)
    (hd : s.readU8 (ix + 8) = Revoke.discriminator ∨
      s.readU8 (ix + 8) = SetAuthority.discriminator)
    (h : s.readU8 (second + ABI.accIsSignerOffset) = 0) :
    dispatchTwo first second ix s = .ok none s := by
  unfold dispatchTwo discriminatorByte
  rcases hd with hd | hd <;>
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU64, rawLoadU8,
    rawLoadU64, hd, hasApproved_unsigned _ _ h, ite_run]

/-- On two accounts, the entrypoint refuses it. -/
theorem entrypoint_unsigned_two {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 2 index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (entrypoint input s) s := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 2 == 3) = false by decide, show (UInt64.ofNat 2 == 4) = false by decide,
    show (UInt64.ofNat 2 == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, parseTwo_eq]
  have hsecond : Two.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  by_cases hnd : s.readU8 (Two.second input s) = ABI.nonDupMarker
  · have hix : Two.ix input s = entryAt s input 2 := by
      rw [entryAt_succ, ← hsecond]; simp only [hnd, ↓reduceIte]; rfl
    have hidx : index.toNat = 1 := by
      have := authorityIndex_pos h.names; have := h.present; omega
    have hone : index = 1 := by
      rw [← UInt64.ofNat_toNat (x := index), hidx]; rfl
    have hd := h.names
    rw [hone] at hd
    have hun := h.unsigned
    rw [hidx, accountOf_nondup _ _ _ (by rw [← hsecond]; exact hnd), ← hsecond] at hun
    rw [← hix] at hd
    simp only [hnd, ↓reduceIte, SolanaM.bind,
      dispatchTwo_unsigned _ _ _ s (authorityIndex_one hd) hun]
    exact h.general
  · simp only [hnd, ↓reduceIte]
    exact h.general

/-! ## Three accounts -/

/-- The entries of an input whose first entry holds a token account and whose
    second does too, or is a duplicate. -/
theorem entry_one_token {s : SvmState} {input : Ptr} {n : Nat} {hi : UInt64}
    (hser : Serialized s input n hi) (hn : 0 < n)
    (hlen : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size) :
    entryAt s input 1 = input + 0x2910 := by
  rw [entryAt_succ]
  simp only [entryAt_zero_nondup hser hn, ↓reduceIte]
  show input + 8 + accountStride (s.readU64 (input + 8 + ABI.accDataLenOffset)) = _
  rw [hlen]
  have : accountStride TokenAccount.size = 0x2908 := by decide
  rw [this]; bv_decide

/-- The address of the data behind an authority of `len` bytes, as the frames and
    as the walk of the input compute it. -/
theorem stride_split (a len : UInt64) :
    a + accountStride len = a + accountStride 0 + ((len + 7) &&& ABI.align8Mask) := by
  unfold accountStride; simp only [ABI.accStrideRoundAdd, ABI.align8Mask]; bv_decide

/-- The usual `Transfer` frame needs its authority to have signed. -/
theorem UnsignedInput.not_frame {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 3 index) : ¬ Transfer.Spec.FrameOk input s := by
  intro hf
  obtain ⟨hsrc, hdst, hdstlen, hauth, hms, _, hdisc⟩ := hf
  have hser := h.serialized
  unfold Transfer.Spec.source Transfer.Spec.destination Transfer.Spec.authority at *
  have he1 : entryAt s input 1 = input + TransferFrame.destination :=
    entry_one_token hser (by omega) hsrc
  have hdst' : s.readU8 (entryAt s input 1) = ABI.nonDupMarker := by
    rw [he1]; simpa [ABI.accDupOffset] using hdst
  have he2 : entryAt s input 2 = input + TransferFrame.authority := by
    rw [entryAt_succ]; simp only [hdst', ↓reduceIte]; rw [he1, hdstlen]
    have : accountStride TokenAccount.size = 0x2908 := by decide
    rw [this]; show input + 0x2910 + 0x2908 = input + 0x5218; bv_decide
  obtain ⟨hnd2, hsig2⟩ := signed_of_header s _ hauth
  have he3 : entryAt s input 3 = Transfer.Spec.ix input s := by
    rw [entryAt_succ, he2]; simp only [hnd2, ↓reduceIte]
    unfold Transfer.Spec.ix Transfer.Spec.authority
    rw [stride_split]
    have : accountStride 0 = 0x2860 := by decide
    rw [this]
    show input + 0x5218 + 0x2860 + _ = input + 0x7a78 + _
    generalize ((s.readU64 (input + 0x5218 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) = x
    bv_decide
  have hidx := h.names
  rw [he3, hdisc, show authorityIndex Transfer.discriminator = some 2 by decide] at hidx
  cases hidx
  have hun := h.unsigned
  rw [show (2 : UInt64).toNat = 2 from rfl, accountOf_nondup _ _ _ (by rw [he2]; exact hnd2),
    he2, hsig2] at hun
  exact absurd hun (by decide)

/-- `parseThree` finds nothing unless the last two of three accounts are not
    duplicates, the third is not a multisig and its header says it signed or not. -/
theorem parseThree_none (input : Ptr) (s : SvmState)
    (h : ¬ (s.readU8 (Three.second input s) = ABI.nonDupMarker ∧
      s.readU64 (Three.third input s + ABI.accDataLenOffset) ≠ Multisig.size ∧
      (s.readU16 (Three.third input s) = signedNonDupHeader ∨
        s.readU16 (Three.third input s) = unsignedNonDupHeader))) :
    parseThree input s = .ok none s := by
  simp only [Three.third, Three.second, Three.first] at h
  unfold parseThree parseThree.finish
  by_cases h2 : s.readU8 (Input.firstAccount input +
      accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset))) =
      ABI.nonDupMarker
  · simp only [h2, true_and, not_and] at h
    by_cases hm : s.readU64 (Input.firstAccount input +
        accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
        accountStride (s.readU64 (Input.firstAccount input +
          accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
          ABI.accDataLenOffset)) + ABI.accDataLenOffset) = Multisig.size
    · have h0 : ¬ s.readU64 (Input.firstAccount input +
          accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
          accountStride (s.readU64 (Input.firstAccount input +
            accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
            ABI.accDataLenOffset)) + ABI.accDataLenOffset) = 0 := by
        rw [hm]; decide
      have hz : (Multisig.size = 0) = False := by decide
      simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU16, rawLoadU8,
        rawLoadU16, rawLoadU64, AccountView.dataLen, ABI.accDupOffset, h2, hm, hz, ite_run]
    · have hh := h hm
      simp only [not_or] at hh
      simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU16, rawLoadU8,
        rawLoadU16, rawLoadU64, AccountView.dataLen, ABI.accDupOffset, h2, hh.1, hh.2]
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, rawLoadU8, rawLoadU64,
      AccountView.dataLen, ABI.accDupOffset, h2]

/-- `Revoke` and `SetAuthority` are not run inline on three accounts. -/
theorem dispatchThree_second (p : Parsed) (s : SvmState)
    (hd : s.readU8 (p.ix + 8) = Revoke.discriminator ∨
      s.readU8 (p.ix + 8) = SetAuthority.discriminator) :
    dispatchThree p s = .ok none s := by
  unfold dispatchThree discriminatorByte
  rcases hd with hd | hd <;>
  by_cases h9 : s.readU64 p.ix ≥ 9 <;>
  by_cases h10 : s.readU64 p.ix ≥ 10 <;>
  by_cases h1 : s.readU64 p.ix ≥ 1 <;>
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU64, rawLoadU8,
    rawLoadU64, hd, h9, h10, h1]

/-- Three distinct accounts whose third did not sign: `processThreeUnsigned`
    refuses an instruction whose authority is an ordinary account that did not sign,
    second or third. -/
theorem processThreeUnsigned_refused (input : Ptr) (s : SvmState) (index : UInt64)
    (hsp : 32 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hfirst : Above s.stackSp (Three.first input))
    (hsecond : Above s.stackSp (Three.second input s))
    (hthird : Above s.stackSp (Three.third input s))
    (hix : Above s.stackSp (Three.ix input s))
    (hindex : authorityIndex (s.readU8 (Three.ix input s + 8)) = some index)
    (hsize : s.readU64 ((Three.parsed input s).slot index + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : s.readU8 ((Three.parsed input s).slot index + ABI.accIsSignerOffset) = 0)
    (howned : actsOnOwnerless (s.readU8 (Three.ix input s + 8)) →
      ¬ Ownerless (Three.first input) s) :
    RefusedSparing (s.stackSp - 32) s.stackSp
      (processThreeUnsigned (Three.parsed input s) s) s := by
  have hdp := dispatchParsed_refused (Three.parsed input s) s index hsp hstack hfirst hsecond
    hthird hix hix hindex hsize hunsigned howned
  have hthirdOf (h2 : index = 2) :
      s.readU8 (Three.third input s + ABI.accIsSignerOffset) = 0 := by
    subst h2; simpa [Parsed.slot, Three.parsed] using hunsigned
  unfold processThreeUnsigned discriminatorAt closeAccount burn
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64, rawLoadU8, loadU64,
    loadU8, Three.parsed, Parsed.amount, UInt64.add_zero, ite_run]
  try simp only [Three.parsed] at hdp
  have hinit : s.readU8 (Three.ix input s + 8) ≠ InitializeAccount.discriminator2 := by
    intro heq
    rw [heq, show authorityIndex InitializeAccount.discriminator2 = none by decide] at hindex
    cases hindex
  by_cases hlen : s.readU64 (Three.ix input s) ≥ 1
  · simp only [hlen, ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hclose : s.readU8 (Three.ix input s + 8) = CloseAccount.discriminator
    · have h2 : index = 2 := by
        rw [hclose, show authorityIndex CloseAccount.discriminator = some 2 by decide] at hindex
        cases hindex; rfl
      simp only [hclose, ↓reduceIte]
      refine Refused.weaken _ _ (CloseAccount.process_unapproved _ s ?_ ?_)
      · exact howned (by unfold actsOnOwnerless; rw [hclose]; decide)
      · exact hthirdOf h2
    by_cases hburn : s.readU8 (Three.ix input s + 8) = Burn.discriminator ∧
        s.readU64 (Three.ix input s) ≥ 9
    · have h2 : index = 2 := by
        rw [hburn.1, show authorityIndex Burn.discriminator = some 2 by decide] at hindex
        cases hindex; rfl
      simp only [hburn, and_self, ↓reduceIte,
        show Burn.discriminator ≠ CloseAccount.discriminator by decide]
      refine Refused.weaken _ _ (Burn.process_unapproved _ _ s ?_ ?_)
      · exact howned (by unfold actsOnOwnerless; rw [hburn.1]; decide)
      · exact hthirdOf h2
    simp only [hclose, hburn, hinit, false_and, ↓reduceIte]
    exact hdp
  · have h255 : (255 : UInt8) ≠ CloseAccount.discriminator ∧
        (255 : UInt8) ≠ Burn.discriminator ∧
        (255 : UInt8) ≠ InitializeAccount.discriminator2 := by decide
    simp only [hlen, ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, h255.1,
      h255.2.1, h255.2.2, false_and]
    exact hdp

/-- A transfer to the source itself is run inline only once its authority signed. -/
theorem UnsignedInput.selfFrame_none {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 3 index) : Transfer.parseSelfFrame input s = .ok none s := by
  have hser := h.serialized
  -- What the frame would need, and why the input cannot have it.
  have himpossible (hsrc : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size)
      (hdst : s.readU8 (input + 0x2910) = 0)
      (hauth : s.readU16 (input + 0x2918) = signedNonDupHeader)
      (hdisc : s.readU8 (input + 0x2918 + accountStride 0 +
        ((s.readU64 (input + 0x2918 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) + 8) =
        Transfer.discriminator) : False := by
    have he1 := entry_one_token hser (by omega) hsrc
    have he2 : entryAt s input 2 = input + 0x2918 := by
      rw [entryAt_succ, he1]
      simp only [hdst, show (0 : UInt8) ≠ ABI.nonDupMarker by decide, ↓reduceIte]
      bv_decide
    obtain ⟨hnd2, hsig2⟩ :=
      signed_of_header s _ (by rw [ABI.accDupOffset, UInt64.add_zero]; exact hauth)
    have he3 : entryAt s input 3 = input + 0x2918 + accountStride 0 +
        ((s.readU64 (input + 0x2918 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) := by
      rw [entryAt_succ, he2]; simp only [hnd2, ↓reduceIte]; rw [stride_split]
    have hidx := h.names
    rw [he3, hdisc, show authorityIndex Transfer.discriminator = some 2 by decide] at hidx
    cases hidx
    have hun := h.unsigned
    rw [show (2 : UInt64).toNat = 2 from rfl, accountOf_nondup _ _ _ (by rw [he2]; exact hnd2),
      he2, hsig2] at hun
    exact absurd hun (by decide)
  unfold Transfer.parseSelfFrame Transfer.parseTail
  simp only [TransferFrame.source, TransferFrame.destination, TransferFrame.selfAuthority]
  by_cases hsrc : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64, hsrc]
  by_cases hdst : s.readU8 (input + 0x2910) = 0
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, hsrc, hdst]
  by_cases hauth : s.readU16 (input + 0x2918) = signedNonDupHeader
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, ABI.accDupOffset, hsrc, hdst, hauth]
  by_cases hdisc : s.readU8 (input + 0x2918 + accountStride 0 +
      ((s.readU64 (input + 0x2918 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) + 8) =
      Transfer.discriminator
  · exact (himpossible hsrc hdst hauth hdisc).elim
  · by_cases hms : s.readU64 (input + 0x2918 + ABI.accDataLenOffset) = Multisig.size <;>
    by_cases hshort : s.readU64 (input + 0x2918 + accountStride 0 +
        ((s.readU64 (input + 0x2918 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask)) < 9 <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, loadU64, ABI.accDupOffset, hsrc, hdst, hauth, hdisc,
      hms, hshort]

/-- On three accounts, the entrypoint refuses it. -/
theorem entrypoint_unsigned_three {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 3 index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (entrypoint input s) s := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hsp32 : 32 ≤ s.stackSp := by have := h.stack.1; bv_decide
  have hwiden : s.stackSp - 2040 ≤ s.stackSp - 32 := by have := h.stack.1; bv_decide
  have hidx := authorityIndex_pos h.names
  have hin := h.present
  have hfirst : Three.first input = entryAt s input 0 := rfl
  have hsecond : Three.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 3 == 3) = true by decide, ↓reduceIte, Transfer.parseFrame_eq,
    h.not_frame]
  by_cases hc : s.readU8 (Three.second input s) = ABI.nonDupMarker ∧
      s.readU64 (Three.third input s + ABI.accDataLenOffset) ≠ Multisig.size ∧
      (s.readU16 (Three.third input s) = signedNonDupHeader ∨
        s.readU16 (Three.third input s) = unsignedNonDupHeader)
  rotate_left
  · -- Not three distinct ordinary accounts: the self-transfer frame, then the general path.
    simp only [parseThree_none input s hc]
    unfold processSelfTransfer
    simp only [Bind.bind, SolanaM.bind, h.selfFrame_none]
    exact h.general
  obtain ⟨h2, hms, hheader⟩ := hc
  have hthird : Three.third input s = entryAt s input 2 := by
    rw [entryAt_succ, ← hsecond]; simp only [h2, ↓reduceIte]; rfl
  have h3nd : s.readU8 (Three.third input s) = ABI.nonDupMarker := by
    have hw : (s.readU16 (Three.third input s)).toUInt8 = ABI.nonDupMarker := by
      rcases hheader with hh | hh <;> rw [hh] <;> decide
    exact nondup_of_header s _ hw
  have hix : Three.ix input s = entryAt s input 3 := by
    rw [entryAt_succ, ← hthird]; simp only [h3nd, ↓reduceIte]; rfl
  have hacc1 : accountOf s input 1 = Three.second input s := by
    rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)]
  have hacc2 : accountOf s input 2 = Three.third input s := by
    rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3nd)]
  have hacc0 : accountOf s input 0 = Three.first input := by
    rw [hfirst, accountOf_nondup _ _ _ h0]
  have habove := fun k (hk : k ≤ 3) => hser.above k hk
  have hA0 : Above s.stackSp (Three.first input) := by rw [hfirst]; exact habove 0 (by omega)
  have hA1 : Above s.stackSp (Three.second input s) := by rw [hsecond]; exact habove 1 (by omega)
  have hA2 : Above s.stackSp (Three.third input s) := by rw [hthird]; exact habove 2 (by omega)
  have hA3 : Above s.stackSp (Three.ix input s) := by rw [hix]; exact habove 3 (by omega)
  have hindex : authorityIndex (s.readU8 (Three.ix input s + 8)) = some index := by
    rw [hix]; exact h.names
  have howned : actsOnOwnerless (s.readU8 (Three.ix input s + 8)) →
      ¬ Ownerless (Three.first input) s := by
    rw [hix, ← hacc0]; exact h.owned
  -- The authority, second or third, is the one the request names.
  have hslot : (Three.parsed input s).slot index = accountOf s input index.toNat := by
    have hcases : index = 1 ∨ index = 2 := by
      rcases authorityIndex_cases h.names with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd hin (by decide)
    rcases hcases with rfl | rfl
    · rw [show (1 : UInt64).toNat = 1 from rfl, hacc1]; rfl
    · rw [show (2 : UInt64).toNat = 2 from rfl, hacc2]; rfl
  have hsize : s.readU64 ((Three.parsed input s).slot index + ABI.accDataLenOffset) ≠
      Multisig.size := by rw [hslot]; exact h.ordinary
  have hunsigned : s.readU8 ((Three.parsed input s).slot index + ABI.accIsSignerOffset) = 0 := by
    rw [hslot]; exact h.unsigned
  rcases hheader with hs | hu
  · -- The third signed, so it is not the authority: the second is.
    have hsigned3 := (signed_of_header s _ (by rw [ABI.accDupOffset, UInt64.add_zero]; exact hs)).2
    have hone : index = 1 := by
      rcases authorityIndex_cases h.names with rfl | rfl | rfl
      · rfl
      · have hun := h.unsigned
        rw [show (2 : UInt64).toNat = 2 from rfl, hacc2, hsigned3] at hun
        exact absurd hun (by decide)
      · exact absurd hin (by decide)
    have hst : Three.Signed input s :=
      ⟨by rw [hnum]; rfl, h.not_frame, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hs, hms⟩
    simp only [Three.parseThree_signed input s hst, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    have hd : s.readU8 ((Three.parsed input s).ix + 8) = Revoke.discriminator ∨
        s.readU8 ((Three.parsed input s).ix + 8) = SetAuthority.discriminator := by
      apply authorityIndex_one; rw [← hone]; exact hindex
    simp only [SolanaM.bind, dispatchThree_second _ s hd]
    exact (dispatchParsed_refused _ s index hsp32 h.stack.2 hA0 hA1 hA2 hA3 hA3 hindex hsize
      hunsigned howned).widen hwiden (UInt64.le_refl _)
  · have hun : Three.Unsigned input s :=
      ⟨by rw [hnum]; rfl, h.not_frame, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hu, hms⟩
    simp only [Three.parseThree_unsigned input s hun, Bool.not_false, ↓reduceIte]
    exact (processThreeUnsigned_refused input s index hsp32 h.stack.2 hA0 hA1 hA2 hA3 hindex
      hsize hunsigned howned).widen hwiden (UInt64.le_refl _)

/-! ## Four accounts -/

/-- The usual `TransferChecked` frame needs its authority to have signed. -/
theorem UnsignedInput.not_checked_frame {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 4 index) : ¬ Transfer.Spec.Checked.FrameOk input s := by
  intro hf
  obtain ⟨hsrc, hmint, hmintlen, hdst, hdstlen, hauth, hms, _, hdisc⟩ := hf
  have hser := h.serialized
  unfold Transfer.Spec.Checked.source Transfer.Spec.Checked.mint
    Transfer.Spec.Checked.destination Transfer.Spec.Checked.authority at *
  have he1 : entryAt s input 1 = input + TransferCheckedFrame.mint :=
    entry_one_token hser (by omega) hsrc
  have hmint' : s.readU8 (entryAt s input 1) = ABI.nonDupMarker := by
    rw [he1]; simpa [ABI.accDupOffset] using hmint
  have he2 : entryAt s input 2 = input + TransferCheckedFrame.destination := by
    rw [entryAt_succ]; simp only [hmint', ↓reduceIte]; rw [he1, hmintlen]
    have : accountStride Mint.size = 0x28b8 := by decide
    rw [this]; show input + 0x2910 + 0x28b8 = input + 0x51c8; bv_decide
  have hdst' : s.readU8 (entryAt s input 2) = ABI.nonDupMarker := by
    rw [he2]; simpa [ABI.accDupOffset] using hdst
  have he3 : entryAt s input 3 = input + TransferCheckedFrame.authority := by
    rw [entryAt_succ]; simp only [hdst', ↓reduceIte]; rw [he2, hdstlen]
    have : accountStride TokenAccount.size = 0x2908 := by decide
    rw [this]; show input + 0x51c8 + 0x2908 = input + 0x7ad0; bv_decide
  obtain ⟨hnd3, hsig3⟩ := signed_of_header s _ hauth
  have he4 : entryAt s input 4 = Transfer.Spec.Checked.ix input s := by
    rw [entryAt_succ, he3]; simp only [hnd3, ↓reduceIte]
    unfold Transfer.Spec.Checked.ix Transfer.Spec.Checked.authority
    rw [stride_split]
    have : accountStride 0 = 0x2860 := by decide
    rw [this]
    show input + 0x7ad0 + 0x2860 + _ = input + 0xa330 + _
    generalize ((s.readU64 (input + 0x7ad0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) = x
    bv_decide
  have hidx := h.names
  rw [he4, hdisc, show authorityIndex Transfer.checkedDiscriminator = some 3 by decide] at hidx
  cases hidx
  have hun := h.unsigned
  rw [show (3 : UInt64).toNat = 3 from rfl, accountOf_nondup _ _ _ (by rw [he3]; exact hnd3),
    he3, hsig3] at hun
  exact absurd hun (by decide)

/-- A checked transfer to the source itself is run inline only once its authority
    signed. -/
theorem UnsignedInput.checkedSelfFrame_none {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 4 index) : Transfer.parseCheckedSelfFrame input s = .ok none s := by
  have hser := h.serialized
  have himpossible (hsrc : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size)
      (hmint : s.readU8 (input + 0x2910) = ABI.nonDupMarker)
      (hmintlen : s.readU64 (input + 0x2910 + ABI.accDataLenOffset) = Mint.size)
      (hdst : s.readU8 (input + 0x51c8) = 0)
      (hauth : s.readU16 (input + 0x51d0) = signedNonDupHeader)
      (hdisc : s.readU8 (input + 0x51d0 + accountStride 0 +
        ((s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) + 8) =
        Transfer.checkedDiscriminator) : False := by
    have he1 := entry_one_token hser (by omega) hsrc
    have he2 : entryAt s input 2 = input + 0x51c8 := by
      rw [entryAt_succ, he1]; simp only [hmint, ↓reduceIte, hmintlen]
      have : accountStride Mint.size = 0x28b8 := by decide
      rw [this]; bv_decide
    have he3 : entryAt s input 3 = input + 0x51d0 := by
      rw [entryAt_succ, he2]
      simp only [hdst, show (0 : UInt8) ≠ ABI.nonDupMarker by decide, ↓reduceIte]
      bv_decide
    obtain ⟨hnd3, hsig3⟩ :=
      signed_of_header s _ (by rw [ABI.accDupOffset, UInt64.add_zero]; exact hauth)
    have he4 : entryAt s input 4 = input + 0x51d0 + accountStride 0 +
        ((s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) := by
      rw [entryAt_succ, he3]; simp only [hnd3, ↓reduceIte]; rw [stride_split]
    have hidx := h.names
    rw [he4, hdisc, show authorityIndex Transfer.checkedDiscriminator = some 3 by decide] at hidx
    cases hidx
    have hun := h.unsigned
    rw [show (3 : UInt64).toNat = 3 from rfl, accountOf_nondup _ _ _ (by rw [he3]; exact hnd3),
      he3, hsig3] at hun
    exact absurd hun (by decide)
  unfold Transfer.parseCheckedSelfFrame Transfer.parseTail
  simp only [TransferCheckedFrame.source, TransferCheckedFrame.mint,
    TransferCheckedFrame.destination, TransferCheckedFrame.selfAuthority]
  by_cases hsrc : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64, hsrc]
  by_cases hmint : s.readU8 (input + 0x2910) = ABI.nonDupMarker
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, ABI.accDupOffset, hsrc, hmint]
  by_cases hmintlen : s.readU64 (input + 0x2910 + ABI.accDataLenOffset) = Mint.size
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, ABI.accDupOffset, hsrc, hmint, hmintlen]
  by_cases hdst : s.readU8 (input + 0x51c8) = 0
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, ABI.accDupOffset, hsrc, hmint, hmintlen, hdst]
  by_cases hauth : s.readU16 (input + 0x51d0) = signedNonDupHeader
  rotate_left
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, ABI.accDupOffset, hsrc, hmint, hmintlen, hdst, hauth]
  by_cases hdisc : s.readU8 (input + 0x51d0 + accountStride 0 +
      ((s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) + 8) =
      Transfer.checkedDiscriminator
  · exact (himpossible hsrc hmint hmintlen hdst hauth hdisc).elim
  · by_cases hms : s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) = Multisig.size <;>
    by_cases hshort : s.readU64 (input + 0x51d0 + accountStride 0 +
        ((s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask)) < 10 <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, loadU64, ABI.accDupOffset, hsrc, hmint, hmintlen,
      hdst, hauth, hdisc, hms, hshort]

theorem parseFour_eq (input : Ptr) (s : SvmState) :
    parseFour input s = .ok
      (if s.readU8 (Four.second input s) = ABI.nonDupMarker ∧
          s.readU8 (Four.third input s) = ABI.nonDupMarker ∧
          (s.readU16 (Four.fourth input s)).toUInt8 = ABI.nonDupMarker
        then some (Four.parsed input s, s.readU16 (Four.fourth input s)) else none) s := by
  by_cases h2 : s.readU8 (Four.second input s) = ABI.nonDupMarker <;>
  by_cases h3 : s.readU8 (Four.third input s) = ABI.nonDupMarker <;>
  by_cases h4 : (s.readU16 (Four.fourth input s)).toUInt8 = ABI.nonDupMarker
  all_goals
    simp only [Four.parsed, Four.ix, Four.fourth, Four.third, Four.second, Four.first]
      at h2 h3 h4 ⊢
    unfold parseFour
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU16, rawLoadU8,
      rawLoadU16, rawLoadU64, AccountView.dataLen, ABI.accDupOffset, h2, h3, h4]

/-- `processFour` on four distinct accounts serves them from a table, unless the
    instruction is an `ApproveChecked` whose authority signed, or an
    `InitializeAccount`. -/
theorem processFour_table (input : Ptr) (s : SvmState) (p : Parsed) (hdr : UInt16)
    (hp : parseFour input s = .ok (some (p, hdr)) s)
    (hinline : ¬ (hdr = signedNonDupHeader ∧ s.readU8 (p.ix + 8) = Approve.checkedDiscriminator))
    (hinit : s.readU8 (p.ix + 8) ≠ InitializeAccount.discriminator) :
    processFour input s = dispatchParsed p s := by
  unfold processFour
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hp, AccountView.dataLen,
    rawLoadU64, discriminatorAt, loadU64, loadU8, rawLoadU8, Parsed.amount, Parsed.decimals,
    ite_run, UInt64.add_zero]
  have h255 : (255 : UInt8) ≠ InitializeAccount.discriminator ∧
      (255 : UInt8) ≠ Approve.checkedDiscriminator := by decide
  by_cases hs : hdr = signedNonDupHeader <;>
  by_cases hm : s.readU64 (p.rest + ABI.accDataLenOffset) = Multisig.size <;>
  by_cases hl : s.readU64 p.ix ≥ 1 <;>
  by_cases hd : s.readU8 (p.ix + 8) = Approve.checkedDiscriminator
  all_goals first
    | (exfalso; exact hinline ⟨hs, hd⟩)
    | (simp +decide [hs, hm, hl, hd, hinit]; done)

/-- On four accounts, the entrypoint refuses it. -/
theorem entrypoint_unsigned_four {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnsignedInput s input 4 index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (entrypoint input s) s := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hsp32 : 32 ≤ s.stackSp := by have := h.stack.1; bv_decide
  have hwiden : s.stackSp - 2040 ≤ s.stackSp - 32 := by have := h.stack.1; bv_decide
  have hin := h.present
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 4 == 3) = false by decide, show (UInt64.ofNat 4 == 4) = true by decide,
    Bool.false_eq_true, ↓reduceIte, Transfer.parseCheckedFrame_eq, h.not_checked_frame]
  have hsecond : Four.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  by_cases hc : s.readU8 (Four.second input s) = ABI.nonDupMarker ∧
      s.readU8 (Four.third input s) = ABI.nonDupMarker ∧
      (s.readU16 (Four.fourth input s)).toUInt8 = ABI.nonDupMarker
  rotate_left
  · -- Not four distinct accounts: the checked self-transfer frame, then the general path.
    unfold processFour
    simp only [Bind.bind, SolanaM.bind, parseFour_eq, hc, ↓reduceIte]
    unfold processCheckedSelfTransfer
    simp only [Bind.bind, SolanaM.bind, h.checkedSelfFrame_none]
    exact h.general
  obtain ⟨h2, h3, h4⟩ := hc
  have h4nd := nondup_of_header s _ h4
  have hthird : Four.third input s = entryAt s input 2 := by
    rw [entryAt_succ, ← hsecond]; simp only [h2, ↓reduceIte]; rfl
  have hfourth : Four.fourth input s = entryAt s input 3 := by
    rw [entryAt_succ, ← hthird]; simp only [h3, ↓reduceIte]; rfl
  have hix : Four.ix input s = entryAt s input 4 := by
    rw [entryAt_succ, ← hfourth]; simp only [h4nd, ↓reduceIte]; rfl
  have hacc1 : accountOf s input 1 = Four.second input s := by
    rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)]
  have hacc2 : accountOf s input 2 = Four.third input s := by
    rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3)]
  have hacc3 : accountOf s input 3 = Four.fourth input s := by
    rw [hfourth, accountOf_nondup _ _ _ (by rw [← hfourth]; exact h4nd)]
  have hacc0 : accountOf s input 0 = Four.first input := accountOf_nondup _ _ _ h0
  have habove := fun k (hk : k ≤ 4) => hser.above k hk
  have hA0 : Above s.stackSp (Four.first input) := habove 0 (by omega)
  have hA1 : Above s.stackSp (Four.second input s) := by rw [hsecond]; exact habove 1 (by omega)
  have hA2 : Above s.stackSp (Four.third input s) := by rw [hthird]; exact habove 2 (by omega)
  have hA3 : Above s.stackSp (Four.fourth input s) := by rw [hfourth]; exact habove 3 (by omega)
  have hA4 : Above s.stackSp (Four.ix input s) := by rw [hix]; exact habove 4 (by omega)
  have hindex : authorityIndex (s.readU8 ((Four.parsed input s).ix + 8)) = some index := by
    show authorityIndex (s.readU8 (Four.ix input s + 8)) = some index
    rw [hix]; exact h.names
  have hslot : (Four.parsed input s).slot index = accountOf s input index.toNat := by
    rcases authorityIndex_cases h.names with rfl | rfl | rfl
    · rw [show (1 : UInt64).toNat = 1 from rfl, hacc1]; rfl
    · rw [show (2 : UInt64).toNat = 2 from rfl, hacc2]; rfl
    · rw [show (3 : UInt64).toNat = 3 from rfl, hacc3]; rfl
  have hinline : ¬ (s.readU16 (Four.fourth input s) = signedNonDupHeader ∧
      s.readU8 ((Four.parsed input s).ix + 8) = Approve.checkedDiscriminator) := by
    rintro ⟨hs, hd⟩
    have hthree : index = 3 := by
      rw [hd, show authorityIndex Approve.checkedDiscriminator = some 3 by decide] at hindex
      cases hindex; rfl
    have hsig := (signed_of_header s _ (by rw [ABI.accDupOffset, UInt64.add_zero]; exact hs)).2
    have hun := h.unsigned
    rw [hthree, show (3 : UInt64).toNat = 3 from rfl, hacc3, hsig] at hun
    exact absurd hun (by decide)
  have hinit : s.readU8 ((Four.parsed input s).ix + 8) ≠ InitializeAccount.discriminator := by
    intro heq
    rw [heq, show authorityIndex InitializeAccount.discriminator = none by decide] at hindex
    cases hindex
  rw [processFour_table input s _ _ (by rw [parseFour_eq]; simp [h2, h3, h4]) hinline hinit]
  exact (dispatchParsed_refused _ s index hsp32 h.stack.2 hA0 hA1 hA2 hA3 hA4 hindex
    (by rw [hslot]; exact h.ordinary) (by rw [hslot]; exact h.unsigned)
    (by show actsOnOwnerless (s.readU8 (Four.ix input s + 8)) → ¬ Ownerless (Four.first input) s
        rw [hix, ← hacc0]; exact h.owned)).widen
    hwiden (UInt64.le_refl _)

/-! ## Any number of accounts -/

theorem ofNat_ne {n k : Nat} (hn : n ≤ 255) (hk : k ≤ 255) (h : n ≠ k) :
    (UInt64.ofNat n == UInt64.ofNat k) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have := congrArg UInt64.toNat heq
  rw [toNat_ofNat_small hn, toNat_ofNat_small hk] at this
  exact h this

/-- On five accounts or more, the entrypoint goes straight to the general path. -/
theorem entrypoint_unsigned_many {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}
    (h : UnsignedInput s input n index) (hn : 5 ≤ n) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (entrypoint input s) s := by
  have hsmall := h.small
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, h.numAccounts,
    show (UInt64.ofNat n == 3) = false from ofNat_ne (k := 3) hsmall (by omega) (by omega),
    show (UInt64.ofNat n == 4) = false from ofNat_ne (k := 4) hsmall (by omega) (by omega),
    show (UInt64.ofNat n == 2) = false from ofNat_ne (k := 2) hsmall (by omega) (by omega),
    show (UInt64.ofNat n == 1) = false from ofNat_ne (k := 1) hsmall (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte]
  exact h.general

/-- **No signature, no write.** On any input the runtime serializes, of up to 255
    accounts, an instruction whose authority is an ordinary account that did not
    sign is refused by the entrypoint, having written nothing outside the stack:
    whichever instruction it is, whatever the shape of its accounts, by whichever
    path the entrypoint takes. -/
theorem entrypoint_unsigned {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}
    (h : UnsignedInput s input n index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (entrypoint input s) s := by
  have h2 := h.two_le
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | hn
  · exact entrypoint_unsigned_two h
  · exact entrypoint_unsigned_three h
  · exact entrypoint_unsigned_four h
  · exact entrypoint_unsigned_many h hn

end LeanToken
