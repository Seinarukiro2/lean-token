import LeanToken.Proofs.Table
import LeanToken.Proofs.Two
import LeanToken.Proofs.Four

/-
  No approval, no write, from the entrypoint, for every shape of input; and how the
  entrypoint serves a batch and a multisig.

  The entrypoint runs the common shapes inline. Every inline path that asks for an
  approval is taken only once the authority has signed and is not a multisig; the
  one that does not, burning from or closing an account that is ownerless, needs no
  approval. Any other input falls through to a table of accounts and the general
  instances.
-/

open LeanSVM

namespace LeanToken

open Layout

/-! ## The input, entry by entry -/

/-- An instruction on an input as the runtime serializes it, whose authority has not
    approved: it did not sign and, if it is a multisig, fewer of its signers than it
    requires are accounts after it that signed. -/
structure UnapprovedInput (s : SvmState) (input : Ptr) (n : Nat) (index : UInt64) : Prop where
  stack      : 2040 ≤ s.stackSp ∧ s.stackSp ≤ 0xFFFFFFFFFFFF0000
  above      : Above s.stackSp input
  count      : (s.readU64 input).toNat = n
  small      : n ≤ 255
  serialized : Serialized s input n s.stackSp
  names      : authorityIndex (s.readU8 (entryAt s input n + 8)) = some index
  present    : index.toNat < n
  unendorsed : Unendorsed s (accountOf s input index.toNat) (accountsAfter s input n index)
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
  by_cases h14 : d = WithdrawExcessLamports.discriminator
  · subst h14; first | (left; rfl) | (right; rfl) | (simp +decide at h)
  simp only [h14, ↓reduceIte] at h
  cases h

namespace UnapprovedInput

variable {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}

theorem unsigned (h : UnapprovedInput s input n index) :
    s.readU8 (accountOf s input index.toNat + ABI.accIsSignerOffset) = 0 := h.unendorsed.1

theorem two_le (h : UnapprovedInput s input n index) : 2 ≤ n := by
  have := authorityIndex_pos h.names; have := h.present; omega

/-- The general path refuses it. -/
theorem general (h : UnapprovedInput s input n index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (processGeneral input s) s := by
  have hn := h.count
  have h2 := h.two_le
  apply processGeneral_refused input s index h.stack.1 h.stack.2 h.above
  all_goals (try rw [hn])
  · exact ⟨by omega, h.small⟩
  · exact h.serialized
  · exact h.names
  · exact h.present
  · exact h.unendorsed
  · exact h.owned

/-- The number of accounts, as the entrypoint reads it. -/
theorem numAccounts (h : UnapprovedInput s input n index) : s.readU64 input = UInt64.ofNat n := by
  rw [← h.count, UInt64.ofNat_toNat]

end UnapprovedInput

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
theorem entrypoint_unapproved_two {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 2 index) :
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
theorem not_frame_of {s : SvmState} {input : Ptr} {hi : UInt64}
    (hser : Serialized s input 3 hi)
    (hT : s.readU8 (entryAt s input 3 + 8) = Transfer.discriminator →
      s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) = Multisig.size) :
    ¬ Transfer.Spec.FrameOk input s := by
  intro hf
  obtain ⟨hsrc, hdst, hdstlen, hauth, hms, _, hdisc⟩ := hf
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
  rcases hT (by rw [he3]; exact hdisc) with hun | hmul
  · rw [accountOf_nondup _ _ _ (by rw [he2]; exact hnd2),
      he2, hsig2] at hun
    exact absurd hun (by decide)
  · rw [accountOf_nondup _ _ _ (by rw [he2]; exact hnd2),
      he2] at hmul
    exact hms hmul

theorem UnapprovedInput.not_frame {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 3 index) : ¬ Transfer.Spec.FrameOk input s :=
  not_frame_of h.serialized fun hd => by
    have hidx := h.names
    rw [hd, show authorityIndex Transfer.discriminator = some 2 by decide] at hidx
    cases hidx; exact Or.inl h.unsigned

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
    refuses an instruction whose authority, second or third, has not approved. -/
theorem processThreeUnsigned_refused (input : Ptr) (s : SvmState) (index : UInt64)
    (hsp : 32 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hfirst : Above s.stackSp (Three.first input))
    (hsecond : Above s.stackSp (Three.second input s))
    (hthird : Above s.stackSp (Three.third input s))
    (hix : Above s.stackSp (Three.ix input s))
    (hindex : authorityIndex (s.readU8 (Three.ix input s + 8)) = some index)
    (hin : index < 3) (present : List AccountView)
    (hpresent : ∀ c ∈ present, Above s.stackSp c)
    (hcand : ∀ j : UInt64, index < j → j < 3 → (Three.parsed input s).slot j ∈ present)
    (hun : Unendorsed s ((Three.parsed input s).slot index) present)
    (howned : actsOnOwnerless (s.readU8 (Three.ix input s + 8)) →
      ¬ Ownerless (Three.first input) s) :
    RefusedSparing (s.stackSp - 32) s.stackSp
      (processThreeUnsigned (Three.parsed input s) s) s := by
  have hdp := dispatchParsed_refused (Three.parsed input s) s index hsp hstack hfirst hsecond
    hthird hix hix hindex (by simpa [Three.parsed] using hin) present hpresent
    (by simpa [Three.parsed] using hcand) hun howned
  have hthirdOf (h2 : index = 2) :
      s.readU8 (Three.third input s + ABI.accIsSignerOffset) = 0 := by
    subst h2; simpa [Parsed.slot, Three.parsed] using hun.1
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
theorem selfFrame_none_of {s : SvmState} {input : Ptr} {hi : UInt64}
    (hser : Serialized s input 3 hi)
    (hT : s.readU8 (entryAt s input 3 + 8) = Transfer.discriminator →
      s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) = Multisig.size) :
    Transfer.parseSelfFrame input s = .ok none s := by
  -- What the frame would need, and why the input cannot have it.
  have himpossible (hsrc : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size)
      (hdst : s.readU8 (input + 0x2910) = 0)
      (hauth : s.readU16 (input + 0x2918) = signedNonDupHeader)
      (hnms : s.readU64 (input + 0x2918 + ABI.accDataLenOffset) ≠ Multisig.size)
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
    rcases hT (by rw [he3]; exact hdisc) with hun | hmul
    · rw [accountOf_nondup _ _ _ (by rw [he2]; exact hnd2),
        he2, hsig2] at hun
      exact absurd hun (by decide)
    · rw [accountOf_nondup _ _ _ (by rw [he2]; exact hnd2),
        he2] at hmul
      exact hnms hmul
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
  by_cases hms : s.readU64 (input + 0x2918 + ABI.accDataLenOffset) = Multisig.size
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, ABI.accDupOffset, hsrc, hdst, hauth, hms]
  by_cases hdisc : s.readU8 (input + 0x2918 + accountStride 0 +
      ((s.readU64 (input + 0x2918 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) + 8) =
      Transfer.discriminator
  · exact (himpossible hsrc hdst hauth hms hdisc).elim
  · by_cases hshort : s.readU64 (input + 0x2918 + accountStride 0 +
        ((s.readU64 (input + 0x2918 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask)) < 9 <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, loadU64, ABI.accDupOffset, hsrc, hdst, hauth, hdisc,
      hms, hshort]

theorem UnapprovedInput.selfFrame_none {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 3 index) : Transfer.parseSelfFrame input s = .ok none s :=
  selfFrame_none_of h.serialized fun hd => by
    have hidx := h.names
    rw [hd, show authorityIndex Transfer.discriminator = some 2 by decide] at hidx
    cases hidx; exact Or.inl h.unsigned

/-- On three accounts, the entrypoint refuses it. -/
theorem entrypoint_unapproved_three {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 3 index) :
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
  have hauth : Unendorsed s ((Three.parsed input s).slot index) (accountsAfter s input 3 index) := by
    rw [hslot]; exact h.unendorsed
  have hin3 : index < 3 := UInt64.lt_iff_toNat_lt.mpr hin
  have hcand : ∀ j : UInt64, index < j → j < 3 →
      (Three.parsed input s).slot j ∈ accountsAfter s input 3 index := by
    intro j h1 h2
    have hone : 1 ≤ index := UInt64.le_iff_toNat_le.mpr hidx.1
    have hj : j = 2 := by bv_decide
    subst hj
    rw [show (Three.parsed input s).slot 2 = Three.third input s by simp [Parsed.slot, Three.parsed],
      ← hacc2]
    exact mem_accountsAfter s input 3 index 2 (UInt64.lt_iff_toNat_lt.mp h1) (by omega)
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
    exact (dispatchParsed_refused _ s index hsp32 h.stack.2 hA0 hA1 hA2 hA3 hA3 hindex
      (by simpa [Three.parsed] using hin3) _ (accountsAfter_above hser index)
      (by simpa [Three.parsed] using hcand) hauth howned).widen hwiden (UInt64.le_refl _)
  · have hun : Three.Unsigned input s :=
      ⟨by rw [hnum]; rfl, h.not_frame, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hu, hms⟩
    simp only [Three.parseThree_unsigned input s hun, Bool.not_false, ↓reduceIte]
    exact (processThreeUnsigned_refused input s index hsp32 h.stack.2 hA0 hA1 hA2 hA3 hindex
      hin3 _ (accountsAfter_above hser index) hcand hauth howned).widen hwiden (UInt64.le_refl _)

/-! ## Four accounts -/

/-- The usual `TransferChecked` frame needs its authority to have signed. -/
theorem not_checked_frame_of {s : SvmState} {input : Ptr} {hi : UInt64}
    (hser : Serialized s input 4 hi)
    (hT : s.readU8 (entryAt s input 4 + 8) = Transfer.checkedDiscriminator →
      s.readU8 (accountOf s input 3 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 3 + ABI.accDataLenOffset) = Multisig.size) :
    ¬ Transfer.Spec.Checked.FrameOk input s := by
  intro hf
  obtain ⟨hsrc, hmint, hmintlen, hdst, hdstlen, hauth, hms, _, hdisc⟩ := hf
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
  rcases hT (by rw [he4]; exact hdisc) with hun | hmul
  · rw [accountOf_nondup _ _ _ (by rw [he3]; exact hnd3),
      he3, hsig3] at hun
    exact absurd hun (by decide)
  · rw [accountOf_nondup _ _ _ (by rw [he3]; exact hnd3),
      he3] at hmul
    exact hms hmul

theorem UnapprovedInput.not_checked_frame {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 4 index) : ¬ Transfer.Spec.Checked.FrameOk input s :=
  not_checked_frame_of h.serialized fun hd => by
    have hidx := h.names
    rw [hd, show authorityIndex Transfer.checkedDiscriminator = some 3 by decide] at hidx
    cases hidx; exact Or.inl h.unsigned

/-- A checked transfer to the source itself is run inline only once its authority
    signed. -/
theorem checkedSelfFrame_none_of {s : SvmState} {input : Ptr} {hi : UInt64}
    (hser : Serialized s input 4 hi)
    (hT : s.readU8 (entryAt s input 4 + 8) = Transfer.checkedDiscriminator →
      s.readU8 (accountOf s input 3 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 3 + ABI.accDataLenOffset) = Multisig.size) :
    Transfer.parseCheckedSelfFrame input s = .ok none s := by
  have himpossible (hsrc : s.readU64 (input + 8 + ABI.accDataLenOffset) = TokenAccount.size)
      (hmint : s.readU8 (input + 0x2910) = ABI.nonDupMarker)
      (hmintlen : s.readU64 (input + 0x2910 + ABI.accDataLenOffset) = Mint.size)
      (hdst : s.readU8 (input + 0x51c8) = 0)
      (hauth : s.readU16 (input + 0x51d0) = signedNonDupHeader)
      (hnms : s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) ≠ Multisig.size)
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
    rcases hT (by rw [he4]; exact hdisc) with hun | hmul
    · rw [accountOf_nondup _ _ _ (by rw [he3]; exact hnd3),
        he3, hsig3] at hun
      exact absurd hun (by decide)
    · rw [accountOf_nondup _ _ _ (by rw [he3]; exact hnd3),
        he3] at hmul
      exact hnms hmul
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
  by_cases hms : s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) = Multisig.size
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, ABI.accDupOffset, hsrc, hmint, hmintlen,
      hdst, hauth, hms]
  by_cases hdisc : s.readU8 (input + 0x51d0 + accountStride 0 +
      ((s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask) + 8) =
      Transfer.checkedDiscriminator
  · exact (himpossible hsrc hmint hmintlen hdst hauth hms hdisc).elim
  · by_cases hshort : s.readU64 (input + 0x51d0 + accountStride 0 +
        ((s.readU64 (input + 0x51d0 + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask)) < 10 <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
      loadU8, rawLoadU8, loadU16, rawLoadU16, loadU64, ABI.accDupOffset, hsrc, hmint, hmintlen,
      hdst, hauth, hdisc, hms, hshort]

theorem UnapprovedInput.checkedSelfFrame_none {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 4 index) : Transfer.parseCheckedSelfFrame input s = .ok none s :=
  checkedSelfFrame_none_of h.serialized fun hd => by
    have hidx := h.names
    rw [hd, show authorityIndex Transfer.checkedDiscriminator = some 3 by decide] at hidx
    cases hidx; exact Or.inl h.unsigned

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
    (hinline : ¬ (hdr = signedNonDupHeader ∧
      s.readU64 (p.rest + ABI.accDataLenOffset) ≠ Multisig.size ∧
      s.readU8 (p.ix + 8) = Approve.checkedDiscriminator))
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
    | (exfalso; exact hinline ⟨hs, hm, hd⟩)
    | (simp +decide [hs, hm, hl, hd, hinit]; done)

/-- On four accounts, the entrypoint refuses it. -/
theorem entrypoint_unapproved_four {s : SvmState} {input : Ptr} {index : UInt64}
    (h : UnapprovedInput s input 4 index) :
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
  have hslotAll : ∀ j : UInt64, 1 ≤ j → j ≤ 3 →
      (Four.parsed input s).slot j = accountOf s input j.toNat := by
    intro j h1 h2
    have : j = 1 ∨ j = 2 ∨ j = 3 := by bv_decide
    rcases this with rfl | rfl | rfl
    · rw [show (1 : UInt64).toNat = 1 from rfl, hacc1]; rfl
    · rw [show (2 : UInt64).toNat = 2 from rfl, hacc2]; rfl
    · rw [show (3 : UInt64).toNat = 3 from rfl, hacc3]; rfl
  have hidx := authorityIndex_pos h.names
  have hone : 1 ≤ index := UInt64.le_iff_toNat_le.mpr hidx.1
  have hslot := hslotAll index hone (UInt64.le_iff_toNat_le.mpr hidx.2)
  -- The fourth account is not where the data begins: the table holds four.
  have hrest : ¬ (Four.parsed input s).rest = (Four.parsed input s).ix := by
    show ¬ Four.fourth input s = Four.ix input s
    rw [hfourth, hix]
    exact UInt64.ne_of_lt (hser.ascending 3 (by omega))
  have hin4 : index < if (Four.parsed input s).rest = (Four.parsed input s).ix then 3 else 4 := by
    simp only [hrest, ↓reduceIte]; exact UInt64.lt_iff_toNat_lt.mpr hin
  have hcand : ∀ j : UInt64, index < j →
      j < (if (Four.parsed input s).rest = (Four.parsed input s).ix then 3 else 4) →
      (Four.parsed input s).slot j ∈ accountsAfter s input 4 index := by
    intro j h1 h2
    simp only [hrest, ↓reduceIte] at h2
    rw [hslotAll j (by bv_decide) (by bv_decide)]
    exact mem_accountsAfter s input 4 index _ (UInt64.lt_iff_toNat_lt.mp h1)
      (UInt64.lt_iff_toNat_lt.mp h2)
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
  rw [processFour_table input s _ _ (by rw [parseFour_eq]; simp [h2, h3, h4])
    (fun ⟨hs, _, hd⟩ => hinline ⟨hs, hd⟩) hinit]
  exact (dispatchParsed_refused _ s index hsp32 h.stack.2 hA0 hA1 hA2 hA3 hA4 hindex hin4 _
    (accountsAfter_above hser index) hcand (by rw [hslot]; exact h.unendorsed)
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
theorem entrypoint_unapproved_many {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}
    (h : UnapprovedInput s input n index) (hn : 5 ≤ n) :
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

/-- **No approval, no write.** On any input the runtime serializes, of up to 255
    accounts, an instruction whose authority has not approved is refused by the
    entrypoint: an account that did not sign, or a multisig fewer of whose signers
    than it requires are accounts after it that signed. It is refused having written
    nothing outside the stack: whichever instruction it is, whatever the shape of its
    accounts, by whichever path the entrypoint takes. Burning from or closing an
    ownerless account needs no approval and is excluded. -/
theorem entrypoint_unapproved {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}
    (h : UnapprovedInput s input n index) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (entrypoint input s) s := by
  have h2 := h.two_le
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | hn
  · exact entrypoint_unapproved_two h
  · exact entrypoint_unapproved_three h
  · exact entrypoint_unapproved_four h
  · exact entrypoint_unapproved_many h hn

/-! ## A batch -/

/-- An input as the runtime serializes it, of one to 255 accounts. -/
structure Shaped (s : SvmState) (input : Ptr) (n : Nat) : Prop where
  stack      : 2040 ≤ s.stackSp ∧ s.stackSp ≤ 0xFFFFFFFFFFFF0000
  above      : Above s.stackSp input
  count      : (s.readU64 input).toNat = n
  nonempty   : 1 ≤ n
  small      : n ≤ 255
  serialized : Serialized s input n s.stackSp

/-- Such an input whose instruction is a `Batch`. -/
structure BatchInput (s : SvmState) (input : Ptr) (n : Nat) : Prop extends Shaped s input n where
  data       : 1 ≤ s.readU64 (entryAt s input n)
  batch      : s.readU8 (entryAt s input n + 8) = Batch.discriminator

/-- The request an input is served as by the general instances, and the state it is
    served in: a table of the accounts of the input on the stack, and nothing written
    outside the stack. -/
structure Served (s : SvmState) (input : Ptr) (n : Nat) (r : Request) (t : SvmState) :
    Prop where
  spared    : Spared (s.stackSp - 2040) s.stackSp s t
  ix        : r.ix = entryAt s input n
  count     : r.count = UInt64.ofNat n
  slots     : ∀ k < n, t.readU64 (slotAt r.accounts k) = accountOf s input k
  programId : r.programId = entryAt s input n + s.readU64 (entryAt s input n) + 8

/-- `dispatchParsed` writes its table of four and serves the accounts in it. -/
theorem dispatchParsed_serves (p : Parsed) (s : SvmState) (hsp : 32 ≤ s.stackSp)
    (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000) :
    ∃ t, Spared (s.stackSp - 32) s.stackSp s t ∧
      t.readU64 (s.stackSp - 32) = p.first ∧ t.readU64 (s.stackSp - 32 + 8) = p.second ∧
      t.readU64 (s.stackSp - 32 + 16) = p.third ∧ t.readU64 (s.stackSp - 32 + 24) = p.rest ∧
      dispatchParsed p s = serve
        { accounts := s.stackSp - 32, count := if p.rest == p.ix then 3 else 4, ix := p.ix,
          programId := p.ix + t.readU64 p.ix + 8 } t := by
  have hal : (32 + 7 &&& 18446744073709551608 : UInt64) = 32 := by decide
  have hlo : s.stackSp - 32 ≤ 0xFFFFFFFFFFFFFFD7 := by bv_decide
  obtain ⟨r0, r1, r2, r3⟩ := table4_read { s with stackSp := s.stackSp - 32 }
    (s.stackSp - 32) p.first p.second p.third p.rest hlo
  have hw : ∀ (u : SvmState) (k v : UInt64), k ≤ 24 →
      Spared (s.stackSp - 32) s.stackSp u (u.writeU64 (s.stackSp - 32 + k) v) := by
    intro u k v hk
    exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
  have hw0 : ∀ (u : SvmState) (v : UInt64),
      Spared (s.stackSp - 32) s.stackSp u (u.writeU64 (s.stackSp - 32) v) := by
    intro u v
    exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
  refine ⟨_, ?_, r0, r1, r2, r3, ?_⟩
  · refine Spared.trans ?_ (hw _ 24 _ (by decide))
    refine Spared.trans ?_ (hw _ 16 _ (by decide))
    refine Spared.trans ?_ (hw _ 8 _ (by decide))
    refine Spared.trans ?_ (hw0 _ _)
    intro _ _; rfl
  · unfold dispatchParsed stackAlloc rawStackAlloc Parsed.programId programIdAfter
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, storeU64, rawStoreU64, loadU64,
      rawLoadU64, UInt64.add_zero, hal]

/-- A request whose data is a batch is served by running the batch. -/
theorem serve_batch (r : Request) (t : SvmState) (hl : 1 ≤ t.readU64 r.ix)
    (hd : t.readU8 (r.ix + 8) = Batch.discriminator) :
    serve r t = Batch.run r.programId (r.accounts + r.count * 8) r.accounts (r.ix + 9) t := by
  unfold serve Request.requireData
  simp [Bind.bind, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64, loadU8,
    rawLoadU64, rawLoadU8, hl, hd]

theorem dispatchTwo_batch (first second ix : Ptr) (s : SvmState)
    (hd : s.readU8 (ix + 8) = Batch.discriminator) : dispatchTwo first second ix s = .ok none s := by
  unfold dispatchTwo discriminatorByte
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, rawLoadU8, hd]

theorem dispatchThree_batch (p : Parsed) (s : SvmState)
    (hd : s.readU8 (p.ix + 8) = Batch.discriminator) : dispatchThree p s = .ok none s := by
  unfold dispatchThree discriminatorByte
  by_cases h9 : s.readU64 p.ix ≥ 9 <;>
  by_cases h10 : s.readU64 p.ix ≥ 10 <;>
  by_cases h1 : s.readU64 p.ix ≥ 1 <;>
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU64, rawLoadU8,
    rawLoadU64, hd, h9, h10, h1]

theorem processThreeUnsigned_batch (p : Parsed) (s : SvmState) (hl : 1 ≤ s.readU64 p.ix)
    (hd : s.readU8 (p.ix + 8) = Batch.discriminator) :
    processThreeUnsigned p s = dispatchParsed p s := by
  have hne : Batch.discriminator ≠ CloseAccount.discriminator ∧
      Batch.discriminator ≠ Burn.discriminator ∧
      Batch.discriminator ≠ InitializeAccount.discriminator2 := by decide
  unfold processThreeUnsigned discriminatorAt
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64, rawLoadU8, loadU64,
    loadU8, UInt64.add_zero, ite_run]
  simp only [ge_iff_le, hl, ↓reduceIte, hd, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    hne.1, hne.2.1, hne.2.2, false_and]

theorem processOneUncommon_batch (input ix : Ptr) (s : SvmState)
    (hd : s.readU8 (ix + 8) = Batch.discriminator) :
    processOneUncommon input ix s = processGeneral input s := by
  -- Only the conditions are rewritten: rewriting the byte throughout the term is slow
  -- for the kernel to check.
  have h1 : (s.readU8 (ix + 8) == GetAccountDataSize.discriminator) = false := by
    rw [hd]; decide
  have h2 : (s.readU8 (ix + 8) == AmountToUiAmount.discriminator) = false := by
    rw [hd]; decide
  have h3 : (s.readU8 (ix + 8) == UiAmountToAmount.discriminator) = false := by
    rw [hd]; decide
  unfold processOneUncommon
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, rawLoadU8, loadU64,
    rawLoadU64, programIdAfter, UInt64.add_zero, h1, h2, h3, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

namespace Shaped

variable {s : SvmState} {input : Ptr} {n : Nat}

theorem numAccounts (h : Shaped s input n) : s.readU64 input = UInt64.ofNat n := by
  rw [← h.count, UInt64.ofNat_toNat]

/-- The general path serves it from its table. -/
theorem general (h : Shaped s input n) :
    ∃ r t, Served s input n r t ∧ processGeneral input s = serve r t := by
  obtain ⟨t, hspared, hslots, heq⟩ := processGeneral_serves input s n h.stack.1 h.stack.2
    h.above h.count ⟨h.nonempty, h.small⟩ h.serialized
  obtain ⟨hixlo, hixno⟩ := h.serialized.above n (Nat.le_refl n)
  refine ⟨_, t, ?_, heq⟩
  refine ⟨hspared, rfl, rfl, hslots, ?_⟩
  show entryAt s input n + t.readU64 (entryAt s input n) + 8 = _
  rw [readU64_spared hspared _ hixlo (by bv_decide)]

/-- So does the table of three or four accounts already located. -/
theorem parsed (h : Shaped s input n) (p : Parsed) (hn : n = 3 ∨ n = 4)
    (hix : p.ix = entryAt s input n)
    (hcount : (if p.rest == p.ix then 3 else 4 : UInt64) = UInt64.ofNat n)
    (h0 : p.first = accountOf s input 0) (h1 : p.second = accountOf s input 1)
    (h2 : p.third = accountOf s input 2) (h3 : n = 4 → p.rest = accountOf s input 3) :
    ∃ r t, Served s input n r t ∧ dispatchParsed p s = serve r t := by
  have hsp32 : 32 ≤ s.stackSp := by have := h.stack.1; bv_decide
  have hsp := h.stack.1
  obtain ⟨t, hspared, r0, r1, r2, r3, heq⟩ := dispatchParsed_serves p s hsp32 h.stack.2
  obtain ⟨hixlo, hixno⟩ := h.serialized.above n (Nat.le_refl n)
  refine ⟨_, t, ?_, heq⟩
  refine ⟨?_, hix, hcount, ?_, ?_⟩
  · intro a ha
    apply hspared
    rcases ha with ha | ha
    · left; bv_decide
    · right; exact ha
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [show slotAt (s.stackSp - 32) 0 = s.stackSp - 32 by simp [slotAt], r0, h0]
    · rw [show slotAt (s.stackSp - 32) 1 = s.stackSp - 32 + 8 from rfl, r1, h1]
    · rw [show slotAt (s.stackSp - 32) 2 = s.stackSp - 32 + 16 from rfl, r2, h2]
    · rw [show slotAt (s.stackSp - 32) 3 = s.stackSp - 32 + 24 from rfl, r3, h3 (by omega)]
  · show p.ix + t.readU64 p.ix + 8 = _
    rw [hix, readU64_spared hspared _ hixlo (by bv_decide)]

theorem many (h : Shaped s input n) (hn : 5 ≤ n) :
    entrypoint input s = processGeneral input s := by
  have hsmall := h.small
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, h.numAccounts,
    show (UInt64.ofNat n == 3) = false from ofNat_ne (k := 3) hsmall (by omega) (by omega),
    show (UInt64.ofNat n == 4) = false from ofNat_ne (k := 4) hsmall (by omega) (by omega),
    show (UInt64.ofNat n == 2) = false from ofNat_ne (k := 2) hsmall (by omega) (by omega),
    show (UInt64.ofNat n == 1) = false from ofNat_ne (k := 1) hsmall (by omega) (by omega),
    Bool.false_eq_true, ↓reduceIte]

end Shaped

namespace BatchInput

variable {s : SvmState} {input : Ptr} {n : Nat}

theorem not_transfer (h : BatchInput s input n) (d : UInt8) (hd : d ≠ Batch.discriminator) :
    s.readU8 (entryAt s input n + 8) ≠ d := by
  rw [h.batch]; exact fun heq => hd heq.symm

theorem one (h : BatchInput s input 1) : entrypoint input s = processGeneral input s := by
  have h0 := entryAt_zero_nondup h.serialized (by omega)
  have hix : Input.firstAccount input +
      accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) =
      entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  have hd := h.batch
  have hl := h.data
  rw [← hix] at hd hl
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, h.numAccounts,
    show (UInt64.ofNat 1 == 3) = false by decide, show (UInt64.ofNat 1 == 4) = false by decide,
    show (UInt64.ofNat 1 == 2) = false by decide, show (UInt64.ofNat 1 == 1) = true by decide,
    Bool.false_eq_true, ↓reduceIte, AccountView.dataLen, discriminatorByte, loadU8, rawLoadU8,
    loadU64, UInt64.add_zero]
  generalize Input.firstAccount input +
    accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) = ix at hd hl ⊢
  have h1 : (s.readU8 (ix + 8) == InitializeMint.discriminator2) = false := by rw [hd]; decide
  have h2 : (s.readU8 (ix + 8) == InitializeImmutableOwner.discriminator) = false := by
    rw [hd]; decide
  have h3 : (s.readU8 (ix + 8) == SyncNative.discriminator) = false := by rw [hd]; decide
  have h4 : GetAccountDataSize.discriminator ≤ s.readU8 (ix + 8) := by rw [hd]; decide
  simp only [ge_iff_le, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, SolanaM.bind, rawLoadU64,
    hl]
  exact processOneUncommon_batch _ _ s hd

theorem two (h : BatchInput s input 2) : entrypoint input s = processGeneral input s := by
  have h0 := entryAt_zero_nondup h.serialized (by omega)
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, h.numAccounts,
    show (UInt64.ofNat 2 == 3) = false by decide, show (UInt64.ofNat 2 == 4) = false by decide,
    show (UInt64.ofNat 2 == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, parseTwo_eq]
  have hsecond : Two.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  by_cases hnd : s.readU8 (Two.second input s) = ABI.nonDupMarker
  · have hix : Two.ix input s = entryAt s input 2 := by
      rw [entryAt_succ, ← hsecond]; simp only [hnd, ↓reduceIte]; rfl
    have hd := h.batch
    rw [← hix] at hd
    simp only [hnd, ↓reduceIte, SolanaM.bind, dispatchTwo_batch _ _ _ s hd]
  · simp only [hnd, ↓reduceIte]

theorem three (h : BatchInput s input 3) :
    ∃ r t, Served s input 3 r t ∧ entrypoint input s = serve r t := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hsecond : Three.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  have hnot : ¬ Transfer.Spec.FrameOk input s :=
    not_frame_of hser fun hd => absurd hd (h.not_transfer _ (by decide))
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 3 == 3) = true by decide, ↓reduceIte, Transfer.parseFrame_eq, hnot]
  by_cases hc : s.readU8 (Three.second input s) = ABI.nonDupMarker ∧
      s.readU64 (Three.third input s + ABI.accDataLenOffset) ≠ Multisig.size ∧
      (s.readU16 (Three.third input s) = signedNonDupHeader ∨
        s.readU16 (Three.third input s) = unsignedNonDupHeader)
  rotate_left
  · obtain ⟨r, t, hb, heq⟩ := h.general
    refine ⟨r, t, hb, ?_⟩
    simp only [parseThree_none input s hc]
    unfold processSelfTransfer
    simp only [Bind.bind, SolanaM.bind,
      selfFrame_none_of hser fun hd => absurd hd (h.not_transfer _ (by decide))]
    exact heq
  obtain ⟨h2, hms, hheader⟩ := hc
  have hthird : Three.third input s = entryAt s input 2 := by
    rw [entryAt_succ, ← hsecond]; simp only [h2, ↓reduceIte]; rfl
  have h3nd : s.readU8 (Three.third input s) = ABI.nonDupMarker := by
    have hw : (s.readU16 (Three.third input s)).toUInt8 = ABI.nonDupMarker := by
      rcases hheader with hh | hh <;> rw [hh] <;> decide
    exact nondup_of_header s _ hw
  have hix : Three.ix input s = entryAt s input 3 := by
    rw [entryAt_succ, ← hthird]; simp only [h3nd, ↓reduceIte]; rfl
  have hd : s.readU8 ((Three.parsed input s).ix + 8) = Batch.discriminator := by
    show s.readU8 (Three.ix input s + 8) = _; rw [hix]; exact h.batch
  have hl : 1 ≤ s.readU64 (Three.parsed input s).ix := by
    show 1 ≤ s.readU64 (Three.ix input s); rw [hix]; exact h.data
  obtain ⟨r, t, hb, heq⟩ := h.parsed (Three.parsed input s) (Or.inl rfl) hix
    (by simp [Three.parsed])
    (by show Three.first input = _; rw [accountOf_nondup _ _ _ h0]; rfl)
    (by show Three.second input s = _
        rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)])
    (by show Three.third input s = _
        rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3nd)])
    (by omega)
  refine ⟨r, t, hb, ?_⟩
  rcases hheader with hs | hu
  · have hst : Three.Signed input s :=
      ⟨by rw [hnum]; rfl, hnot, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hs, hms⟩
    simp only [Three.parseThree_signed input s hst, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simp only [SolanaM.bind, dispatchThree_batch _ s hd]
    exact heq
  · have hun : Three.Unsigned input s :=
      ⟨by rw [hnum]; rfl, hnot, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hu, hms⟩
    simp only [Three.parseThree_unsigned input s hun, Bool.not_false, ↓reduceIte,
      processThreeUnsigned_batch _ s hl hd]
    exact heq

theorem four (h : BatchInput s input 4) :
    ∃ r t, Served s input 4 r t ∧ entrypoint input s = serve r t := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hnot : ¬ Transfer.Spec.Checked.FrameOk input s :=
    not_checked_frame_of hser fun hd => absurd hd (h.not_transfer _ (by decide))
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 4 == 3) = false by decide, show (UInt64.ofNat 4 == 4) = true by decide,
    Bool.false_eq_true, ↓reduceIte, Transfer.parseCheckedFrame_eq, hnot]
  have hsecond : Four.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  by_cases hc : s.readU8 (Four.second input s) = ABI.nonDupMarker ∧
      s.readU8 (Four.third input s) = ABI.nonDupMarker ∧
      (s.readU16 (Four.fourth input s)).toUInt8 = ABI.nonDupMarker
  rotate_left
  · obtain ⟨r, t, hb, heq⟩ := h.general
    refine ⟨r, t, hb, ?_⟩
    unfold processFour
    simp only [Bind.bind, SolanaM.bind, parseFour_eq, hc, ↓reduceIte]
    unfold processCheckedSelfTransfer
    simp only [Bind.bind, SolanaM.bind,
      checkedSelfFrame_none_of hser fun hd => absurd hd (h.not_transfer _ (by decide))]
    exact heq
  obtain ⟨h2, h3, h4⟩ := hc
  have h4nd := nondup_of_header s _ h4
  have hthird : Four.third input s = entryAt s input 2 := by
    rw [entryAt_succ, ← hsecond]; simp only [h2, ↓reduceIte]; rfl
  have hfourth : Four.fourth input s = entryAt s input 3 := by
    rw [entryAt_succ, ← hthird]; simp only [h3, ↓reduceIte]; rfl
  have hix : Four.ix input s = entryAt s input 4 := by
    rw [entryAt_succ, ← hfourth]; simp only [h4nd, ↓reduceIte]; rfl
  have hd : s.readU8 ((Four.parsed input s).ix + 8) = Batch.discriminator := by
    show s.readU8 (Four.ix input s + 8) = _; rw [hix]; exact h.batch
  have hrest : ¬ (Four.parsed input s).rest = (Four.parsed input s).ix := by
    show ¬ Four.fourth input s = Four.ix input s
    rw [hfourth, hix]
    exact UInt64.ne_of_lt (hser.ascending 3 (by omega))
  rw [processFour_table input s (Four.parsed input s) (s.readU16 (Four.fourth input s))
    (by rw [parseFour_eq]; simp [h2, h3, h4])
    (fun ⟨_, _, hd'⟩ => absurd (hd.symm.trans hd') (by decide)) (by rw [hd]; decide)]
  exact h.parsed _ (Or.inr rfl) hix (by simp [hrest])
    (by show Four.first input = _; rw [accountOf_nondup _ _ _ h0]; rfl)
    (by show Four.second input s = _
        rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)])
    (by show Four.third input s = _
        rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3)])
    (fun _ => by
      show Four.fourth input s = _
      rw [hfourth, accountOf_nondup _ _ _ (by rw [← hfourth]; exact h4nd)])

/-- Whatever its shape, the entrypoint serves it from a table of its accounts. -/
theorem serves (h : BatchInput s input n) :
    ∃ r t, Served s input n r t ∧ entrypoint input s = serve r t := by
  have h1 := h.nonempty
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | hn
  · rw [h.one]; exact h.general
  · rw [h.two]; exact h.general
  · exact h.three
  · exact h.four
  · rw [h.many hn]; exact h.general

end BatchInput

/-- **A batch fails with any of its instructions.** On any input the runtime
    serializes, of up to 255 accounts, whose instruction is a `Batch`, the entrypoint
    runs the batch on a table of the input's accounts, having written nothing outside
    the stack, and the batch fails if an instruction it gets to is refused. -/
theorem entrypoint_batch {s : SvmState} {input : Ptr} {n : Nat} (h : BatchInput s input n) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = Batch.run r.programId (r.accounts + r.count * 8) r.accounts
        (r.ix + 9) t ∧
      ∀ accounts cursor u, Batch.Reaches r.programId (r.accounts + r.count * 8) r.accounts
          (r.ix + 9) t accounts cursor u →
        Refused (Batch.step (Batch.firstRequest r.programId accounts cursor u)
          (Batch.firstState cursor u)) (Batch.firstState cursor u) →
        ∃ e w, entrypoint input s = .err e w := by
  obtain ⟨r, t, hb, heq⟩ := h.serves
  obtain ⟨hixlo, hixno⟩ := h.serialized.above n (Nat.le_refl n)
  have hrun : entrypoint input s =
      Batch.run r.programId (r.accounts + r.count * 8) r.accounts (r.ix + 9) t := by
    rw [heq]
    apply serve_batch
    · rw [hb.ix, readU64_spared hb.spared _ hixlo (by bv_decide)]; exact h.data
    · rw [hb.ix, readU8_spared hb.spared _ (by bv_decide)]; exact h.batch
  refine ⟨r, t, hb, hrun, fun accounts cursor u hr hs => ?_⟩
  rw [hrun]
  exact Batch.run_reaches_refused hr hs

/-- **No approval, no write, in a batch.** An instruction of a batch whose authority
    has not approved, in the state where it runs, of the accounts after it among
    those it is given, fails the batch; the runtime then discards what it wrote. -/
theorem entrypoint_batch_unapproved {s : SvmState} {input : Ptr} {n : Nat}
    (h : BatchInput s input n) :
    ∃ r t, Served s input n r t ∧
      ∀ accounts cursor u index, Batch.Reaches r.programId (r.accounts + r.count * 8)
          r.accounts (r.ix + 9) t accounts cursor u →
        let q := Batch.firstRequest r.programId accounts cursor u
        let v := Batch.firstState cursor u
        authorityIndex (v.readU8 (q.ix + 8)) = some index →
        Unendorsed v (v.readU64 (q.accounts + index * 8))
          (Authority.candidates v (q.accounts + (index + 1) * 8) (q.count - (index + 1)).toNat) →
        (actsOnOwnerless (v.readU8 (q.ix + 8)) → ¬ Ownerless (q.accountAt v 0) v) →
        ∃ e w, entrypoint input s = .err e w := by
  obtain ⟨r, t, hb, _, hfails⟩ := entrypoint_batch h
  exact ⟨r, t, hb, fun accounts cursor u index hr hindex hun howned =>
    hfails accounts cursor u hr (Batch.step_refused _ _ index hindex
      (Request.refuses_unendorsed _ _ index hun) howned)⟩

/-! ## A multisig authority -/

/-- Such an input whose instruction's authority is `Multisig`-sized, and whose
    program id, which follows the data, lies above the stack too. -/
structure MultisigInput (s : SvmState) (input : Ptr) (n : Nat) (index : UInt64) : Prop
    extends Shaped s input n where
  names    : authorityIndex (s.readU8 (entryAt s input n + 8)) = some index
  present  : index.toNat < n
  multisig : s.readU64 (accountOf s input index.toNat + ABI.accDataLenOffset) = Multisig.size
  program  : Above s.stackSp (entryAt s input n + s.readU64 (entryAt s input n) + 8)

/-- A `Multisig`-sized account has not approved, as the inline paths ask it. -/
theorem hasApproved_multisig (a : AccountView) (s : SvmState)
    (h : s.readU64 (a + ABI.accDataLenOffset) = Multisig.size) : hasApproved a s = .ok false s := by
  unfold hasApproved
  by_cases hh : s.readU16 a = signedNonDupHeader <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU16, rawLoadU16, AccountView.dataLen,
    rawLoadU64, ABI.accDupOffset, hh, h]

theorem dispatchTwo_multisig (first second ix : Ptr) (s : SvmState)
    (hd : s.readU8 (ix + 8) = Revoke.discriminator ∨
      s.readU8 (ix + 8) = SetAuthority.discriminator)
    (h : s.readU64 (second + ABI.accDataLenOffset) = Multisig.size) :
    dispatchTwo first second ix s = .ok none s := by
  unfold dispatchTwo discriminatorByte
  rcases hd with hd | hd <;>
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU64, rawLoadU8,
    rawLoadU64, hd, hasApproved_multisig _ _ h, ite_run]

theorem processThreeUnsigned_second (p : Parsed) (s : SvmState)
    (hd : s.readU8 (p.ix + 8) = Revoke.discriminator ∨
      s.readU8 (p.ix + 8) = SetAuthority.discriminator) :
    processThreeUnsigned p s = dispatchParsed p s := by
  have hne : s.readU8 (p.ix + 8) ≠ CloseAccount.discriminator ∧
      s.readU8 (p.ix + 8) ≠ Burn.discriminator ∧
      s.readU8 (p.ix + 8) ≠ InitializeAccount.discriminator2 := by
    rcases hd with hd | hd <;> rw [hd] <;> decide
  have h255 : (255 : UInt8) ≠ CloseAccount.discriminator ∧ (255 : UInt8) ≠ Burn.discriminator ∧
      (255 : UInt8) ≠ InitializeAccount.discriminator2 := by decide
  unfold processThreeUnsigned discriminatorAt
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64, rawLoadU8, loadU64,
    loadU8, UInt64.add_zero, ite_run]
  by_cases hl : s.readU64 p.ix ≥ 1
  · simp only [hl, ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, hne.1, hne.2.1,
      hne.2.2, false_and]
  · simp only [hl, ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, h255.1, h255.2.1,
      h255.2.2, false_and]

namespace MultisigInput

variable {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}

/-- The authority of a transfer of either kind, when that is the instruction, is the
    multisig. -/
theorem transfer_multisig (h : MultisigInput s input n index) (d : UInt8) (k : UInt64)
    (hk : authorityIndex d = some k) (hd : s.readU8 (entryAt s input n + 8) = d) :
    s.readU64 (accountOf s input k.toNat + ABI.accDataLenOffset) = Multisig.size := by
  have hidx := h.names
  rw [hd, hk] at hidx
  cases hidx
  exact h.multisig

theorem two (h : MultisigInput s input 2 index) :
    ∃ r t, Served s input 2 r t ∧ entrypoint input s = serve r t := by
  obtain ⟨r, t, hb, heq⟩ := h.general
  refine ⟨r, t, hb, ?_⟩
  have h0 := entryAt_zero_nondup h.serialized (by omega)
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, h.numAccounts,
    show (UInt64.ofNat 2 == 3) = false by decide, show (UInt64.ofNat 2 == 4) = false by decide,
    show (UInt64.ofNat 2 == 2) = true by decide, Bool.false_eq_true, ↓reduceIte, parseTwo_eq]
  have hsecond : Two.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  by_cases hnd : s.readU8 (Two.second input s) = ABI.nonDupMarker
  · have hix : Two.ix input s = entryAt s input 2 := by
      rw [entryAt_succ, ← hsecond]; simp only [hnd, ↓reduceIte]; rfl
    have hone : index = 1 := by
      have := authorityIndex_pos h.names; have := h.present
      rw [← UInt64.ofNat_toNat (x := index), show index.toNat = 1 by omega]; rfl
    have hd := h.names
    rw [hone, ← hix] at hd
    have hms := h.multisig
    rw [hone, show (1 : UInt64).toNat = 1 from rfl,
      accountOf_nondup _ _ _ (by rw [← hsecond]; exact hnd), ← hsecond] at hms
    simp only [hnd, ↓reduceIte, SolanaM.bind,
      dispatchTwo_multisig _ _ _ s (authorityIndex_one hd) hms]
    exact heq
  · simp only [hnd, ↓reduceIte]
    exact heq

theorem three (h : MultisigInput s input 3 index) :
    ∃ r t, Served s input 3 r t ∧ entrypoint input s = serve r t := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hsecond : Three.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  have hT : s.readU8 (entryAt s input 3 + 8) = Transfer.discriminator →
      s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) = Multisig.size :=
    fun hd => Or.inr (h.transfer_multisig _ 2 (by decide) hd)
  have hnot : ¬ Transfer.Spec.FrameOk input s := not_frame_of hser hT
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 3 == 3) = true by decide, ↓reduceIte, Transfer.parseFrame_eq, hnot]
  by_cases hc : s.readU8 (Three.second input s) = ABI.nonDupMarker ∧
      s.readU64 (Three.third input s + ABI.accDataLenOffset) ≠ Multisig.size ∧
      (s.readU16 (Three.third input s) = signedNonDupHeader ∨
        s.readU16 (Three.third input s) = unsignedNonDupHeader)
  rotate_left
  · obtain ⟨r, t, hb, heq⟩ := h.general
    refine ⟨r, t, hb, ?_⟩
    simp only [parseThree_none input s hc]
    unfold processSelfTransfer
    simp only [Bind.bind, SolanaM.bind, selfFrame_none_of hser hT]
    exact heq
  obtain ⟨h2, hms, hheader⟩ := hc
  have hthird : Three.third input s = entryAt s input 2 := by
    rw [entryAt_succ, ← hsecond]; simp only [h2, ↓reduceIte]; rfl
  have h3nd : s.readU8 (Three.third input s) = ABI.nonDupMarker := by
    have hw : (s.readU16 (Three.third input s)).toUInt8 = ABI.nonDupMarker := by
      rcases hheader with hh | hh <;> rw [hh] <;> decide
    exact nondup_of_header s _ hw
  have hix : Three.ix input s = entryAt s input 3 := by
    rw [entryAt_succ, ← hthird]; simp only [h3nd, ↓reduceIte]; rfl
  have hacc2 : accountOf s input 2 = Three.third input s := by
    rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3nd)]
  -- The third is not a multisig, so the authority is the second.
  have hone : index = 1 := by
    have := h.present
    rcases authorityIndex_cases h.names with rfl | rfl | rfl
    · rfl
    · have := h.multisig
      rw [show (2 : UInt64).toNat = 2 from rfl, hacc2] at this
      exact absurd this hms
    · exact absurd this (by decide)
  have hd : s.readU8 ((Three.parsed input s).ix + 8) = Revoke.discriminator ∨
      s.readU8 ((Three.parsed input s).ix + 8) = SetAuthority.discriminator := by
    apply authorityIndex_one
    show authorityIndex (s.readU8 (Three.ix input s + 8)) = some 1
    rw [hix, ← hone]; exact h.names
  obtain ⟨r, t, hb, heq⟩ := h.parsed (Three.parsed input s) (Or.inl rfl) hix
    (by simp [Three.parsed])
    (by show Three.first input = _; rw [accountOf_nondup _ _ _ h0]; rfl)
    (by show Three.second input s = _
        rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)])
    (by show Three.third input s = _; rw [hacc2])
    (by omega)
  refine ⟨r, t, hb, ?_⟩
  rcases hheader with hs | hu
  · have hst : Three.Signed input s :=
      ⟨by rw [hnum]; rfl, hnot, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hs, hms⟩
    simp only [Three.parseThree_signed input s hst, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    simp only [SolanaM.bind, dispatchThree_second _ s hd]
    exact heq
  · have hun : Three.Unsigned input s :=
      ⟨by rw [hnum]; rfl, hnot, by simpa [ABI.accDupOffset] using h2,
        by simpa [ABI.accDupOffset] using hu, hms⟩
    simp only [Three.parseThree_unsigned input s hun, Bool.not_false, ↓reduceIte,
      processThreeUnsigned_second _ s hd]
    exact heq

theorem four (h : MultisigInput s input 4 index) :
    ∃ r t, Served s input 4 r t ∧ entrypoint input s = serve r t := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hT : s.readU8 (entryAt s input 4 + 8) = Transfer.checkedDiscriminator →
      s.readU8 (accountOf s input 3 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 3 + ABI.accDataLenOffset) = Multisig.size :=
    fun hd => Or.inr (h.transfer_multisig _ 3 (by decide) hd)
  have hnot : ¬ Transfer.Spec.Checked.FrameOk input s := not_checked_frame_of hser hT
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 4 == 3) = false by decide, show (UInt64.ofNat 4 == 4) = true by decide,
    Bool.false_eq_true, ↓reduceIte, Transfer.parseCheckedFrame_eq, hnot]
  have hsecond : Four.second input s = entryAt s input 1 := by
    rw [entryAt_succ]; simp only [h0, ↓reduceIte]; rfl
  by_cases hc : s.readU8 (Four.second input s) = ABI.nonDupMarker ∧
      s.readU8 (Four.third input s) = ABI.nonDupMarker ∧
      (s.readU16 (Four.fourth input s)).toUInt8 = ABI.nonDupMarker
  rotate_left
  · obtain ⟨r, t, hb, heq⟩ := h.general
    refine ⟨r, t, hb, ?_⟩
    unfold processFour
    simp only [Bind.bind, SolanaM.bind, parseFour_eq, hc, ↓reduceIte]
    unfold processCheckedSelfTransfer
    simp only [Bind.bind, SolanaM.bind, checkedSelfFrame_none_of hser hT]
    exact heq
  obtain ⟨h2, h3, h4⟩ := hc
  have h4nd := nondup_of_header s _ h4
  have hthird : Four.third input s = entryAt s input 2 := by
    rw [entryAt_succ, ← hsecond]; simp only [h2, ↓reduceIte]; rfl
  have hfourth : Four.fourth input s = entryAt s input 3 := by
    rw [entryAt_succ, ← hthird]; simp only [h3, ↓reduceIte]; rfl
  have hix : Four.ix input s = entryAt s input 4 := by
    rw [entryAt_succ, ← hfourth]; simp only [h4nd, ↓reduceIte]; rfl
  have hacc3 : accountOf s input 3 = Four.fourth input s := by
    rw [hfourth, accountOf_nondup _ _ _ (by rw [← hfourth]; exact h4nd)]
  have hrest : ¬ (Four.parsed input s).rest = (Four.parsed input s).ix := by
    show ¬ Four.fourth input s = Four.ix input s
    rw [hfourth, hix]
    exact UInt64.ne_of_lt (hser.ascending 3 (by omega))
  have hdisc : s.readU8 ((Four.parsed input s).ix + 8) = s.readU8 (entryAt s input 4 + 8) := by
    show s.readU8 (Four.ix input s + 8) = _; rw [hix]
  rw [processFour_table input s (Four.parsed input s) (s.readU16 (Four.fourth input s))
    (by rw [parseFour_eq]; simp [h2, h3, h4])
    (fun ⟨_, hm, hd'⟩ => by
      have := h.transfer_multisig Approve.checkedDiscriminator 3 (by decide)
        (by rw [← hdisc]; exact hd')
      rw [show (3 : UInt64).toNat = 3 from rfl, hacc3] at this
      exact hm this)
    (by
      intro hd'
      have hidx := h.names
      rw [← hdisc, hd', show authorityIndex InitializeAccount.discriminator = none by decide]
        at hidx
      cases hidx)]
  exact h.parsed _ (Or.inr rfl) hix (by simp [hrest])
    (by show Four.first input = _; rw [accountOf_nondup _ _ _ h0]; rfl)
    (by show Four.second input s = _
        rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)])
    (by show Four.third input s = _
        rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3)])
    (fun _ => by show Four.fourth input s = _; rw [hacc3])

/-- Whatever its shape, the entrypoint serves it from a table of its accounts: no
    inline path takes a multisig. -/
theorem serves (h : MultisigInput s input n index) :
    ∃ r t, Served s input n r t ∧ entrypoint input s = serve r t := by
  have := authorityIndex_pos h.names
  have := h.present
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | hn
  · exact h.two
  · exact h.three
  · exact h.four
  · rw [h.many hn]; exact h.general

end MultisigInput

/-- **A multisig that has approved counts as a signature.** On any input the runtime
    serializes, of up to 255 accounts, whose instruction's authority is a multisig
    the program owns, with enough of its signers among the accounts after it and
    none of them there unsigned, the entrypoint serves the request from a table of
    the input's accounts, having written nothing outside the stack, and the verdict
    on the authority is `0`: what an authority that signed gets. -/
theorem entrypoint_multisig {s : SvmState} {input : Ptr} {n : Nat} {index : UInt64}
    (h : MultisigInput s input n index)
    (hend : Endorsed s (accountOf s input index.toNat)
      (entryAt s input n + s.readU64 (entryAt s input n) + 8) (accountsAfter s input n index)) :
    ∃ r t, Served s input n r t ∧ entrypoint input s = serve r t ∧
      r.verdict index t = .ok 0 t := by
  obtain ⟨r, t, hb, heq⟩ := h.serves
  refine ⟨r, t, hb, heq, Request.verdict_endorsed r t index ?_⟩
  have hsmall : index ≤ 3 := by
    rcases authorityIndex_cases h.names with rfl | rfl | rfl <;> decide
  have hslot : r.accounts + index * 8 = slotAt r.accounts index.toNat := by
    unfold slotAt; rw [UInt64.ofNat_toNat, UInt64.mul_comm]
  rw [hslot, hb.slots _ h.present, hb.count,
    candidates_after s t input r.accounts n index h.small h.present hsmall hb.slots, hb.programId]
  exact hend.spared hb.spared (accountOf_above s input n _ h.serialized _ h.present) h.program
    (accountsAfter_above h.serialized index)

end LeanToken
