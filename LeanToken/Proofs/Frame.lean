import LeanToken.Proofs.General
import LeanToken.Proofs.Unsigned
import Std.Tactic.BVDecide

/-
  The general path keeps a table of accounts on the stack. What it writes there
  is not a write to any account: the theorems below say that memory outside the
  table is left as it was, and that what the instruction reads from the input
  comes out the same either side of the table being written.
-/

open LeanSVM

namespace LeanToken

open Layout

/-! ## Memory outside a region -/

/-- `t` holds what `s` held at every address outside `[lo, hi)`. -/
def Spared (lo hi : UInt64) (s t : SvmState) : Prop :=
  ∀ a, (a < lo ∨ hi ≤ a) → t.mem a = s.mem a

theorem Spared.refl (lo hi : UInt64) (s : SvmState) : Spared lo hi s s := fun _ _ => rfl

theorem Spared.trans {lo hi : UInt64} {s t u : SvmState} (h₁ : Spared lo hi s t)
    (h₂ : Spared lo hi t u) : Spared lo hi s u :=
  fun a ha => (h₂ a ha).trans (h₁ a ha)

/-- Writing a word inside the region spares what is outside it. -/
theorem Spared.writeU64 {lo hi : UInt64} (s : SvmState) (a v : UInt64)
    (hlo : lo ≤ a) (hhi : a + 8 ≤ hi) (hno : a ≤ 0xFFFFFFFFFFFFFFF7) :
    Spared lo hi s (s.writeU64 a v) := by
  intro x hx
  have hout : x < a ∨ a + 8 ≤ x := by
    rcases hx with hx | hx
    · left; bv_decide
    · right; bv_decide
  exact SvmState.mem_writeU64_outside s a x v hno hout

/-- The address lies above the region, with room for the fields read from it. -/
def Above (hi a : UInt64) : Prop := hi ≤ a ∧ a ≤ 0xFFFFFFFFFFFF0000

theorem readU8_spared {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t) (a : UInt64)
    (ha : hi ≤ a) : t.readU8 a = s.readU8 a := h a (Or.inr ha)

theorem readU64_spared {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t) (a : UInt64)
    (ha : hi ≤ a) (hno : a ≤ 0xFFFFFFFFFFFFFFF7) : t.readU64 a = s.readU64 a := by
  have m : ∀ x, hi ≤ x → t.mem x = s.mem x := fun x hx => h x (Or.inr hx)
  unfold SvmState.readU64 SvmState.readU32
  rw [m a ha, m (a + 1) (by bv_decide), m (a + 2) (by bv_decide), m (a + 3) (by bv_decide),
    m (a + 4) (by bv_decide), m (a + 4 + 1) (by bv_decide), m (a + 4 + 2) (by bv_decide),
    m (a + 4 + 3) (by bv_decide)]

theorem readU16_spared {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t) (a : UInt64)
    (ha : hi ≤ a) (hno : a ≤ 0xFFFFFFFFFFFFFFF7) : t.readU16 a = s.readU16 a := by
  have m : ∀ x, hi ≤ x → t.mem x = s.mem x := fun x hx => h x (Or.inr hx)
  unfold SvmState.readU16
  rw [m a ha, m (a + 1) (by bv_decide)]

/-- An account above the region is ownerless in one state if it is in the other. -/
theorem ownerless_spared {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t)
    (acc : AccountView) (ha : Above hi acc) : Ownerless acc t ↔ Ownerless acc s := by
  obtain ⟨ha, hno⟩ := ha
  unfold Ownerless IsIncinerator KeyIs fieldPtr
  rw [readU64_spared h _ (by bv_decide) (by bv_decide),
    readU64_spared h (acc + (ABI.accDataOffset + TokenAccount.owner) + 8) (by bv_decide)
      (by bv_decide),
    readU64_spared h (acc + (ABI.accDataOffset + TokenAccount.owner) + 16) (by bv_decide)
      (by bv_decide),
    readU64_spared h (acc + (ABI.accDataOffset + TokenAccount.owner) + 24) (by bv_decide)
      (by bv_decide)]

theorem readU8_spared_below {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t)
    (a : UInt64) (ha : a < lo) : t.readU8 a = s.readU8 a := h a (Or.inl ha)

theorem readU64_spared_below {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t)
    (a : UInt64) (ha : a + 8 ≤ lo) (hno : a ≤ 0xFFFFFFFFFFFFFFF7) :
    t.readU64 a = s.readU64 a := by
  have m : ∀ x, x < lo → t.mem x = s.mem x := fun x hx => h x (Or.inl hx)
  unfold SvmState.readU64 SvmState.readU32
  rw [m a (by bv_decide), m (a + 1) (by bv_decide), m (a + 2) (by bv_decide),
    m (a + 3) (by bv_decide), m (a + 4) (by bv_decide), m (a + 4 + 1) (by bv_decide),
    m (a + 4 + 2) (by bv_decide), m (a + 4 + 3) (by bv_decide)]

/-- An account well below the region is ownerless in one state if it is in the other. -/
theorem ownerless_spared_below {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t)
    (acc : AccountView) (ha : acc + 0x100 ≤ lo) (hno : acc ≤ 0xFFFFFFFFFFFF0000) :
    Ownerless acc t ↔ Ownerless acc s := by
  unfold Ownerless IsIncinerator KeyIs fieldPtr
  rw [readU64_spared_below h _ (by bv_decide) (by bv_decide),
    readU64_spared_below h (acc + (ABI.accDataOffset + TokenAccount.owner) + 8) (by bv_decide)
      (by bv_decide),
    readU64_spared_below h (acc + (ABI.accDataOffset + TokenAccount.owner) + 16) (by bv_decide)
      (by bv_decide),
    readU64_spared_below h (acc + (ABI.accDataOffset + TokenAccount.owner) + 24) (by bv_decide)
      (by bv_decide)]

/-- A step that failed, having written nothing outside `[lo, hi)`. -/
def RefusedSparing {α : Type} (lo hi : UInt64) (r : SvmStep α) (s : SvmState) : Prop :=
  match r with
  | .ok _ _ => False
  | .err _ t => Spared lo hi s t

theorem Refused.sparing {α : Type} {r : SvmStep α} {s t : SvmState} {lo hi : UInt64}
    (hr : Refused r t) (h : Spared lo hi s t) : RefusedSparing lo hi r s := by
  unfold Refused at hr
  unfold RefusedSparing
  split at hr
  · exact hr
  · rename_i t'; subst hr; exact h

theorem Refused.weaken {α : Type} {r : SvmStep α} {s : SvmState} (lo hi : UInt64)
    (hr : Refused r s) : RefusedSparing lo hi r s := hr.sparing (Spared.refl lo hi s)

/-! ## Serving a request -/

/-- A request served outside a batch, for an instruction whose authority's verdict
    is an error, is refused, having written nothing. -/
theorem serve_refused (r : Request) (t : SvmState) (index : UInt64)
    (hindex : authorityIndex (t.readU8 (r.ix + 8)) = some index)
    (h : r.Refuses t index)
    (howned : actsOnOwnerless (t.readU8 (r.ix + 8)) → ¬ Ownerless (r.accountAt t 0) t) :
    Refused (serve r t) t := by
  have hbatch : t.readU8 (r.ix + 8) ≠ Batch.discriminator := by
    intro heq; rw [heq] at hindex; simp +decide [authorityIndex] at hindex
  unfold serve Request.requireData
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, loadU64, loadU8, rawLoadU64, rawLoadU8,
    UInt64.add_zero]
  by_cases hlen : t.readU64 r.ix ≥ 1
  · have hb : (t.readU8 (r.ix + 8) == Batch.discriminator) = false := by
      simpa using hbatch
    simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure, hb, Bool.false_eq_true]
    exact dispatch_refused r t index hindex h howned
  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- A request served outside a batch from a table the path has just written, for an
    instruction whose authority is an ordinary account that did not sign, is
    refused, having written nothing outside the table. What the instruction reads
    from the input is the same as before the table was written. -/
theorem serve_table_refused (r : Request) (s t : SvmState) (lo hi index : UInt64)
    (hspared : Spared lo hi s t) (hix : Above hi r.ix)
    (hindex : authorityIndex (s.readU8 (r.ix + 8)) = some index)
    (hauth : Above hi (r.accountAt t index))
    (hsize : s.readU64 (r.accountAt t index + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : s.readU8 (r.accountAt t index + ABI.accIsSignerOffset) = 0)
    (hfirst : Above hi (r.accountAt t 0))
    (howned : actsOnOwnerless (s.readU8 (r.ix + 8)) → ¬ Ownerless (r.accountAt t 0) s) :
    RefusedSparing lo hi (serve r t) s := by
  obtain ⟨hix, hixno⟩ := hix
  obtain ⟨hauth, hauthno⟩ := hauth
  have hdisc : t.readU8 (r.ix + 8) = s.readU8 (r.ix + 8) :=
    readU8_spared hspared _ (by bv_decide)
  refine Refused.sparing (serve_refused r t index (by rw [hdisc]; exact hindex) ?_ ?_) hspared
  · apply Request.refuses_unsigned
    · rw [readU64_spared hspared _ (by bv_decide) (by bv_decide)]; exact hsize
    · rw [readU8_spared hspared _ (by bv_decide)]; exact hunsigned
  · intro hacts
    rw [ownerless_spared hspared _ hfirst]
    exact howned (by rw [← hdisc]; exact hacts)

/-! ## A table of the accounts already located -/

/-- The account a parsed input has at `index` among its first four. -/
def Parsed.slot (p : Parsed) (index : UInt64) : AccountView :=
  if index = 0 then p.first else if index = 1 then p.second
  else if index = 2 then p.third else p.rest

theorem authorityIndex_cases {d : UInt8} {index : UInt64} (h : authorityIndex d = some index) :
    index = 1 ∨ index = 2 ∨ index = 3 := by
  unfold authorityIndex at h
  by_cases h0 : d = Transfer.discriminator
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h0, ↓reduceIte] at h
  by_cases h1 : d = Approve.discriminator
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : d = Revoke.discriminator
  · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : d = SetAuthority.discriminator
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : d = MintTo.discriminator
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : d = Burn.discriminator
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h5, ↓reduceIte] at h
  by_cases h6 : d = CloseAccount.discriminator
  · simp only [h6, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h6, ↓reduceIte] at h
  by_cases h7 : d = ToggleState.freezeDiscriminator
  · simp only [h7, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h7, ↓reduceIte] at h
  by_cases h8 : d = ToggleState.thawDiscriminator
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h8, ↓reduceIte] at h
  by_cases h9 : d = Transfer.checkedDiscriminator
  · simp only [h9, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h9, ↓reduceIte] at h
  by_cases h10 : d = Approve.checkedDiscriminator
  · simp only [h10, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h10, ↓reduceIte] at h
  by_cases h11 : d = MintTo.checkedDiscriminator
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : d = Burn.checkedDiscriminator
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : d = UnwrapLamports.discriminator
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h; subst h; decide
  simp only [h13, ↓reduceIte] at h
  cases h

/-- A table of four words reads back what was written to it. -/
theorem table4_read (x : SvmState) (tb a b c d : UInt64) (htb : tb ≤ 0xFFFFFFFFFFFFFFD7) :
    let t := (((x.writeU64 tb a).writeU64 (tb + 8) b).writeU64 (tb + 16) c).writeU64 (tb + 24) d
    t.readU64 tb = a ∧ t.readU64 (tb + 8) = b ∧ t.readU64 (tb + 16) = c ∧
      t.readU64 (tb + 24) = d := by
  have d1 := fun (y : SvmState) (u v w : UInt64) (hu : u + 8 ≤ v ∨ v + 8 ≤ u)
    (hu' : u ≤ 0xFFFFFFFFFFFFFFF7) (hv' : v ≤ 0xFFFFFFFFFFFFFFF7) =>
    SvmState.readU64_writeU64_disjoint y u v w hu hu' hv'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d1 _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      d1 _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      d1 _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide), SvmState.readU64_writeU64_same]
  · rw [d1 _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      d1 _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide), SvmState.readU64_writeU64_same]
  · rw [d1 _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide), SvmState.readU64_writeU64_same]
  · rw [SvmState.readU64_writeU64_same]

/-- When `dispatchParsed` serves three or four accounts already located, an
    instruction whose authority is an ordinary account that did not sign is refused,
    having written nothing outside its table on the stack. The stack lies below the
    input, as the runtime lays them out. -/
theorem dispatchParsed_refused (p : Parsed) (s : SvmState) (index : UInt64)
    (hsp : 32 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hfirst : Above s.stackSp p.first) (hsecond : Above s.stackSp p.second)
    (hthird : Above s.stackSp p.third) (hrest : Above s.stackSp p.rest)
    (hix : Above s.stackSp p.ix)
    (hindex : authorityIndex (s.readU8 (p.ix + 8)) = some index)
    (hsize : s.readU64 (p.slot index + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : s.readU8 (p.slot index + ABI.accIsSignerOffset) = 0)
    (howned : actsOnOwnerless (s.readU8 (p.ix + 8)) → ¬ Ownerless p.first s) :
    RefusedSparing (s.stackSp - 32) s.stackSp (dispatchParsed p s) s := by
  have hal : (32 + 7 &&& 18446744073709551608 : UInt64) = 32 := by decide
  have hlo : s.stackSp - 32 ≤ 0xFFFFFFFFFFFFFFD7 := by bv_decide
  unfold dispatchParsed stackAlloc rawStackAlloc Parsed.programId programIdAfter
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, storeU64, rawStoreU64, loadU64,
    rawLoadU64, UInt64.add_zero, hal]
  obtain ⟨r0, r1, r2, r3⟩ := table4_read
    { mem := s.mem, logs := s.logs, stackSp := s.stackSp - 32, slot := s.slot,
      epochStartTimestamp := s.epochStartTimestamp, epoch := s.epoch,
      leaderScheduleEpoch := s.leaderScheduleEpoch, unixTimestamp := s.unixTimestamp,
      rentLamportsPerByte := s.rentLamportsPerByte,
      rentExemptionThreshold := s.rentExemptionThreshold, rentBurnPercent := s.rentBurnPercent,
      returnData := s.returnData, cpiHandler := s.cpiHandler }
    (s.stackSp - 32) p.first p.second p.third p.rest hlo
  have hw : ∀ (u : SvmState) (k v : UInt64), k ≤ 24 →
      Spared (s.stackSp - 32) s.stackSp u (u.writeU64 (s.stackSp - 32 + k) v) := by
    intro u k v hk
    exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
  have hw0 : ∀ (u : SvmState) (v : UInt64),
      Spared (s.stackSp - 32) s.stackSp u (u.writeU64 (s.stackSp - 32) v) := by
    intro u v
    exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
  refine serve_table_refused _ s _ (s.stackSp - 32) s.stackSp index ?_ hix hindex ?_ ?_ ?_ ?_ ?_
  · refine Spared.trans ?_ (hw _ 24 _ (by decide))
    refine Spared.trans ?_ (hw _ 16 _ (by decide))
    refine Spared.trans ?_ (hw _ 8 _ (by decide))
    refine Spared.trans ?_ (hw0 _ _)
    intro _ _; rfl
  all_goals simp only [Request.accountAt, show (0 : UInt64) * 8 = 0 from rfl, UInt64.add_zero, r0]
  all_goals first
    | exact hfirst
    | exact howned
    | (rcases authorityIndex_cases hindex with rfl | rfl | rfl <;>
        simp only [show (1 : UInt64) * 8 = 8 from rfl, show (2 : UInt64) * 8 = 16 from rfl,
          show (3 : UInt64) * 8 = 24 from rfl, r1, r2, r3] <;>
        simpa [Parsed.slot] using ‹_›)

/-! ## The entrypoint on three accounts -/

/-- On three distinct accounts whose third did not sign and is not a multisig, the
    entrypoint refuses every instruction whose authority is that third account,
    having written nothing outside a table on the stack. -/
theorem entrypoint_three_unsigned (input : Ptr) (s : SvmState) (h : Three.Unsigned input s)
    (hindex : authorityIndex (s.readU8 (Three.ix input s + 8)) = some 2)
    (hsp : 32 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hfirst : Above s.stackSp (Three.first input))
    (hsecond : Above s.stackSp (Three.second input s))
    (hthird : Above s.stackSp (Three.third input s))
    (hix : Above s.stackSp (Three.ix input s))
    (howned : actsOnOwnerless (s.readU8 (Three.ix input s + 8)) →
      ¬ Ownerless (Three.first input) s) :
    RefusedSparing (s.stackSp - 32) s.stackSp (entrypoint input s) s := by
  have hsigner := h.signerFlag
  have hms := h.notMultisig
  have hdp := dispatchParsed_refused (Three.parsed input s) s 2 hsp hstack hfirst hsecond hthird
    hix hix hindex hms hsigner howned
  unfold entrypoint processThreeUnsigned discriminatorAt closeAccount burn
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts, rawLoadU64,
    rawLoadU8, loadU64, loadU8, h.threeAccounts, beq_self_eq_true,
    Transfer.parseFrame_eq, h.notTransfer, Three.parseThree_unsigned input s h, Three.parsed,
    Parsed.amount, Bool.not_false, ↓reduceIte, UInt64.add_zero, ite_run]
  simp only [Three.parsed] at hdp
  have hinit : s.readU8 (Three.ix input s + 8) ≠ InitializeAccount.discriminator2 := by
    intro heq; rw [heq] at hindex; simp +decide at hindex
  by_cases hlen : s.readU64 (Three.ix input s) ≥ 1
  · simp only [hlen, ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hclose : s.readU8 (Three.ix input s + 8) = CloseAccount.discriminator
    · simp only [hclose, ↓reduceIte]
      refine Refused.weaken _ _ (CloseAccount.process_unapproved _ s ?_ ?_)
      · exact howned (by unfold actsOnOwnerless; rw [hclose]; decide)
      · exact hsigner
    by_cases hburn : s.readU8 (Three.ix input s + 8) = Burn.discriminator ∧
        s.readU64 (Three.ix input s) ≥ 9
    · simp only [hburn, and_self, ↓reduceIte,
        show Burn.discriminator ≠ CloseAccount.discriminator by decide]
      refine Refused.weaken _ _ (Burn.process_unapproved _ _ s ?_ ?_)
      · exact howned (by unfold actsOnOwnerless; rw [hburn.1]; decide)
      · exact hsigner
    simp only [hclose, hburn, hinit, false_and, ↓reduceIte]
    exact hdp
  · have h255 : (255 : UInt8) ≠ CloseAccount.discriminator ∧
        (255 : UInt8) ≠ Burn.discriminator ∧
        (255 : UInt8) ≠ InitializeAccount.discriminator2 := by decide
    simp only [hlen, ↓reduceIte, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, h255.1,
      h255.2.1, h255.2.2, false_and]
    exact hdp

end LeanToken
