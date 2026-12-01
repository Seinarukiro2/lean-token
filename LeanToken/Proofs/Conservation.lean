import LeanToken.Proofs.TransferChecked
import LeanToken.Proofs.Burn
import LeanToken.Proofs.Frame

/-
  Conservation. A transfer that succeeds leaves the sum of the two balances as it
  was, and the sum of their lamports; a burn takes the same amount off the balance
  and off the supply. Whoever authorized it: charging a delegate touches neither.
-/

open LeanSVM

namespace LeanToken

/-- Writing a byte inside the region spares what is outside it. -/
theorem Spared.writeU8 {lo hi : UInt64} (s : SvmState) (a : UInt64) (v : UInt8)
    (hlo : lo ≤ a) (hhi : a < hi) : Spared lo hi s (s.writeU8 a v) := by
  intro x hx
  unfold SvmState.writeU8
  have : (x == a) = false := by
    rw [beq_eq_false_iff_ne]; rcases hx with hx | hx <;> bv_decide
  simp [this]

theorem readU64_spared_outside {lo hi : UInt64} {s t : SvmState} (h : Spared lo hi s t)
    (a : UInt64) (ha : a + 8 ≤ lo ∨ hi ≤ a) (hno : a ≤ 0xFFFFFFFFFFFFFFF7) :
    t.readU64 a = s.readU64 a := by
  rcases ha with ha | ha
  · exact readU64_spared_below h a ha hno
  · exact readU64_spared h a ha hno

/-- Two accounts far enough apart that their headers and token fields do not meet,
    and with room above them in the address space. -/
def Apart (src dst : AccountView) : Prop :=
  src ≤ 0xFFFFFFFFFFFFF000 ∧ dst ≤ 0xFFFFFFFFFFFFF000 ∧ (src + 0x100 ≤ dst ∨ dst + 0x100 ≤ src)

namespace Transfer

open Layout Spec

/-- Charging a delegate writes only its allowance and its tag, in the source. -/
theorem spent_spared (src : AccountView) (amount : UInt64) (s : SvmState)
    (hsrc : src ≤ 0xFFFFFFFFFFFFF000) :
    Spared (src + 160) (src + 217) s (spent src amount s) := by
  have hw : Spared (src + 160) (src + 217) s
      (s.writeU64 (fieldPtr src TokenAccount.delegatedAmount + 0) (allowance src s - amount)) :=
    Spared.writeU64 _ _ _ (by unfold fieldPtr; bv_decide) (by unfold fieldPtr; bv_decide)
      (by unfold fieldPtr; bv_decide)
  unfold spent
  split
  · exact hw.trans (Spared.writeU8 _ _ _ (by unfold fieldPtr; bv_decide)
      (by unfold fieldPtr; bv_decide))
  · exact hw

/-- **Charging a delegate moves no tokens and no lamports.** -/
theorem spent_reads (src dst : AccountView) (amount : UInt64) (s : SvmState)
    (h : Apart src dst) :
    balance src (spent src amount s) = balance src s ∧
    balance dst (spent src amount s) = balance dst s ∧
    lamports src (spent src amount s) = lamports src s ∧
    lamports dst (spent src amount s) = lamports dst s := by
  obtain ⟨hs, hd, hsd⟩ := h
  have hsp := spent_spared src amount s hs
  unfold balance balancePtr lamports lamportsPtr fieldPtr
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  exact readU64_spared_outside hsp _ (by bv_decide) (by bv_decide)

/-- Setting the two balances leaves the lamports. -/
theorem balances_written (src dst : AccountView) (t : SvmState) (x y : UInt64)
    (h : Apart src dst) :
    let m := (t.writeU64 (balancePtr src) x).writeU64 (balancePtr dst) y
    balance src m = x ∧ balance dst m = y ∧
    lamports src m = lamports src t ∧ lamports dst m = lamports dst t := by
  obtain ⟨hs, hd, hsd⟩ := h
  intro m
  unfold m balance balancePtr lamports lamportsPtr fieldPtr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_same]
  · rw [SvmState.readU64_writeU64_same]
  all_goals
    rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)]

/-- Setting the two lamport balances leaves the token balances. -/
theorem lamports_written (src dst : AccountView) (t : SvmState) (x y : UInt64)
    (h : Apart src dst) :
    let m := (t.writeU64 (lamportsPtr src) x).writeU64 (lamportsPtr dst) y
    lamports src m = x ∧ lamports dst m = y ∧
    balance src m = balance src t ∧ balance dst m = balance dst t := by
  obtain ⟨hs, hd, hsd⟩ := h
  intro m
  unfold m balance balancePtr lamports lamportsPtr fieldPtr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_same]
  · rw [SvmState.readU64_writeU64_same]
  all_goals
    rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
      SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)]

/-- What a settled transfer leaves: given that it was covered, that the payment
    moved nothing, and the state it ended in. Shared by both shapes of transfer. -/
theorem settled_conserves (src dst : AccountView) (h : Apart src dst) (amount : UInt64)
    (s t s' : SvmState) (wrapped : Prop) [Decidable wrapped] (ownership : SvmStep Unit)
    (hcov : amount ≤ balance src s)
    (b1 : balance src t = balance src s) (b2 : balance dst t = balance dst s)
    (l1 : lamports src t = lamports src s) (l2 : lamports dst t = lamports dst s)
    (hown : ∀ u, ownership = .ok () u → u = t)
    (hok : (if balance dst t + amount ≤ balance dst t then
        (if amount ≠ 0 then .err Err.arithmeticOverflow t else ownership)
      else
        let moved := (t.writeU64 (balancePtr src) (balance src s - amount)).writeU64
          (balancePtr dst) (balance dst t + amount)
        if wrapped then
          (if lamports src moved < amount then .err Err.arithmeticOverflow moved
          else if lamports dst moved + amount < lamports dst moved then
            .err Err.arithmeticOverflow moved
          else .ok () ((moved.writeU64 (lamportsPtr src) (lamports src moved - amount)).writeU64
            (lamportsPtr dst) (lamports dst moved + amount)))
        else .ok () moved) = SvmStep.ok () s') :
    (balance src s').toNat + (balance dst s').toNat =
      (balance src s).toNat + (balance dst s).toNat ∧
    (lamports src s').toNat + (lamports dst s').toNat =
      (lamports src s).toNat + (lamports dst s).toNat := by
  by_cases hgrow : balance dst t + amount ≤ balance dst t
  · simp only [hgrow, ↓reduceIte] at hok
    split at hok
    · cases hok
    · have hs := hown s' hok
      subst hs
      rw [b1, b2, l1, l2]; exact ⟨rfl, rfl⟩
  · simp only [hgrow, ↓reduceIte] at hok
    have hy : balance dst s ≤ balance dst s + amount := by
      rw [← b2]; exact UInt64.le_of_lt (UInt64.not_le.mp hgrow)
    obtain ⟨m1, m2, m3, m4⟩ := balances_written src dst t (balance src s - amount)
      (balance dst t + amount) h
    generalize (t.writeU64 (balancePtr src) (balance src s - amount)).writeU64
      (balancePtr dst) (balance dst t + amount) = m at hok m1 m2 m3 m4
    rw [b2] at m2
    rw [l1] at m3
    rw [l2] at m4
    have hbal := toNat_sub_add_conserve _ _ _ hcov hy
    split at hok
    · by_cases hl1 : lamports src m < amount
      · simp [hl1] at hok
      by_cases hl2 : lamports dst m + amount < lamports dst m
      · simp [hl1, hl2] at hok
      simp only [hl1, hl2, ↓reduceIte] at hok
      injection hok with _ hok
      subst hok
      obtain ⟨n1, n2, n3, n4⟩ := lamports_written src dst m (lamports src m - amount)
        (lamports dst m + amount) h
      rw [n1, n2, n3, n4, m1, m2, m3, m4]
      refine ⟨hbal, toNat_sub_add_conserve _ _ _ ?_ ?_⟩
      · rw [← m3]; exact UInt64.not_lt.mp hl1
      · rw [← m4]; exact UInt64.not_lt.mp hl2
    · injection hok with _ hok
      subst hok
      rw [m1, m2, m3, m4]
      exact ⟨hbal, rfl⟩

theorem covered_of_refusal (input : Ptr) (s : SvmState) (h : refusal input s = none) :
    amount input s ≤ balance (source input) s := by
  by_cases hc : balance (source input) s < amount input s
  · exfalso
    unfold refusal at h
    simp only [hc, ↓reduceIte] at h
    split at h <;> cases h
  · exact UInt64.not_lt.mp hc

/-- **A transfer conserves tokens and lamports.** A transfer in the usual shape
    that succeeds, whoever authorized it, owner or delegate, and whether or not it
    moves wrapped SOL, leaves the sum of the two balances as it was, and the sum
    of the two accounts' lamports. -/
theorem entrypoint_usual_conserves (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (hthree : s.readU64 input = 3) (hframe : FrameOk input s)
    (h : entrypoint input s = .ok () s') :
    (balance (source input) s').toNat + (balance (destination input) s').toNat =
      (balance (source input) s).toNat + (balance (destination input) s).toNat ∧
    (lamports (source input) s').toNat + (lamports (destination input) s').toNat =
      (lamports (source input) s).toNat + (lamports (destination input) s).toNat := by
  have hapart : Apart (source input) (destination input) := by
    unfold Apart source destination; bv_decide
  rw [entrypoint_usual input s hthree hframe] at h
  unfold outcome at h
  cases hr : refusal input s with
  | some e => simp [hr] at h
  | none =>
    simp only [hr] at h
    have hreads : charged input s = s ∨ charged input s =
        spent (source input) (amount input s) s := by
      unfold charged; split
      · exact Or.inr rfl
      · exact Or.inl rfl
    obtain ⟨b1, b2, l1, l2⟩ : balance (source input) (charged input s) = balance (source input) s ∧
        balance (destination input) (charged input s) = balance (destination input) s ∧
        lamports (source input) (charged input s) = lamports (source input) s ∧
        lamports (destination input) (charged input s) = lamports (destination input) s := by
      rcases hreads with hc | hc <;> rw [hc]
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact spent_reads _ _ _ _ hapart
    generalize charged input s = t at h b1 b2 l1 l2
    unfold settled lamportsMoved at h
    exact settled_conserves _ _ hapart _ s t s' (Wrapped input s) _
      (covered_of_refusal input s hr) b1 b2 l1 l2
      (fun u hu => by
        split at hu; · cases hu
        split at hu; · cases hu
        injection hu with _ hu; exact hu.symm) h

/-- A transfer on located accounts that succeeds conserves tokens and lamports, if
    the two accounts are apart. -/
theorem Framed.outcome_conserves (a : Framed.Accounts) (check : Option MintCheck)
    (s s' : SvmState) (hapart : Apart a.source a.destination)
    (h : Framed.outcome a check s = .ok () s') :
    (balance a.source s').toNat + (balance a.destination s').toNat =
      (balance a.source s).toNat + (balance a.destination s).toNat ∧
    (lamports a.source s').toNat + (lamports a.destination s').toNat =
      (lamports a.source s).toNat + (lamports a.destination s).toNat := by
  unfold Framed.outcome at h
  cases hr : Framed.refusal a check s with
  | some e => simp [hr] at h
  | none =>
    simp only [hr] at h
    have hcov : Framed.amount a s ≤ balance a.source s := by
      by_cases hc : balance a.source s < Framed.amount a s
      · exfalso
        unfold Framed.refusal at hr
        simp only [hc, ↓reduceIte] at hr
        split at hr <;> cases hr
      · exact UInt64.not_lt.mp hc
    obtain ⟨b1, b2, l1, l2⟩ : balance a.source (Framed.charged a s) = balance a.source s ∧
        balance a.destination (Framed.charged a s) = balance a.destination s ∧
        lamports a.source (Framed.charged a s) = lamports a.source s ∧
        lamports a.destination (Framed.charged a s) = lamports a.destination s := by
      unfold Framed.charged; split
      · exact spent_reads _ _ _ _ hapart
      · exact ⟨rfl, rfl, rfl, rfl⟩
    generalize Framed.charged a s = t at h b1 b2 l1 l2
    unfold Framed.settled Framed.lamportsMoved at h
    exact settled_conserves _ _ hapart _ s t s' _ _ hcov b1 b2 l1 l2
      (fun u hu => by
        split at hu; · cases hu
        split at hu; · cases hu
        injection hu with _ hu; exact hu.symm) h

/-- **`TransferChecked` conserves tokens and lamports**, in the usual shape. -/
theorem entrypoint_usual_checked_conserves (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (hfour : s.readU64 input = 4)
    (hframe : Spec.Checked.FrameOk input s) (h : entrypoint input s = .ok () s') :
    (balance (Spec.Checked.source input) s').toNat +
        (balance (Spec.Checked.destination input) s').toNat =
      (balance (Spec.Checked.source input) s).toNat +
        (balance (Spec.Checked.destination input) s).toNat ∧
    (lamports (Spec.Checked.source input) s').toNat +
        (lamports (Spec.Checked.destination input) s').toNat =
      (lamports (Spec.Checked.source input) s).toNat +
        (lamports (Spec.Checked.destination input) s).toNat := by
  rw [entrypoint_usual_checked input s hfour hframe] at h
  have hapart : Apart (Spec.Checked.accounts input s).source
      (Spec.Checked.accounts input s).destination := by
    show Apart (input + TransferCheckedFrame.source) (input + TransferCheckedFrame.destination)
    unfold Apart; bv_decide
  exact Framed.outcome_conserves (Spec.Checked.accounts input s)
    (some (Spec.Checked.stated input s)) s s' hapart h

end Transfer

namespace Burn

open Layout Spec

/-- **A burn takes the same amount off the balance and off the supply.** A `Burn` or
    a `BurnChecked` in the usual shape that succeeds, whoever authorized it, owner
    or delegate, takes the amount off the supply and off the source balance as
    natural numbers: neither wraps around, so the supply keeps pace with the tokens
    in existence. `hin` rules out an input buffer that wraps around the address
    space. -/
theorem entrypoint_usual_burns (checked : Bool) (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (h : Usual checked input s)
    (hok : entrypoint input s = .ok () s') :
    (s'.readU64 (supplyPtr input s)).toNat + (amount input s).toNat = (supply input s).toNat ∧
    (s'.readU64 (balancePtr input)).toNat + (amount input s).toNat =
      (balance input s).toNat := by
  rw [entrypoint_usual checked input s h] at hok
  unfold outcome at hok
  cases hr : refusal (stated checked input s) input s with
  | some e => simp [hr] at hok
  | none =>
    obtain ⟨hsize, hcov⟩ := source_of_not_refused _ input s hr
    have hsrc : source input = input + 8 := rfl
    have hmint : mint input s = input + 8 + 0x2908 := by
      show input + 8 + accountStride (s.readU64 (input + 8 + ABI.accDataLenOffset)) = _
      rw [← hsrc, hsize]
      have : accountStride TokenAccount.size = 0x2908 := by decide
      rw [this, hsrc]
    -- Charging a delegate leaves the supply and the balance.
    have hsp : Spared (input + 8 + 160) (input + 8 + 217) s (charged input s) := by
      unfold charged; split
      · rw [hsrc]; exact Transfer.spent_spared _ _ _ (by bv_decide)
      · exact Spared.refl _ _ _
    have hsupply : (charged input s).readU64 (supplyPtr input s) = supply input s := by
      unfold supply supplyPtr fieldPtr
      rw [hmint]
      exact readU64_spared_outside hsp _ (by bv_decide) (by bv_decide)
    simp only [hr, settled] at hok
    generalize charged input s = t at hok hsupply hsp
    rw [hsupply] at hok
    by_cases hwrap : supply input s ≤ supply input s - amount input s
    · by_cases hzero : amount input s = 0
      · simp only [hwrap, ↓reduceIte] at hok
        simp only [hzero, ne_eq, not_true_eq_false, ↓reduceIte] at hok
        repeat' (split at hok)
        all_goals first
          | contradiction
          | skip
        injection hok with _ hs
        subst hs
        simp only [hzero, UInt64.toNat_zero, Nat.add_zero]
        refine ⟨by rw [hsupply], ?_⟩
        unfold balancePtr balance fieldPtr
        rw [hsrc, readU64_spared_outside hsp _ (by bv_decide) (by bv_decide)]
        rfl
      · simp [hwrap, hzero] at hok
    · simp only [hwrap, ↓reduceIte] at hok
      injection hok with _ hs
      subst hs
      have hsupply' : ((t.writeU64 (balancePtr input) (balance input s - amount input s)).writeU64
            (supplyPtr input s) (supply input s - amount input s)).readU64
              (supplyPtr input s) = supply input s - amount input s :=
        SvmState.readU64_writeU64_same _ _ _
      have hbalance : ((t.writeU64 (balancePtr input) (balance input s - amount input s)).writeU64
            (supplyPtr input s) (supply input s - amount input s)).readU64
              (balancePtr input) = balance input s - amount input s := by
        unfold balancePtr supplyPtr fieldPtr
        rw [hmint, hsrc]
        rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by right; bv_decide) (by bv_decide)
          (by bv_decide), SvmState.readU64_writeU64_same]
      rw [hsupply', hbalance]
      refine ⟨toNat_sub_of_not_le _ _ hwrap, ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ hcov]
      have := UInt64.le_iff_toNat_le.mp hcov
      omega

end Burn

end LeanToken
