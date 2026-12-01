import LeanToken.Proofs.TransferChecked
import LeanToken.Proofs.Burn
import LeanToken.Proofs.Frame
import LeanToken.Proofs.CloseAccount

/-
  Conservation. A transfer that succeeds leaves the sum of the two balances as it
  was, and the sum of their lamports; a burn takes the same amount off the balance
  and off the supply. Whoever authorized it: charging a delegate touches neither.
  Closing, unwrapping and withdrawing move lamports and create none.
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

/-! ## Lamports -/

open Layout

theorem Kept.cases {α : Type} {r : SvmStep α} {s : SvmState} (h : Kept r s) :
    (∃ a, r = .ok a s) ∨ (∃ e, r = .err e s) := by
  unfold Kept at h
  cases r with
  | ok a t => subst h; exact Or.inl ⟨a, rfl⟩
  | err e t => subst h; exact Or.inr ⟨e, rfl⟩

theorem kept_isSigner (a : AccountView) (s : SvmState) : Kept (AccountView.isSigner a s) s := rfl
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_isSigner _ _)

theorem kept_requireApproval (a : AccountView) (v : Option UInt64) (s : SvmState) :
    Kept (Authority.requireApproval a v s) s := by
  unfold Authority.requireApproval
  rcases v with _ | v <;> simp only [Bind.bind, Pure.pure] <;> kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireApproval _ _ _)

theorem WithdrawExcessLamports.kept_authorize (ctx : Context) (len : UInt64) (s : SvmState) :
    Kept (authorize ctx len s) s := by
  unfold authorize Authority.requireOwner
  simp only [Bind.bind]
  kept

/-- Asking for the rent writes only the rent buffer on the stack. -/
theorem rentExemptMinimum_spared (len : UInt64) (s : SvmState) (hsp : 24 ≤ s.stackSp) :
    ∀ m t, rentExemptMinimum len none s = .ok m t → Spared (s.stackSp - 24) s.stackSp s t := by
  intro m t h
  unfold rentExemptMinimum stackAlloc rawStackAlloc getRent sysGetRent at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
    SolanaM.require, show ((Rent.size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64) = 24 by decide] at h
  have htail : ∀ (u : SvmState) (c1 c2 : Bool) (x y : UInt64),
      (if c1 = true then SolanaM.pure x
        else (if c2 = true then SolanaM.pure () else SolanaM.fail Err.unsupportedSysvar).bind
          fun _ => SolanaM.pure y) u = .ok m t → t = u := by
    intro u c1 c2 x y hu
    cases c1 <;> cases c2 <;>
      simp [SolanaM.pure, SolanaM.fail, SolanaM.bind] at hu <;> exact hu.2.symm
  by_cases hz : (s.stackSp - 24 == 0) = true
  · simp only [hz, ↓reduceIte] at h
    have ht := htail _ _ _ _ _ h
    subst ht; intro a _; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    have ht := htail _ _ _ _ _ h
    subst ht
    have hw : ∀ (u : SvmState) (k v : UInt64), k ≤ 16 →
        Spared (s.stackSp - 24) s.stackSp u (u.writeU64 (s.stackSp - 24 + k) v) := by
      intro u k v hk
      exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
    refine Spared.trans ?_ (hw _ 16 _ (by decide))
    refine Spared.trans ?_ (hw _ 8 _ (by decide))
    refine Spared.trans ?_ (by simpa using hw _ 0 s.rentLamportsPerByte (by decide))
    intro _ _; rfl

open Transfer.Spec in
/-- **`WithdrawExcessLamports` creates no lamports**: what leaves the source arrives
    at the destination. -/
theorem WithdrawExcessLamports.process_conserves (ctx : WithdrawExcessLamports.Context)
    (s s' : SvmState) (hsp : 24 ≤ s.stackSp)
    (hsrc : Above s.stackSp ctx.source) (hdst : Above s.stackSp ctx.destination)
    (hcase : ctx.source = ctx.destination ∨ Apart ctx.source ctx.destination)
    (h : WithdrawExcessLamports.process ctx s = .ok () s') :
    (lamports ctx.source s').toNat + (lamports ctx.destination s').toNat =
      (lamports ctx.source s).toNat + (lamports ctx.destination s).toNat := by
  obtain ⟨hslo, hsno⟩ := hsrc
  obtain ⟨hdlo, hdno⟩ := hdst
  unfold WithdrawExcessLamports.process at h
  simp only [Bind.bind, SolanaM.bind, AccountView.dataLen, rawLoadU64] at h
  rcases (WithdrawExcessLamports.kept_authorize ctx _ s).cases with ⟨_, ha⟩ | ⟨e, ha⟩
  rotate_left
  · rw [ha] at h; simp at h
  rw [ha] at h
  simp only at h
  cases hr : rentExemptMinimum (s.readU64 (ctx.source + ABI.accDataLenOffset)) none s with
  | err e t => rw [hr] at h; simp at h
  | ok m t =>
    rw [hr] at h
    simp only at h
    have hspd := rentExemptMinimum_spared _ s hsp m t hr
    have ls : t.readU64 (ctx.source + ABI.accLamportsOffset) =
        s.readU64 (ctx.source + ABI.accLamportsOffset) :=
      readU64_spared hspd _ (by bv_decide) (by bv_decide)
    have ld : t.readU64 (ctx.destination + ABI.accLamportsOffset) =
        s.readU64 (ctx.destination + ABI.accLamportsOffset) :=
      readU64_spared hspd _ (by bv_decide) (by bv_decide)
    simp only [AccountView.lamports, AccountView.setLamports, rawLoadU64, rawStoreU64,
      checkedAdd64, SolanaM.require, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, ls] at h
    generalize hL : s.readU64 (ctx.source + ABI.accLamportsOffset) = L at h
    by_cases c1 : L ≥ m
    rotate_left
    · simp [c1, SolanaM.fail] at h
    simp only [c1, decide_true, ↓reduceIte, SolanaM.pure] at h
    generalize hu : t.writeU64 (ctx.source + ABI.accLamportsOffset) m = u at h
    generalize hD : u.readU64 (ctx.destination + ABI.accLamportsOffset) = D at h
    by_cases c2 : D + (L - m) ≥ D
    rotate_left
    · simp [c2, SolanaM.fail] at h
    simp only [c2, decide_true, ↓reduceIte, SolanaM.pure] at h
    injection h with _ h
    subst h
    unfold lamports lamportsPtr
    rcases hcase with heq | hapart
    · rw [← heq] at hD ⊢
      rw [← hD, ← hu, SvmState.readU64_writeU64_same] at *
      rw [SvmState.readU64_writeU64_same, hL]
      have : m + (L - m) = L := by bv_decide
      rw [this]
    · obtain ⟨_, _, hsd⟩ := hapart
      have hD' : D = s.readU64 (ctx.destination + ABI.accLamportsOffset) := by
        rw [← hD, ← hu, SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide)
          (by bv_decide), ld]
      rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        ← hu, SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_same, hL, ← hD']
      have hm : L - (L - m) = m := by bv_decide
      have := Transfer.toNat_sub_add_conserve L D (L - m) (by bv_decide) c2
      rw [hm] at this
      exact this

/-- A step that, if it succeeds, has written nothing outside `[lo, hi)`. -/
def SparesOk (lo hi : UInt64) {α : Type} (r : SvmStep α) (s : SvmState) : Prop :=
  ∀ a t, r = .ok a t → Spared lo hi s t

theorem sparesOk_bind {lo hi : UInt64} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s : SvmState} (hm : SparesOk lo hi (m s) s)
    (hf : ∀ a t, m s = .ok a t → SparesOk lo hi (f a t) t) :
    SparesOk lo hi (SolanaM.bind m f s) s := by
  intro b u h
  unfold SolanaM.bind at h
  cases hms : m s with
  | ok a t => rw [hms] at h; exact (hm a t hms).trans (hf a t hms b u h)
  | err e t => rw [hms] at h; cases h

theorem sparesOk_of_kept {lo hi : UInt64} {α : Type} {r : SvmStep α} {s : SvmState}
    (h : Kept r s) : SparesOk lo hi r s := by
  intro a t hr
  subst hr
  unfold Kept at h
  subst h
  exact Spared.refl _ _ _

/-- Authorizing a spend writes at most the delegate's allowance and tag. -/
theorem requireSpend_spared (src authority : AccountView) (verdict? : Option UInt64)
    (amount : UInt64) (s : SvmState) (hsrc : src ≤ 0xFFFFFFFFFFFFF000) :
    SparesOk (src + 160) (src + 217)
      (Authority.requireSpend src authority verdict? amount true s) s := by
  unfold Authority.requireSpend
  simp only [Bind.bind, Pure.pure]
  repeat' first
    | (apply sparesOk_of_kept; kept; done)
    | (intro a t hr
       simp only [storeU64, rawStoreU64, UInt64.add_zero] at hr
       injection hr with _ hr; subst hr
       exact Spared.writeU64 _ _ _ (by unfold fieldPtr; bv_decide) (by unfold fieldPtr; bv_decide)
         (by unfold fieldPtr; bv_decide))
    | (intro a t hr
       simp only [storeU8, rawStoreU8, UInt64.add_zero] at hr
       injection hr with _ hr; subst hr
       exact Spared.writeU8 _ _ _ (by unfold fieldPtr; bv_decide) (by unfold fieldPtr; bv_decide))
    | refine sparesOk_bind ?_ (fun _ _ _ => ?_)
    | split

theorem UnwrapLamports.kept_requireData (ix : Ptr) (s : SvmState) :
    Kept (UnwrapLamports.requireData ix s) s := by
  unfold UnwrapLamports.requireData; simp only [Bind.bind, Pure.pure]; kept

open Transfer.Spec in
/-- What follows the amount: the spend, and the move of the lamports. -/
theorem UnwrapLamports.tail_conserves (ctx : UnwrapLamports.Context) (bal x : UInt64)
    (s s' : SvmState) (hprog : ∀ u, Kept (ctx.programId u) u)
    (hsrc : ctx.source ≤ 0xFFFFFFFFFFFFF000)
    (hcase : ctx.source = ctx.destination ∨ Apart ctx.source ctx.destination)
    (h : ((Authority.requireSpend ctx.source ctx.authority ctx.verdict x true).bind fun _ =>
        if (x == 0) = true then
          ctx.programId.bind fun p => requireOwnedByProgram ctx.source p
        else
          (storeU64 (fieldPtr ctx.source TokenAccount.amount) 0 (bal - x)).bind fun _ =>
            if (ctx.source != ctx.destination) = true then
              ctx.source.lamports.bind fun l =>
                (checkedSub64 l x).bind fun sl =>
                  (ctx.source.setLamports sl).bind fun _ =>
                    ctx.destination.lamports.bind fun d =>
                      (checkedAdd64 d x).bind fun dl => ctx.destination.setLamports dl
            else pure ()) s = .ok () s') :
    (lamports ctx.source s').toNat + (lamports ctx.destination s').toNat =
      (lamports ctx.source s).toNat + (lamports ctx.destination s).toNat := by
  unfold SolanaM.bind at h
  cases hs : Authority.requireSpend ctx.source ctx.authority ctx.verdict x true s with
  | err e t => rw [hs] at h; simp at h
  | ok _ t =>
    rw [hs] at h
    simp only at h
    have hsp := requireSpend_spared ctx.source ctx.authority ctx.verdict x s hsrc _ t hs
    -- The spend leaves both lamport balances.
    have ls : lamports ctx.source t = lamports ctx.source s := by
      unfold lamports lamportsPtr
      exact readU64_spared_outside hsp _ (by bv_decide) (by bv_decide)
    have ld : lamports ctx.destination t = lamports ctx.destination s := by
      rcases hcase with heq | ⟨_, _, hsd⟩
      · rw [← heq]; exact ls
      · unfold lamports lamportsPtr
        exact readU64_spared_outside hsp _ (by bv_decide) (by bv_decide)
    by_cases hz : (x == 0) = true
    · simp only [hz, ↓reduceIte] at h
      unfold requireOwnedByProgram at h
      rcases (hprog t).cases with ⟨p, hp⟩ | ⟨e, hp⟩
      rotate_left
      · rw [hp] at h; cases h
      rw [hp] at h; simp only at h
      rcases (kept_requireKeyEq (AccountView.ownerPtr ctx.source) p Err.incorrectProgramId t).cases
        with ⟨_, hq⟩ | ⟨e, hq⟩ <;> rw [hq] at h
      · injection h with _ h; subst h; rw [ls, ld]
      · cases h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, storeU64, rawStoreU64, UInt64.add_zero] at h
      generalize hu : t.writeU64 (fieldPtr ctx.source TokenAccount.amount) (bal - x) = u at h
      have us : lamports ctx.source u = lamports ctx.source s := by
        rw [← ls, ← hu]; unfold lamports lamportsPtr fieldPtr
        exact SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
      by_cases hne : (ctx.source != ctx.destination) = true
      · have hapart : Apart ctx.source ctx.destination := by
          rcases hcase with heq | ha
          · simp [heq] at hne
          · exact ha
        obtain ⟨_, _, hsd⟩ := hapart
        have ud : lamports ctx.destination u = lamports ctx.destination s := by
          rw [← ld, ← hu]; unfold lamports lamportsPtr fieldPtr
          exact SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide)
            (by bv_decide)
        simp only [hne, ↓reduceIte, AccountView.lamports, AccountView.setLamports, rawLoadU64,
          rawStoreU64, checkedSub64, checkedAdd64, SolanaM.require, SolanaM.bind, SolanaM.pure,
          Pure.pure, Bind.bind] at h
        generalize hL : u.readU64 (ctx.source + ABI.accLamportsOffset) = L at h
        by_cases c1 : L ≥ x
        rotate_left
        · simp [c1, SolanaM.fail] at h
        simp only [c1, decide_true, ↓reduceIte, SolanaM.pure] at h
        generalize hD : (u.writeU64 (ctx.source + ABI.accLamportsOffset) (L - x)).readU64
          (ctx.destination + ABI.accLamportsOffset) = D at h
        by_cases c2 : D + x ≥ D
        rotate_left
        · simp [show ¬ (D ≤ D + x) from c2, SolanaM.fail] at h
        simp only [show D ≤ D + x from c2, decide_true, ↓reduceIte, SolanaM.pure] at h
        injection h with _ h
        subst h
        have hD' : D = lamports ctx.destination s := by
          rw [← hD, ← ud]; unfold lamports lamportsPtr
          exact SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide)
            (by bv_decide)
        have hL' : L = lamports ctx.source s := by rw [← hL, ← us]; rfl
        unfold lamports lamportsPtr
        rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
          SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_same]
        unfold lamports lamportsPtr at hD' hL'
        rw [← hD', ← hL']
        exact Transfer.toNat_sub_add_conserve _ _ _ c1 c2
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure] at h
        injection h with _ h
        subst h
        have heq : ctx.source = ctx.destination := by simpa using hne
        rw [← heq, us]

open Transfer.Spec in
/-- **`UnwrapLamports` creates no lamports**: what leaves one account arrives at the
    other. -/
theorem UnwrapLamports.process_conserves (ctx : UnwrapLamports.Context) (s s' : SvmState)
    (hprog : ∀ u, Kept (ctx.programId u) u) (hsrc : ctx.source ≤ 0xFFFFFFFFFFFFF000)
    (hcase : ctx.source = ctx.destination ∨ Apart ctx.source ctx.destination)
    (h : UnwrapLamports.process ctx s = .ok () s') :
    (lamports ctx.source s').toNat + (lamports ctx.destination s').toNat =
      (lamports ctx.source s).toNat + (lamports ctx.destination s).toNat := by
  unfold UnwrapLamports.process at h
  simp only [Bind.bind] at h
  have bind_ok : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {a : α},
      m s = .ok a s → SolanaM.bind m f s = f a s := by
    intro α m f a hm; unfold SolanaM.bind; rw [hm]
  have bind_err : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {e : UInt64},
      m s = .err e s → SolanaM.bind m f s = .err e s := by
    intro α m f e hm; unfold SolanaM.bind; rw [hm]
  rcases (UnwrapLamports.kept_requireData ctx.ix s).cases with ⟨_, ha⟩ | ⟨e, ha⟩
  rotate_left
  · rw [bind_err ha] at h; cases h
  rw [bind_ok ha] at h
  rcases (kept_requireWrapped ctx.source s).cases with ⟨_, hb⟩ | ⟨e, hb⟩
  rotate_left
  · rw [bind_err hb] at h; cases h
  rw [bind_ok hb, bind_ok (loadU64_eq _ _ _), bind_ok (loadU8_eq _ _ _)] at h
  by_cases htag : (s.readU8 (ctx.ix + 9) != 0) = true
  · simp only [htag, ↓reduceIte] at h
    rw [bind_ok (loadU64_eq _ _ _)] at h
    by_cases hc : s.readU64 (fieldPtr ctx.source TokenAccount.amount + 0) ≥ s.readU64 (ctx.ix + 10)
    · rw [bind_ok (show SolanaM.require (decide (s.readU64 (fieldPtr ctx.source
          TokenAccount.amount + 0) ≥ s.readU64 (ctx.ix + 10))) TokenError.insufficientFunds s =
          .ok () s by simp only [SolanaM.require, decide_eq_true hc, ↓reduceIte]; rfl)] at h
      exact UnwrapLamports.tail_conserves ctx _ _ s s' hprog hsrc hcase h
    · rw [bind_err (show SolanaM.require (decide (s.readU64 (fieldPtr ctx.source
          TokenAccount.amount + 0) ≥ s.readU64 (ctx.ix + 10))) TokenError.insufficientFunds s =
          .err TokenError.insufficientFunds s by
        simp only [SolanaM.require, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]; rfl)] at h
      cases h
  · simp only [htag, Bool.false_eq_true, ↓reduceIte] at h
    exact UnwrapLamports.tail_conserves ctx _ _ s s' hprog hsrc hcase h

namespace CloseAccount

open Spec

/-- **Closing creates no lamports**: those of the account all go to the destination,
    and the account is left with none. -/
theorem entrypoint_usual_conserves (input : Ptr) (s s' : SvmState)
    (hin : input ≤ 0xFFFFFFFFFFFF0000) (h : Usual input s) (hok : entrypoint input s = .ok () s') :
    lamports (source input) s' = 0 ∧
    (lamports (source input) s').toNat + (lamports (destination input s) s').toNat =
      (lamports (source input) s).toNat + (lamports (destination input s) s).toNat := by
  rw [entrypoint_usual input s h] at hok
  unfold outcome at hok
  cases hr : refusal input s with
  | some e => simp [hr] at hok
  | none =>
    simp only [hr] at hok
    injection hok with _ hok
    subst hok
    -- What nothing refused: a token account, and a destination that does not wrap.
    unfold refusal at hr
    simp only [] at hr
    have hlen : s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size := by
      by_cases h1 : source input = destination input s
      · simp [h1] at hr
      by_cases h2 : s.readU64 (source input + ABI.accDataLenOffset) ≠ TokenAccount.size
      · simp [h1, h2] at hr
      exact Decidable.not_not.mp h2
    have hover : lamports (destination input s) s ≤
        lamports (destination input s) s + lamports (source input) s := by
      by_cases hw : lamports (destination input s) s + lamports (source input) s <
          lamports (destination input s) s
      · exfalso
        repeat' (split at hr)
        all_goals first | cases hr | simp_all
      · exact UInt64.not_lt.mp hw
    have hsrc : source input = input + 8 := rfl
    have hdst : destination input s = input + 8 + 0x2908 := by
      show input + 8 + accountStride (s.readU64 (input + 8 + ABI.accDataLenOffset)) = _
      rw [← hsrc, hlen]
      have : accountStride TokenAccount.size = 0x2908 := by decide
      rw [this, hsrc]
    unfold closed
    simp only []
    rw [hdst] at hover ⊢
    unfold lamports lamportsPtr at hover ⊢
    unfold AccountView.ownerPtr
    rw [hsrc] at hover ⊢
    simp only [ABI.accLamportsOffset, ABI.accOwnerOffset, ABI.accDataLenOffset] at hover ⊢
    have d := fun (t : SvmState) (a b v : UInt64) (hab : a + 8 ≤ b ∨ b + 8 ≤ a)
      (ha : a ≤ 0xFFFFFFFFFFFFFFF7) (hb : b ≤ 0xFFFFFFFFFFFFFFF7) =>
      SvmState.readU64_writeU64_disjoint t a b v hab ha hb
    refine ⟨?_, ?_⟩
    · rw [d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide), SvmState.readU64_writeU64_same]
    · rw [d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide), SvmState.readU64_writeU64_same,
        d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        d _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide),
        SvmState.readU64_writeU64_same]
      have key : ∀ x y : UInt64, x ≤ x + y → (x + y).toNat = x.toNat + y.toNat := by
        intro x y hxy
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_add] at hxy
        rw [UInt64.toNat_add]
        have := x.toNat_lt; have := y.toNat_lt
        omega
      rw [key _ _ hover]
      simp only [UInt64.toNat_zero, Nat.zero_add]
      omega

end CloseAccount

end LeanToken
