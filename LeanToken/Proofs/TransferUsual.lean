import LeanToken.Proofs.TransferOutcome

open LeanSVM

namespace LeanToken.Transfer

open Layout

/-! ## Specification -/

namespace Spec

/-- The state once the delegate has spent `amount` of its allowance on `src`: the
    allowance is reduced, and a delegate with nothing left is removed. -/
def spent (src : AccountView) (amount : UInt64) (s : SvmState) : SvmState :=
  let left := allowance src s - amount
  let s' := s.writeU64 (fieldPtr src TokenAccount.delegatedAmount + 0) left
  if allowance src s = amount then s'.writeU8 (fieldPtr src TokenAccount.delegateTag + 0) 0
  else s'

/-- The state once whoever authorized the transfer has been charged for it: the
    delegate its allowance, the owner nothing. -/
def charged (input : Ptr) (s : SvmState) : SvmState :=
  if ByDelegate input s then spent (source input) (amount input s) s else s

/-- The executing program's id, which follows the instruction data. -/
def programId (input : Ptr) (s : SvmState) : Ptr :=
  ix input s + s.readU64 (ix input s + 0) + 8

/-- The program owns the account. -/
def Owned (input : Ptr) (s : SvmState) (acc : AccountView) : Prop :=
  KeyEq s (AccountView.ownerPtr acc) (programId input s)

instance (input : Ptr) (s : SvmState) (acc : AccountView) : Decidable (Owned input s acc) := by
  unfold Owned; infer_instance

def lamportsPtr (acc : AccountView) : Ptr := acc + ABI.accLamportsOffset
def lamports (acc : AccountView) (s : SvmState) : UInt64 := s.readU64 (lamportsPtr acc)

/-- The source is wrapped SOL: its tokens are backed by its lamports. -/
def Wrapped (input : Ptr) (s : SvmState) : Prop :=
  s.readU16 (fieldPtr (source input) TokenAccount.state + 0) = nativeStateWord

instance (input : Ptr) (s : SvmState) : Decidable (Wrapped input s) := by
  unfold Wrapped; infer_instance

/-- Move the lamports behind `amount` of wrapped SOL from the source to the
    destination, in the state `t`, unless either balance would wrap around. -/
def lamportsMoved (input : Ptr) (amount : UInt64) (t : SvmState) : SvmStep Unit :=
  let src := source input
  let dst := destination input
  if lamports src t < amount then .err Err.arithmeticOverflow t
  else if lamports dst t + amount < lamports dst t then .err Err.arithmeticOverflow t
  else .ok () ((t.writeU64 (lamportsPtr src) (lamports src t - amount)).writeU64
    (lamportsPtr dst) (lamports dst t + amount))

/-- What a transfer that nothing refuses does, where `s` is the state it began in
    and `t` the state once it has been paid for.

    If the destination balance does not grow, the amount is zero or the sum wrapped
    around. The latter is an overflow. A transfer of nothing writes no more, and so
    checks what the runtime then would not: that the program owns both accounts.

    Otherwise the amount moves between the balances, and for wrapped SOL so do the
    lamports behind it. -/
def settled (input : Ptr) (s t : SvmState) : SvmStep Unit :=
  let src := source input
  let dst := destination input
  let amount := amount input s
  if balance dst t + amount ≤ balance dst t then
    if amount ≠ 0 then .err Err.arithmeticOverflow t
    else if ¬ Owned input t src then .err Err.incorrectProgramId t
    else if ¬ Owned input t dst then .err Err.incorrectProgramId t
    else .ok () t
  else
    let moved := (t.writeU64 (balancePtr src) (balance src s - amount)).writeU64
      (balancePtr dst) (balance dst t + amount)
    if Wrapped input s then lamportsMoved input amount moved else .ok () moved

/-- What a transfer in the usual shape does. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal input s with
  | some e => .err e s
  | none => settled input s (charged input s)

end Spec

open Spec

/-! ## Lemmas -/

/-- Authorizing a spend by an authority that has approved: the delegate is charged
    its allowance, the owner nothing, and anyone else is refused. -/
theorem requireSpend_eq (src authority : AccountView) (amount : UInt64) (s : SvmState) :
    Authority.requireSpend src authority (some 0) amount true s =
      if s.readU8 (fieldPtr src TokenAccount.delegateTag + 0) = 1 ∧
          KeyEq s (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr authority) then
        if allowance src s < amount then .err TokenError.insufficientFunds s
        else .ok () (spent src amount s)
      else if KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr authority) then
        .ok () s
      else .err TokenError.ownerMismatch s := by
  unfold Authority.requireSpend Authority.requireApproval spent allowance
  have hlt : s.readU64 (fieldPtr src TokenAccount.delegatedAmount) < amount ↔
      ¬ amount ≤ s.readU64 (fieldPtr src TokenAccount.delegatedAmount) := UInt64.not_le.symm
  by_cases htag : s.readU8 (fieldPtr src TokenAccount.delegateTag) = 1 <;>
  by_cases hkey : KeyEq s (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr authority) <;>
  by_cases hown : KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr authority) <;>
  by_cases hle : amount ≤ s.readU64 (fieldPtr src TokenAccount.delegatedAmount) <;>
  by_cases heq : s.readU64 (fieldPtr src TokenAccount.delegatedAmount) = amount <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU64, loadU8, storeU64, storeU8, rawLoadU64, rawLoadU8, rawStoreU64, rawStoreU8,
    keyEq_eq, requireKeyEq_eq, htag, hkey, hown, hlt, hle, heq]

/-- Moving the lamports behind wrapped SOL. -/
theorem moveLamports_eq (input : Ptr) (s t : SvmState) :
    moveLamports (frameContext input s) t = lamportsMoved input (amount input s) t := by
  unfold moveLamports lamportsMoved frameContext lamports lamportsPtr checkedSub64 checkedAdd64
  have hsrc : s.readU64 (ix input s + 9) = amount input s := rfl
  have hlt : t.readU64 (source input + ABI.accLamportsOffset) < amount input s ↔
      ¬ amount input s ≤ t.readU64 (source input + ABI.accLamportsOffset) := UInt64.not_le.symm
  have hwrap : t.readU64 (destination input + ABI.accLamportsOffset) + amount input s <
        t.readU64 (destination input + ABI.accLamportsOffset) ↔
      ¬ t.readU64 (destination input + ABI.accLamportsOffset) ≤
        t.readU64 (destination input + ABI.accLamportsOffset) + amount input s :=
    UInt64.not_le.symm
  by_cases h1 : amount input s ≤ t.readU64 (source input + ABI.accLamportsOffset) <;>
  by_cases h2 : t.readU64 (destination input + ABI.accLamportsOffset) ≤
      t.readU64 (destination input + ABI.accLamportsOffset) + amount input s <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    AccountView.lamports, AccountView.setLamports, rawLoadU64, rawStoreU64,
    hlt, hwrap, h1, h2]

/-! ## Theorems -/

/-- The instruction on a transfer in the usual shape does what `outcome` says. -/
theorem process_usual (input : Ptr) (s : SvmState) :
    process (frameContext input s) frameKnown none s = outcome input s := by
  unfold outcome
  cases hr : refusal input s with
  | some e => exact process_refused input s e hr
  | none =>
    have hok := hr
    unfold refusal Spec.state invalidState allowance balance balancePtr ByDelegate at hok
    simp only [UInt64.add_zero] at hok
    by_cases hsrc :
        s.readU8 (fieldPtr (source input) TokenAccount.state) = AccountState.initialized
    · by_cases hdst :
          s.readU8 (fieldPtr (destination input) TokenAccount.state) = AccountState.initialized
      · simp +decide only [hsrc, hdst, and_self, not_true_eq_false, ↓reduceIte] at hok
        by_cases hfunds :
            s.readU64 (fieldPtr (source input) TokenAccount.amount) < amount input s
        · simp [hfunds] at hok
        · have hfunds' := UInt64.not_lt.mp hfunds
          simp only [hfunds, ↓reduceIte] at hok
          by_cases hmint : KeyEq s (fieldPtr (source input) TokenAccount.mint)
              (fieldPtr (destination input) TokenAccount.mint)
          · simp only [hmint, not_true_eq_false, ↓reduceIte] at hok
            have hspend : Authority.requireSpend (source input) (authority input) (some 0)
                (amount input s) true s = .ok () (charged input s) := by
              rw [requireSpend_eq]
              unfold charged ByDelegate allowance
              simp only [UInt64.add_zero]
              by_cases hd : s.readU8 (fieldPtr (source input) TokenAccount.delegateTag) = 1 ∧
                  KeyEq s (fieldPtr (source input) TokenAccount.delegate)
                    (AccountView.keyPtr (authority input))
              · simp only [hd, and_self, ↓reduceIte] at hok ⊢
                by_cases hallow :
                    s.readU64 (fieldPtr (source input) TokenAccount.delegatedAmount) <
                      amount input s
                · simp [hallow] at hok
                · simp only [hallow, ↓reduceIte]
              · simp only [hd, ↓reduceIte] at hok ⊢
                by_cases hown : KeyEq s (fieldPtr (source input) TokenAccount.owner)
                    (AccountView.keyPtr (authority input))
                · simp only [hown, ↓reduceIte]
                · simp [hown] at hok
            unfold process loadStateWord loadState isUsual requireInitialized requireValidState
            simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
              SolanaM.fail, loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8,
              rawLoadU16, rawStoreU64, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
              readU16_toUInt8, ite_run, requireKeyEq_eq, ite_self,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
              decide_true, not_true_eq_false, ge_iff_le, bne_self_eq_false, decide_eq_true_eq,
              Bool.or_eq_true, Bool.not_eq_true',
              frameContext, hsrc, hdst, hfunds', hmint, hspend]
            have hlamports : ∀ u, moveLamports {
                source := source input, destination := destination input,
                authority := authority input, verdict := some 0,
                programId := some (programIdBehind (authority input)
                  (input + TransferFrame.ixLenBase)),
                amount := amount input s } u = lamportsMoved input (amount input s) u :=
              moveLamports_eq input s
            simp only [hlamports]
            generalize charged input s = t
            unfold settled Owned Spec.programId Spec.ix Wrapped balance balancePtr
              programIdBehind ixBehind programIdAfter requireOwnedByProgram
            by_cases hwrap :
                t.readU64 (fieldPtr (destination input) TokenAccount.amount) + amount input s ≤
                  t.readU64 (fieldPtr (destination input) TokenAccount.amount) <;>
            by_cases hzero : amount input s = 0 <;>
            simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
              AccountView.dataLen, requireKeyEq_eq, hwrap, hzero]
            all_goals (repeat' split) <;> simp_all
          · simp [hmint] at hok
      · simp +decide [hsrc, hdst] at hok
    · simp +decide [hsrc] at hok

/-- A transfer in the usual shape does what `outcome` says: whoever signed it,
    whatever the tokens and the amount. -/
theorem entrypoint_usual (input : Ptr) (s : SvmState)
    (hthree : s.readU64 input = 3) (hframe : FrameOk input s) :
    entrypoint input s = outcome input s := by
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hthree,
    beq_self_eq_true, ite_true, parseFrame_eq, hframe]
  exact process_usual input s

end LeanToken.Transfer

/-- info: 'LeanToken.Transfer.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.entrypoint_usual
