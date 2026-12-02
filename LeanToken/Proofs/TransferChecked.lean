import LeanToken.Proofs.Four
import LeanToken.Proofs.TransferUsual

/-
  A transfer between accounts that a frame has located, wherever in the input they
  are and whether or not a mint is checked; and `TransferChecked`, the entrypoint's
  use of it on four accounts.
-/

open LeanSVM

namespace LeanToken.Transfer

open Layout

/-! ## Specification -/

namespace Framed

/-- The accounts of a transfer and the address of its instruction-data length. -/
structure Accounts where
  source      : AccountView
  destination : AccountView
  authority   : AccountView
  ix          : Ptr

def amount (a : Accounts) (s : SvmState) : UInt64 := s.readU64 (a.ix + 9)

/-- What the frames hand to the instruction: an authority that has approved. -/
def context (a : Accounts) (s : SvmState) : Context :=
  { source := a.source, destination := a.destination, authority := a.authority,
    amount := amount a s, verdict := some 0, programId := some (programIdAfter a.ix) }

def state (acc : AccountView) (s : SvmState) : UInt8 :=
  s.readU8 (fieldPtr acc TokenAccount.state + 0)

def balancePtr (acc : AccountView) : Ptr := fieldPtr acc TokenAccount.amount
def balance (acc : AccountView) (s : SvmState) : UInt64 := s.readU64 (balancePtr acc)

/-- The authority is the delegate of the source, and so spends its allowance. -/
def ByDelegate (a : Accounts) (s : SvmState) : Prop :=
  s.readU8 (fieldPtr a.source TokenAccount.delegateTag + 0) = 1 ∧
  KeyEq s (fieldPtr a.source TokenAccount.delegate) (AccountView.keyPtr a.authority)

instance (a : Accounts) (s : SvmState) : Decidable (ByDelegate a s) := by
  unfold ByDelegate; infer_instance

/-- Why a transfer is refused before anything is written, if it is: the first of
    these, in the order `spl-token` reports them.

    - The source or the destination is not an initialized token account.
    - The source holds less than the amount.
    - The two accounts are of different mints.
    - The mint and decimals stated, if any were, are not the source's.
    - The authority is the delegate, and its allowance is less than the amount.
    - The authority is neither the delegate nor the owner of the source. -/
def refusal (a : Accounts) (check : Option MintCheck) (s : SvmState) : Option UInt64 :=
  let src := a.source
  let dst := a.destination
  if ¬ (state src s = AccountState.initialized ∧ state dst s = AccountState.initialized) then
    some ((invalidState (state src s) <|> invalidState (state dst s)).getD
      TokenError.accountFrozen)
  else if balance src s < amount a s then some TokenError.insufficientFunds
  else if ¬ KeyEq s (fieldPtr src TokenAccount.mint) (fieldPtr dst TokenAccount.mint) then
    some TokenError.mintMismatch
  else match check.bind (mintRefusal s src) with
    | some e => some e
    | none =>
      if ByDelegate a s then
        if Spec.allowance src s < amount a s then some TokenError.insufficientFunds else none
      else if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr a.authority) then
        some TokenError.ownerMismatch
      else none

/-- The state once whoever authorized the transfer has been charged for it: the
    delegate its allowance, the owner nothing. -/
def charged (a : Accounts) (s : SvmState) : SvmState :=
  if ByDelegate a s then Spec.spent a.source (amount a s) s else s

/-- The program owns the account. Its id follows the instruction data. -/
def Owned (a : Accounts) (t : SvmState) (acc : AccountView) : Prop :=
  KeyEq t (AccountView.ownerPtr acc) (a.ix + t.readU64 (a.ix + 0) + 8)

instance (a : Accounts) (t : SvmState) (acc : AccountView) : Decidable (Owned a t acc) := by
  unfold Owned; infer_instance

def lamportsPtr (acc : AccountView) : Ptr := acc + ABI.accLamportsOffset
def lamports (acc : AccountView) (s : SvmState) : UInt64 := s.readU64 (lamportsPtr acc)

/-- Move the lamports behind `amount` of wrapped SOL from the source to the
    destination, in the state `t`, unless either balance would wrap around. -/
def lamportsMoved (a : Accounts) (amount : UInt64) (t : SvmState) : SvmStep Unit :=
  let src := a.source
  let dst := a.destination
  if lamports src t < amount then .err Err.arithmeticOverflow t
  else if lamports dst t + amount < lamports dst t then .err Err.arithmeticOverflow t
  else .ok () ((t.writeU64 (lamportsPtr src) (lamports src t - amount)).writeU64
    (lamportsPtr dst) (lamports dst t + amount))

/-- What a transfer that nothing refuses does, where `s` is the state it began in
    and `t` the state once it has been paid for: see `Spec.settled`. -/
def settled (a : Accounts) (s t : SvmState) : SvmStep Unit :=
  let src := a.source
  let dst := a.destination
  let amount := amount a s
  if balance dst t + amount ≤ balance dst t then
    if amount ≠ 0 then .err Err.arithmeticOverflow t
    else if ¬ Owned a t src then .err Err.incorrectProgramId t
    else if ¬ Owned a t dst then .err Err.incorrectProgramId t
    else .ok () t
  else
    let moved := (t.writeU64 (balancePtr src) (balance src s - amount)).writeU64
      (balancePtr dst) (balance dst t + amount)
    if s.readU16 (fieldPtr src TokenAccount.state + 0) = nativeStateWord then
      lamportsMoved a amount moved
    else .ok () moved

/-- What a transfer on located accounts does. -/
def outcome (a : Accounts) (check : Option MintCheck) (s : SvmState) : SvmStep Unit :=
  match refusal a check s with
  | some e => .err e s
  | none => settled a s (charged a s)

end Framed

open Framed

/-! ## Lemmas -/

/-- Checking the mint and decimals stated against a mint of the right size never
    writes, and fails as `mintRefusal` says. -/
theorem requireMintMatches_sized (acc : AccountView) (check : MintCheck) (s : SvmState)
    (hsize : s.readU64 (check.mint + ABI.accDataLenOffset) = Mint.size) :
    requireMintMatches acc check true s =
      match mintRefusal s acc check with
      | some e => .err e s
      | none => .ok () s := by
  have hflag : fieldPtr check.mint Mint.isInitialized =
      fieldPtr check.mint Mint.decimals + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  unfold requireMintMatches requireMintWithDecimals mintRefusal
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU16, rawLoadU8, rawLoadU16, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
    ite_run, requireKeyEq_eq, readU16_eq_flagged, hflag, hsize]
  by_cases hkey : KeyEq s (AccountView.keyPtr check.mint) (fieldPtr acc TokenAccount.mint) <;>
  by_cases hinit : s.readU8 (fieldPtr check.mint Mint.decimals + 1) = 1 <;>
  by_cases hinit0 : s.readU8 (fieldPtr check.mint Mint.decimals + 1) = 0 <;>
  by_cases hdec : s.readU8 (fieldPtr check.mint Mint.decimals) = check.decimals <;>
  simp +decide [hkey, hinit, hinit0, hdec]

/-- Moving the lamports behind wrapped SOL. -/
theorem moveLamports_framed (a : Accounts) (s t : SvmState) :
    moveLamports (context a s) t = lamportsMoved a (amount a s) t := by
  unfold moveLamports lamportsMoved context lamports lamportsPtr checkedSub64 checkedAdd64
  have hlt : t.readU64 (a.source + ABI.accLamportsOffset) < amount a s ↔
      ¬ amount a s ≤ t.readU64 (a.source + ABI.accLamportsOffset) := UInt64.not_le.symm
  have hwrap : t.readU64 (a.destination + ABI.accLamportsOffset) + amount a s <
        t.readU64 (a.destination + ABI.accLamportsOffset) ↔
      ¬ t.readU64 (a.destination + ABI.accLamportsOffset) ≤
        t.readU64 (a.destination + ABI.accLamportsOffset) + amount a s :=
    UInt64.not_le.symm
  by_cases h1 : amount a s ≤ t.readU64 (a.source + ABI.accLamportsOffset) <;>
  by_cases h2 : t.readU64 (a.destination + ABI.accLamportsOffset) ≤
      t.readU64 (a.destination + ABI.accLamportsOffset) + amount a s <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    AccountView.lamports, AccountView.setLamports, rawLoadU64, rawStoreU64, hlt, hwrap, h1, h2]

/-- Unfold the instruction on located accounts and its outcome, and decide their
    tests with the given facts. -/
syntax "run_framed" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run_framed [$hs,*]) => `(tactic| (
      unfold process Authority.requireSpend loadStateWord loadState isUsual requireInitialized
        requireValidState Authority.requireApproval frameKnown context
      unfold outcome refusal Framed.state invalidState ByDelegate Spec.allowance balance
        balancePtr
      simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
        loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
        bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, readU16_toUInt8, ite_run,
        keyEq_eq, requireKeyEq_eq, Option.bind,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_or, Bool.false_or,
        Bool.false_and,
        Bool.or_true, Bool.or_false, Bool.or_self, ↓reduceIte, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, ge_iff_le, beq_self_eq_true, bne_self_eq_false,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', $hs,*]
      try simp +decide [$hs,*]))

/-! ## Theorems -/

set_option maxHeartbeats 400000 in
/-- The instruction on located accounts does what `outcome` says. A mint that is
    checked is of the size of a mint: the frame that located it saw to that. -/
theorem process_framed (a : Accounts) (check : Option MintCheck) (s : SvmState)
    (hsize : ∀ c, check = some c → s.readU64 (c.mint + ABI.accDataLenOffset) = Mint.size) :
    process (context a s) frameKnown check s = outcome a check s := by
  have hfunds : s.readU64 (fieldPtr a.source TokenAccount.amount) < amount a s ↔
      ¬ amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.amount) := UInt64.not_le.symm
  have hallow : s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) < amount a s ↔
      ¬ amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) :=
    UInt64.not_le.symm
  -- What the mint check comes to, if there is one: `hcheck` below.
  rcases check with _ | c
  all_goals
    by_cases hs : s.readU8 (fieldPtr a.source TokenAccount.state) = AccountState.initialized
    rotate_left
    · obtain ⟨hw1, hw2⟩ := word_ne_of_state_ne s _ hs
      by_cases hs0 :
          s.readU8 (fieldPtr a.source TokenAccount.state) = AccountState.uninitialized
      · run_framed [hs, hw1, hw2, hs0]
      by_cases hsle : s.readU8 (fieldPtr a.source TokenAccount.state) ≤ AccountState.frozen
      rotate_left
      · run_framed [hs, hw1, hw2, hs0, hsle]
      by_cases hd0 :
          s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.uninitialized
      · run_framed [hs, hw1, hw2, hs0, hsle, hd0]
      by_cases hdle :
          s.readU8 (fieldPtr a.destination TokenAccount.state) ≤ AccountState.frozen
      · run_framed [hs, hw1, hw2, hs0, hsle, hd0, hdle]
      · run_framed [hs, hw1, hw2, hs0, hsle, hd0, hdle]
    by_cases hd :
        s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.initialized
    rotate_left
    · by_cases hd0 :
          s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.uninitialized
      · run_framed [hs, hd, hd0]
      by_cases hdle :
          s.readU8 (fieldPtr a.destination TokenAccount.state) ≤ AccountState.frozen
      · run_framed [hs, hd, hd0, hdle]
      · run_framed [hs, hd, hd0, hdle]
    by_cases hcov : amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.amount)
    rotate_left
    · run_framed [hs, hd, hfunds, hcov]
    by_cases hmint : KeyEq s (fieldPtr a.source TokenAccount.mint)
        (fieldPtr a.destination TokenAccount.mint)
    rotate_left
    · run_framed [hs, hd, hfunds, hcov, hmint]
    -- Only the checked form has a mint to check.
    first
      | (have hc := hsize c rfl
         rcases hm : mintRefusal s a.source c with _ | e
         rotate_left
         · have hcheck : requireMintMatches a.source c true s = .err e s := by
             rw [requireMintMatches_sized _ _ _ hc, hm]
           run_framed [hs, hd, hfunds, hcov, hmint, hm, hcheck]
         have hcheck : requireMintMatches a.source c true s = .ok () s := by
           rw [requireMintMatches_sized _ _ _ hc, hm])
      | (have hm : True := trivial
         have hcheck : True := trivial)
    by_cases htag : s.readU8 (fieldPtr a.source TokenAccount.delegateTag) = 1 <;>
    by_cases hkey : KeyEq s (fieldPtr a.source TokenAccount.delegate)
        (AccountView.keyPtr a.authority) <;>
    by_cases hle : amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) <;>
    by_cases hown : KeyEq s (fieldPtr a.source TokenAccount.owner)
        (AccountView.keyPtr a.authority)
    all_goals first
      | (run_framed [hs, hd, hfunds, hcov, hmint, hm, hcheck, htag, hkey, hallow, hle, hown]
         done)
      | skip
  -- What is left is refused by nothing: it is paid for and settled.
  all_goals
    have hspend : Authority.requireSpend a.source a.authority (some 0) (amount a s) true s =
        .ok () (charged a s) := by
      rw [requireSpend_eq]
      unfold charged ByDelegate Spec.allowance
      simp +decide [htag, hkey, hallow, hle, hown]
    unfold outcome
    generalize hrefusal : refusal a _ s = r
    have hr : r = none := by
      rw [← hrefusal]
      unfold refusal Framed.state invalidState ByDelegate Spec.allowance balance balancePtr
      simp +decide [Option.bind, hs, hd, hfunds, hcov, hmint, hm, htag, hkey, hallow, hle, hown]
    subst hr
    unfold process context frameKnown
    have hlamports : ∀ u, moveLamports {
        source := a.source, destination := a.destination, authority := a.authority,
        verdict := some 0, programId := some (programIdAfter a.ix), amount := amount a s } u =
          lamportsMoved a (amount a s) u := moveLamports_framed a s
    simp only []
    unfold loadStateWord loadState isUsual requireInitialized requireValidState
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
      SolanaM.fail, loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8,
      rawLoadU16, rawStoreU64, beq_iff_eq, UInt64.add_zero,
      readU16_toUInt8, ite_run, requireKeyEq_eq, ite_self,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
      decide_true, ge_iff_le, bne_self_eq_false,
      Bool.or_eq_true, Bool.not_eq_true', hs, hd, hcov, hmint, hspend, hcheck]
    generalize charged a s = t
    unfold settled Owned balance balancePtr programIdAfter requireOwnedByProgram
    by_cases hwrap :
        t.readU64 (fieldPtr a.destination TokenAccount.amount) + amount a s ≤
          t.readU64 (fieldPtr a.destination TokenAccount.amount) <;>
    by_cases hzero : amount a s = 0 <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
      requireKeyEq_eq, hwrap, hzero]
    all_goals (repeat' split) <;> simp_all
    -- Wrapped SOL is left with its lamports to move.
    all_goals exact moveLamports_framed a s _

namespace Spec.Checked

/-- The accounts of a `TransferChecked` in the usual shape. -/
def accounts (input : Ptr) (s : SvmState) : Framed.Accounts :=
  { source := source input, destination := destination input, authority := authority input,
    ix := ix input s }

/-- The mint and decimals it states. -/
def stated (input : Ptr) (s : SvmState) : MintCheck :=
  { mint := mint input, decimals := s.readU8 (ix input s + 17) }

end Spec.Checked

/-- A `TransferChecked` in the usual shape does what `Framed.outcome` says of its
    accounts, with the mint and decimals it states: whoever signed it, whatever the
    tokens and the amount. -/
theorem entrypoint_usual_checked (input : Ptr) (s : SvmState)
    (hfour : s.readU64 input = 4) (hframe : Spec.Checked.FrameOk input s) :
    entrypoint input s =
      outcome (Spec.Checked.accounts input s) (some (Spec.Checked.stated input s)) s := by
  have hsize := hframe.2.2.1
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hfour,
    show ((4 : UInt64) == 3) = false by decide, beq_self_eq_true, Bool.false_eq_true,
    parseCheckedFrame_eq, hframe, ↓reduceIte]
  exact process_framed (Spec.Checked.accounts input s) (some (Spec.Checked.stated input s)) s
    (fun c hc => by rw [← Option.some.inj hc]; exact hsize)

end LeanToken.Transfer

/-- info: 'LeanToken.Transfer.entrypoint_usual_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.entrypoint_usual_checked
