import LeanToken.Proofs.TransferChecked
import LeanToken.Proofs.Entry

/-
  A transfer on the general path: accounts from a table, whose sizes are still to be
  checked, and an authority whose verdict was asked for up front. Ownership of the
  accounts of a transfer that writes nothing is left to the caller.
-/

open LeanSVM

namespace LeanToken.Transfer

open Layout Framed

/-! ## Specification -/

namespace General

/-- What the general path hands to the instruction: the verdict `v` on the authority,
    and no program id. -/
def context (a : Accounts) (v : UInt64) (s : SvmState) : Context :=
  { source := a.source, destination := a.destination, authority := a.authority,
    amount := amount a s, verdict := some v, programId := none }

/-- Nothing established about the accounts, which are distinct. -/
abbrev known : Known := { selfTransfer := false, sized := false }

/-- Why a transfer on the general path is refused before anything is written, if it
    is: the first of these, in the order `spl-token` reports them.

    - The source or the destination is not 165 bytes long.
    - Then as on a frame: the states, the funds and the mints.
    - The authority is the delegate: it has not approved, or its allowance is short.
    - Otherwise: it is not the owner, or it has not approved. -/
def refusal (a : Accounts) (v : UInt64) (s : SvmState) : Option UInt64 :=
  let src := a.source
  let dst := a.destination
  if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if s.readU64 (dst + ABI.accDataLenOffset) ≠ TokenAccount.size then
    some Err.invalidAccountData
  else if ¬ (state src s = AccountState.initialized ∧ state dst s = AccountState.initialized) then
    some ((invalidState (state src s) <|> invalidState (state dst s)).getD
      TokenError.accountFrozen)
  else if balance src s < amount a s then some TokenError.insufficientFunds
  else if ¬ KeyEq s (fieldPtr src TokenAccount.mint) (fieldPtr dst TokenAccount.mint) then
    some TokenError.mintMismatch
  else if ByDelegate a s then
    if v ≠ 0 then some v
    else if Spec.allowance src s < amount a s then some TokenError.insufficientFunds else none
  else if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr a.authority) then
    some TokenError.ownerMismatch
  else if v ≠ 0 then some v
  else none

/-- What a transfer that nothing refuses does, where `s` is the state it began in and
    `t` the state once it has been paid for. A transfer of nothing writes no more.
    Otherwise the amount moves between the balances and, if the source then reads as
    wrapped SOL, so do the lamports behind it. -/
def settled (a : Accounts) (s t : SvmState) : SvmStep Unit :=
  let src := a.source
  let dst := a.destination
  let amount := amount a s
  if balance dst t + amount ≤ balance dst t then
    if amount ≠ 0 then .err Err.arithmeticOverflow t else .ok () t
  else
    let moved := (t.writeU64 (balancePtr src) (balance src s - amount)).writeU64
      (balancePtr dst) (balance dst t + amount)
    if moved.readU16 (fieldPtr src TokenAccount.state + 0) = nativeStateWord then
      lamportsMoved a amount moved
    else .ok () moved

/-- What a transfer between distinct accounts does on the general path. -/
def outcome (a : Accounts) (v : UInt64) (s : SvmState) : SvmStep Unit :=
  match refusal a v s with
  | some e => .err e s
  | none => settled a s (charged a s)

end General

open General

/-- Unfold the instruction on the general path and its outcome, and decide their
    tests with the given facts. -/
syntax "run_general" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| run_general [$hs,*]) => `(tactic| (
      unfold process Authority.requireSpend loadStateWord loadState isUsual requireInitialized
        requireValidState Authority.requireApproval General.known General.context
      unfold General.outcome General.refusal Framed.state invalidState ByDelegate
        Spec.allowance balance balancePtr
      simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
        loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
        AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, readU16_toUInt8,
        ite_run, keyEq_eq, requireKeyEq_eq, Option.bind,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_or, Bool.false_or,
        Bool.or_true, Bool.or_false, Bool.or_self, ↓reduceIte, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, ge_iff_le, beq_self_eq_true, bne_self_eq_false,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', $hs,*]
      try simp +decide [$hs,*]))

theorem process_general (a : Accounts) (v : UInt64) (s : SvmState) :
    process (General.context a v s) General.known none s = General.outcome a v s := by
  have hfunds : s.readU64 (fieldPtr a.source TokenAccount.amount) < amount a s ↔
      ¬ amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.amount) := UInt64.not_le.symm
  have hallow : s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) < amount a s ↔
      ¬ amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) :=
    UInt64.not_le.symm
  by_cases hls : s.readU64 (a.source + ABI.accDataLenOffset) = TokenAccount.size
  rotate_left
  · run_general [hls]
  by_cases hld : s.readU64 (a.destination + ABI.accDataLenOffset) = TokenAccount.size
  rotate_left
  · run_general [hls, hld]
  by_cases hs : s.readU8 (fieldPtr a.source TokenAccount.state) = AccountState.initialized
  rotate_left
  · obtain ⟨hw1, hw2⟩ := word_ne_of_state_ne s _ hs
    by_cases hs0 :
        s.readU8 (fieldPtr a.source TokenAccount.state) = AccountState.uninitialized
    · run_general [hls, hld, hs, hw1, hw2, hs0]
    by_cases hsle : s.readU8 (fieldPtr a.source TokenAccount.state) ≤ AccountState.frozen
    rotate_left
    · run_general [hls, hld, hs, hw1, hw2, hs0, hsle]
    by_cases hd0 :
        s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.uninitialized
    · run_general [hls, hld, hs, hw1, hw2, hs0, hsle, hd0]
    by_cases hdle :
        s.readU8 (fieldPtr a.destination TokenAccount.state) ≤ AccountState.frozen
    · run_general [hls, hld, hs, hw1, hw2, hs0, hsle, hd0, hdle]
    · run_general [hls, hld, hs, hw1, hw2, hs0, hsle, hd0, hdle]
  by_cases hd :
      s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.initialized
  rotate_left
  · by_cases hd0 :
        s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.uninitialized
    · run_general [hls, hld, hs, hd, hd0]
    by_cases hdle :
        s.readU8 (fieldPtr a.destination TokenAccount.state) ≤ AccountState.frozen
    · run_general [hls, hld, hs, hd, hd0, hdle]
    · run_general [hls, hld, hs, hd, hd0, hdle]
  by_cases hcov : amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.amount)
  rotate_left
  · run_general [hls, hld, hs, hd, hfunds, hcov]
  by_cases hmint : KeyEq s (fieldPtr a.source TokenAccount.mint)
      (fieldPtr a.destination TokenAccount.mint)
  rotate_left
  · run_general [hls, hld, hs, hd, hfunds, hcov, hmint]
  by_cases htag : s.readU8 (fieldPtr a.source TokenAccount.delegateTag) = 1 <;>
  by_cases hkey : KeyEq s (fieldPtr a.source TokenAccount.delegate)
      (AccountView.keyPtr a.authority) <;>
  by_cases hle : amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) <;>
  by_cases hown : KeyEq s (fieldPtr a.source TokenAccount.owner)
      (AccountView.keyPtr a.authority) <;>
  by_cases hv : v = 0
  all_goals first
    | (run_general [hls, hld, hs, hd, hfunds, hcov, hmint, htag, hkey, hallow, hle, hown, hv]
       done)
    | skip
  -- What is left is refused by nothing: it is paid for and settled.
  all_goals
    subst hv
    have hspend : Authority.requireSpend a.source a.authority (some 0) (amount a s) true s =
        .ok () (charged a s) := by
      rw [requireSpend_eq]
      unfold charged ByDelegate Spec.allowance
      simp +decide [htag, hkey, hallow, hle, hown]
    unfold General.outcome
    generalize hrefusal : General.refusal a 0 s = r
    have hr : r = none := by
      rw [← hrefusal]
      unfold General.refusal Framed.state invalidState ByDelegate Spec.allowance balance
        balancePtr
      simp +decide [hls, hld, hs, hd, hfunds, hcov, hmint, htag, hkey, hallow, hle, hown]
    subst hr
    unfold process General.context General.known
    simp only []
    unfold loadStateWord loadState isUsual requireInitialized requireValidState
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
      SolanaM.fail, loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8,
      rawLoadU16, rawStoreU64, AccountView.dataLen, beq_iff_eq, UInt64.add_zero,
      readU16_toUInt8, ite_run, requireKeyEq_eq, ite_self,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
      decide_true, ge_iff_le, bne_self_eq_false,
      Bool.or_eq_true, Bool.not_eq_true', hls, hld, hs, hd, hcov, hmint, hspend]
    generalize charged a s = t
    unfold General.settled balance balancePtr
    by_cases hwrap :
        t.readU64 (fieldPtr a.destination TokenAccount.amount) + amount a s ≤
          t.readU64 (fieldPtr a.destination TokenAccount.amount) <;>
    by_cases hzero : amount a s = 0 <;>
    simp [
      hwrap, hzero]
    all_goals (repeat' split) <;> simp_all
    all_goals exact moveLamports_framed a s _

/-! ## The general instance -/

/-- The accounts of a transfer as the general path reads them from its table. -/
def General.accountsOf (r : Request) (t : SvmState) : Accounts :=
  { source := t.readU64 r.accounts, destination := t.readU64 (r.accounts + 8),
    authority := t.readU64 (r.accounts + 16), ix := r.ix }

/-- The general instance of `Transfer`, between distinct accounts, does what
    `General.outcome` says with the verdict asked for up front, and then checks that
    the program owns the accounts of a transfer that wrote nothing. -/
theorem processTransfer_general (r : Request) (t : SvmState) (v : UInt64)
    (hdata : 9 ≤ t.readU64 r.ix) (hcount : 3 ≤ r.count) (hv : r.verdict 2 t = .ok v t)
    (hne : t.readU64 (r.accounts + 8) ≠ t.readU64 r.accounts) :
    processTransfer r t =
      SolanaM.bind (General.outcome (General.accountsOf r t) v)
        (fun _ => requireTransferOwned r 1) t := by
  have hself : (t.readU64 (r.accounts + 8) == t.readU64 r.accounts) = false := by
    simpa using hne
  have hproc := process_general (General.accountsOf r t) v t
  unfold General.context General.accountsOf Framed.amount at hproc
  unfold processTransfer Request.requireData Request.requireAccounts runTransferFor runTransfer
    transfer Request.account
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64,
    rawLoadU64, UInt64.add_zero, ge_iff_le, hdata, hcount, decide_true, ↓reduceIte,
    show ((1 : UInt64) + 1) = 2 from rfl, hv, show (1 : UInt64) * 8 = 8 from rfl,
    show (0 : UInt64) * 8 = 0 from rfl, show (2 : UInt64) * 8 = 16 from rfl,
    show ((2 : UInt64) - 1) * 8 = 8 from rfl, hself, Bool.false_eq_true]
  simp only [hproc]
  unfold General.accountsOf
  rfl

/-- A request whose data is not a batch is dispatched. -/
theorem serve_dispatch (r : Request) (t : SvmState) (hl : 1 ≤ t.readU64 r.ix)
    (hd : (t.readU8 (r.ix + 8) == Batch.discriminator) = false) :
    serve r t = dispatch r t := by
  unfold serve Request.requireData
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, loadU64, loadU8, rawLoadU64, rawLoadU8,
    UInt64.add_zero, ge_iff_le, hl, decide_true, ↓reduceIte, SolanaM.pure, hd,
    Bool.false_eq_true]

/-- A request whose data is a `Transfer` is served by its general instance. -/
theorem dispatch_transfer (r : Request) (t : SvmState)
    (hd : t.readU8 (r.ix + 8) = Transfer.discriminator) :
    dispatch r t = processTransfer r t := by
  have h9 : t.readU8 (r.ix + 8) ≤ 9 := by rw [hd]; decide
  have h3 : (t.readU8 (r.ix + 8) == Transfer.discriminator) = true := by rw [hd]; rfl
  unfold dispatch route
  simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, h9, h3, ↓reduceIte,
    Bool.false_eq_true]

/-- **A transfer authorized by a multisig.** On any input the runtime serializes, of
    up to 255 accounts, carrying a `Transfer` between two distinct accounts whose
    authority is a multisig that has approved, the entrypoint does what
    `General.outcome` says of those accounts with the verdict `0`, as for an
    authority that signed, in the state with its table written; then it checks that
    the program owns the accounts of a transfer that wrote nothing. -/
theorem entrypoint_multisig {s : SvmState} {input : Ptr} {n : Nat}
    (h : MultisigInput s input n 2)
    (hd : s.readU8 (entryAt s input n + 8) = discriminator)
    (hdata : 9 ≤ s.readU64 (entryAt s input n))
    (hne : accountOf s input 1 ≠ accountOf s input 0)
    (hend : Endorsed s (accountOf s input 2)
      (entryAt s input n + s.readU64 (entryAt s input n) + 8) (accountsAfter s input n 2)) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = SolanaM.bind
        (General.outcome
          { source := accountOf s input 0, destination := accountOf s input 1,
            authority := accountOf s input 2, ix := entryAt s input n } 0)
        (fun _ => requireTransferOwned r 1) t := by
  obtain ⟨r, t, hb, heq, hv⟩ := LeanToken.entrypoint_multisig h hend
  refine ⟨r, t, hb, ?_⟩
  obtain ⟨hixlo, hixno⟩ := h.serialized.above n (Nat.le_refl n)
  have hn3 : 3 ≤ n := by
    have := h.present; rw [show (2 : UInt64).toNat = 2 from rfl] at this; omega
  have hlen : t.readU64 r.ix = s.readU64 (entryAt s input n) := by
    rw [hb.ix, readU64_spared hb.spared _ hixlo (by bv_decide)]
  have hdisc : t.readU8 (r.ix + 8) = s.readU8 (entryAt s input n + 8) := by
    rw [hb.ix, readU8_spared hb.spared _ (by bv_decide)]
  have hslot : ∀ k : Nat, k < n → t.readU64 (r.accounts + 8 * UInt64.ofNat k) =
      accountOf s input k := fun k hk => hb.slots k hk
  have h0 := hslot 0 (by omega)
  have h1 := hslot 1 (by omega)
  have h2 := hslot 2 (by omega)
  simp only [show (8 : UInt64) * UInt64.ofNat 0 = 0 from rfl,
    show (8 : UInt64) * UInt64.ofNat 1 = 8 from rfl,
    show (8 : UInt64) * UInt64.ofNat 2 = 16 from rfl, UInt64.add_zero] at h0 h1 h2
  have hcount : 3 ≤ r.count := by
    rw [hb.count, UInt64.le_iff_toNat_le, toNat_ofNat_small h.small]; exact hn3
  rw [heq, serve_dispatch r t (by rw [hlen]; exact UInt64.le_trans (by decide) hdata) (by rw [hdisc, hd]; rfl),
    dispatch_transfer r t (by rw [hdisc, hd]),
    processTransfer_general r t 0 (by rw [hlen]; exact hdata) hcount hv
      (by rw [h0, h1]; exact hne)]
  unfold General.accountsOf
  rw [h0, h1, h2, hb.ix]

/-! ## Extra accounts -/

/-- On four accounts, an instruction none of the inline paths runs is served from a
    table of them: not a `TransferChecked`, an `ApproveChecked` or an
    `InitializeAccount`. -/
theorem _root_.LeanToken.Shaped.four_other {s : SvmState} {input : Ptr} (h : Shaped s input 4)
    (h12 : s.readU8 (entryAt s input 4 + 8) ≠ checkedDiscriminator)
    (h13 : s.readU8 (entryAt s input 4 + 8) ≠ Approve.checkedDiscriminator)
    (h1 : s.readU8 (entryAt s input 4 + 8) ≠ InitializeAccount.discriminator) :
    ∃ r t, Served s input 4 r t ∧ entrypoint input s = serve r t := by
  have hnum := h.numAccounts
  have hser := h.serialized
  have h0 := entryAt_zero_nondup hser (by omega)
  have hT : s.readU8 (entryAt s input 4 + 8) = checkedDiscriminator →
      s.readU8 (accountOf s input 3 + ABI.accIsSignerOffset) = 0 ∨
      s.readU64 (accountOf s input 3 + ABI.accDataLenOffset) = Multisig.size :=
    fun hd => absurd hd h12
  have hnot : ¬ Spec.Checked.FrameOk input s := not_checked_frame_of hser hT
  unfold entrypoint
  simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, hnum,
    show (UInt64.ofNat 4 == 3) = false by decide, show (UInt64.ofNat 4 == 4) = true by decide,
    Bool.false_eq_true, ↓reduceIte, parseCheckedFrame_eq, hnot]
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
  have hrest : ¬ (Four.parsed input s).rest = (Four.parsed input s).ix := by
    show ¬ Four.fourth input s = Four.ix input s
    rw [hfourth, hix]
    exact UInt64.ne_of_lt (hser.ascending 3 (by omega))
  have hdisc : s.readU8 ((Four.parsed input s).ix + 8) = s.readU8 (entryAt s input 4 + 8) := by
    show s.readU8 (Four.ix input s + 8) = _; rw [hix]
  rw [processFour_table input s (Four.parsed input s) (s.readU16 (Four.fourth input s))
    (by rw [parseFour_eq]; simp [h2, h3, h4])
    (fun ⟨_, _, hd'⟩ => h13 (by rw [← hdisc]; exact hd')) (by rw [hdisc]; exact h1)]
  exact h.parsed _ (Or.inr rfl) hix (by simp [hrest])
    (by show Four.first input = _; rw [accountOf_nondup _ _ _ h0]; rfl)
    (by show Four.second input s = _
        rw [hsecond, accountOf_nondup _ _ _ (by rw [← hsecond]; exact h2)])
    (by show Four.third input s = _
        rw [hthird, accountOf_nondup _ _ _ (by rw [← hthird]; exact h3)])
    (fun _ => by
      show Four.fourth input s = _
      rw [hfourth, accountOf_nondup _ _ _ (by rw [← hfourth]; exact h4nd)])

/-- The verdict on an authority that is not `Multisig`-sized: `0` if it signed. -/
theorem Request.verdict_ordinary (r : Request) (t : SvmState) (index : UInt64)
    (h : t.readU64 (t.readU64 (r.accounts + index * 8) + ABI.accDataLenOffset) ≠ Multisig.size) :
    r.verdict index t = .ok (if t.readU8 (t.readU64 (r.accounts + index * 8) +
      ABI.accIsSignerOffset) ≠ 0 then 0 else Err.missingRequiredSignature) t := by
  unfold Request.verdict Request.account
  by_cases hs : t.readU8 (t.readU64 (r.accounts + index * 8) + ABI.accIsSignerOffset) = 0 <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
    AccountView.dataLen, AccountView.isSigner, rawLoadU8, h, hs]

/-- **A transfer with extra accounts.** On any input the runtime serializes, of four
    to 255 accounts, carrying a `Transfer` between two distinct accounts whose
    authority is not a multisig, the entrypoint does what `General.outcome` says of
    those accounts, with the verdict `0` if the authority signed and a missing
    signature otherwise, in the state with its table written; then it checks that the
    program owns the accounts of a transfer that wrote nothing. -/
theorem entrypoint_extra {s : SvmState} {input : Ptr} {n : Nat}
    (h : Shaped s input n) (hn : 4 ≤ n)
    (hd : s.readU8 (entryAt s input n + 8) = discriminator)
    (hdata : 9 ≤ s.readU64 (entryAt s input n))
    (hne : accountOf s input 1 ≠ accountOf s input 0)
    (hord : s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) ≠ Multisig.size) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = SolanaM.bind
        (General.outcome
          { source := accountOf s input 0, destination := accountOf s input 1,
            authority := accountOf s input 2, ix := entryAt s input n }
          (if s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) ≠ 0 then 0
            else Err.missingRequiredSignature))
        (fun _ => requireTransferOwned r 1) t := by
  obtain ⟨r, t, hb, heq⟩ : ∃ r t, Served s input n r t ∧ entrypoint input s = serve r t := by
    rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
    · exact h.four_other (by rw [hd]; decide) (by rw [hd]; decide) (by rw [hd]; decide)
    · rw [h.many h5]; exact h.general
  refine ⟨r, t, hb, ?_⟩
  obtain ⟨hixlo, hixno⟩ := h.serialized.above n (Nat.le_refl n)
  obtain ⟨halo, hano⟩ := accountOf_above s input n _ h.serialized 2 (by omega)
  have hlen : t.readU64 r.ix = s.readU64 (entryAt s input n) := by
    rw [hb.ix, readU64_spared hb.spared _ hixlo (by bv_decide)]
  have hdisc : t.readU8 (r.ix + 8) = s.readU8 (entryAt s input n + 8) := by
    rw [hb.ix, readU8_spared hb.spared _ (by bv_decide)]
  have hslot : ∀ k : Nat, k < n → t.readU64 (r.accounts + 8 * UInt64.ofNat k) =
      accountOf s input k := fun k hk => hb.slots k hk
  have h0 := hslot 0 (by omega)
  have h1 := hslot 1 (by omega)
  have h2 := hslot 2 (by omega)
  simp only [show (8 : UInt64) * UInt64.ofNat 0 = 0 from rfl,
    show (8 : UInt64) * UInt64.ofNat 1 = 8 from rfl,
    show (8 : UInt64) * UInt64.ofNat 2 = 16 from rfl, UInt64.add_zero] at h0 h1 h2
  have hcount : 3 ≤ r.count := by
    rw [hb.count, UInt64.le_iff_toNat_le, toNat_ofNat_small h.small]
    show 3 ≤ n; omega
  have hv := Request.verdict_ordinary r t 2 (by
    rw [show (2 : UInt64) * 8 = 16 from rfl, h2,
      readU64_spared hb.spared _ (by bv_decide) (by bv_decide)]
    exact hord)
  rw [show (2 : UInt64) * 8 = 16 from rfl, h2,
    readU8_spared hb.spared _ (by bv_decide)] at hv
  rw [heq, serve_dispatch r t (by rw [hlen]; exact UInt64.le_trans (by decide) hdata)
      (by rw [hdisc, hd]; rfl),
    dispatch_transfer r t (by rw [hdisc, hd]),
    processTransfer_general r t _ (by rw [hlen]; exact hdata) hcount hv
      (by rw [h0, h1]; exact hne)]
  unfold General.accountsOf
  rw [h0, h1, h2, hb.ix]

end LeanToken.Transfer
