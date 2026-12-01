import LeanToken.Proofs.MintTo
import LeanToken.Proofs.Burn
import LeanToken.Proofs.TransferGeneral

/-
  `MintTo` and `Burn` on the general path: accounts from a table, an authority whose
  verdict was asked for up front, and the ownership of accounts that nothing is
  written to left to the caller.
-/

open LeanSVM

namespace LeanToken

open Layout

namespace MintTo.General

/-- The accounts of a mint and the address of its instruction-data length. -/
structure Accounts where
  mint        : AccountView
  destination : AccountView
  authority   : AccountView
  ix          : Ptr

def amount (a : Accounts) (s : SvmState) : UInt64 := s.readU64 (a.ix + 9)

def context (a : Accounts) (v : UInt64) (s : SvmState) : Context :=
  { mint := a.mint, destination := a.destination, authority := a.authority,
    verdict := some v, programId := none, amount := amount a s }

/-- Why minting is refused, if it is: as in the usual shape, and last the verdict on
    the authority. -/
def refusal (decimals : Option UInt8) (a : Accounts) (v : UInt64) (s : SvmState) :
    Option UInt64 :=
  let mint := a.mint
  let dst := a.destination
  let state := s.readU8 (fieldPtr dst TokenAccount.state + 0)
  let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
  if s.readU64 (dst + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized then
    some ((invalidState state).getD TokenError.accountFrozen)
  else if s.readU16 (fieldPtr dst TokenAccount.state + 0) = nativeStateWord then
    some TokenError.nativeNotSupported
  else if ¬ KeyEq s (AccountView.keyPtr mint) (fieldPtr dst TokenAccount.mint) then
    some TokenError.mintMismatch
  else if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then some Err.invalidAccountData
  else if initialized ≠ 1 then
    some (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData)
  else if decimals ≠ none ∧ decimals ≠ some (s.readU8 (fieldPtr mint Mint.decimals + 0)) then
    some TokenError.mintDecimalsMismatch
  else if s.readU8 (fieldPtr mint Mint.authorityTag + 0) ≠ 1 then some TokenError.fixedSupply
  else if ¬ KeyEq s (fieldPtr mint Mint.authority) (AccountView.keyPtr a.authority) then
    some TokenError.ownerMismatch
  else if v ≠ 0 then some v
  else none

def supply (a : Accounts) (s : SvmState) : UInt64 := s.readU64 (fieldPtr a.mint Mint.supply)
def balance (a : Accounts) (s : SvmState) : UInt64 :=
  s.readU64 (fieldPtr a.destination TokenAccount.amount)

/-- The state with the amount added to the supply and to the destination balance. -/
def minted (a : Accounts) (s : SvmState) : SvmState :=
  (s.writeU64 (fieldPtr a.mint Mint.supply) (supply a s + amount a s)).writeU64
    (fieldPtr a.destination TokenAccount.amount) (balance a s + amount a s)

/-- What a mint does on the general path: refused, or an overflow, or for an amount
    of zero nothing, or the supply and the balance both grow by the amount. -/
def outcome (decimals : Option UInt8) (a : Accounts) (v : UInt64) (s : SvmState) :
    SvmStep Unit :=
  match refusal decimals a v s with
  | some e => .err e s
  | none =>
    if supply a s + amount a s ≤ supply a s then
      if amount a s ≠ 0 then .err TokenError.overflow s else .ok () s
    else if balance a s + amount a s < balance a s then .err TokenError.overflow s
    else .ok () (minted a s)

theorem process_general (decimals : Option UInt8) (a : Accounts) (v : UInt64) (s : SvmState) :
    process (context a v s) decimals s = outcome decimals a v s := by
  have hflag : fieldPtr a.mint Mint.isInitialized = fieldPtr a.mint Mint.decimals + 1 := by
    unfold fieldPtr; rw [UInt64.add_assoc]; rfl
  unfold process requirePlain loadStateWord requireValidState requireMint
    requireMintWithDecimals Authority.requireApproval context
  unfold outcome refusal invalidState minted supply balance
  rcases decimals with _ | d
  all_goals
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
      AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
      ite_run, requireKeyEq_eq, readU16_eq_flagged, hflag]
    by_cases hlen : s.readU64 (a.destination + ABI.accDataLenOffset) = TokenAccount.size
    rotate_left
    · simp +decide [hlen]
    by_cases hstate :
        s.readU8 (fieldPtr a.destination TokenAccount.state) = AccountState.initialized
    rotate_left
    · have hword : ¬ s.readU16 (fieldPtr a.destination TokenAccount.state) =
          plainStateWord := by
        intro hw; rw [← readU16_toUInt8, hw] at hstate; exact hstate (by decide)
      by_cases h0 : s.readU8 (fieldPtr a.destination TokenAccount.state) =
          AccountState.uninitialized <;>
      by_cases hle : s.readU8 (fieldPtr a.destination TokenAccount.state) ≤
          AccountState.frozen <;>
      simp +decide [readU16_toUInt8, hlen, hstate, hword, h0, hle]
    by_cases hnative :
        s.readU16 (fieldPtr a.destination TokenAccount.state) = nativeStateWord
    · simp +decide [hlen, hstate, hnative]
    by_cases hmint : KeyEq s (AccountView.keyPtr a.mint)
        (fieldPtr a.destination TokenAccount.mint)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint]
    by_cases hmlen : s.readU64 (a.mint + ABI.accDataLenOffset) = Mint.size
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen]
    by_cases hinit : s.readU8 (fieldPtr a.mint Mint.decimals + 1) = 1
    rotate_left
    · by_cases hinit0 : s.readU8 (fieldPtr a.mint Mint.decimals + 1) = 0 <;>
      simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hinit0]
    first
      | (by_cases hdec : s.readU8 (fieldPtr a.mint Mint.decimals) = d
         rotate_left
         · have hdec' : ¬ d = s.readU8 (fieldPtr a.mint Mint.decimals) :=
             fun h => hdec h.symm
           simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec,
             hdec'])
      | have hdec : True := trivial
    by_cases htag : s.readU8 (fieldPtr a.mint Mint.authorityTag) = 1
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag]
    by_cases hauth : KeyEq s (fieldPtr a.mint Mint.authority) (AccountView.keyPtr a.authority)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag, hauth]
    by_cases hv : v = 0
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag, hauth,
        hv]
    subst hv
    have hgrow : s.readU64 (fieldPtr a.destination TokenAccount.amount) + amount a s <
          s.readU64 (fieldPtr a.destination TokenAccount.amount) ↔
        ¬ s.readU64 (fieldPtr a.destination TokenAccount.amount) ≤
          s.readU64 (fieldPtr a.destination TokenAccount.amount) + amount a s :=
      UInt64.not_le.symm
    by_cases hwrap : s.readU64 (fieldPtr a.mint Mint.supply) + amount a s ≤
        s.readU64 (fieldPtr a.mint Mint.supply) <;>
    by_cases hzero : amount a s = 0 <;>
    by_cases hfits : s.readU64 (fieldPtr a.destination TokenAccount.amount) ≤
        s.readU64 (fieldPtr a.destination TokenAccount.amount) + amount a s <;>
    simp +decide [readU16_toUInt8, hlen, hstate, hnative, hmint, hmlen, hinit, hdec, htag, hauth,
      hgrow, hwrap, hzero, hfits]
    all_goals (repeat' split) <;> simp_all

end MintTo.General

/-- Authorizing a spend by an authority with the verdict `v`: the delegate is charged
    its allowance, the owner nothing, if `v` is `0`; otherwise either is refused with
    `v`, and anyone else as not the owner. -/
theorem requireSpend_some (src authority : AccountView) (v amount : UInt64) (s : SvmState) :
    Authority.requireSpend src authority (some v) amount true s =
      if s.readU8 (fieldPtr src TokenAccount.delegateTag + 0) = 1 ∧
          KeyEq s (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr authority) then
        if v ≠ 0 then .err v s
        else if Transfer.Spec.allowance src s < amount then .err TokenError.insufficientFunds s
        else .ok () (Transfer.Spec.spent src amount s)
      else if KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr authority) then
        if v ≠ 0 then .err v s else .ok () s
      else .err TokenError.ownerMismatch s := by
  by_cases hv : v = 0
  · subst hv; rw [Transfer.requireSpend_eq]; simp
  unfold Authority.requireSpend Authority.requireApproval
  by_cases htag : s.readU8 (fieldPtr src TokenAccount.delegateTag) = 1 <;>
  by_cases hkey : KeyEq s (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr authority) <;>
  by_cases hown : KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr authority) <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.fail,
    loadU64, loadU8, rawLoadU8, keyEq_eq, requireKeyEq_eq, htag, hkey, hown, hv]

namespace Burn.General

/-- The accounts of a burn and the address of its instruction-data length. -/
structure Accounts where
  source    : AccountView
  mint      : AccountView
  authority : AccountView
  ix        : Ptr

def amount (a : Accounts) (s : SvmState) : UInt64 := s.readU64 (a.ix + 9)

def context (a : Accounts) (v : UInt64) (s : SvmState) : Context :=
  { source := a.source, mint := a.mint, authority := a.authority,
    verdict := some v, programId := none, amount := amount a s }

def balance (a : Accounts) (s : SvmState) : UInt64 :=
  s.readU64 (fieldPtr a.source TokenAccount.amount)

/-- The authority is the delegate of the source. -/
def ByDelegate (a : Accounts) (s : SvmState) : Prop :=
  s.readU8 (fieldPtr a.source TokenAccount.delegateTag + 0) = 1 ∧
  KeyEq s (fieldPtr a.source TokenAccount.delegate) (AccountView.keyPtr a.authority)

instance (a : Accounts) (s : SvmState) : Decidable (ByDelegate a s) := by
  unfold ByDelegate; infer_instance

/-- Why burning is refused, if it is: as in the usual shape, with the verdict on the
    authority where it approves, which an ownerless source does not ask for. -/
def refusal (decimals : Option UInt8) (a : Accounts) (v : UInt64) (s : SvmState) :
    Option UInt64 :=
  let src := a.source
  let mint := a.mint
  let state := s.readU8 (fieldPtr src TokenAccount.state + 0)
  let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
  if s.readU64 (src + ABI.accDataLenOffset) ≠ TokenAccount.size then some Err.invalidAccountData
  else if state ≠ AccountState.initialized ∧ (invalidState state).isSome then invalidState state
  else if s.readU64 (mint + ABI.accDataLenOffset) ≠ Mint.size then some Err.invalidAccountData
  else if initialized ≠ 1 then
    some (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData)
  else if state ≠ AccountState.initialized then some TokenError.accountFrozen
  else if s.readU16 (fieldPtr src TokenAccount.state + 0) = nativeStateWord then
    some TokenError.nativeNotSupported
  else if balance a s < amount a s then some TokenError.insufficientFunds
  else if ¬ KeyEq s (AccountView.keyPtr mint) (fieldPtr src TokenAccount.mint) then
    some TokenError.mintMismatch
  else if decimals ≠ none ∧ decimals ≠ some (s.readU8 (fieldPtr mint Mint.decimals + 0)) then
    some TokenError.mintDecimalsMismatch
  else if Ownerless src s then none
  else if ByDelegate a s then
    if v ≠ 0 then some v
    else if Transfer.Spec.allowance src s < amount a s then some TokenError.insufficientFunds
    else none
  else if ¬ KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr a.authority) then
    some TokenError.ownerMismatch
  else if v ≠ 0 then some v
  else none

/-- The state once whoever authorized the burn has been charged for it. -/
def charged (a : Accounts) (s : SvmState) : SvmState :=
  if ¬ Ownerless a.source s ∧ ByDelegate a s then
    Transfer.Spec.spent a.source (amount a s) s
  else s

/-- What a burn that nothing refuses does: for an amount of zero nothing more, an
    amount over the supply an overflow, and otherwise the amount leaves the balance
    and the supply. -/
def settled (a : Accounts) (s t : SvmState) : SvmStep Unit :=
  let supply := t.readU64 (fieldPtr a.mint Mint.supply)
  if supply ≤ supply - amount a s then
    if amount a s ≠ 0 then .err TokenError.overflow t else .ok () t
  else
    .ok () ((t.writeU64 (fieldPtr a.source TokenAccount.amount) (balance a s - amount a s)).writeU64
      (fieldPtr a.mint Mint.supply) (supply - amount a s))

def outcome (decimals : Option UInt8) (a : Accounts) (v : UInt64) (s : SvmState) :
    SvmStep Unit :=
  match refusal decimals a v s with
  | some e => .err e s
  | none => settled a s (charged a s)

set_option maxHeartbeats 1600000 in
-- The walk covers both forms, and the source and the mint each in every state.
theorem process_general (decimals : Option UInt8) (a : Accounts) (v : UInt64) (s : SvmState) :
    process (context a v s) decimals s = outcome decimals a v s := by
  unfold process loadStateWord requireValidState requireMint context
  unfold outcome refusal invalidState settled charged ByDelegate Transfer.Spec.allowance balance
  rcases decimals with _ | d
  all_goals
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
      loadU64, loadU8, loadU16, storeU64, rawLoadU64, rawLoadU8, rawLoadU16, rawStoreU64,
      AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero,
      ite_run, requireKeyEq_eq, ownerless_eq, requireSpend_some, Transfer.Spec.allowance]
    by_cases hlen : s.readU64 (a.source + ABI.accDataLenOffset) = TokenAccount.size
    rotate_left
    · simp +decide [hlen]
    by_cases hmlen : s.readU64 (a.mint + ABI.accDataLenOffset) = Mint.size <;>
    by_cases hinit : s.readU8 (fieldPtr a.mint Mint.isInitialized) = 1 <;>
    by_cases hinit0 : s.readU8 (fieldPtr a.mint Mint.isInitialized) = 0
    all_goals
      by_cases hstate :
          s.readU8 (fieldPtr a.source TokenAccount.state) = AccountState.initialized
      rotate_left
      · have hword : ¬ s.readU16 (fieldPtr a.source TokenAccount.state) =
            plainStateWord := by
          intro hw; rw [← readU16_toUInt8, hw] at hstate; exact hstate (by decide)
        by_cases h0 : s.readU8 (fieldPtr a.source TokenAccount.state) =
            AccountState.uninitialized <;>
        by_cases hle : s.readU8 (fieldPtr a.source TokenAccount.state) ≤
            AccountState.frozen <;>
        simp +decide [readU16_toUInt8, hlen, hstate, hword, h0, hle, hmlen, hinit, hinit0]
    all_goals first
      | (simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hinit0]; done)
      | (rw [hinit] at hinit0; exact absurd hinit0 (by decide))
      | skip
    by_cases hnative :
        s.readU16 (fieldPtr a.source TokenAccount.state) = nativeStateWord
    · simp +decide [hlen, hstate, hmlen, hinit, hnative]
    have hfunds : s.readU64 (fieldPtr a.source TokenAccount.amount) < amount a s ↔
        ¬ amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.amount) :=
      UInt64.not_le.symm
    by_cases hcov : amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.amount)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov]
    by_cases hmint : KeyEq s (AccountView.keyPtr a.mint) (fieldPtr a.source TokenAccount.mint)
    rotate_left
    · simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov, hmint]
    first
      | (by_cases hdec : s.readU8 (fieldPtr a.mint Mint.decimals) = d
         rotate_left
         · have hdec' : ¬ d = s.readU8 (fieldPtr a.mint Mint.decimals) :=
             fun h => hdec h.symm
           simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov,
             hmint, hdec, hdec'])
      | have hdec : True := trivial
    have hallow : s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) < amount a s ↔
        ¬ amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) :=
      UInt64.not_le.symm
    by_cases hnobody : Ownerless a.source s <;>
    by_cases hd : s.readU8 (fieldPtr a.source TokenAccount.delegateTag) = 1 ∧
        KeyEq s (fieldPtr a.source TokenAccount.delegate) (AccountView.keyPtr a.authority) <;>
    by_cases hle : amount a s ≤ s.readU64 (fieldPtr a.source TokenAccount.delegatedAmount) <;>
    by_cases hown : KeyEq s (fieldPtr a.source TokenAccount.owner)
        (AccountView.keyPtr a.authority) <;>
    by_cases hv : v = 0 <;>
    simp +decide [readU16_toUInt8, hlen, hstate, hmlen, hinit, hnative, hfunds, hcov, hmint, hdec,
      hallow, hnobody, hd, hle, hown, hv]
    all_goals (repeat' split) <;> simp_all

end Burn.General

/-! ## The general instances -/

/-- The decimals stated by the checked form, read from the data at `ix`. -/
def statedAt (checked : Bool) (ix : Ptr) (t : SvmState) : Option UInt8 :=
  if checked then some (t.readU8 (ix + 17)) else none

/-- The accounts of a mint as the general path reads them from its table. -/
def MintTo.General.accountsOf (r : Request) (t : SvmState) : MintTo.General.Accounts :=
  { mint := t.readU64 r.accounts, destination := t.readU64 (r.accounts + 8),
    authority := t.readU64 (r.accounts + 16), ix := r.ix }

/-- The accounts of a burn as the general path reads them from its table. -/
def Burn.General.accountsOf (r : Request) (t : SvmState) : Burn.General.Accounts :=
  { source := t.readU64 r.accounts, mint := t.readU64 (r.accounts + 8),
    authority := t.readU64 (r.accounts + 16), ix := r.ix }

/-- The general instance of `MintTo`, or with `checked` of `MintToChecked`, does what
    `MintTo.General.outcome` says, then checks that the program owns the first two
    accounts if nothing was minted. -/
theorem processMintTo_general (checked : Bool) (r : Request) (t : SvmState) (v : UInt64)
    (hdata : (if checked then 10 else 9) ≤ t.readU64 r.ix) (hcount : 3 ≤ r.count)
    (hv : r.verdict 2 t = .ok v t) :
    (if checked then processMintToChecked r false else processMintTo r false) t =
      SolanaM.bind (MintTo.General.outcome (statedAt checked r.ix t)
        (MintTo.General.accountsOf r t) v) (fun _ => requireFirstTwoOwned r) t := by
  have hproc := MintTo.General.process_general (statedAt checked r.ix t)
    (MintTo.General.accountsOf r t) v t
  unfold MintTo.General.context MintTo.General.accountsOf MintTo.General.amount at hproc
  cases checked
  · have h9 : (9 : UInt64) ≤ t.readU64 r.ix := hdata
    unfold processMintTo runMintTo mintTo threeAt Request.requireData Request.requireAccounts
      Parsed.amount
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64,
      rawLoadU64, UInt64.add_zero, ge_iff_le, h9, hcount, decide_true,
      ↓reduceIte, hv, Bool.false_eq_true, statedAt] at hproc ⊢
    simp only [hproc]
    try unfold MintTo.General.accountsOf
    rfl
  · have h10 : (10 : UInt64) ≤ t.readU64 r.ix := hdata
    unfold processMintToChecked runMintToChecked mintTo threeAt Request.requireData
      Request.requireAccounts Parsed.amount
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64,
      loadU8, rawLoadU64, rawLoadU8, UInt64.add_zero, ge_iff_le, h10, hcount, decide_true,
      ↓reduceIte, hv, Bool.false_eq_true, statedAt] at hproc ⊢
    simp only [hproc]
    try unfold MintTo.General.accountsOf
    rfl

/-- The general instance of `Burn`, or with `checked` of `BurnChecked`, does what
    `Burn.General.outcome` says, then checks that the program owns the first two
    accounts if nothing was burned. -/
theorem processBurn_general (checked : Bool) (r : Request) (t : SvmState) (v : UInt64)
    (hdata : (if checked then 10 else 9) ≤ t.readU64 r.ix) (hcount : 3 ≤ r.count)
    (hv : r.verdict 2 t = .ok v t) :
    (if checked then processBurnChecked r false else processBurn r false) t =
      SolanaM.bind (Burn.General.outcome (statedAt checked r.ix t)
        (Burn.General.accountsOf r t) v) (fun _ => requireFirstTwoOwned r) t := by
  have hproc := Burn.General.process_general (statedAt checked r.ix t)
    (Burn.General.accountsOf r t) v t
  unfold Burn.General.context Burn.General.accountsOf Burn.General.amount at hproc
  cases checked
  · have h9 : (9 : UInt64) ≤ t.readU64 r.ix := hdata
    unfold processBurn runBurn burn threeAt Request.requireData Request.requireAccounts
      Parsed.amount
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64,
      rawLoadU64, UInt64.add_zero, ge_iff_le, h9, hcount, decide_true,
      ↓reduceIte, hv, Bool.false_eq_true, statedAt] at hproc ⊢
    simp only [hproc]
    try unfold Burn.General.accountsOf
    rfl
  · have h10 : (10 : UInt64) ≤ t.readU64 r.ix := hdata
    unfold processBurnChecked runBurnChecked burn threeAt Request.requireData
      Request.requireAccounts Parsed.amount
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, loadU64,
      loadU8, rawLoadU64, rawLoadU8, UInt64.add_zero, ge_iff_le, h10, hcount, decide_true,
      ↓reduceIte, hv, Bool.false_eq_true, statedAt] at hproc ⊢
    simp only [hproc]
    try unfold Burn.General.accountsOf
    rfl

/-- A request whose data is a `MintTo`, or a `MintToChecked`, is served by its general
    instance. -/
theorem dispatch_mintTo (checked : Bool) (r : Request) (t : SvmState)
    (hd : t.readU8 (r.ix + 8) = if checked then MintTo.checkedDiscriminator
      else MintTo.discriminator) :
    dispatch r t = (if checked then processMintToChecked r false else processMintTo r false) t := by
  cases checked
  · have h9 : t.readU8 (r.ix + 8) ≤ 9 := by rw [hd]; decide
    have h3 : (t.readU8 (r.ix + 8) == Transfer.discriminator) = false := by rw [hd]; rfl
    have h7 : (t.readU8 (r.ix + 8) == MintTo.discriminator) = true := by rw [hd]; rfl
    unfold dispatch route
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, h9, h3, h7,
      ↓reduceIte, Bool.false_eq_true]
  · have h9 : ¬ t.readU8 (r.ix + 8) ≤ 9 := by rw [hd]; decide
    have h16 : t.readU8 (r.ix + 8) ≤ 16 := by rw [hd]; decide
    have h12 : (t.readU8 (r.ix + 8) == Transfer.checkedDiscriminator) = false := by rw [hd]; rfl
    have h13 : (t.readU8 (r.ix + 8) == Approve.checkedDiscriminator) = false := by rw [hd]; rfl
    have h14 : (t.readU8 (r.ix + 8) == MintTo.checkedDiscriminator) = true := by rw [hd]; rfl
    unfold dispatch route
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, h9, h16, h12, h13,
      h14, ↓reduceIte, Bool.false_eq_true]

/-- A request whose data is a `Burn`, or a `BurnChecked`, is served by its general
    instance. -/
theorem dispatch_burn (checked : Bool) (r : Request) (t : SvmState)
    (hd : t.readU8 (r.ix + 8) = if checked then Burn.checkedDiscriminator
      else Burn.discriminator) :
    dispatch r t = (if checked then processBurnChecked r false else processBurn r false) t := by
  cases checked
  · have h9 : t.readU8 (r.ix + 8) ≤ 9 := by rw [hd]; decide
    have h3 : (t.readU8 (r.ix + 8) == Transfer.discriminator) = false := by rw [hd]; rfl
    have h7 : (t.readU8 (r.ix + 8) == MintTo.discriminator) = false := by rw [hd]; rfl
    have h8 : (t.readU8 (r.ix + 8) == Burn.discriminator) = true := by rw [hd]; rfl
    unfold dispatch route
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, h9, h3, h7, h8,
      ↓reduceIte, Bool.false_eq_true]
  · have h9 : ¬ t.readU8 (r.ix + 8) ≤ 9 := by rw [hd]; decide
    have h16 : t.readU8 (r.ix + 8) ≤ 16 := by rw [hd]; decide
    have h12 : (t.readU8 (r.ix + 8) == Transfer.checkedDiscriminator) = false := by rw [hd]; rfl
    have h13 : (t.readU8 (r.ix + 8) == Approve.checkedDiscriminator) = false := by rw [hd]; rfl
    have h14 : (t.readU8 (r.ix + 8) == MintTo.checkedDiscriminator) = false := by rw [hd]; rfl
    have h15 : (t.readU8 (r.ix + 8) == Burn.checkedDiscriminator) = true := by rw [hd]; rfl
    unfold dispatch route
    simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8, h9, h16, h12, h13,
      h14, h15, ↓reduceIte, Bool.false_eq_true]

/-- What a table of the input's accounts and the data say, read in the state it was
    written in, is what they say in the input. -/
theorem Served.reads {s : SvmState} {input : Ptr} {n : Nat} {r : Request} {t : SvmState}
    (h : Shaped s input n) (hb : Served s input n r t) (hn : 3 ≤ n) (checked : Bool) :
    t.readU64 r.ix = s.readU64 (entryAt s input n) ∧
    t.readU8 (r.ix + 8) = s.readU8 (entryAt s input n + 8) ∧
    statedAt checked r.ix t = statedAt checked (entryAt s input n) s ∧
    t.readU64 r.accounts = accountOf s input 0 ∧
    t.readU64 (r.accounts + 8) = accountOf s input 1 ∧
    t.readU64 (r.accounts + 16) = accountOf s input 2 ∧
    3 ≤ r.count := by
  obtain ⟨hixlo, hixno⟩ := h.serialized.above n (Nat.le_refl n)
  have hslot : ∀ k : Nat, k < n → t.readU64 (r.accounts + 8 * UInt64.ofNat k) =
      accountOf s input k := fun k hk => hb.slots k hk
  have h0 := hslot 0 (by omega)
  have h1 := hslot 1 (by omega)
  have h2 := hslot 2 (by omega)
  simp only [show (8 : UInt64) * UInt64.ofNat 0 = 0 from rfl,
    show (8 : UInt64) * UInt64.ofNat 1 = 8 from rfl,
    show (8 : UInt64) * UInt64.ofNat 2 = 16 from rfl, UInt64.add_zero] at h0 h1 h2
  refine ⟨?_, ?_, ?_, h0, h1, h2, ?_⟩
  · rw [hb.ix, readU64_spared hb.spared _ hixlo (by bv_decide)]
  · rw [hb.ix, readU8_spared hb.spared _ (by bv_decide)]
  · cases checked
    · rfl
    · simp only [statedAt, ↓reduceIte]
      rw [hb.ix, readU8_spared hb.spared _ (by bv_decide)]
  · rw [hb.count, UInt64.le_iff_toNat_le, toNat_ofNat_small h.small]
    show 3 ≤ n; omega

/-- Serving a `MintTo` or a `MintToChecked` from a table of the input's accounts, with
    the verdict `v` on its authority. -/
theorem MintTo.serve_general (checked : Bool) {s : SvmState} {input : Ptr} {n : Nat}
    {r : Request} {t : SvmState} (h : Shaped s input n) (hb : Served s input n r t)
    (hn : 3 ≤ n) (v : UInt64)
    (hd : s.readU8 (entryAt s input n + 8) =
      if checked then MintTo.checkedDiscriminator else MintTo.discriminator)
    (hdata : (if checked then 10 else 9) ≤ s.readU64 (entryAt s input n))
    (hv : r.verdict 2 t = .ok v t) :
    serve r t = SolanaM.bind
      (MintTo.General.outcome (statedAt checked (entryAt s input n) s)
        { mint := accountOf s input 0, destination := accountOf s input 1,
          authority := accountOf s input 2, ix := entryAt s input n } v)
      (fun _ => requireFirstTwoOwned r) t := by
  obtain ⟨hlen, hdisc, hstated, h0, h1, h2, hcount⟩ := Served.reads h hb hn checked
  have hdata' : (if checked then 10 else 9) ≤ t.readU64 r.ix := by rw [hlen]; exact hdata
  rw [Transfer.serve_dispatch r t (by
        rw [hlen]; exact UInt64.le_trans (by cases checked <;> decide) hdata)
      (by rw [hdisc, hd]; cases checked <;> rfl),
    dispatch_mintTo checked r t (by rw [hdisc, hd]),
    processMintTo_general checked r t v hdata' hcount hv]
  unfold MintTo.General.accountsOf
  rw [hstated, h0, h1, h2, hb.ix]

/-- Serving a `Burn` or a `BurnChecked` from a table of the input's accounts, with the
    verdict `v` on its authority. -/
theorem Burn.serve_general (checked : Bool) {s : SvmState} {input : Ptr} {n : Nat}
    {r : Request} {t : SvmState} (h : Shaped s input n) (hb : Served s input n r t)
    (hn : 3 ≤ n) (v : UInt64)
    (hd : s.readU8 (entryAt s input n + 8) =
      if checked then Burn.checkedDiscriminator else Burn.discriminator)
    (hdata : (if checked then 10 else 9) ≤ s.readU64 (entryAt s input n))
    (hv : r.verdict 2 t = .ok v t) :
    serve r t = SolanaM.bind
      (Burn.General.outcome (statedAt checked (entryAt s input n) s)
        { source := accountOf s input 0, mint := accountOf s input 1,
          authority := accountOf s input 2, ix := entryAt s input n } v)
      (fun _ => requireFirstTwoOwned r) t := by
  obtain ⟨hlen, hdisc, hstated, h0, h1, h2, hcount⟩ := Served.reads h hb hn checked
  have hdata' : (if checked then 10 else 9) ≤ t.readU64 r.ix := by rw [hlen]; exact hdata
  rw [Transfer.serve_dispatch r t (by
        rw [hlen]; exact UInt64.le_trans (by cases checked <;> decide) hdata)
      (by rw [hdisc, hd]; cases checked <;> rfl),
    dispatch_burn checked r t (by rw [hdisc, hd]),
    processBurn_general checked r t v hdata' hcount hv]
  unfold Burn.General.accountsOf
  rw [hstated, h0, h1, h2, hb.ix]

/-- The verdict on an ordinary authority third in a table of the input's accounts. -/
theorem Served.verdict_ordinary {s : SvmState} {input : Ptr} {n : Nat} {r : Request}
    {t : SvmState} (h : Shaped s input n) (hb : Served s input n r t) (hn : 3 ≤ n)
    (hord : s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) ≠ Multisig.size) :
    r.verdict 2 t = .ok (if s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) ≠ 0 then 0
      else Err.missingRequiredSignature) t := by
  obtain ⟨halo, hano⟩ := accountOf_above s input n _ h.serialized 2 (by omega)
  obtain ⟨_, _, _, _, _, h2, _⟩ := Served.reads h hb hn false
  have hv := Transfer.Request.verdict_ordinary r t 2 (by
    rw [show (2 : UInt64) * 8 = 16 from rfl, h2,
      readU64_spared hb.spared _ (by bv_decide) (by bv_decide)]
    exact hord)
  rw [show (2 : UInt64) * 8 = 16 from rfl, h2, readU8_spared hb.spared _ (by bv_decide)] at hv
  exact hv

/-- The input is served from a table, with four accounts or more, for an instruction
    none of the inline paths runs on four. -/
theorem Shaped.served_four_or_more {s : SvmState} {input : Ptr} {n : Nat}
    (h : Shaped s input n) (hn : 4 ≤ n)
    (h12 : s.readU8 (entryAt s input n + 8) ≠ Transfer.checkedDiscriminator)
    (h13 : s.readU8 (entryAt s input n + 8) ≠ Approve.checkedDiscriminator)
    (h1 : s.readU8 (entryAt s input n + 8) ≠ InitializeAccount.discriminator) :
    ∃ r t, Served s input n r t ∧ entrypoint input s = serve r t := by
  rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
  · exact h.four_other h12 h13 h1
  · rw [h.many h5]; exact h.general

/-- **`MintTo` and `MintToChecked` with a multisig**, on any input: exactly
    `MintTo.General.outcome` with the verdict `0`. -/
theorem MintTo.entrypoint_multisig (checked : Bool) {s : SvmState} {input : Ptr} {n : Nat}
    (h : MultisigInput s input n 2)
    (hd : s.readU8 (entryAt s input n + 8) =
      if checked then MintTo.checkedDiscriminator else MintTo.discriminator)
    (hdata : (if checked then 10 else 9) ≤ s.readU64 (entryAt s input n))
    (hend : Endorsed s (accountOf s input 2)
      (entryAt s input n + s.readU64 (entryAt s input n) + 8) (accountsAfter s input n 2)) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = SolanaM.bind
        (MintTo.General.outcome (statedAt checked (entryAt s input n) s)
          { mint := accountOf s input 0, destination := accountOf s input 1,
            authority := accountOf s input 2, ix := entryAt s input n } 0)
        (fun _ => requireFirstTwoOwned r) t := by
  obtain ⟨r, t, hb, heq, hv⟩ := LeanToken.entrypoint_multisig h hend
  have hn : 3 ≤ n := by
    have := h.present; rw [show (2 : UInt64).toNat = 2 from rfl] at this; omega
  exact ⟨r, t, hb, by rw [heq]; exact MintTo.serve_general checked h.toShaped hb hn 0 hd hdata hv⟩

/-- **`MintTo` and `MintToChecked` with extra accounts** and an ordinary authority:
    exactly `MintTo.General.outcome`, with the verdict `0` if the authority signed. -/
theorem MintTo.entrypoint_extra (checked : Bool) {s : SvmState} {input : Ptr} {n : Nat}
    (h : Shaped s input n) (hn : 4 ≤ n)
    (hd : s.readU8 (entryAt s input n + 8) =
      if checked then MintTo.checkedDiscriminator else MintTo.discriminator)
    (hdata : (if checked then 10 else 9) ≤ s.readU64 (entryAt s input n))
    (hord : s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) ≠ Multisig.size) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = SolanaM.bind
        (MintTo.General.outcome (statedAt checked (entryAt s input n) s)
          { mint := accountOf s input 0, destination := accountOf s input 1,
            authority := accountOf s input 2, ix := entryAt s input n }
          (if s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) ≠ 0 then 0
            else Err.missingRequiredSignature))
        (fun _ => requireFirstTwoOwned r) t := by
  obtain ⟨r, t, hb, heq⟩ := h.served_four_or_more hn
    (by rw [hd]; cases checked <;> decide) (by rw [hd]; cases checked <;> decide)
    (by rw [hd]; cases checked <;> decide)
  exact ⟨r, t, hb, by
    rw [heq]
    exact MintTo.serve_general checked h hb (by omega) _ hd hdata
      (Served.verdict_ordinary h hb (by omega) hord)⟩

/-- **`Burn` and `BurnChecked` with a multisig**, on any input: exactly
    `Burn.General.outcome` with the verdict `0`. -/
theorem Burn.entrypoint_multisig (checked : Bool) {s : SvmState} {input : Ptr} {n : Nat}
    (h : MultisigInput s input n 2)
    (hd : s.readU8 (entryAt s input n + 8) =
      if checked then Burn.checkedDiscriminator else Burn.discriminator)
    (hdata : (if checked then 10 else 9) ≤ s.readU64 (entryAt s input n))
    (hend : Endorsed s (accountOf s input 2)
      (entryAt s input n + s.readU64 (entryAt s input n) + 8) (accountsAfter s input n 2)) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = SolanaM.bind
        (Burn.General.outcome (statedAt checked (entryAt s input n) s)
          { source := accountOf s input 0, mint := accountOf s input 1,
            authority := accountOf s input 2, ix := entryAt s input n } 0)
        (fun _ => requireFirstTwoOwned r) t := by
  obtain ⟨r, t, hb, heq, hv⟩ := LeanToken.entrypoint_multisig h hend
  have hn : 3 ≤ n := by
    have := h.present; rw [show (2 : UInt64).toNat = 2 from rfl] at this; omega
  exact ⟨r, t, hb, by rw [heq]; exact Burn.serve_general checked h.toShaped hb hn 0 hd hdata hv⟩

/-- **`Burn` and `BurnChecked` with extra accounts** and an ordinary authority:
    exactly `Burn.General.outcome`, with the verdict `0` if the authority signed. -/
theorem Burn.entrypoint_extra (checked : Bool) {s : SvmState} {input : Ptr} {n : Nat}
    (h : Shaped s input n) (hn : 4 ≤ n)
    (hd : s.readU8 (entryAt s input n + 8) =
      if checked then Burn.checkedDiscriminator else Burn.discriminator)
    (hdata : (if checked then 10 else 9) ≤ s.readU64 (entryAt s input n))
    (hord : s.readU64 (accountOf s input 2 + ABI.accDataLenOffset) ≠ Multisig.size) :
    ∃ r t, Served s input n r t ∧
      entrypoint input s = SolanaM.bind
        (Burn.General.outcome (statedAt checked (entryAt s input n) s)
          { source := accountOf s input 0, mint := accountOf s input 1,
            authority := accountOf s input 2, ix := entryAt s input n }
          (if s.readU8 (accountOf s input 2 + ABI.accIsSignerOffset) ≠ 0 then 0
            else Err.missingRequiredSignature))
        (fun _ => requireFirstTwoOwned r) t := by
  obtain ⟨r, t, hb, heq⟩ := h.served_four_or_more hn
    (by rw [hd]; cases checked <;> decide) (by rw [hd]; cases checked <;> decide)
    (by rw [hd]; cases checked <;> decide)
  exact ⟨r, t, hb, by
    rw [heq]
    exact Burn.serve_general checked h hb (by omega) _ hd hdata
      (Served.verdict_ordinary h hb (by omega) hord)⟩

end LeanToken
