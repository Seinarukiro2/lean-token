import LeanToken.Proofs.Two

open LeanSVM

namespace LeanToken.SetAuthority

open Layout

/-! ## Specification -/

namespace Spec

/- The accounts, in the order the instruction takes them. -/
def account (input : Ptr) : AccountView := Two.first input
def authority (input : Ptr) (s : SvmState) : AccountView := Two.second input s

/-- Address of the instruction-data length. -/
def ix (input : Ptr) (s : SvmState) : Ptr := Two.ix input s

/- The data: which authority to set, and the new one or none. -/
def kind (input : Ptr) (s : SvmState) : UInt8 := s.readU8 (ix input s + Data.authorityType)
def newTag (input : Ptr) (s : SvmState) : UInt8 := s.readU8 (ix input s + Data.newTag)
def newKey (input : Ptr) (s : SvmState) : Ptr := ix input s + Data.newAuthority

/-- The usual shape of a `SetAuthority`: two accounts whose authority signed, and
    the discriminator of the instruction. -/
structure Usual (input : Ptr) (s : SvmState) : Prop where
  signed        : Two.Signed input s
  discriminator : s.readU8 (ix input s + 8) = discriminator

/-- The data is too short, names no kind of authority, or carries a new authority
    in no valid form. -/
def Malformed (input : Ptr) (s : SvmState) : Prop :=
  s.readU64 (ix input s + 0) < 3 ∨ AuthorityType.closeAccount < kind input s ∨
  (newTag input s ≠ 0 ∧ ¬ (newTag input s = 1 ∧ 35 ≤ s.readU64 (ix input s + 0)))

instance (input : Ptr) (s : SvmState) : Decidable (Malformed input s) := by
  unfold Malformed; infer_instance

/-- The state with the optional key at `tag`, `key` set to the new authority, or
    cleared if there is none. -/
def optionSet (tag key : Ptr) (input : Ptr) (s : SvmState) : SvmState :=
  if newTag input s ≠ 0 then keyCopied key (newKey input s) (s.writeU8 (tag + 0) 1)
  else s.writeU8 (tag + 0) 0

/-- The state with the account given a new owner. The delegation does not pass on,
    and neither does the close authority of wrapped SOL. -/
def ownerSet (input : Ptr) (s : SvmState) : SvmState :=
  let acc := account input
  let named := keyCopied (fieldPtr acc TokenAccount.owner) (newKey input s) s
  let undelegated := (named.writeU8 (fieldPtr acc TokenAccount.delegateTag + 0) 0).writeU64
    (fieldPtr acc TokenAccount.delegatedAmount + 0) 0
  if undelegated.readU8 (fieldPtr acc TokenAccount.nativeTag + 0) = 1 then
    undelegated.writeU8 (fieldPtr acc TokenAccount.closeAuthTag + 0) 0
  else undelegated

/-- Require that the key at `current` is the authority that signed, then go on. -/
def held (current : Ptr) (input : Ptr) (s : SvmState) (next : SvmStep Unit) : SvmStep Unit :=
  if KeyEq s current (AccountView.keyPtr (authority input s)) then next
  else .err TokenError.ownerMismatch s

/-- On a token account: its owner, which cannot be cleared, or its close authority,
    which until set is the owner's to set. -/
def onAccount (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let acc := account input
  let state := s.readU8 (fieldPtr acc TokenAccount.state + 0)
  let owner := fieldPtr acc TokenAccount.owner
  if state ≠ AccountState.initialized then
    .err ((invalidState state).getD TokenError.accountFrozen) s
  else if kind input s = AuthorityType.accountOwner then
    held owner input s
      (if newTag input s = 0 then .err TokenError.invalidInstruction s
       else .ok () (ownerSet input s))
  else if kind input s = AuthorityType.closeAccount then
    let current :=
      if s.readU8 (fieldPtr acc TokenAccount.closeAuthTag + 0) = 1
      then fieldPtr acc TokenAccount.closeAuth else owner
    held current input s (.ok () (optionSet (fieldPtr acc TokenAccount.closeAuthTag)
      (fieldPtr acc TokenAccount.closeAuth) input s))
  else .err TokenError.authorityTypeNotSupported s

/-- On a mint: its mint authority or its freeze authority, neither of which can be
    set again once cleared. -/
def onMint (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let mint := account input
  let initialized := s.readU8 (fieldPtr mint Mint.isInitialized + 0)
  if initialized ≠ 1 then
    .err (if initialized = 0 then Err.uninitializedAccount else Err.invalidAccountData) s
  else if kind input s = AuthorityType.mintTokens then
    if s.readU8 (fieldPtr mint Mint.authorityTag + 0) ≠ 1 then .err TokenError.fixedSupply s
    else held (fieldPtr mint Mint.authority) input s (.ok () (optionSet
      (fieldPtr mint Mint.authorityTag) (fieldPtr mint Mint.authority) input s))
  else if kind input s = AuthorityType.freezeAccount then
    if s.readU8 (fieldPtr mint Mint.freezeAuthTag + 0) ≠ 1 then
      .err TokenError.mintCannotFreeze s
    else held (fieldPtr mint Mint.freezeAuth) input s (.ok () (optionSet
      (fieldPtr mint Mint.freezeAuthTag) (fieldPtr mint Mint.freezeAuth) input s))
  else .err TokenError.authorityTypeNotSupported s

/-- What a `SetAuthority` in the usual shape does. What the account is, its size
    alone tells. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  let size := s.readU64 (account input + ABI.accDataLenOffset)
  if Malformed input s then .err TokenError.invalidInstruction s
  else if size = TokenAccount.size then onAccount input s
  else if size = Mint.size then onMint input s
  else .err Err.invalidArgument s

end Spec

open Spec

/-! ## Theorems -/

/-- The instruction on the accounts of the usual shape does what `outcome` says. -/
theorem process_usual (input : Ptr) (s : SvmState) :
    process (account input) (authority input s) (ix input s) (some 0) s = outcome input s := by
  have hlt3 : s.readU64 (ix input s) < 3 ↔ ¬ (3 : UInt64) ≤ s.readU64 (ix input s) :=
    UInt64.not_le.symm
  have hkind : AuthorityType.closeAccount < s.readU8 (ix input s + Data.authorityType) ↔
      ¬ s.readU8 (ix input s + Data.authorityType) ≤ AuthorityType.closeAccount :=
    UInt8.not_le.symm
  unfold process requireData processAccount processMint setOption requireMint
    requireValidState Authority.requireOwner Authority.requireApproval
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, SolanaM.fail,
    loadU8, loadU64, storeU64, storeU8, rawLoadU64, rawLoadU8, rawStoreU64, rawStoreU8,
    AccountView.dataLen, bne_iff_ne, ne_eq, beq_iff_eq, UInt64.add_zero, ite_run,
    requireKeyEq_eq, copyKey_eq]
  unfold outcome Malformed onAccount onMint held optionSet ownerSet invalidState kind newTag
    newKey
  simp only [UInt64.add_zero, hlt3, hkind]
  by_cases hlen : (3 : UInt64) ≤ s.readU64 (ix input s)
  rotate_left
  · simp +decide [hlen]
  by_cases hk : s.readU8 (ix input s + Data.authorityType) ≤ AuthorityType.closeAccount
  rotate_left
  · simp +decide [hlen, hk]
  by_cases htag0 : s.readU8 (ix input s + Data.newTag) = 0 <;>
  by_cases htag1 : s.readU8 (ix input s + Data.newTag) = 1 <;>
  by_cases h35 : (35 : UInt64) ≤ s.readU64 (ix input s)
  all_goals first
    | (simp +decide [hlen, hk, htag0, htag1, h35]; done)
    | (rw [htag0] at htag1; exact absurd htag1 (by decide))
    | skip
  -- What is left has well-formed data: no new authority, or one in full.
  all_goals
    by_cases hacc : s.readU64 (account input + ABI.accDataLenOffset) = TokenAccount.size
    · by_cases hstate :
          s.readU8 (fieldPtr (account input) TokenAccount.state) = AccountState.initialized
      rotate_left
      · by_cases h0 : s.readU8 (fieldPtr (account input) TokenAccount.state) =
            AccountState.uninitialized <;>
        by_cases hle : s.readU8 (fieldPtr (account input) TokenAccount.state) ≤
            AccountState.frozen <;>
        simp +decide [hlen, hk, htag0, htag1, h35, hacc, hstate, h0, hle]
      by_cases hk2 : s.readU8 (ix input s + Data.authorityType) = AuthorityType.accountOwner <;>
      by_cases hk3 : s.readU8 (ix input s + Data.authorityType) = AuthorityType.closeAccount <;>
      by_cases hown : KeyEq s (fieldPtr (account input) TokenAccount.owner)
          (AccountView.keyPtr (authority input s)) <;>
      by_cases hctag : s.readU8 (fieldPtr (account input) TokenAccount.closeAuthTag) = 1 <;>
      by_cases hckey : KeyEq s (fieldPtr (account input) TokenAccount.closeAuth)
          (AccountView.keyPtr (authority input s)) <;>
      simp +decide [hlen, hk, htag0, htag1, h35, hacc, hstate, hk2, hk3, hown, hctag, hckey]
      all_goals first
        | (rw [hk2] at hk3; exact absurd hk3 (by decide))
        | ((repeat' split) <;> simp_all)
    by_cases hmint : s.readU64 (account input + ABI.accDataLenOffset) = Mint.size
    · by_cases hinit : s.readU8 (fieldPtr (account input) Mint.isInitialized) = 1
      rotate_left
      · by_cases hinit0 : s.readU8 (fieldPtr (account input) Mint.isInitialized) = 0 <;>
        simp +decide [hlen, hk, htag0, htag1, h35, hmint, hinit, hinit0]
      by_cases hk0 : s.readU8 (ix input s + Data.authorityType) = AuthorityType.mintTokens <;>
      by_cases hk1 : s.readU8 (ix input s + Data.authorityType) = AuthorityType.freezeAccount <;>
      by_cases hmtag : s.readU8 (fieldPtr (account input) Mint.authorityTag) = 1 <;>
      by_cases hmkey : KeyEq s (fieldPtr (account input) Mint.authority)
          (AccountView.keyPtr (authority input s)) <;>
      by_cases hftag : s.readU8 (fieldPtr (account input) Mint.freezeAuthTag) = 1 <;>
      by_cases hfkey : KeyEq s (fieldPtr (account input) Mint.freezeAuth)
          (AccountView.keyPtr (authority input s)) <;>
      simp +decide [hlen, hk, htag0, htag1, h35, hmint, hinit, hk0, hk1, hmtag, hmkey,
        hftag, hfkey]
      all_goals (rw [hk0] at hk1; exact absurd hk1 (by decide))
    simp +decide [hlen, hk, htag0, htag1, h35, hacc, hmint]

/-- A `SetAuthority` in the usual shape does what `outcome` says. -/
theorem entrypoint_usual (input : Ptr) (s : SvmState) (h : Usual input s) :
    entrypoint input s = outcome input s := by
  have hdisc := h.discriminator
  have hproc := process_usual input s
  simp only [Spec.account, Spec.authority, Spec.ix, Two.first] at hdisc hproc
  unfold entrypoint dispatchTwo discriminatorByte
  simp +decide only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.signed.twoAccounts, Two.parseTwo_signed input s
    h.signed, Two.hasApproved_signed input s h.signed, hdisc,
    ↓reduceIte, UInt64.add_zero]
  rw [hproc]
  cases outcome input s <;> rfl

end LeanToken.SetAuthority

/-- info: 'LeanToken.SetAuthority.entrypoint_usual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.SetAuthority.entrypoint_usual
