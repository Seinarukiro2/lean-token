import LeanToken.Proofs.Basic

/-
  No approval, no write. An instruction whose authority has not approved is refused,
  in the state it began in: whatever else is true of its accounts, it has written
  nothing by the time the approval is asked for.
-/

open LeanSVM

namespace LeanToken

open Layout

/-- The step failed, having written nothing. -/
def Refused {α : Type} (r : SvmStep α) (s : SvmState) : Prop :=
  match r with
  | .ok _ _ => False
  | .err _ s' => s' = s

/-- The step wrote nothing, whether it failed or not. -/
def Kept {α : Type} (r : SvmStep α) (s : SvmState) : Prop :=
  match r with
  | .ok _ s' => s' = s
  | .err _ s' => s' = s

theorem kept_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : Kept (m s) s) (hf : ∀ a, Kept (f a s) s) : Kept (SolanaM.bind m f s) s := by
  unfold SolanaM.bind
  cases hr : m s with
  | ok a s' => rw [hr] at hm; cases hm; exact hf a
  | err c s' => rw [hr] at hm; exact hm

/-- After steps that wrote nothing, a refusal is still one in the state begun in. -/
theorem refused_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : Kept (m s) s) (hf : ∀ a, Refused (f a s) s) : Refused (SolanaM.bind m f s) s := by
  unfold SolanaM.bind
  cases hr : m s with
  | ok a s' => rw [hr] at hm; cases hm; exact hf a
  | err c s' => rw [hr] at hm; exact hm

/-- Nothing after a refusal is run. -/
theorem refused_then {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    (hm : Refused (m s) s) : Refused (SolanaM.bind m f s) s := by
  unfold SolanaM.bind
  cases hr : m s with
  | ok a s' => rw [hr] at hm; exact hm.elim
  | err c s' => rw [hr] at hm; exact hm

theorem kept_pure {α : Type} (a : α) (s : SvmState) : Kept (SolanaM.pure a s) s := rfl
theorem kept_fail {α : Type} (e : UInt64) (s : SvmState) :
    Kept (SolanaM.fail (α := α) e s) s := rfl
theorem refused_fail {α : Type} (e : UInt64) (s : SvmState) :
    Refused (SolanaM.fail (α := α) e s) s := rfl
theorem kept_require (c : Bool) (e : UInt64) (s : SvmState) :
    Kept (SolanaM.require c e s) s := by
  unfold SolanaM.require; cases c <;> rfl
theorem kept_loadU8 (p o : UInt64) (s : SvmState) : Kept (loadU8 p o s) s := rfl
theorem kept_loadU16 (p o : UInt64) (s : SvmState) : Kept (loadU16 p o s) s := rfl
theorem kept_loadU64 (p o : UInt64) (s : SvmState) : Kept (loadU64 p o s) s := rfl
theorem kept_dataLen (acc : AccountView) (s : SvmState) :
    Kept (AccountView.dataLen acc s) s := rfl
theorem kept_keyEq (a b : Ptr) (s : SvmState) : Kept (keyEq a b s) s := by
  rw [keyEq_eq]; rfl
theorem kept_requireKeyEq (a b : Ptr) (e : UInt64) (s : SvmState) :
    Kept (requireKeyEq a b e s) s := by
  rw [requireKeyEq_eq]; split <;> rfl

/-- A step whose outcome is known leaves the rest to refuse. -/
theorem refused_after {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {a : α}
    (hm : m s = .ok a s) (hf : Refused (f a s) s) : Refused (SolanaM.bind m f s) s := by
  unfold SolanaM.bind; rw [hm]; exact hf

/-- Steps in sequence associate, so that a sequence can be read from its head. -/
theorem bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    (m.bind f).bind g = m.bind fun a => (f a).bind g := by
  funext s
  unfold SolanaM.bind
  cases m s <;> rfl

/- Not proved by `rfl` alone: as a definitional rewrite it has the kernel compare
   whole instructions before and after. -/
theorem pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (SolanaM.pure a).bind f = f a := by
  funext s; rfl

theorem loadU64_eq (p o : UInt64) (s : SvmState) :
    loadU64 p o s = .ok (s.readU64 (p + o)) s := rfl

theorem loadU8_eq (p o : UInt64) (s : SvmState) :
    loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl

/-- Close a goal that a single step wrote nothing. More steps are added below. -/
syntax "kept_leaf" : tactic
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_pure _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_fail _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_require _ _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_loadU8 _ _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_loadU16 _ _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_loadU64 _ _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_dataLen _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_keyEq _ _ _)
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireKeyEq _ _ _ _)

/-- Show that steps in sequence, each of which wrote nothing, wrote nothing. -/
macro "kept" : tactic => `(tactic|
  repeat' first
    | kept_leaf
    | with_reducible refine kept_bind ?_ (fun _ => ?_)
    | split
    | dsimp only)

theorem kept_loadState (acc : AccountView) (sized : Bool) (s : SvmState) :
    Kept (loadState acc sized s) s := by
  unfold loadState; simp only [Bind.bind]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_loadState _ _ _)

theorem kept_loadStateWord (acc : AccountView) (sized : Bool) (s : SvmState) :
    Kept (loadStateWord acc sized s) s := by
  unfold loadStateWord; simp only [Bind.bind]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_loadStateWord _ _ _)

theorem kept_requireValidState (state : UInt8) (s : SvmState) :
    Kept (requireValidState state s) s := by
  unfold requireValidState; simp only [Bind.bind]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireValidState _ _)

theorem kept_requireUsable (acc : AccountView) (s : SvmState) :
    Kept (requireUsable acc s) s := by
  unfold requireUsable; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireUsable _ _)

theorem kept_requirePlain (acc : AccountView) (s : SvmState) :
    Kept (requirePlain acc s) s := by
  unfold requirePlain; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requirePlain _ _)

theorem kept_requireMint (mint : AccountView) (sized : Bool) (s : SvmState) :
    Kept (requireMint mint sized s) s := by
  unfold requireMint; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireMint _ _ _)

theorem kept_requireMintWithDecimals (mint : AccountView) (decimals : UInt8) (sized : Bool)
    (s : SvmState) : Kept (requireMintWithDecimals mint decimals sized s) s := by
  unfold requireMintWithDecimals; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireMintWithDecimals _ _ _ _)

theorem kept_requireMintMatches (acc : AccountView) (check : MintCheck) (sized : Bool)
    (s : SvmState) : Kept (requireMintMatches acc check sized s) s := by
  unfold requireMintMatches; simp only [Bind.bind]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireMintMatches _ _ _ _)

/-- The authority has not approved: with no verdict it did not sign, and a verdict
    is an error. `Authority.verdict` gives such a verdict to an authority that did
    not sign and to a multisig short of signers. -/
def Unapproved (authority : AccountView) (verdict? : Option UInt64) (s : SvmState) : Prop :=
  match verdict? with
  | none => s.readU8 (authority + ABI.accIsSignerOffset) = 0
  | some v => v ≠ 0

/-- What an authority that has not approved is refused with. -/
def approvalError (verdict? : Option UInt64) : UInt64 :=
  match verdict? with
  | none => Err.missingRequiredSignature
  | some v => v

theorem requireApproval_unapproved (authority : AccountView) (verdict? : Option UInt64)
    (s : SvmState) (h : Unapproved authority verdict? s) :
    Authority.requireApproval authority verdict? s = .err (approvalError verdict?) s := by
  unfold Authority.requireApproval approvalError
  cases verdict? with
  | none =>
    have h0 : s.readU8 (authority + ABI.accIsSignerOffset) = 0 := h
    simp [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, AccountView.isSigner,
      Pure.pure, SolanaM.pure, rawLoadU8, h0]
  | some v =>
    have hv : v ≠ 0 := h
    simp [SolanaM.fail, hv]

/-- Requiring the owner of an account to have approved, when the authority has
    not: refused, as somebody else or as not having approved. -/
theorem requireOwner_unapproved (expected : Ptr) (authority : AccountView)
    (verdict? : Option UInt64) (s : SvmState) (h : Unapproved authority verdict? s) :
    Refused (Authority.requireOwner expected authority verdict? s) s := by
  unfold Authority.requireOwner
  by_cases hkey : KeyEq s expected (AccountView.keyPtr authority) <;>
  simp [Bind.bind, SolanaM.bind, requireKeyEq_eq, requireApproval_unapproved _ _ _ h, hkey,
    Refused]

/-- Authorizing a spend, when the authority has not approved: refused, whether it
    is the delegate, the owner or neither. -/
theorem requireSpend_unapproved (src authority : AccountView) (verdict? : Option UInt64)
    (amount : UInt64) (consume : Bool) (s : SvmState) (h : Unapproved authority verdict? s) :
    Refused (Authority.requireSpend src authority verdict? amount consume s) s := by
  unfold Authority.requireSpend
  by_cases htag : s.readU8 (fieldPtr src TokenAccount.delegateTag) = 1 <;>
  by_cases hkey : KeyEq s (fieldPtr src TokenAccount.delegate) (AccountView.keyPtr authority) <;>
  by_cases hown : KeyEq s (fieldPtr src TokenAccount.owner) (AccountView.keyPtr authority) <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, loadU8, rawLoadU8, keyEq_eq,
    requireKeyEq_eq, requireApproval_unapproved _ _ _ h, htag, hkey, hown, Refused]

theorem kept_revokeSource (src : AccountView) (s : SvmState) :
    Kept (Revoke.loadSource src s) s := by
  unfold Revoke.loadSource; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_revokeSource _ _)

theorem kept_setAuthorityData (ix : Ptr) (s : SvmState) :
    Kept (SetAuthority.requireData ix s) s := by
  unfold SetAuthority.requireData; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_setAuthorityData _ _)

theorem kept_unwrapData (ix : Ptr) (s : SvmState) :
    Kept (UnwrapLamports.requireData ix s) s := by
  unfold UnwrapLamports.requireData; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_unwrapData _ _)

theorem kept_requireWrapped (acc : AccountView) (s : SvmState) :
    Kept (requireWrapped acc s) s := by
  unfold requireWrapped; simp only [Bind.bind, Pure.pure]; kept
macro_rules | `(tactic| kept_leaf) => `(tactic| with_reducible exact kept_requireWrapped _ _)

theorem requireApproval_refused (authority : AccountView) (verdict? : Option UInt64)
    (s : SvmState) (h : Unapproved authority verdict? s) :
    Refused (Authority.requireApproval authority verdict? s) s := by
  rw [requireApproval_unapproved _ _ _ h]; rfl

/-- Close a goal that a single step refuses. -/
syntax "refuse_leaf" : tactic
macro_rules | `(tactic| refuse_leaf) => `(tactic| with_reducible exact refused_fail _ _)
macro_rules
  | `(tactic| refuse_leaf) => `(tactic| with_reducible exact requireApproval_refused _ _ _ (by assumption))
macro_rules
  | `(tactic| refuse_leaf) => `(tactic| with_reducible exact requireOwner_unapproved _ _ _ _ (by assumption))
macro_rules
  | `(tactic| refuse_leaf) => `(tactic| with_reducible exact requireSpend_unapproved _ _ _ _ _ _ (by assumption))

/-- Show that an instruction refuses: it reads and checks, writing nothing, until a
    step refuses. A step that writes before one refuses leaves the goal open. -/
macro "refuse" : tactic => `(tactic|
  repeat' first
    | refuse_leaf
    | (with_reducible refine refused_then ?_; refuse_leaf)
    | (with_reducible refine refused_after (ownerless_eq _ _) ?_
       simp only [*, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte])
    | (with_reducible refine refused_after (by assumption) ?_)
    | (with_reducible refine refused_after (loadU64_eq _ _ _) ?_)
    | (with_reducible refine refused_bind ?_ (fun _ => ?_); focus (kept; done))
    | with_reducible refine refused_then ?_
    | split
    | dsimp only)

end LeanToken

namespace LeanToken

/-! ## The instructions -/

/-- A transfer whose authority has not approved is refused, having written
    nothing: in any shape, checked or not, to another account or the same. -/
theorem Transfer.process_unapproved (ctx : Transfer.Context) (known : Transfer.Known)
    (check : Option MintCheck) (s : SvmState) (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (Transfer.process ctx known check s) s := by
  unfold Transfer.process Transfer.requireInitialized
  simp only [Bind.bind, Pure.pure]
  refuse

/-- Minting whose authority has not approved is refused, having written nothing. -/
theorem MintTo.process_unapproved (ctx : MintTo.Context) (decimals : Option UInt8)
    (s : SvmState) (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (MintTo.process ctx decimals s) s := by
  unfold MintTo.process
  simp only [Bind.bind, Pure.pure]
  refuse

/-- Burning from an account that somebody owns, when the authority has not
    approved, is refused, having written nothing. -/
theorem Burn.process_unapproved (ctx : Burn.Context) (decimals : Option UInt8)
    (s : SvmState) (howned : ¬ Ownerless ctx.source s)
    (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (Burn.process ctx decimals s) s := by
  unfold Burn.process
  simp only [Bind.bind, Pure.pure]
  refuse

/-- Closing an account that somebody owns, when the authority has not approved, is
    refused, having written nothing. -/
theorem CloseAccount.process_unapproved (ctx : CloseAccount.Context) (s : SvmState)
    (howned : ¬ Ownerless ctx.source s) (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (CloseAccount.process ctx s) s := by
  unfold CloseAccount.process
  simp only [Bind.bind]
  refuse

/-- An approval whose owner has not approved is refused, having written nothing. -/
theorem Approve.process_unapproved (ctx : Approve.Context) (check : Option MintCheck)
    (s : SvmState) (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (Approve.process ctx check s) s := by
  unfold Approve.process
  simp only [Bind.bind]
  refuse

/-- Revoking, when the authority has not approved, is refused, having written
    nothing. -/
theorem Revoke.process_unapproved (src authority : AccountView) (verdict? : Option UInt64)
    (s : SvmState) (h : Unapproved authority verdict? s) :
    Refused (Revoke.process src authority verdict? s) s := by
  unfold Revoke.process
  simp only [Bind.bind]
  refuse

/-- Setting an authority, when the current one has not approved, is refused, having
    written nothing: on an account or a mint, whichever authority it is. -/
theorem SetAuthority.process_unapproved (account authority : AccountView) (ix : Ptr)
    (verdict? : Option UInt64) (s : SvmState) (h : Unapproved authority verdict? s) :
    Refused (SetAuthority.process account authority ix verdict? s) s := by
  unfold SetAuthority.process SetAuthority.processAccount SetAuthority.processMint
  simp only [Bind.bind, Pure.pure]
  refuse

/-- Freezing or thawing, when the freeze authority has not approved, is refused,
    having written nothing. -/
theorem ToggleState.process_unapproved (ctx : ToggleState.Context) (freeze : Bool)
    (s : SvmState) (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (ToggleState.process ctx freeze s) s := by
  unfold ToggleState.process
  simp only [Bind.bind]
  refuse

/-- Unwrapping lamports, when the authority has not approved, is refused, having
    written nothing. -/
theorem UnwrapLamports.process_unapproved (ctx : UnwrapLamports.Context) (s : SvmState)
    (h : Unapproved ctx.authority ctx.verdict s) :
    Refused (UnwrapLamports.process ctx s) s := by
  unfold UnwrapLamports.process
  simp only [Bind.bind, Pure.pure]
  refuse

/-- Withdrawing excess lamports, when the authority has not approved, is refused,
    having written nothing. A mint without an authority withdraws as itself, and
    there the authority's own signature is asked for, which an account that is not
    a multisig and has not approved lacks. -/
theorem WithdrawExcessLamports.process_unapproved (ctx : WithdrawExcessLamports.Context)
    (s : SvmState) (h : Unapproved ctx.authority ctx.verdict s)
    (hsig : s.readU64 (ctx.authority + ABI.accDataLenOffset) ≠ Layout.Multisig.size →
      s.readU8 (ctx.authority + ABI.accIsSignerOffset) = 0) :
    Refused (WithdrawExcessLamports.process ctx s) s := by
  unfold WithdrawExcessLamports.process
  simp only [Bind.bind]
  refine refused_after (s := s) (a := s.readU64 (ctx.source + ABI.accDataLenOffset)) rfl ?_
  -- Everything after the authorization is past a refusal.
  refine refused_then ?_
  unfold WithdrawExcessLamports.authorize
  simp only [Bind.bind]
  by_cases htoken : s.readU64 (ctx.source + ABI.accDataLenOffset) = Layout.TokenAccount.size
  · simp only [htoken, beq_self_eq_true, ↓reduceIte]
    refuse
  by_cases hmint : s.readU64 (ctx.source + ABI.accDataLenOffset) = Layout.Mint.size
  · simp only [hmint, beq_self_eq_true, beq_iff_eq, ↓reduceIte,
      show Layout.Mint.size ≠ Layout.TokenAccount.size by decide]
    refine refused_bind (by kept) (fun _ => ?_)
    refine refused_after (a := s.readU8 (fieldPtr ctx.source Layout.Mint.authorityTag + 0)) rfl ?_
    by_cases htag : s.readU8 (fieldPtr ctx.source Layout.Mint.authorityTag + 0) = 1
    · simp only [htag, ↓reduceIte]
      refuse
    simp only [htag, ↓reduceIte]
    by_cases hsame : ctx.source = ctx.authority
    · have hsigned : s.readU8 (ctx.authority + ABI.accIsSignerOffset) = 0 := by
        apply hsig; rw [← hsame, hmint]; decide
      unfold SolanaM.require
      simp only [hsame, beq_self_eq_true, ↓reduceIte, SolanaM.bind, SolanaM.pure,
        AccountView.isSigner, rawLoadU8, hsigned, bne_self_eq_false, Bool.false_eq_true,
        Bind.bind, Pure.pure]
      rfl
    · unfold SolanaM.require
      simp only [beq_iff_eq, hsame, ↓reduceIte, SolanaM.bind, SolanaM.fail]
      rfl
  · simp only [htoken, hmint, beq_iff_eq, ↓reduceIte]
    refuse

end LeanToken
