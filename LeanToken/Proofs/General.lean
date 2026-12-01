import LeanToken.Proofs.Unsigned
import LeanToken.Proofs.Multisig

/-
  No approval, no write, on the general path: the instances that serve a request
  from a table of accounts, inside a batch or not.
-/

open LeanSVM

namespace LeanToken

open Layout

namespace Request

/-- The account a request has at `index`, in the state `t`. -/
def accountAt (r : Request) (t : SvmState) (index : UInt64) : AccountView :=
  t.readU64 (r.accounts + index * 8)

/-- The verdict on the account at `index` is an error. -/
def Refuses (r : Request) (t : SvmState) (index : UInt64) : Prop :=
  ∃ v, r.verdict index t = .ok v t ∧ v ≠ 0

/-- An account that is not `Multisig`-sized and did not sign is refused. -/
theorem refuses_unsigned (r : Request) (t : SvmState) (index : UInt64)
    (hsize : t.readU64 (r.accountAt t index + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : t.readU8 (r.accountAt t index + ABI.accIsSignerOffset) = 0) :
    r.Refuses t index := by
  refine ⟨Err.missingRequiredSignature, ?_, by decide⟩
  unfold accountAt at hsize hunsigned
  unfold Request.verdict Request.account
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
    AccountView.dataLen, AccountView.isSigner, rawLoadU8, hsize, hunsigned]

/-- A multisig short of signers is refused: fewer of its registered keys than it
    requires belong to accounts that follow it in the request and signed. -/
theorem refuses_few (r : Request) (t : SvmState) (index : UInt64)
    (hmultisig : Authority.isMultisig (r.accountAt t index) r.programId t = .ok true t)
    (hfew : ¬ ∃ keys : List Nat, keys.Nodup ∧
      (t.readU8 (fieldPtr (r.accountAt t index) Multisig.required)).toUInt64.toNat ≤
        keys.length ∧
      ∀ i ∈ keys, Authority.SignedBy t (r.accountAt t index)
        (Authority.candidates t (r.accounts + (index + 1) * 8) (r.count - (index + 1)).toNat)
        (t.readU8 (fieldPtr (r.accountAt t index) Multisig.count)).toUInt64.toNat i) :
    r.Refuses t index := by
  have hsize : t.readU64 (r.accountAt t index + ABI.accDataLenOffset) = Multisig.size := by
    by_cases h : t.readU64 (r.accountAt t index + ABI.accDataLenOffset) = Multisig.size
    · exact h
    · unfold Authority.isMultisig at hmultisig
      simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
        h] at hmultisig
  obtain ⟨v, hv, hne⟩ := Authority.unapproved_of_few _ _ _ _ t hmultisig hfew
  refine ⟨v, ?_, hne⟩
  unfold accountAt at hsize hv
  unfold Request.verdict Request.account
  simp [Bind.bind, SolanaM.bind, loadU64, rawLoadU64,
    AccountView.dataLen, hsize, hv]

end Request

/-! ## The general instances -/

/-- A verdict that is an error is no approval, whoever the authority is. -/
theorem Unapproved.of_error {a : AccountView} {v : UInt64} {t : SvmState} (h : v ≠ 0) :
    Unapproved a (some v) t := h

/- An instruction whose verdict is an error refuses. -/
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact Transfer.process_unapproved _ _ _ _ (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact MintTo.process_unapproved _ _ _ (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact Approve.process_unapproved _ _ _ (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact Revoke.process_unapproved _ _ _ _ (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact SetAuthority.process_unapproved _ _ _ _ _ (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact ToggleState.process_unapproved _ _ _ (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact UnwrapLamports.process_unapproved _ _ (.of_error (by assumption)))

macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact Burn.process_unapproved _ _ _ (by assumption) (.of_error (by assumption)))
macro_rules | `(tactic| refuse_leaf) => `(tactic|
  with_reducible exact CloseAccount.process_unapproved _ _ (by assumption) (.of_error (by assumption)))

/-- A transfer among listed accounts, given a verdict that is an error, is refused,
    having written nothing. Every step before the instruction is a load, whose value
    is carried along. -/

theorem transfer_refused_plain (accounts ix : Ptr) (v : UInt64) (selfTransfer : Bool)
    (t : SvmState) (hne : v ≠ 0) :
    Refused (transfer accounts ix v false selfTransfer t) t := by
  have hunapproved : ∀ a, Unapproved a (some v) t := fun _ => hne
  unfold transfer
  simp only [Bind.bind, Pure.pure, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  exact Transfer.process_unapproved _ _ _ t (hunapproved _)

theorem transfer_refused_checked (accounts ix : Ptr) (v : UInt64) (selfTransfer : Bool)
    (t : SvmState) (hne : v ≠ 0) :
    Refused (transfer accounts ix v true selfTransfer t) t := by
  have hunapproved : ∀ a, Unapproved a (some v) t := fun _ => hne
  unfold transfer
  simp only [Bind.bind, Pure.pure, pure_bind, ↓reduceIte]
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU8_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  exact Transfer.process_unapproved _ _ _ t (hunapproved _)

theorem transfer_refused (accounts ix : Ptr) (v : UInt64) (checked selfTransfer : Bool)
    (t : SvmState) (hne : v ≠ 0) :
    Refused (transfer accounts ix v checked selfTransfer t) t := by
  cases checked
  · exact transfer_refused_plain accounts ix v selfTransfer t hne
  · exact transfer_refused_checked accounts ix v selfTransfer t hne

/-- Whichever instance of a transfer fits the accounts of a request, a verdict that
    is an error has it refused. -/
theorem runTransferFor_refused (r : Request) (destination : UInt64) (checked : Bool)
    (t : SvmState) (h : r.Refuses t (destination + 1)) :
    Refused (runTransferFor r destination checked t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold runTransferFor runTransfer runTransferToSelf runTransferChecked
    runTransferCheckedToSelf Request.account
  simp only [Bind.bind]
  refine refused_after hv ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  refine refused_after (loadU64_eq _ _ _) ?_
  cases checked <;>
  cases t.readU64 (r.accounts + destination * 8) == t.readU64 (r.accounts + 0 * 8) <;>
  exact transfer_refused _ _ _ _ _ t hne

/-! Each theorem below says of one general instance: when the verdict on its
    authority is an error, it is refused, having written nothing, inside a batch
    or not. -/

/-- `Transfer`. -/
theorem processTransfer_refused (r : Request) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processTransfer r t) t := by
  unfold processTransfer
  try unfold Request.requireOwned
  try unfold Request.account
  try unfold requireOwnedByProgram
  unfold Request.requireData Request.requireAccounts
  have hindex : (1 : UInt64) + 1 = 2 := by decide
  rw [← hindex] at h
  simp only [Bind.bind, bind_assoc]
  refuse
  all_goals exact runTransferFor_refused _ _ _ _ h

/-- `Transfer` inside a batch. -/
theorem processNestedTransfer_refused (r : Request) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processNestedTransfer r t) t := by
  unfold processNestedTransfer
  try unfold Request.requireOwned
  try unfold Request.account
  try unfold requireOwnedByProgram
  unfold Request.requireData Request.requireAccounts
  have hindex : (1 : UInt64) + 1 = 2 := by decide
  rw [← hindex] at h
  simp only [Bind.bind, Pure.pure, bind_assoc]
  refuse
  all_goals exact runTransferFor_refused _ _ _ _ h

/-- `TransferChecked`. -/
theorem processTransferChecked_refused (r : Request) (t : SvmState)
    (h : r.Refuses t 3) : Refused (processTransferChecked r t) t := by
  unfold processTransferChecked
  try unfold Request.requireOwned
  try unfold Request.account
  try unfold requireOwnedByProgram
  unfold Request.requireData Request.requireAccounts
  have hindex : (2 : UInt64) + 1 = 3 := by decide
  rw [← hindex] at h
  simp only [Bind.bind, bind_assoc]
  refuse
  all_goals exact runTransferFor_refused _ _ _ _ h

/-- `TransferChecked` inside a batch. -/
theorem processNestedTransferChecked_refused (r : Request) (t : SvmState)
    (h : r.Refuses t 3) : Refused (processNestedTransferChecked r t) t := by
  unfold processNestedTransferChecked
  try unfold Request.requireOwned
  try unfold Request.account
  try unfold requireOwnedByProgram
  unfold Request.requireData Request.requireAccounts
  have hindex : (2 : UInt64) + 1 = 3 := by decide
  rw [← hindex] at h
  simp only [Bind.bind, Pure.pure, bind_assoc]
  refuse
  all_goals exact runTransferFor_refused _ _ _ _ h

/-- `MintTo`. -/
theorem processMintTo_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processMintTo r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processMintTo
  try unfold runMintTo
  try unfold mintTo
  try unfold threeAt
  try unfold Parsed.amount
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `MintToChecked`. -/
theorem processMintToChecked_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processMintToChecked r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processMintToChecked
  try unfold runMintToChecked
  try unfold mintTo
  try unfold threeAt
  try unfold Parsed.amount
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `Burn`, from an account that somebody owns. -/
theorem processBurn_refused (r : Request) (nested : Bool) (t : SvmState)
    (howned : ¬ Ownerless (r.accountAt t 0) t)
    (h : r.Refuses t 2) : Refused (processBurn r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  have howned' : ¬ Ownerless (t.readU64 (r.accounts + 0)) t := by
    simpa [Request.accountAt] using howned
  unfold processBurn
  try unfold runBurn
  try unfold burn
  try unfold threeAt
  try unfold Parsed.amount
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `BurnChecked`, from an account that somebody owns. -/
theorem processBurnChecked_refused (r : Request) (nested : Bool) (t : SvmState)
    (howned : ¬ Ownerless (r.accountAt t 0) t)
    (h : r.Refuses t 2) : Refused (processBurnChecked r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  have howned' : ¬ Ownerless (t.readU64 (r.accounts + 0)) t := by
    simpa [Request.accountAt] using howned
  unfold processBurnChecked
  try unfold runBurnChecked
  try unfold burn
  try unfold threeAt
  try unfold Parsed.amount
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `CloseAccount`, of an account that somebody owns. -/
theorem processCloseAccount_refused (r : Request) (nested : Bool) (t : SvmState)
    (howned : ¬ Ownerless (r.accountAt t 0) t)
    (h : r.Refuses t 2) : Refused (processCloseAccount r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold Request.accountAt at howned
  unfold processCloseAccount
  try unfold closeAccount
  try unfold Request.three
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `Approve`. -/
theorem processApprove_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processApprove r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processApprove
  try unfold approve
  try unfold Request.three
  try unfold Parsed.amount
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `ApproveChecked`. -/
theorem processApproveChecked_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 3) : Refused (processApproveChecked r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processApproveChecked
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc]
  refuse

/-- `Revoke`. -/
theorem processRevoke_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 1) : Refused (processRevoke r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processRevoke
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc]
  refuse

/-- `SetAuthority`. -/
theorem processSetAuthority_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 1) : Refused (processSetAuthority r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processSetAuthority
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc]
  refuse

/-- `FreezeAccount`. -/
theorem processFreeze_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processFreeze r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processFreeze
  try unfold toggleState
  try unfold Request.three
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `ThawAccount`. -/
theorem processThaw_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processThaw r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processThaw
  try unfold toggleState
  try unfold Request.three
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- `UnwrapLamports`. -/
theorem processUnwrapLamports_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processUnwrapLamports r nested t) t := by
  obtain ⟨v, hv, hne⟩ := h
  unfold processUnwrapLamports
  try unfold unwrapLamports
  try unfold Request.three
  try unfold Request.programIdThunk
  try unfold Request.requireOwned
  try unfold Request.requireData
  try unfold Request.requireAccounts
  try unfold Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse

/-- An authority whose verdict is an error, and that is not a multisig, did not
    sign. -/
theorem Request.unsigned_of_refuses {r : Request} {t : SvmState} {index : UInt64}
    (h : r.Refuses t index)
    (hsize : t.readU64 (t.readU64 (r.accounts + index * 8) + ABI.accDataLenOffset) ≠ Multisig.size) :
    t.readU8 (t.readU64 (r.accounts + index * 8) + ABI.accIsSignerOffset) = 0 := by
  obtain ⟨v, hv, hne⟩ := h
  unfold Request.verdict Request.account at hv
  by_cases hs : t.readU8 (t.readU64 (r.accounts + index * 8) + ABI.accIsSignerOffset) = 0
  · exact hs
  · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU64, rawLoadU64,
      AccountView.dataLen, AccountView.isSigner, rawLoadU8, hsize, hs] at hv
    exact absurd hv.symm hne

/-- `WithdrawExcessLamports`. -/
theorem processWithdrawExcessLamports_refused (r : Request) (nested : Bool) (t : SvmState)
    (h : r.Refuses t 2) : Refused (processWithdrawExcessLamports r nested t) t := by
  have hsig := Request.unsigned_of_refuses h
  obtain ⟨v, hv, hne⟩ := h
  unfold processWithdrawExcessLamports withdrawExcessLamports Request.three
  try unfold Request.requireOwned
  unfold Request.requireAccounts Request.account
  try unfold requireOwnedByProgram
  simp only [Bind.bind, Pure.pure, bind_assoc, pure_bind]
  refuse
  all_goals exact WithdrawExcessLamports.process_unapproved _ t hne hsig

/-! ## The dispatch -/

/-- Where the authority of an instruction is among its accounts, if it has one
    whose approval every write waits for. -/
def authorityIndex (discriminator : UInt8) : Option UInt64 :=
  if discriminator = Transfer.discriminator then some 2
  else if discriminator = Approve.discriminator then some 2
  else if discriminator = Revoke.discriminator then some 1
  else if discriminator = SetAuthority.discriminator then some 1
  else if discriminator = MintTo.discriminator then some 2
  else if discriminator = Burn.discriminator then some 2
  else if discriminator = CloseAccount.discriminator then some 2
  else if discriminator = ToggleState.freezeDiscriminator then some 2
  else if discriminator = ToggleState.thawDiscriminator then some 2
  else if discriminator = Transfer.checkedDiscriminator then some 3
  else if discriminator = Approve.checkedDiscriminator then some 3
  else if discriminator = MintTo.checkedDiscriminator then some 2
  else if discriminator = Burn.checkedDiscriminator then some 2
  else if discriminator = UnwrapLamports.discriminator then some 2
  else if discriminator = WithdrawExcessLamports.discriminator then some 2
  else none

/-- The instruction lets anybody act on an ownerless account: burn from it, or
    close it. -/
def actsOnOwnerless (discriminator : UInt8) : Prop :=
  discriminator = Burn.discriminator ∨ discriminator = Burn.checkedDiscriminator ∨
  discriminator = CloseAccount.discriminator

/-- No approval, no write, whatever the instruction: a request for an instruction
    with an authority, when the verdict on that authority is an error, is refused
    by the dispatch, having written nothing. The three instructions that act on an
    ownerless account for anybody are refused if the account is somebody's. -/
theorem route_refused (r : Request) (nested : Bool) (t : SvmState) (index : UInt64)
    (hindex : authorityIndex (t.readU8 (r.ix + 8)) = some index)
    (h : r.Refuses t index)
    (howned : actsOnOwnerless (t.readU8 (r.ix + 8)) → ¬ Ownerless (r.accountAt t 0) t) :
    Refused (route r nested t) t := by
  unfold route
  simp only [Bind.bind, SolanaM.bind, loadU8, rawLoadU8]
  generalize t.readU8 (r.ix + 8) = d at hindex howned
  unfold actsOnOwnerless at howned
  -- One instruction at a time: its discriminator fixes where the authority is.
  by_cases h0 : d = Transfer.discriminator
  · subst h0
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processTransfer_refused r t h
      | exact processNestedTransfer_refused r t h
  by_cases h1 : d = Approve.discriminator
  · subst h1
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processApprove_refused r _ t h
  by_cases h2 : d = Revoke.discriminator
  · subst h2
    have hi : some index = some (1 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processRevoke_refused r _ t h
  by_cases h3 : d = SetAuthority.discriminator
  · subst h3
    have hi : some index = some (1 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processSetAuthority_refused r _ t h
  by_cases h4 : d = MintTo.discriminator
  · subst h4
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processMintTo_refused r _ t h
  by_cases h5 : d = Burn.discriminator
  · subst h5
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processBurn_refused r _ t (howned (by decide)) h
  by_cases h6 : d = CloseAccount.discriminator
  · subst h6
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processCloseAccount_refused r _ t (howned (by decide)) h
  by_cases h7 : d = ToggleState.freezeDiscriminator
  · subst h7
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processFreeze_refused r _ t h
  by_cases h8 : d = ToggleState.thawDiscriminator
  · subst h8
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processThaw_refused r _ t h
  by_cases h9 : d = Transfer.checkedDiscriminator
  · subst h9
    have hi : some index = some (3 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processTransferChecked_refused r t h
      | exact processNestedTransferChecked_refused r t h
  by_cases h10 : d = Approve.checkedDiscriminator
  · subst h10
    have hi : some index = some (3 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processApproveChecked_refused r _ t h
  by_cases h11 : d = MintTo.checkedDiscriminator
  · subst h11
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processMintToChecked_refused r _ t h
  by_cases h12 : d = Burn.checkedDiscriminator
  · subst h12
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processBurnChecked_refused r _ t (howned (by decide)) h
  by_cases h13 : d = UnwrapLamports.discriminator
  · subst h13
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processUnwrapLamports_refused r _ t h
  by_cases h14 : d = WithdrawExcessLamports.discriminator
  · subst h14
    have hi : some index = some (2 : UInt64) := hindex.symm.trans (by decide)
    cases hi
    cases nested <;> simp +decide only [↓reduceIte] <;> first
      | exact processWithdrawExcessLamports_refused r _ t h
  simp [authorityIndex, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] at hindex

/-- The same for a request that is not part of a batch, and for one that is. -/
theorem dispatch_refused (r : Request) (t : SvmState) (index : UInt64)
    (hindex : authorityIndex (t.readU8 (r.ix + 8)) = some index)
    (h : r.Refuses t index)
    (howned : actsOnOwnerless (t.readU8 (r.ix + 8)) → ¬ Ownerless (r.accountAt t 0) t) :
    Refused (dispatch r t) t := route_refused r false t index hindex h howned

theorem Batch.step_refused (r : Request) (t : SvmState) (index : UInt64)
    (hindex : authorityIndex (t.readU8 (r.ix + 8)) = some index)
    (h : r.Refuses t index)
    (howned : actsOnOwnerless (t.readU8 (r.ix + 8)) → ¬ Ownerless (r.accountAt t 0) t) :
    Refused (Batch.step r t) t := route_refused r true t index hindex h howned

end LeanToken

/-- info: 'LeanToken.route_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.route_refused
