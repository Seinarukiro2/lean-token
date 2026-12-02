import LeanToken.Proofs.One

open LeanSVM

namespace LeanToken.GetAccountDataSize

open Layout

/-! ## Specification -/

namespace Spec

def mint (input : Ptr) : AccountView := One.account input

/-- Address of the executing program's id, behind the instruction data. -/
def programId (input : Ptr) (s : SvmState) : Ptr :=
  One.ix input s + s.readU64 (One.ix input s) + 8

/-- Why the instruction is refused, if it is: the first of these, in the order
    `spl-token` reports them.

    - The account is not the program's.
    - It is not the size of a mint, or no mint has been initialized in it. -/
def refusal (input : Ptr) (s : SvmState) : Option UInt64 :=
  if ¬ KeyEq s (AccountView.ownerPtr (mint input)) (programId input s) then
    some Err.incorrectProgramId
  else if s.readU64 (mint input + ABI.accDataLenOffset) ≠ Mint.size then some TokenError.invalidMint
  else if s.readU8 (fieldPtr (mint input) Mint.isInitialized + 0) ≠ 1 then
    some TokenError.invalidMint
  else none

/-- The state after `value` is returned to the caller: eight bytes of stack hold it,
    and they are the return data. -/
def returned (value : UInt64) (s : SvmState) : SvmState :=
  let top := s.stackSp - 8
  let written := { s with stackSp := top }.writeU64 (top + 0) value
  { written with returnData := written.readBytes top 8 }

/-- What a `GetAccountDataSize` does: it is refused, or it returns the size of a
    token account and writes to no account. -/
def outcome (input : Ptr) (s : SvmState) : SvmStep Unit :=
  match refusal input s with
  | some e => .err e s
  | none => .ok () (returned TokenAccount.size s)

end Spec

open Spec

/-! ## Theorems -/

/-- Returning a value never fails. -/
theorem returnU64_eq (value : UInt64) (s : SvmState) :
    returnU64 value s = .ok () (returned value s) := by
  unfold returnU64 returned
  simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc, storeU64, rawStoreU64,
    setReturnData, sysSetReturnData]
  rfl

/-- The instruction on a mint and the program's id does what `outcome` says. -/
theorem process_eq (input : Ptr) (s : SvmState) :
    process (mint input) (programId input s) s = outcome input s := by
  unfold process requireReadableMint requireOwnedByProgram requireValidMint
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, SolanaM.pure, loadU8,
    rawLoadU64, rawLoadU8, AccountView.dataLen, beq_iff_eq, UInt64.add_zero, ite_run,
    requireKeyEq_eq, returnU64_eq]
  unfold outcome refusal
  simp only [UInt64.add_zero]
  by_cases hown : KeyEq s (AccountView.ownerPtr (mint input)) (programId input s) <;>
  by_cases hlen : s.readU64 (mint input + ABI.accDataLenOffset) = Mint.size <;>
  by_cases hinit : s.readU8 (fieldPtr (mint input) Mint.isInitialized) = 1 <;>
  simp +decide [hown, hlen, hinit]

/-- A `GetAccountDataSize` with one account does what `outcome` says, whatever the
    account is. -/
theorem entrypoint_one (input : Ptr) (s : SvmState) (h : One.Shape discriminator input s) :
    entrypoint input s = outcome input s := by
  have hdata := h.data
  have hdisc := h.discriminator
  have hproc := process_eq input s
  simp only [Spec.mint, Spec.programId, One.account, One.ix] at hdata hdisc hproc
  unfold entrypoint discriminatorByte
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, rawLoadU8,
    loadU64, loadU8, AccountView.dataLen, h.oneAccount, hdisc, ↓reduceIte, UInt64.add_zero]
  rw [ite_run, ite_eq_left (UInt64.not_lt.mp hdata)]
  unfold processOneUncommon programIdAfter getAccountDataSize
  simp +decide only [Bind.bind, SolanaM.bind, SolanaM.pure, Pure.pure, rawLoadU64, rawLoadU8,
    loadU64, loadU8, hdisc, ↓reduceIte, UInt64.add_zero]
  exact hproc

end LeanToken.GetAccountDataSize

/-- info: 'LeanToken.GetAccountDataSize.entrypoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.GetAccountDataSize.entrypoint_one
