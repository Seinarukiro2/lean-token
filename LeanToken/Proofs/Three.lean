import LeanToken.Proofs.Transfer

/-
  Three accounts whose third signed: the shape in which the entrypoint runs most
  instructions inline, once it has seen that the input is not the usual `Transfer`.
-/

open LeanSVM

namespace LeanToken.Three

open Layout

/-- The first account; where the others are follows from how much data the accounts
    before them hold. -/
def first (input : Ptr) : AccountView := Input.firstAccount input

def second (input : Ptr) (s : SvmState) : AccountView :=
  first input + accountStride (s.readU64 (first input + ABI.accDataLenOffset))

def third (input : Ptr) (s : SvmState) : AccountView :=
  second input s + accountStride (s.readU64 (second input s + ABI.accDataLenOffset))

/-- Address of the instruction-data length, behind the third account. -/
def ix (input : Ptr) (s : SvmState) : Ptr :=
  third input s + accountStride (s.readU64 (third input s + ABI.accDataLenOffset))

/-- Three accounts, the last two not duplicates, the third a signer that is not
    `Multisig`-sized, and not the usual `Transfer`. -/
structure Signed (input : Ptr) (s : SvmState) : Prop where
  threeAccounts : s.readU64 input = 3
  notTransfer   : ¬ Transfer.Spec.FrameOk input s
  notDuplicate  : s.readU8 (second input s + ABI.accDupOffset) = ABI.nonDupMarker
  signed        : s.readU16 (third input s + ABI.accDupOffset) = signedNonDupHeader
  notMultisig   : s.readU64 (third input s + ABI.accDataLenOffset) ≠ Multisig.size

def parsed (input : Ptr) (s : SvmState) : Parsed :=
  { first := first input, second := second input s, third := third input s,
    rest := ix input s, ix := ix input s }

/-- The entrypoint locates the three accounts and sees that the third signed. -/
theorem parseThree_signed (input : Ptr) (s : SvmState) (h : Signed input s) :
    parseThree input s = .ok (some (parsed input s, true)) s := by
  obtain ⟨_, _, hdst, hauth, hms⟩ := h
  unfold parseThree parseThree.finish
  simp only [parsed, ix, third, second, first, ABI.accDupOffset, UInt64.add_zero]
    at hdst hauth hms ⊢
  by_cases hzero : s.readU64 (Input.firstAccount input +
      accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
      accountStride (s.readU64 (Input.firstAccount input +
        accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
        ABI.accDataLenOffset)) + ABI.accDataLenOffset) = 0 <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU16, rawLoadU8,
    rawLoadU16, rawLoadU64, AccountView.dataLen, hdst, hauth, hms, hzero, Option.map]

end LeanToken.Three
