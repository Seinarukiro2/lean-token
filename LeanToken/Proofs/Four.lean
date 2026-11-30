import LeanToken.Proofs.Transfer

/-
  Four accounts whose fourth signed: the shape of the checked instructions that
  name a mint beside the accounts they act on.
-/

open LeanSVM

namespace LeanToken.Transfer

open Layout

namespace Spec.Checked

def source (input : Ptr) : AccountView := input + TransferCheckedFrame.source
def mint (input : Ptr) : AccountView := input + TransferCheckedFrame.mint
def destination (input : Ptr) : AccountView := input + TransferCheckedFrame.destination
def authority (input : Ptr) : AccountView := input + TransferCheckedFrame.authority

def ix (input : Ptr) (s : SvmState) : Ptr :=
  input + TransferCheckedFrame.ixLenBase +
    ((s.readU64 (authority input + ABI.accDataLenOffset) + 7) &&& ABI.align8Mask)

/-- The accounts and data have the shape `parseCheckedFrame` recognizes: a token
    account, a mint, another token account and an authority that signed, none a
    duplicate, with the data of a `TransferChecked`. -/
def FrameOk (input : Ptr) (s : SvmState) : Prop :=
  s.readU64 (source input + ABI.accDataLenOffset) = TokenAccount.size ∧
  s.readU8 (mint input + ABI.accDupOffset) = ABI.nonDupMarker ∧
  s.readU64 (mint input + ABI.accDataLenOffset) = Mint.size ∧
  s.readU8 (destination input + ABI.accDupOffset) = ABI.nonDupMarker ∧
  s.readU64 (destination input + ABI.accDataLenOffset) = TokenAccount.size ∧
  s.readU16 (authority input + ABI.accDupOffset) = signedNonDupHeader ∧
  s.readU64 (authority input + ABI.accDataLenOffset) ≠ Multisig.size ∧
  ¬ s.readU64 (ix input s + 0) < 10 ∧
  s.readU8 (ix input s + 8) = checkedDiscriminator

instance (input : Ptr) (s : SvmState) : Decidable (FrameOk input s) := by
  unfold FrameOk; infer_instance

def frame (input : Ptr) (s : SvmState) : Context × MintCheck :=
  ({ source := source input, destination := destination input, authority := authority input,
     amount := s.readU64 (ix input s + 9), verdict := some 0,
     programId := some (programIdAfter (ix input s)) },
   { mint := mint input, decimals := s.readU8 (ix input s + 17) })

end Spec.Checked

/-- `parseCheckedFrame` never writes or fails, and succeeds exactly on `FrameOk`. -/
theorem parseCheckedFrame_eq (input : Ptr) (s : SvmState) :
    parseCheckedFrame input s =
      .ok (if Spec.Checked.FrameOk input s then some (Spec.Checked.frame input s) else none) s := by
  unfold parseCheckedFrame Spec.Checked.FrameOk Spec.Checked.frame Spec.Checked.ix
    Spec.Checked.source Spec.Checked.mint Spec.Checked.destination Spec.Checked.authority
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU64, rawLoadU64,
    rawLoadU8, loadU16, rawLoadU16, AccountView.dataLen, ite_run, bne_iff_ne, ne_eq,
    beq_iff_eq]
  repeat' split
  all_goals first
    | rfl
    | (simp_all; done)
    | (simp_all; rfl)

end LeanToken.Transfer

namespace LeanToken.Four

open Layout

/-- The first account; where the others are follows from how much data the accounts
    before them hold. -/
def first (input : Ptr) : AccountView := Input.firstAccount input

def second (input : Ptr) (s : SvmState) : AccountView :=
  first input + accountStride (s.readU64 (first input + ABI.accDataLenOffset))

def third (input : Ptr) (s : SvmState) : AccountView :=
  second input s + accountStride (s.readU64 (second input s + ABI.accDataLenOffset))

def fourth (input : Ptr) (s : SvmState) : AccountView :=
  third input s + accountStride (s.readU64 (third input s + ABI.accDataLenOffset))

/-- Address of the instruction-data length, behind the fourth account. -/
def ix (input : Ptr) (s : SvmState) : Ptr :=
  fourth input s + accountStride (s.readU64 (fourth input s + ABI.accDataLenOffset))

/-- Four accounts, none a duplicate, the fourth a signer that is not
    `Multisig`-sized, and not the usual `TransferChecked`. -/
structure Signed (input : Ptr) (s : SvmState) : Prop where
  fourAccounts  : s.readU64 input = 4
  notTransfer   : ¬ Transfer.Spec.Checked.FrameOk input s
  secondNotDup  : s.readU8 (second input s + ABI.accDupOffset) = ABI.nonDupMarker
  thirdNotDup   : s.readU8 (third input s + ABI.accDupOffset) = ABI.nonDupMarker
  signed        : s.readU16 (fourth input s + ABI.accDupOffset) = signedNonDupHeader
  notMultisig   : s.readU64 (fourth input s + ABI.accDataLenOffset) ≠ Multisig.size

def parsed (input : Ptr) (s : SvmState) : Parsed :=
  { first := first input, second := second input s, third := third input s,
    rest := fourth input s, ix := ix input s }

/-- The entrypoint locates the four accounts and reads the header of the fourth. -/
theorem parseFour_signed (input : Ptr) (s : SvmState) (h : Signed input s) :
    parseFour input s = .ok (some (parsed input s, signedNonDupHeader)) s := by
  obtain ⟨_, _, h2, h3, h4, _⟩ := h
  unfold parseFour
  simp only [parsed, ix, fourth, third, second, first, ABI.accDupOffset, UInt64.add_zero]
    at h2 h3 h4 ⊢
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU16, rawLoadU8,
    rawLoadU16, rawLoadU64, AccountView.dataLen, h2, h3, h4]

end LeanToken.Four
