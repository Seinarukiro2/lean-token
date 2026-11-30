import LeanToken.Proofs.Basic

/-
  Two accounts whose second signed: the shape in which the entrypoint runs inline
  the instructions that take an account and its authority.
-/

open LeanSVM

namespace LeanToken.Two

open Layout

def first (input : Ptr) : AccountView := Input.firstAccount input

/-- Where the second account is follows from how much data the first holds. -/
def second (input : Ptr) (s : SvmState) : AccountView :=
  first input + accountStride (s.readU64 (first input + ABI.accDataLenOffset))

/-- Address of the instruction-data length, behind the second account. -/
def ix (input : Ptr) (s : SvmState) : Ptr :=
  second input s + accountStride (s.readU64 (second input s + ABI.accDataLenOffset))

/-- Two accounts, the second not a duplicate and a signer that is not
    `Multisig`-sized. -/
structure Signed (input : Ptr) (s : SvmState) : Prop where
  twoAccounts : s.readU64 input = 2
  signed      : s.readU16 (second input s + ABI.accDupOffset) = signedNonDupHeader
  notMultisig : s.readU64 (second input s + ABI.accDataLenOffset) ≠ Multisig.size

/-- The entrypoint locates the second account and the instruction data. -/
theorem parseTwo_signed (input : Ptr) (s : SvmState) (h : Signed input s) :
    parseTwo input s = .ok (some (second input s, ix input s)) s := by
  have hmarker : s.readU8 (second input s) = ABI.nonDupMarker := by
    have := h.signed
    rw [ABI.accDupOffset, UInt64.add_zero] at this
    rw [← readU16_toUInt8, this]; decide
  unfold parseTwo
  simp only [ix, second, first, ABI.accDupOffset] at hmarker ⊢
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, rawLoadU8, rawLoadU64,
    AccountView.dataLen, hmarker]

/-- The entrypoint sees that the second account has approved. -/
theorem hasApproved_signed (input : Ptr) (s : SvmState) (h : Signed input s) :
    hasApproved (second input s) s = .ok true s := by
  have hsigned := h.signed
  have hms := h.notMultisig
  rw [ABI.accDupOffset, UInt64.add_zero] at hsigned
  unfold hasApproved
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU16, rawLoadU16, rawLoadU64,
    AccountView.dataLen, hsigned, hms]

end LeanToken.Two
