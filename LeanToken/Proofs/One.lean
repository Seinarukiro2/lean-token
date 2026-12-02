import LeanToken.Proofs.Basic

/-
  One account: the shape in which the entrypoint runs inline the instructions that
  take an account or a mint and nothing else.
-/

open LeanSVM

namespace LeanToken.One

open Layout

def account (input : Ptr) : AccountView := Input.firstAccount input

/-- Address of the instruction-data length, behind the account. -/
def ix (input : Ptr) (s : SvmState) : Ptr :=
  account input + accountStride (s.readU64 (account input + ABI.accDataLenOffset))

/-- One account, and data that starts with the discriminator `d`. Nothing is
    asked of the account. -/
structure Shape (d : UInt8) (input : Ptr) (s : SvmState) : Prop where
  oneAccount    : s.readU64 input = 1
  data          : ¬ s.readU64 (ix input s) < 1
  discriminator : s.readU8 (ix input s + 8) = d

end LeanToken.One
