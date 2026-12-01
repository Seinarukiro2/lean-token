import LeanToken.Proofs.Three
import LeanToken.Proofs.Unapproved

/-
  No signature, no write: what `Unapproved` comes to for an authority that is an
  ordinary account, and the entrypoint on the instructions it runs inline for one
  that did not sign.
-/

open LeanSVM

namespace LeanToken

open Layout

/-- The verdict on an authority that is not `Multisig`-sized: approved exactly if
    it signed. Asking never writes. -/
theorem verdict_of_account (authority : AccountView) (programId signers : Ptr)
    (count : UInt64) (s : SvmState)
    (hsize : s.readU64 (authority + ABI.accDataLenOffset) ≠ Multisig.size) :
    Authority.verdict authority programId signers count s =
      .ok (if s.readU8 (authority + ABI.accIsSignerOffset) = 0
        then Err.missingRequiredSignature else 0) s := by
  unfold Authority.verdict Authority.isMultisig
  by_cases hsigned : s.readU8 (authority + ABI.accIsSignerOffset) = 0 <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen,
    AccountView.isSigner, rawLoadU64, rawLoadU8, hsize, hsigned]

/-- So an ordinary account that did not sign has not approved, whoever asks. -/
theorem unapproved_of_unsigned (authority : AccountView) (programId signers : Ptr)
    (count : UInt64) (s : SvmState)
    (hsize : s.readU64 (authority + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : s.readU8 (authority + ABI.accIsSignerOffset) = 0) :
    ∃ v, Authority.verdict authority programId signers count s = .ok v s ∧
      Unapproved authority (some v) s := by
  refine ⟨Err.missingRequiredSignature, ?_, ?_⟩
  · rw [verdict_of_account _ _ _ _ _ hsize]; simp only [hunsigned, ↓reduceIte]
  · show Err.missingRequiredSignature ≠ 0
    decide

namespace Three

/-- Three accounts, the last two not duplicates, the third not a signer and not
    `Multisig`-sized. Such an input is not the usual `Transfer`, whose authority
    signed; that is kept as a field to save deriving it from the layout. -/
structure Unsigned (input : Ptr) (s : SvmState) : Prop where
  threeAccounts : s.readU64 input = 3
  notTransfer   : ¬ Transfer.Spec.FrameOk input s
  notDuplicate  : s.readU8 (second input s + ABI.accDupOffset) = ABI.nonDupMarker
  unsigned      : s.readU16 (third input s + ABI.accDupOffset) = unsignedNonDupHeader
  notMultisig   : s.readU64 (third input s + ABI.accDataLenOffset) ≠ Multisig.size

/-- The third account did not sign. -/
theorem Unsigned.signerFlag {input : Ptr} {s : SvmState} (h : Unsigned input s) :
    s.readU8 (third input s + ABI.accIsSignerOffset) = 0 := by
  have hword : unsignedNonDupHeader = wordOf 0xFF 0 := by decide
  have := h.unsigned
  rw [ABI.accDupOffset, UInt64.add_zero, hword, readU16_eq_iff] at this
  exact this.2

/-- The entrypoint locates the three accounts and sees that the third did not sign. -/
theorem parseThree_unsigned (input : Ptr) (s : SvmState) (h : Unsigned input s) :
    parseThree input s = .ok (some (parsed input s, false)) s := by
  obtain ⟨_, _, hdst, hauth, hms⟩ := h
  unfold parseThree parseThree.finish
  simp only [parsed, ix, third, second, first, ABI.accDupOffset, UInt64.add_zero]
    at hdst hauth hms ⊢
  by_cases hzero : s.readU64 (Input.firstAccount input +
      accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
      accountStride (s.readU64 (Input.firstAccount input +
        accountStride (s.readU64 (Input.firstAccount input + ABI.accDataLenOffset)) +
        ABI.accDataLenOffset)) + ABI.accDataLenOffset) = 0 <;>
  simp +decide [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, loadU8, loadU16, rawLoadU8,
    rawLoadU16, rawLoadU64, AccountView.dataLen, hdst, hauth, hms, hzero, Option.map]

end Three

/-- A `CloseAccount` on three accounts whose authority did not sign, of an account
    that somebody owns, is refused, having written nothing. -/
theorem entrypoint_unsigned_close (input : Ptr) (s : SvmState) (h : Three.Unsigned input s)
    (hdata : ¬ s.readU64 (Three.ix input s + 0) < 1)
    (hdisc : s.readU8 (Three.ix input s + 8) = CloseAccount.discriminator)
    (howned : ¬ Ownerless (Three.first input) s) :
    Refused (entrypoint input s) s := by
  have hone : (1 : UInt64) ≤ s.readU64 (Three.ix input s) := by
    rw [UInt64.add_zero] at hdata; exact UInt64.not_lt.mp hdata
  unfold entrypoint processThreeUnsigned discriminatorAt closeAccount
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.threeAccounts,
    Transfer.parseFrame_eq, h.notTransfer, Three.parseThree_unsigned input s h, Three.parsed,
    ge_iff_le, hone, hdisc,
    ↓reduceIte, UInt64.add_zero]
  exact CloseAccount.process_unapproved _ s howned h.signerFlag

/-- A `Burn` on three accounts whose authority did not sign, from an account that
    somebody owns, is refused, having written nothing. -/
theorem entrypoint_unsigned_burn (input : Ptr) (s : SvmState) (h : Three.Unsigned input s)
    (hdata : ¬ s.readU64 (Three.ix input s + 0) < 9)
    (hdisc : s.readU8 (Three.ix input s + 8) = Burn.discriminator)
    (howned : ¬ Ownerless (Three.first input) s) :
    Refused (entrypoint input s) s := by
  have hnine : (9 : UInt64) ≤ s.readU64 (Three.ix input s) := by
    rw [UInt64.add_zero] at hdata; exact UInt64.not_lt.mp hdata
  have hone : (1 : UInt64) ≤ s.readU64 (Three.ix input s) := UInt64.le_trans (by decide) hnine
  unfold entrypoint processThreeUnsigned discriminatorAt burn
  simp +decide only [Bind.bind, SolanaM.bind, Input.numAccounts,
    rawLoadU64, rawLoadU8, loadU64, loadU8, h.threeAccounts, beq_self_eq_true,
    Transfer.parseFrame_eq, h.notTransfer, Three.parseThree_unsigned input s h, Three.parsed,
    Parsed.amount, ge_iff_le, decide_eq_true_eq, hone, hnine, hdisc,
    Bool.true_and, ↓reduceIte, UInt64.add_zero]
  exact Burn.process_unapproved _ none s howned h.signerFlag

end LeanToken

/-- info: 'LeanToken.entrypoint_unsigned_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.entrypoint_unsigned_close

/-- info: 'LeanToken.Transfer.process_unapproved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanToken.Transfer.process_unapproved
