import LeanToken.Proofs.Unapproved
import Std.Tactic.BVDecide

/-
  A multisig approves only if enough of its registered keys signed.

  `Authority.verdict` tallies the candidates in one word: a bit for each registered
  key matched so far, the number of them above the bits, and a flag at the top. The
  proof keeps beside that word the list of keys the bits stand for.
-/

open LeanSVM

namespace LeanToken.Authority

open Layout

/-! ## The tally -/

/-- The part of the word below the flag for an unsigned registered key. -/
abbrev tallyMask : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- The number of approvals the word counts. -/
def approvals (m : UInt64) : Nat := ((m &&& tallyMask) >>> 32).toNat

/-- The word `m` is a true tally: its count is the number of distinct registered
    keys, each satisfying `P`, whose bits it has set. -/
def Tally (P : Nat → Prop) (m : UInt64) : Prop :=
  ∃ keys : List Nat, keys.Nodup ∧
    (∀ i ∈ keys, i < 11 ∧ P i ∧ m &&& (1 <<< UInt64.ofNat i) ≠ 0) ∧
    approvals m = keys.length

theorem ofNat_lt_eleven {i : Nat} (h : i < 11) : UInt64.ofNat i < 11 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
  have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [this]; exact h

theorem tally_zero (P : Nat → Prop) : Tally P 0 :=
  ⟨[], List.nodup_nil, by simp, by decide⟩

/-- No more keys are counted than there are bits for. -/
theorem Tally.bound {P : Nat → Prop} {m : UInt64} (h : Tally P m) : approvals m ≤ 11 := by
  obtain ⟨keys, hnodup, hkeys, hcount⟩ := h
  rw [hcount]
  have hsub : keys ⊆ List.range 11 := fun i hi => List.mem_range.mpr (hkeys i hi).1
  simpa using hnodup.length_le_of_subset hsub

/-- A registered key that signed, not yet counted, is counted. -/
theorem Tally.add {P : Nat → Prop} {m : UInt64} (h : Tally P m) (j : UInt64) (hj : j < 11)
    (hP : P j.toNat) (hfree : m &&& (1 <<< j) = 0) :
    Tally P ((m ||| (1 <<< j)) + approval) := by
  have hbound := h.bound
  obtain ⟨keys, hnodup, hkeys, hcount⟩ := h
  have hsmall : (m &&& tallyMask) >>> 32 < 100 := by
    rw [UInt64.lt_iff_toNat_lt]
    have : ((m &&& tallyMask) >>> 32).toNat ≤ 11 := hbound
    have h100 : (100 : UInt64).toNat = 100 := rfl
    omega
  refine ⟨j.toNat :: keys, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnodup⟩
    have := (hkeys _ hmem).2.2
    rw [UInt64.ofNat_toNat] at this
    exact this hfree
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · refine ⟨UInt64.lt_iff_toNat_lt.mp hj, hP, ?_⟩
      rw [UInt64.ofNat_toNat]
      bv_decide
    · obtain ⟨hlt, hPi, hbit⟩ := hkeys i hi
      have hk := ofNat_lt_eleven hlt
      refine ⟨hlt, hPi, ?_⟩
      generalize UInt64.ofNat i = k at hk hbit
      bv_decide
  · have hstep : (((m ||| (1 <<< j)) + approval) &&& tallyMask) >>> 32 =
        ((m &&& tallyMask) >>> 32) + 1 := by bv_decide
    unfold approvals at hcount ⊢
    rw [hstep, UInt64.toNat_add, List.length_cons, ← hcount]
    have hone : (1 : UInt64).toNat = 1 := rfl
    have : ((m &&& tallyMask) >>> 32).toNat ≤ 11 := hbound
    rw [hone, Nat.mod_eq_of_lt (by omega)]

/-- A registered key that did not sign raises the flag and counts for nothing. -/
theorem Tally.flag {P : Nat → Prop} {m : UInt64} (h : Tally P m) :
    Tally P (m ||| unsignedBit) := by
  obtain ⟨keys, hnodup, hkeys, hcount⟩ := h
  refine ⟨keys, hnodup, ?_, ?_⟩
  · intro i hi
    obtain ⟨hlt, hPi, hbit⟩ := hkeys i hi
    have hk := ofNat_lt_eleven hlt
    refine ⟨hlt, hPi, ?_⟩
    generalize UInt64.ofNat i = k at hk hbit
    bv_decide
  · have hstep : ((m ||| unsignedBit) &&& tallyMask) >>> 32 = (m &&& tallyMask) >>> 32 := by
      bv_decide
    unfold approvals at hcount ⊢
    rw [hstep]; exact hcount

/-! ## The loops -/

theorem toNat_pred {count : UInt64} {n : Nat} (h : count.toNat = n + 1) :
    count ≠ 0 ∧ (count - 1).toNat = n := by
  have hne : count ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  refine ⟨hne, ?_⟩
  have := UInt64.toNat_pred_lt hne
  have hone : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hone]; omega)), hone]
  omega

/-- Matching one candidate against the registered keys from the `j`th on keeps the
    tally true and writes nothing. `P` holds of every key the candidate matches as
    a signer. -/
theorem matchSigner_tally (s : SvmState) (signer : AccountView) (slots : Ptr)
    (P : Nat → Prop) (N : Nat) (hN : N ≤ 11)
    (hP : ∀ j : UInt64, j.toNat < N →
      KeyEq s (slots + 32 * j) (AccountView.keyPtr signer) →
      s.readU8 (signer + ABI.accIsSignerOffset) ≠ 0 → P j.toNat) :
    ∀ (n : Nat) (count j matched : UInt64), count.toNat = n → j.toNat + n ≤ N →
      Tally P matched →
      ∃ m, matchSigner signer (slots + 32 * j) (1 <<< j) count matched s = .ok m s ∧
        Tally P m := by
  intro n
  induction n with
  | zero =>
    intro count j matched hcount _ htally
    have hzero : count = 0 := UInt64.toNat_inj.mp (by rw [hcount]; rfl)
    subst hzero
    unfold matchSigner
    exact ⟨matched, by simp [Pure.pure, SolanaM.pure], htally⟩
  | succ n ih =>
    intro count j matched hcount hj htally
    obtain ⟨hne, hpred⟩ := toNat_pred hcount
    have hjN : j.toNat < N := by omega
    have hj11 : j < 11 := by
      rw [UInt64.lt_iff_toNat_lt]; have : (11 : UInt64).toNat = 11 := rfl; omega
    have hnext : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hslot : slots + 32 * j + ABI.pubkeySize = slots + 32 * (j + 1) := by
      show slots + 32 * j + 32 = slots + 32 * (j + 1); bv_decide
    have hbit : ((1 : UInt64) <<< j) <<< 1 = 1 <<< (j + 1) := by bv_decide
    have hrest := fun m (hm : Tally P m) => ih (count - 1) (j + 1) m hpred (by omega) hm
    unfold matchSigner
    by_cases hkey : KeyEq s (slots + 32 * j) (AccountView.keyPtr signer)
    · by_cases hfree : matched &&& 1 <<< j = 0
      · by_cases hsigned : s.readU8 (signer + ABI.accIsSignerOffset) = 0
        · simp [hne, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, keyEq_eq,
            AccountView.isSigner, rawLoadU8, hslot, hbit, hkey, hfree, hsigned]
          exact hrest _ htally.flag
        · simp [hne, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, keyEq_eq,
            AccountView.isSigner, rawLoadU8, hslot, hbit, hkey, hfree, hsigned]
          exact hrest _ (htally.add j hj11 (hP j hjN hkey hsigned) hfree)
      · simp [hne, Bind.bind, SolanaM.bind, keyEq_eq,
          hslot, hbit, hkey, hfree]
        exact hrest _ htally
    · simp [hne, Bind.bind, Pure.pure, SolanaM.bind, keyEq_eq,
        AccountView.isSigner, hslot, hbit, hkey]
      exact hrest _ htally

/-- The accounts whose addresses are listed in the `n` words from `cursor` on. -/
def candidates (s : SvmState) (cursor : Ptr) : Nat → List AccountView
  | 0 => []
  | n + 1 => s.readU64 cursor :: candidates s (cursor + 8) n

/-- Address of the `i`th key registered in a multisig. -/
def registered (multisig : AccountView) (i : UInt64) : Ptr :=
  fieldPtr multisig Multisig.signers + 32 * i

/-- The `i`th of the `registered` keys of the multisig belongs to one of the
    accounts in `present`, and that account signed. -/
def SignedBy (s : SvmState) (multisig : AccountView) (present : List AccountView)
    (count : Nat) (i : Nat) : Prop :=
  i < count ∧ ∃ c ∈ present, KeyEq s (registered multisig (UInt64.ofNat i)) (AccountView.keyPtr c) ∧
    s.readU8 (c + ABI.accIsSignerOffset) ≠ 0

/-- Matching every candidate keeps the tally true and writes nothing. -/
theorem matchSigners_tally (s : SvmState) (multisig : AccountView) (present : List AccountView)
    (hslots : (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64.toNat ≤ 11) :
    ∀ (n : Nat) (count : UInt64) (cursor : Ptr) (matched : UInt64), count.toNat = n →
      (∀ c ∈ candidates s cursor n, c ∈ present) →
      Tally (SignedBy s multisig present
        (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64.toNat) matched →
      ∃ m, matchSigners multisig cursor count matched s = .ok m s ∧
        Tally (SignedBy s multisig present
          (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64.toNat) m := by
  intro n
  induction n with
  | zero =>
    intro count cursor matched hcount _ htally
    have hzero : count = 0 := UInt64.toNat_inj.mp (by rw [hcount]; rfl)
    subst hzero
    unfold matchSigners
    exact ⟨matched, by simp [Pure.pure, SolanaM.pure], htally⟩
  | succ n ih =>
    intro count cursor matched hcount hpresent htally
    obtain ⟨hne, hpred⟩ := toNat_pred hcount
    have hhead : s.readU64 cursor ∈ present := hpresent _ (by simp [candidates])
    have htail : ∀ c ∈ candidates s (cursor + 8) n, c ∈ present :=
      fun c hc => hpresent c (by simp [candidates, hc])
    obtain ⟨m, hm, hmt⟩ := matchSigner_tally s (s.readU64 cursor)
      (fieldPtr multisig Multisig.signers) _ _ hslots
      (fun j hj hkey hsigned => ⟨hj, s.readU64 cursor, hhead, by
        rw [UInt64.ofNat_toNat]; exact hkey, hsigned⟩)
      _ (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64 0 matched rfl (by simp) htally
    have hstart : fieldPtr multisig Multisig.signers + 32 * 0 =
        fieldPtr multisig Multisig.signers := by simp
    have hone : (1 : UInt64) <<< 0 = 1 := by decide
    rw [hstart, hone] at hm
    obtain ⟨m', hm', hmt'⟩ := ih (count - 1) (cursor + 8) m hpred htail hmt
    refine ⟨m', ?_, hmt'⟩
    unfold matchSigners
    simp [hne, Bind.bind, SolanaM.bind, loadU64, loadU8, rawLoadU64,
      rawLoadU8, hm, hm']

/-! ## The verdict -/

/-- A multisig approves only if enough of its registered keys signed: when the
    verdict on an authority that is a multisig is `0`, there are at least as many
    distinct registered keys as it requires, each the key of a candidate that
    signed. Asking writes nothing. -/
theorem verdict_multisig (authority : AccountView) (programId signers : Ptr)
    (count : UInt64) (s s' : SvmState)
    (hmultisig : isMultisig authority programId s = .ok true s)
    (happroved : verdict authority programId signers count s = .ok 0 s') :
    s' = s ∧ ∃ keys : List Nat, keys.Nodup ∧
      (s.readU8 (fieldPtr authority Multisig.required)).toUInt64.toNat ≤ keys.length ∧
      ∀ i ∈ keys, SignedBy s authority (candidates s signers count.toNat)
        (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat i := by
  unfold verdict at happroved
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hmultisig, loadU8, rawLoadU8,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, ite_run, beq_iff_eq,
    bne_iff_ne, ne_eq] at happroved
  by_cases huninit : s.readU8 (fieldPtr authority Multisig.isInitialized) = 0
  · simp +decide [huninit] at happroved
  by_cases hinit : s.readU8 (fieldPtr authority Multisig.isInitialized) = 1
  rotate_left
  · simp +decide [huninit, hinit] at happroved
  by_cases hmany :
      (s.readU8 (fieldPtr authority Multisig.count)).toUInt64 > Multisig.maxSigners
  · simp +decide [hinit, hmany] at happroved
  have hslots : (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat ≤ 11 := by
    have := UInt64.not_lt.mp hmany
    exact UInt64.le_iff_toNat_le.mp this
  obtain ⟨m, hm, keys, hnodup, hkeys, hlength⟩ :=
    matchSigners_tally s authority (candidates s signers count.toNat) hslots count.toNat count
      signers 0 rfl (fun c hc => hc) (tally_zero _)
  simp only [hinit, hmany, hm, not_true_eq_false, ↓reduceIte] at happroved
  by_cases hflag : m ≥ unsignedBit
  · simp +decide [hflag] at happroved
  by_cases hrequired :
      m >>> 32 ≥ (s.readU8 (fieldPtr authority Multisig.required)).toUInt64
  rotate_left
  · simp +decide [hflag, hrequired] at happroved
  simp only [hflag, hrequired, ↓reduceIte] at happroved
  injection happroved with _ hstate
  have hcount : approvals m = (m >>> 32).toNat := by
    have : (m &&& tallyMask) >>> 32 = m >>> 32 := by bv_decide
    unfold approvals; rw [this]
  refine ⟨hstate.symm, keys, hnodup, ?_, fun i hi => (hkeys i hi).2.1⟩
  rw [← hlength, hcount]
  exact UInt64.le_iff_toNat_le.mp hrequired

/-- Telling whether an authority is a multisig never writes or fails. -/
theorem isMultisig_keeps (authority : AccountView) (programId : Ptr) (s : SvmState) :
    ∃ b, isMultisig authority programId s = .ok b s := by
  unfold isMultisig
  by_cases hsize : s.readU64 (authority + ABI.accDataLenOffset) = Multisig.size <;>
  by_cases hours : KeyEq s (AccountView.ownerPtr authority) programId <;>
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, AccountView.dataLen, rawLoadU64,
    keyEq_eq, keyIs_eq, hsize, hours]

/-- Asking for a verdict never writes or fails: it always is a verdict. -/
theorem verdict_keeps (authority : AccountView) (programId signers : Ptr) (count : UInt64)
    (s : SvmState) : ∃ v, verdict authority programId signers count s = .ok v s := by
  obtain ⟨b, hb⟩ := isMultisig_keeps authority programId s
  unfold verdict
  cases b with
  | false =>
    by_cases hsigned : s.readU8 (authority + ABI.accIsSignerOffset) = 0 <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hb, AccountView.isSigner,
      rawLoadU8, hsigned]
  | true =>
    by_cases huninit : s.readU8 (fieldPtr authority Multisig.isInitialized) = 0
    · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hb, loadU8, rawLoadU8,
        huninit]
    by_cases hinit : s.readU8 (fieldPtr authority Multisig.isInitialized) = 1
    rotate_left
    · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hb, loadU8, rawLoadU8,
        huninit, hinit]
    by_cases hmany :
        (s.readU8 (fieldPtr authority Multisig.count)).toUInt64 > Multisig.maxSigners
    · simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hb, loadU8, rawLoadU8,
        hinit, hmany]
    have hslots : (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat ≤ 11 :=
      UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hmany)
    obtain ⟨m, hm, _⟩ :=
      matchSigners_tally s authority (candidates s signers count.toNat) hslots count.toNat count
        signers 0 rfl (fun c hc => hc) (tally_zero _)
    by_cases hflag : m ≥ unsignedBit <;>
    simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hb, loadU8, rawLoadU8,
      hinit, hmany, hm, hflag]

/-- So a multisig short of signers has not approved: unless enough of its
    registered keys signed, its verdict is an error, and an instruction given it
    writes nothing. -/
theorem unapproved_of_few (authority : AccountView) (programId signers : Ptr)
    (count : UInt64) (s : SvmState)
    (hmultisig : isMultisig authority programId s = .ok true s)
    (hfew : ¬ ∃ keys : List Nat, keys.Nodup ∧
      (s.readU8 (fieldPtr authority Multisig.required)).toUInt64.toNat ≤ keys.length ∧
      ∀ i ∈ keys, SignedBy s authority (candidates s signers count.toNat)
        (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat i) :
    ∃ v, verdict authority programId signers count s = .ok v s ∧
      Unapproved authority (some v) s := by
  obtain ⟨v, hv⟩ := verdict_keeps authority programId signers count s
  refine ⟨v, hv, fun hzero => hfew ?_⟩
  rw [hzero] at hv
  exact (verdict_multisig authority programId signers count s s hmultisig hv).2

/-! ## Enough signers -/

/-- The word `m` counts exactly the registered keys satisfying `S`: their bits are
    set and no others among the first eleven, the flag is clear, and the count is
    theirs. -/
def Counts (S : Nat → Prop) (m : UInt64) : Prop :=
  m &&& unsignedBit = 0 ∧ (∀ i < 11, (m &&& (1 <<< UInt64.ofNat i) ≠ 0 ↔ S i)) ∧
  ∃ keys : List Nat, keys.Nodup ∧ (∀ i, i ∈ keys ↔ i < 11 ∧ S i) ∧ approvals m = keys.length

theorem counts_zero : Counts (fun _ => False) 0 :=
  ⟨by decide, fun i _ => by simp, [], List.nodup_nil, by simp, by decide⟩

theorem Counts.congr {S S' : Nat → Prop} {m : UInt64} (h : Counts S m)
    (hS : ∀ i < 11, (S i ↔ S' i)) : Counts S' m := by
  obtain ⟨hflag, hbits, keys, hnodup, hkeys, hcount⟩ := h
  refine ⟨hflag, fun i hi => (hbits i hi).trans (hS i hi), keys, hnodup, fun i => ?_, hcount⟩
  rw [hkeys i]
  exact ⟨fun ⟨hi, h⟩ => ⟨hi, (hS i hi).mp h⟩, fun ⟨hi, h⟩ => ⟨hi, (hS i hi).mpr h⟩⟩

theorem ofNat_eq_iff {i : Nat} {j : UInt64} (hi : i < 11) : UInt64.ofNat i = j ↔ i = j.toNat := by
  constructor
  · rintro rfl; rw [UInt64.toNat_ofNat']; exact (Nat.mod_eq_of_lt (by omega)).symm
  · rintro rfl; exact UInt64.ofNat_toNat

/-- A registered key not yet counted is counted. -/
theorem Counts.add {S : Nat → Prop} {m : UInt64} (h : Counts S m) (j : UInt64) (hj : j < 11)
    (hnot : ¬ S j.toNat) : Counts (fun i => S i ∨ i = j.toNat) ((m ||| (1 <<< j)) + approval) := by
  obtain ⟨hflag, hbits, keys, hnodup, hkeys, hcount⟩ := h
  have hbound : approvals m ≤ 11 := by
    rw [hcount]
    have hsub : keys ⊆ List.range 11 := fun i hi => List.mem_range.mpr ((hkeys i).mp hi).1
    simpa using hnodup.length_le_of_subset hsub
  have hsmall : (m &&& tallyMask) >>> 32 < 100 := by
    rw [UInt64.lt_iff_toNat_lt]
    have : ((m &&& tallyMask) >>> 32).toNat ≤ 11 := hbound
    have h100 : (100 : UInt64).toNat = 100 := rfl
    omega
  have hj' : j.toNat < 11 := UInt64.lt_iff_toNat_lt.mp hj
  refine ⟨by bv_decide, fun i hi => ?_, j.toNat :: keys, ?_, fun i => ?_, ?_⟩
  · have hk := ofNat_lt_eleven hi
    have hstep : (((m ||| (1 <<< j)) + approval) &&& (1 <<< UInt64.ofNat i) ≠ 0) ↔
        (m &&& (1 <<< UInt64.ofNat i) ≠ 0 ∨ UInt64.ofNat i = j) := by
      generalize UInt64.ofNat i = k at hk ⊢
      bv_decide
    rw [hstep, hbits i hi, ofNat_eq_iff hi]
  · exact List.nodup_cons.mpr ⟨fun hmem => hnot ((hkeys _).mp hmem).2, hnodup⟩
  · rw [List.mem_cons, hkeys i]
    constructor
    · rintro (rfl | ⟨hi, hs⟩)
      · exact ⟨hj', Or.inr rfl⟩
      · exact ⟨hi, Or.inl hs⟩
    · rintro ⟨hi, hs | rfl⟩
      · exact Or.inr ⟨hi, hs⟩
      · exact Or.inl rfl
  · have hstep : (((m ||| (1 <<< j)) + approval) &&& tallyMask) >>> 32 =
        ((m &&& tallyMask) >>> 32) + 1 := by bv_decide
    unfold approvals at hcount ⊢
    rw [hstep, UInt64.toNat_add, List.length_cons, ← hcount]
    have hone : (1 : UInt64).toNat = 1 := rfl
    have : ((m &&& tallyMask) >>> 32).toNat ≤ 11 := hbound
    rw [hone, Nat.mod_eq_of_lt (by omega)]

/-- Matching a candidate that signed, if it holds a registered key, counts exactly
    the keys from the `j`th on that it holds. -/
theorem matchSigner_counts (s : SvmState) (signer : AccountView) (slots : Ptr) (N : Nat)
    (hN : N ≤ 11)
    (hsigned : (∃ i < N, KeyEq s (slots + 32 * UInt64.ofNat i) (AccountView.keyPtr signer)) →
      s.readU8 (signer + ABI.accIsSignerOffset) ≠ 0) :
    ∀ (n : Nat) (count j matched : UInt64) (S : Nat → Prop), count.toNat = n →
      j.toNat + n = N → Counts S matched →
      ∃ m, matchSigner signer (slots + 32 * j) (1 <<< j) count matched s = .ok m s ∧
        Counts (fun i => S i ∨ (j.toNat ≤ i ∧ i < N ∧
          KeyEq s (slots + 32 * UInt64.ofNat i) (AccountView.keyPtr signer))) m := by
  intro n
  induction n with
  | zero =>
    intro count j matched S hcount hj hcounts
    have hzero : count = 0 := UInt64.toNat_inj.mp (by rw [hcount]; rfl)
    subst hzero
    unfold matchSigner
    refine ⟨matched, by simp [Pure.pure, SolanaM.pure], hcounts.congr fun i _ => ?_⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, _⟩)
      · exact h
      · omega
  | succ n ih =>
    intro count j matched S hcount hj hcounts
    obtain ⟨hne, hpred⟩ := toNat_pred hcount
    have hjN : j.toNat < N := by omega
    have hj11 : j < 11 := by
      rw [UInt64.lt_iff_toNat_lt]; have : (11 : UInt64).toNat = 11 := rfl; omega
    have hnext : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]; have : (1 : UInt64).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hslot : slots + 32 * j + ABI.pubkeySize = slots + 32 * (j + 1) := by
      show slots + 32 * j + 32 = slots + 32 * (j + 1); bv_decide
    have hbit : ((1 : UInt64) <<< j) <<< 1 = 1 <<< (j + 1) := by bv_decide
    -- What the rest of the slots add, whatever this one did.
    have hrest : ∀ (S' : Nat → Prop) m, Counts S' m →
        (∀ i < 11, (S' i ∨ (j.toNat + 1 ≤ i ∧ i < N ∧
          KeyEq s (slots + 32 * UInt64.ofNat i) (AccountView.keyPtr signer)) ↔
          S i ∨ (j.toNat ≤ i ∧ i < N ∧
          KeyEq s (slots + 32 * UInt64.ofNat i) (AccountView.keyPtr signer)))) →
        ∃ m', matchSigner signer (slots + 32 * (j + 1)) (1 <<< (j + 1)) (count - 1) m s =
          .ok m' s ∧ Counts (fun i => S i ∨ (j.toNat ≤ i ∧ i < N ∧
            KeyEq s (slots + 32 * UInt64.ofNat i) (AccountView.keyPtr signer))) m' := by
      intro S' m hm hS
      obtain ⟨m', hm', hc⟩ := ih (count - 1) (j + 1) m S' hpred (by omega) hm
      rw [hnext] at hc
      exact ⟨m', hm', hc.congr hS⟩
    have hkeyAt : KeyEq s (slots + 32 * j) (AccountView.keyPtr signer) ↔
        KeyEq s (slots + 32 * UInt64.ofNat j.toNat) (AccountView.keyPtr signer) := by
      rw [UInt64.ofNat_toNat]
    unfold matchSigner
    by_cases hkey : KeyEq s (slots + 32 * j) (AccountView.keyPtr signer)
    · have hsig := hsigned ⟨j.toNat, hjN, hkeyAt.mp hkey⟩
      by_cases hfree : matched &&& 1 <<< j = 0
      · have hnot : ¬ S j.toNat := by
          rw [← hcounts.2.1 j.toNat (by omega), UInt64.ofNat_toNat]; exact fun h => h hfree
        simp [hne, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, keyEq_eq,
          AccountView.isSigner, rawLoadU8, hslot, hbit, hkey, hfree, hsig]
        refine hrest _ _ (hcounts.add j hj11 hnot) fun i _ => ?_
        by_cases hij : i = j.toNat
        · subst hij
          exact ⟨fun _ => Or.inr ⟨Nat.le_refl _, hjN, hkeyAt.mp hkey⟩,
            fun _ => Or.inl (Or.inr rfl)⟩
        · constructor
          · rintro ((h | h) | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact absurd h hij
            · exact Or.inr ⟨by omega, h2, h3⟩
          · rintro (h | ⟨h1, h2, h3⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inr ⟨by omega, h2, h3⟩
      · have hS : S j.toNat := by
          rw [← hcounts.2.1 j.toNat (by omega), UInt64.ofNat_toNat]; exact hfree
        simp [hne, Bind.bind, SolanaM.bind, keyEq_eq, hslot, hbit, hkey, hfree]
        refine hrest _ _ hcounts fun i _ => ?_
        by_cases hij : i = j.toNat
        · subst hij; simp only [hS, true_or]
        · constructor
          · rintro (h | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨by omega, h2, h3⟩
          · rintro (h | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨by omega, h2, h3⟩
    · simp [hne, Bind.bind, Pure.pure, SolanaM.bind, keyEq_eq,
        AccountView.isSigner, hslot, hbit, hkey]
      refine hrest _ _ hcounts fun i _ => ?_
      by_cases hij : i = j.toNat
      · subst hij
        constructor
        · rintro (h | ⟨h1, _, _⟩)
          · exact Or.inl h
          · omega
        · rintro (h | ⟨_, _, h3⟩)
          · exact Or.inl h
          · exact absurd (hkeyAt.mpr h3) hkey
      · constructor
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2, h3⟩
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2, h3⟩

/-- Matching every candidate, none of which holds a registered key without having
    signed, counts exactly the registered keys some candidate holds. -/
theorem matchSigners_counts (s : SvmState) (multisig : AccountView)
    (hslots : (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64.toNat ≤ 11) :
    ∀ (n : Nat) (count : UInt64) (cursor : Ptr) (matched : UInt64) (S : Nat → Prop),
      count.toNat = n →
      (∀ c ∈ candidates s cursor n,
        (∃ i < (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64.toNat,
          KeyEq s (registered multisig (UInt64.ofNat i)) (AccountView.keyPtr c)) →
        s.readU8 (c + ABI.accIsSignerOffset) ≠ 0) →
      Counts S matched →
      ∃ m, matchSigners multisig cursor count matched s = .ok m s ∧
        Counts (fun i => S i ∨ (i < (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64.toNat ∧
          ∃ c ∈ candidates s cursor n,
            KeyEq s (registered multisig (UInt64.ofNat i)) (AccountView.keyPtr c))) m := by
  intro n
  induction n with
  | zero =>
    intro count cursor matched S hcount _ hcounts
    have hzero : count = 0 := UInt64.toNat_inj.mp (by rw [hcount]; rfl)
    subst hzero
    unfold matchSigners
    refine ⟨matched, by simp [Pure.pure, SolanaM.pure], hcounts.congr fun i _ => ?_⟩
    simp [candidates]
  | succ n ih =>
    intro count cursor matched S hcount hsigned hcounts
    obtain ⟨hne, hpred⟩ := toNat_pred hcount
    have hhead := hsigned (s.readU64 cursor) (by simp [candidates])
    have htail : ∀ c ∈ candidates s (cursor + 8) n, _ := fun c hc => hsigned c (by simp [candidates, hc])
    obtain ⟨m, hm, hmc⟩ := matchSigner_counts s (s.readU64 cursor)
      (fieldPtr multisig Multisig.signers) _ hslots
      (fun ⟨i, hi, hk⟩ => hhead ⟨i, hi, hk⟩)
      _ (s.readU8 (fieldPtr multisig Multisig.count)).toUInt64 0 matched S rfl (by simp) hcounts
    have hstart : fieldPtr multisig Multisig.signers + 32 * 0 =
        fieldPtr multisig Multisig.signers := by simp
    have hone : (1 : UInt64) <<< 0 = 1 := by decide
    rw [hstart, hone] at hm
    obtain ⟨m', hm', hmc'⟩ := ih (count - 1) (cursor + 8) m _ hpred htail hmc
    refine ⟨m', ?_, hmc'.congr fun i _ => ?_⟩
    · unfold matchSigners
      simp [hne, Bind.bind, SolanaM.bind, loadU64, loadU8, rawLoadU64, rawLoadU8, hm, hm']
    · simp only [candidates, List.mem_cons, registered, UInt64.toNat_zero, Nat.zero_le,
        true_and]
      constructor
      · rintro ((h | ⟨h1, h2⟩) | ⟨h1, c, hc, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, _, Or.inl rfl, h2⟩
        · exact Or.inr ⟨h1, c, Or.inr hc, h3⟩
      · rintro (h | ⟨h1, c, rfl | hc, h3⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨h1, h3⟩)
        · exact Or.inr ⟨h1, c, hc, h3⟩

/-- **Enough signers are enough.** A multisig, initialized and with no more than
    eleven keys, approves when at least as many distinct registered keys as it
    requires belong to candidates that signed, and no candidate holding a registered
    key was passed without having signed. -/
theorem verdict_enough (authority : AccountView) (programId signers : Ptr)
    (count : UInt64) (s : SvmState)
    (hmultisig : isMultisig authority programId s = .ok true s)
    (hinit : s.readU8 (fieldPtr authority Multisig.isInitialized) = 1)
    (hslots : (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat ≤ 11)
    (hsigned : ∀ c ∈ candidates s signers count.toNat,
      (∃ i < (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat,
        KeyEq s (registered authority (UInt64.ofNat i)) (AccountView.keyPtr c)) →
      s.readU8 (c + ABI.accIsSignerOffset) ≠ 0)
    (henough : ∃ keys : List Nat, keys.Nodup ∧
      (s.readU8 (fieldPtr authority Multisig.required)).toUInt64.toNat ≤ keys.length ∧
      ∀ i ∈ keys, SignedBy s authority (candidates s signers count.toNat)
        (s.readU8 (fieldPtr authority Multisig.count)).toUInt64.toNat i) :
    verdict authority programId signers count s = .ok 0 s := by
  obtain ⟨m, hm, hflag, _, counted, _, hcounted, hcount⟩ :=
    matchSigners_counts s authority hslots count.toNat count signers 0 _ rfl hsigned counts_zero
  obtain ⟨keys, hnodup, hreq, hkeys⟩ := henough
  have hsub : keys ⊆ counted := by
    intro i hi
    obtain ⟨hlt, c, hc, hkey, _⟩ := hkeys i hi
    exact (hcounted i).mpr ⟨by omega, Or.inr ⟨hlt, c, hc, hkey⟩⟩
  have hle := hnodup.length_le_of_subset hsub
  have hnoflag : ¬ m ≥ unsignedBit := by
    rw [UInt64.not_le]; bv_decide
  have hshift : approvals m = (m >>> 32).toNat := by
    have : (m &&& tallyMask) >>> 32 = m >>> 32 := by bv_decide
    unfold approvals; rw [this]
  have hrequired : m >>> 32 ≥ (s.readU8 (fieldPtr authority Multisig.required)).toUInt64 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, ← hshift, hcount]; omega
  have hmany : ¬ (s.readU8 (fieldPtr authority Multisig.count)).toUInt64 > Multisig.maxSigners := by
    rw [gt_iff_lt, UInt64.not_lt, UInt64.le_iff_toNat_le]; exact hslots
  unfold verdict
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hmultisig, loadU8, rawLoadU8,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, ite_run, beq_iff_eq,
    bne_iff_ne, ne_eq, hinit, hmany, hm, hnoflag, hrequired]
  simp +decide

end LeanToken.Authority
