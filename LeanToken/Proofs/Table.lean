import LeanToken.Proofs.Frame
import Std.Tactic.BVDecide

/-
  The table of accounts the general path writes on the stack holds the accounts of
  the input, with every duplicate resolved to the account it names.
-/

open LeanSVM

namespace LeanToken

open Layout

/-! ## The serialized input -/

/-- Where the `k`th serialized entry of the input begins. -/
def entryAt (s : SvmState) (input : Ptr) : Nat → Ptr
  | 0 => Input.firstAccount input
  | k + 1 =>
    let e := entryAt s input k
    if s.readU8 e = ABI.nonDupMarker then e + accountStride (s.readU64 (e + ABI.accDataLenOffset))
    else e + 8

/-- The account the `k`th entry stands for: itself, or the earlier account a
    duplicate entry names. -/
def accountOf (s : SvmState) (input : Ptr) (k : Nat) : AccountView :=
  let e := entryAt s input k
  let m := (s.readU8 e).toNat
  if s.readU8 e = ABI.nonDupMarker then e
  else if m < k then accountOf s input m else 0
termination_by k

/-- An input of `n` accounts, as the runtime serializes it: a duplicate entry names
    an earlier account, and every entry lies above `hi`, the top of the stack. -/
structure Serialized (s : SvmState) (input : Ptr) (n : Nat) (hi : UInt64) : Prop where
  earlier : ∀ k < n, s.readU8 (entryAt s input k) ≠ ABI.nonDupMarker →
    (s.readU8 (entryAt s input k)).toNat < k
  above   : ∀ k ≤ n, Above hi (entryAt s input k)

theorem accountOf_entry (s : SvmState) (input : Ptr) (n : Nat) (hi : UInt64)
    (h : Serialized s input n hi) :
    ∀ k < n, ∃ j ≤ k, accountOf s input k = entryAt s input j := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    rw [accountOf]
    by_cases hnd : s.readU8 (entryAt s input k) = ABI.nonDupMarker
    · exact ⟨k, Nat.le_refl k, by simp [hnd]⟩
    · have hm := h.earlier k hk hnd
      obtain ⟨j, hj, he⟩ := ih _ hm (by omega)
      exact ⟨j, by omega, by simp [hnd, hm, he]⟩

theorem accountOf_above (s : SvmState) (input : Ptr) (n : Nat) (hi : UInt64)
    (h : Serialized s input n hi) (k : Nat) (hk : k < n) : Above hi (accountOf s input k) := by
  obtain ⟨j, hj, he⟩ := accountOf_entry s input n hi h k hk
  rw [he]; exact h.above j (by omega)

/-! ## Walking the input -/

/-- One step of `tabulate`: the slot is written, then the next entry located. -/
theorem tabulate_step (table entry slot count : UInt64) (t : SvmState) :
    tabulate table entry slot count t =
      let marker := t.readU8 entry
      let t₁ := t.writeU64 slot
        (if marker = ABI.nonDupMarker then entry else t.readU64 (table + marker.toUInt64 * 8))
      let next := if marker = ABI.nonDupMarker
        then entry + accountStride (t₁.readU64 (entry + ABI.accDataLenOffset)) else entry + 8
      if count ≤ 1 then .ok next t₁ else tabulate table next (slot + 8) (count - 1) t₁ := by
  conv => lhs; unfold tabulate
  simp only [Bind.bind, Pure.pure, SolanaM.bind, loadU8, loadU64, storeU64,
    rawLoadU8, AccountView.dataLen, UInt64.add_zero, beq_iff_eq]
  by_cases hm : t.readU8 entry = ABI.nonDupMarker <;>
  by_cases hc : count ≤ 1 <;>
  simp [hm, hc, SolanaM.bind, SolanaM.pure, rawStoreU64, rawLoadU64]

theorem toNat_ofNat_small {x : Nat} (hx : x ≤ 255) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)

/-- Address of the `k`th slot of the table. -/
abbrev slotAt (table : Ptr) (k : Nat) : Ptr := table + 8 * UInt64.ofNat k

theorem slotAt_succ (table : Ptr) (k : Nat) : slotAt table k + 8 = slotAt table (k + 1) := by
  have h : UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 := by simp [UInt64.ofNat_add]
  unfold slotAt; rw [h]
  generalize UInt64.ofNat k = b
  bv_decide

/-- Writing a slot leaves the others as they were. -/
theorem slot_write_other (t : SvmState) (table v : UInt64) (k j : Nat) (hk : k < j)
    (hj : j ≤ 254) (htable : table ≤ 0xFFFFFFFFFFFF0000) :
    (t.writeU64 (slotAt table j) v).readU64 (slotAt table k) = t.readU64 (slotAt table k) := by
  have hb : UInt64.ofNat j ≤ 254 := by
    rw [UInt64.le_iff_toNat_le, toNat_ofNat_small (by omega)]; exact hj
  have hab : UInt64.ofNat k < UInt64.ofNat j := by
    rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_small (by omega), toNat_ofNat_small (by omega)]
    exact hk
  unfold slotAt
  generalize UInt64.ofNat k = a at hab ⊢
  generalize UInt64.ofNat j = b at hab hb ⊢
  exact SvmState.readU64_writeU64_disjoint _ _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)

theorem slot_write_spared (t : SvmState) (table v : UInt64) (j : Nat) (hj : j ≤ 254)
    (htable : table ≤ 0xFFFFFFFFFFFF0000) :
    Spared table (table + 2040) t (t.writeU64 (slotAt table j) v) := by
  have hb : UInt64.ofNat j ≤ 254 := by
    rw [UInt64.le_iff_toNat_le, toNat_ofNat_small (by omega)]; exact hj
  unfold slotAt
  generalize UInt64.ofNat j = b at hb ⊢
  exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)

/-- The slot a duplicate marker names, as the code addresses it. -/
theorem marker_slot (table : Ptr) (m : UInt8) :
    table + m.toUInt64 * 8 = slotAt table m.toNat := by
  have h : m.toUInt64 = UInt64.ofNat m.toNat := by simp
  unfold slotAt; rw [h, UInt64.mul_comm]

/-- `tabulate` fills the table: walking `n` serialized entries, it writes into slot
    `k` the account the `k`th entry stands for, returns where the instruction data
    begins, and writes nothing outside the table. -/
theorem tabulate_fills (s : SvmState) (input table : Ptr) (n : Nat)
    (hser : Serialized s input n (table + 2040)) (hn : n ≤ 255)
    (htable : table ≤ 0xFFFFFFFFFFFF0000) :
    ∀ (m j : Nat) (t : SvmState), j + m = n → 0 < m →
      Spared table (table + 2040) s t →
      (∀ k < j, t.readU64 (slotAt table k) = accountOf s input k) →
      ∃ t', tabulate table (entryAt s input j) (slotAt table j) (UInt64.ofNat m) t =
          .ok (entryAt s input n) t' ∧ Spared table (table + 2040) s t' ∧
          ∀ k < n, t'.readU64 (slotAt table k) = accountOf s input k := by
  intro m
  induction m with
  | zero => intro j t _ hm; exact absurd hm (Nat.lt_irrefl 0)
  | succ m ih =>
    intro j t hjm _ hspared hslots
    have hj : j < n := by omega
    obtain ⟨hea, heno⟩ := hser.above j (by omega)
    -- The marker, and the length of an account, read the same as in the input.
    have hmarker : t.readU8 (entryAt s input j) = s.readU8 (entryAt s input j) :=
      readU8_spared hspared _ hea
    -- The value written is the account the entry stands for.
    have hvalue : (if t.readU8 (entryAt s input j) = ABI.nonDupMarker then entryAt s input j
        else t.readU64 (table + (t.readU8 (entryAt s input j)).toUInt64 * 8)) =
        accountOf s input j := by
      rw [hmarker, accountOf]
      by_cases hnd : s.readU8 (entryAt s input j) = ABI.nonDupMarker
      · simp [hnd]
      · have hlt := hser.earlier j hj hnd
        simp only [hnd, ↓reduceIte, hlt, marker_slot]
        exact hslots _ hlt
    rw [tabulate_step]
    simp only [hvalue]
    have hspared₁ := hspared.trans (slot_write_spared t table (accountOf s input j) j (by omega)
      htable)
    have hnext : (if t.readU8 (entryAt s input j) = ABI.nonDupMarker then entryAt s input j +
        accountStride ((t.writeU64 (slotAt table j) (accountOf s input j)).readU64
          (entryAt s input j + ABI.accDataLenOffset)) else entryAt s input j + 8) =
        entryAt s input (j + 1) := by
      rw [hmarker, readU64_spared hspared₁ _ (by bv_decide) (by bv_decide)]
      rfl
    have hslots₁ : ∀ k < j + 1, (t.writeU64 (slotAt table j) (accountOf s input j)).readU64
        (slotAt table k) = accountOf s input k := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact SvmState.readU64_writeU64_same _ _ _
      · rw [slot_write_other t table _ k j (by omega) (by omega) htable]
        exact hslots k (by omega)
    simp only [hnext]
    by_cases hlast : m = 0
    · subst hlast
      have hone : UInt64.ofNat (0 + 1) ≤ 1 := by decide
      simp only [hone, ↓reduceIte]
      have hjn : j + 1 = n := by omega
      subst hjn
      exact ⟨_, rfl, hspared₁, hslots₁⟩
    · have hmore : ¬ UInt64.ofNat (m + 1) ≤ 1 := by
        rw [UInt64.le_iff_toNat_le, toNat_ofNat_small (by omega)]
        show ¬ m + 1 ≤ 1; omega
      have hpred : UInt64.ofNat (m + 1) - 1 = UInt64.ofNat m := by simp [UInt64.ofNat_add]
      simp only [hmore, ↓reduceIte, hpred, slotAt_succ]
      exact ih (j + 1) _ (by omega) (by omega) hspared₁ hslots₁

/-! ## The general path -/

/-- The general path writes the table and serves the request it describes: the
    table's slots hold the accounts of the input, and nothing outside the table is
    written. -/
theorem processGeneral_serves (input : Ptr) (s : SvmState) (n : Nat)
    (hsp : 2040 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hinput : Above s.stackSp input) (hn : (s.readU64 input).toNat = n)
    (hcount : 1 ≤ n ∧ n ≤ 255) (hser : Serialized s input n s.stackSp) :
    ∃ t, Spared (s.stackSp - 2040) s.stackSp s t ∧
      (∀ k < n, t.readU64 (slotAt (s.stackSp - 2040) k) = accountOf s input k) ∧
      processGeneral input s = serve
        { accounts := s.stackSp - 2040, count := UInt64.ofNat n, ix := entryAt s input n,
          programId := entryAt s input n + t.readU64 (entryAt s input n) + 8 } t := by
  have hal : (2040 + 7 &&& 18446744073709551608 : UInt64) = 2040 := by decide
  have htop : s.stackSp - 2040 + 2040 = s.stackSp := by bv_decide
  have htable : s.stackSp - 2040 ≤ 0xFFFFFFFFFFFF0000 := by bv_decide
  have hnum : s.readU64 input = UInt64.ofNat n := by rw [← hn, UInt64.ofNat_toNat]
  have hnz : (UInt64.ofNat n == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    have := congrArg UInt64.toNat h0
    rw [toNat_ofNat_small hcount.2] at this
    simp at this; omega
  have hser₁ : Serialized s input n (s.stackSp - 2040 + 2040) := by rw [htop]; exact hser
  let s₁ : SvmState := { s with stackSp := s.stackSp - 2040 }
  have hspared₁ : Spared (s.stackSp - 2040) (s.stackSp - 2040 + 2040) s s₁ := fun _ _ => rfl
  obtain ⟨t, htab, hspared, hslots⟩ := tabulate_fills s input (s.stackSp - 2040) n hser₁
    hcount.2 htable n 0 s₁ (by omega) (by omega) hspared₁
    (fun k hk => absurd hk (Nat.not_lt_zero k))
  have hspared' : Spared (s.stackSp - 2040) s.stackSp s t :=
    fun a ha => hspared a (by rw [htop]; exact ha)
  have h0 : slotAt (s.stackSp - 2040) 0 = s.stackSp - 2040 := by simp [slotAt]
  rw [h0, show entryAt s input 0 = Input.firstAccount input from rfl] at htab
  have hcount₁ : s₁.readU64 input = UInt64.ofNat n := hnum
  have hcount₂ : t.readU64 input = UInt64.ofNat n := by
    obtain ⟨hlo, hno⟩ := hinput
    rw [readU64_spared hspared' _ hlo (by bv_decide), hnum]
  refine ⟨t, hspared', hslots, ?_⟩
  unfold processGeneral stackAlloc rawStackAlloc programIdAfter tableSize
  simp only [Bind.bind, Pure.pure, SolanaM.bind, Input.numAccounts, rawLoadU64, loadU64,
    UInt64.add_zero, hal]
  rw [show ({ s with stackSp := s.stackSp - 2040 } : SvmState).readU64 input = UInt64.ofNat n
    from hcount₁, hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold SolanaM.bind
  rw [htab]
  dsimp only
  unfold rawLoadU64
  dsimp only
  rw [hcount₂]
  rfl

/-- On any input the runtime serializes, of up to 255 accounts, the general path
    refuses an instruction whose authority is an ordinary account that did not
    sign, having written nothing outside its table on the stack. -/
theorem processGeneral_refused (input : Ptr) (s : SvmState) (index : UInt64)
    (hsp : 2040 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hinput : Above s.stackSp input)
    (hcount : 1 ≤ (s.readU64 input).toNat ∧ (s.readU64 input).toNat ≤ 255)
    (hser : Serialized s input (s.readU64 input).toNat s.stackSp)
    (hindex : authorityIndex
      (s.readU8 (entryAt s input (s.readU64 input).toNat + 8)) = some index)
    (hin : index.toNat < (s.readU64 input).toNat)
    (hsize : s.readU64 (accountOf s input index.toNat + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : s.readU8 (accountOf s input index.toNat + ABI.accIsSignerOffset) = 0)
    (howned : actsOnOwnerless (s.readU8 (entryAt s input (s.readU64 input).toNat + 8)) →
      ¬ Ownerless (accountOf s input 0) s) :
    RefusedSparing (s.stackSp - 2040) s.stackSp (processGeneral input s) s := by
  generalize hn : (s.readU64 input).toNat = n at hcount hser hindex hin howned
  obtain ⟨t, hspared, hslots, heq⟩ :=
    processGeneral_serves input s n hsp hstack hinput hn hcount hser
  rw [heq]
  have hslot (i : UInt64) : s.stackSp - 2040 + i * 8 = slotAt (s.stackSp - 2040) i.toNat := by
    unfold slotAt; rw [UInt64.ofNat_toNat, UInt64.mul_comm]
  have hacc := accountOf_above s input n _ hser
  refine serve_table_refused _ s t (s.stackSp - 2040) s.stackSp index hspared
    (hser.above n (Nat.le_refl n)) hindex ?_ ?_ ?_ ?_ ?_
  all_goals simp only [Request.accountAt, hslot, hslots _ hin,
    hslots 0 (by omega), show (0 : UInt64).toNat = 0 from rfl]
  · exact hacc _ hin
  · exact hsize
  · exact hunsigned
  · exact hacc 0 (by omega)
  · exact howned

/-! ## A batch -/

namespace Batch

/-- The request the first instruction packed at `cursor` is served as: the accounts
    from `accounts` on, as many as its header takes, and its data framed in place. -/
def firstRequest (stop accounts cursor : Ptr) (t : SvmState) : Request :=
  { accounts, count := (t.readU8 cursor).toUInt64, ix := cursor + headerSize - 8,
    programId := stop }

/-- The state it is served in: the length of its data written over the eight bytes
    before it. -/
def firstState (cursor : Ptr) (t : SvmState) : SvmState :=
  t.writeU64 (cursor + headerSize - 8) (t.readU8 (cursor + 1)).toUInt64

/-- A batch whose first instruction is refused is refused, having written no more
    than the length word framing that instruction. -/
theorem run_first_refused (stop accountsStop accounts cursor : Ptr) (t : SvmState)
    (h : Refused (step (firstRequest stop accounts cursor t) (firstState cursor t))
      (firstState cursor t)) :
    match run stop accountsStop accounts cursor t with
    | .ok _ _ => False
    | .err _ u => u = t ∨ u = firstState cursor t := by
  unfold firstRequest firstState at h
  rw [run]
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require,
    loadU8, storeU64, rawLoadU8, UInt64.add_zero]
  by_cases hlen : stop - cursor ≥ headerSize
  rotate_left
  · simp [hlen, SolanaM.fail]
  by_cases hsize : stop - cursor < (t.readU8 (cursor + 1)).toUInt64 + headerSize
  · simp [hlen, hsize, SolanaM.fail, SolanaM.pure]
  by_cases hdata : ((t.readU8 (cursor + 1)).toUInt64 != 0) = true
  rotate_left
  · simp [hlen, hsize, hdata, SolanaM.fail, SolanaM.pure, SolanaM.bind]
  by_cases hrest : accounts + (t.readU8 cursor).toUInt64 * 8 ≤ accountsStop
  rotate_left
  · simp [hlen, hsize, hdata, hrest, SolanaM.fail, SolanaM.pure, SolanaM.bind]
  simp only [hlen, hsize, hdata, hrest, decide_true, ↓reduceIte, dite_false, SolanaM.pure,
    SolanaM.bind, rawStoreU64]
  generalize step _ _ = r at h ⊢
  cases r with
  | ok _ _ => exact h.elim
  | err _ u => exact Or.inr h

end Batch

/-- On the general path, a `Batch` whose first instruction's authority is an ordinary
    account that did not sign is refused. It writes nothing outside its table on the
    stack, except the eight bytes that frame that instruction's data. The accounts
    the instruction reads lie before the data of the batch, as the runtime lays them
    out. -/
theorem processGeneral_batch_refused (input : Ptr) (s : SvmState) (n : Nat) (index : UInt64)
    (hsp : 2040 ≤ s.stackSp) (hstack : s.stackSp ≤ 0xFFFFFFFFFFFF0000)
    (hinput : Above s.stackSp input) (hn : (s.readU64 input).toNat = n)
    (hcount : 1 ≤ n ∧ n ≤ 255) (hser : Serialized s input n s.stackSp)
    (hbatch : s.readU8 (entryAt s input n + 8) = Batch.discriminator)
    (hindex : authorityIndex (s.readU8 (entryAt s input n + 11)) = some index)
    (hin : index.toNat < n)
    (hsize : s.readU64 (accountOf s input index.toNat + ABI.accDataLenOffset) ≠ Multisig.size)
    (hunsigned : s.readU8 (accountOf s input index.toNat + ABI.accIsSignerOffset) = 0)
    (hauthBelow : accountOf s input index.toNat + 0x100 ≤ entryAt s input n)
    (hfirstBelow : accountOf s input 0 + 0x100 ≤ entryAt s input n)
    (howned : actsOnOwnerless (s.readU8 (entryAt s input n + 11)) →
      ¬ Ownerless (accountOf s input 0) s) :
    match processGeneral input s with
    | .ok _ _ => False
    | .err _ u => ∀ a, (a < s.stackSp - 2040 ∨ s.stackSp ≤ a) →
        (a < entryAt s input n + 3 ∨ entryAt s input n + 11 ≤ a) → u.mem a = s.mem a := by
  obtain ⟨t, hspared, hslots, heq⟩ :=
    processGeneral_serves input s n hsp hstack hinput hn hcount hser
  rw [heq]
  obtain ⟨hixlo, hixno⟩ := hser.above n (Nat.le_refl n)
  obtain ⟨hauthlo, hauthno⟩ := accountOf_above s input n _ hser _ hin
  obtain ⟨hfirstlo, hfirstno⟩ := accountOf_above s input n _ hser 0 (by omega)
  generalize hix : entryAt s input n = ix at *
  generalize hauth : accountOf s input index.toNat = auth at *
  generalize hfirst : accountOf s input 0 = first at *
  generalize htb : s.stackSp - 2040 = table at *
  have hslot (i : UInt64) : table + i * 8 = slotAt table i.toNat := by
    unfold slotAt; rw [UInt64.ofNat_toNat, UInt64.mul_comm]
  -- The batch's own discriminator reads the same.
  have hdisc : t.readU8 (ix + 8) = Batch.discriminator := by
    rw [readU8_spared hspared _ (by bv_decide)]; exact hbatch
  unfold serve Request.requireData
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, loadU64, loadU8, rawLoadU64, rawLoadU8,
    UInt64.add_zero]
  by_cases hlen : t.readU64 ix ≥ 1
  rotate_left
  · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
    intro a ha _; exact hspared a ha
  simp only [hlen, decide_true, ↓reduceIte, SolanaM.pure, hdisc, beq_self_eq_true]
  -- The first instruction: its request, and the state it is served in.
  have hhead : Batch.headerSize = 2 := rfl
  have hw : ix + 9 + Batch.headerSize - 8 = ix + 3 := by rw [hhead]; bv_decide
  have hfirstSpared : Spared (ix + 3) (ix + 3 + 8) t (Batch.firstState (ix + 9) t) := by
    unfold Batch.firstState; rw [hw]
    exact Spared.writeU64 _ _ _ (by bv_decide) (by bv_decide) (by bv_decide)
  have hidx : index ≤ 3 := by
    rcases authorityIndex_cases hindex with rfl | rfl | rfl <;> decide
  have hsize' : t.readU64 (auth + ABI.accDataLenOffset) = s.readU64 (auth + ABI.accDataLenOffset) :=
    readU64_spared hspared _ (by bv_decide) (by bv_decide)
  have hsigner' :
      t.readU8 (auth + ABI.accIsSignerOffset) = s.readU8 (auth + ABI.accIsSignerOffset) :=
    readU8_spared hspared _ (by bv_decide)
  have hslotAuth : t.readU64 (table + index * 8) = auth := by
    rw [hslot, hslots _ hin, hauth]
  have hslotFirst : t.readU64 (table + 0 * 8) = first := by
    rw [hslot, show (0 : UInt64).toNat = 0 from rfl, hslots 0 (by omega), hfirst]
  have hrefused : Refused (Batch.step (Batch.firstRequest (ix + t.readU64 ix + 8) table (ix + 9) t)
      (Batch.firstState (ix + 9) t)) (Batch.firstState (ix + 9) t) := by
    have hd : (Batch.firstState (ix + 9) t).readU8 (ix + 11) = s.readU8 (ix + 11) := by
      rw [readU8_spared hfirstSpared (ix + 11) (by bv_decide),
        readU8_spared hspared (ix + 11) (by bv_decide)]
    have hrix : (Batch.firstRequest (ix + t.readU64 ix + 8) table (ix + 9) t).ix + 8 = ix + 11 := by
      unfold Batch.firstRequest; dsimp only; rw [hw]; bv_decide
    have hacc : (Batch.firstRequest (ix + t.readU64 ix + 8) table (ix + 9) t).accountAt
        (Batch.firstState (ix + 9) t) index = auth := by
      unfold Request.accountAt Batch.firstRequest; dsimp only
      rw [readU64_spared_below hfirstSpared (table + index * 8) (by bv_decide) (by bv_decide),
        hslotAuth]
    have hacc0 : (Batch.firstRequest (ix + t.readU64 ix + 8) table (ix + 9) t).accountAt
        (Batch.firstState (ix + 9) t) 0 = first := by
      unfold Request.accountAt Batch.firstRequest; dsimp only
      rw [readU64_spared_below hfirstSpared (table + 0 * 8) (by bv_decide) (by bv_decide),
        hslotFirst]
    apply Batch.step_refused _ _ index
    · rw [hrix, hd]; exact hindex
    · apply Request.refuses_unsigned
      · rw [hacc, readU64_spared_below hfirstSpared (auth + ABI.accDataLenOffset) (by bv_decide)
          (by bv_decide), hsize']
        exact hsize
      · rw [hacc, readU8_spared_below hfirstSpared (auth + ABI.accIsSignerOffset) (by bv_decide),
          hsigner']
        exact hunsigned
    · rw [hrix, hd, hacc0, ownerless_spared_below hfirstSpared first (by bv_decide) hfirstno,
        ownerless_spared hspared first ⟨hfirstlo, hfirstno⟩]
      exact howned
  have hrun := Batch.run_first_refused (ix + t.readU64 ix + 8) (table + UInt64.ofNat n * 8) table
    (ix + 9) t hrefused
  generalize Batch.run (ix + t.readU64 ix + 8) (table + UInt64.ofNat n * 8) table (ix + 9) t = res
    at hrun ⊢
  cases res with
  | ok _ _ => exact hrun.elim
  | err _ u =>
    intro a ha hout
    rcases hrun with rfl | rfl
    · exact hspared a ha
    · rw [hfirstSpared a (by rcases hout with h | h; left; exact h; right; bv_decide)]
      exact hspared a ha


end LeanToken
