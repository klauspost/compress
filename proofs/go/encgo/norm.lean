import encgo.ctable
import encgo.share
/-! zstd's `normalizeCountMax`: a log that is good for the counts, probabilities that add up to the size of the table, and the table. It never fails. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
variable {d e f : fseEncoder} {n : Int64} {t : UInt8} {a b : UInt32}
/-! ### The log -/
/-- `minBitsSrc`. -/
theorem bits_src (h : logOf (conv n) a) (h1 : 1 ≤ n.toInt) (h2 : n.toInt < 65536) : (conv (a + 1) : UInt8).toNat = (a + 1).toNat ∧ n.toInt.toNat < 2 ^ (a + 1).toNat := by
  have e := conv_count (x := n) (by omega) (by omega)
  have z : ¬ (conv n : UInt32) = 0 := fun q => by rw [q] at e; change 0 = _ at e; omega
  have h : a.toNat = Nat.log2 n.toInt.toNat := by rw [← e]; exact h.trans (ite_eq_right z)
  have k := (Nat.log2_lt (n := n.toInt.toNat) (k := 16) (by omega)).2 (by omega)
  have s : (a + 1).toNat = Nat.log2 n.toInt.toNat + 1 := by rw [UInt32.toNat_add, h]; show (_ + 1) % 2 ^ 32 = _; omega
  exact ⟨by rw [conv32_8, s]; omega, by rw [s]; exact Nat.lt_log2_self⟩
/-- `minBitsSymbols`: with one symbol, `highBit(0) + 2` is 1. -/
theorem bits_sym {l : UInt16} (h : logOf (conv (l - 1)) b) (h1 : 1 ≤ l.toNat) (h2 : l.toNat ≤ 53) : (conv (b + 2) : UInt8).toNat = (b + 2).toNat ∧ (b + 2).toNat ≤ 7 ∧ 2 * l.toNat ≤ 2 ^ (b + 2).toNat := by
  have p : (l - 1).toNat = l.toNat - 1 := UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 h1)
  have e : (conv (l - 1) : UInt32).toNat = l.toNat - 1 := (conv_len32 _).trans p
  have h : b.toNat = _ := h
  by_cases o : l.toNat = 1
  · have z : (conv (l - 1) : UInt32) = 0 := UInt32.toNat_inj.1 (by rw [e, o]; rfl)
    rw [ite_eq_left z] at h
    have s : (b + 2).toNat = 1 := by rw [UInt32.toNat_add, h]; rfl
    exact ⟨by rw [conv32_8, s], by omega, by rw [s]; omega⟩
  · have z : ¬ (conv (l - 1) : UInt32) = 0 := fun q => by rw [q] at e; change 0 = _ at e; omega
    rw [ite_eq_right z, e] at h
    have k := (Nat.log2_lt (n := l.toNat - 1) (k := 6) (by omega)).2 (by omega)
    have s : (b + 2).toNat = Nat.log2 (l.toNat - 1) + 2 := by rw [UInt32.toNat_add, h]; show (_ + 2) % 2 ^ 32 = _; omega
    have := Nat.lt_log2_self (n := l.toNat - 1)
    exact ⟨by rw [conv32_8, s]; omega, by omega, by rw [s, Nat.pow_succ]; omega⟩
theorem histogram.nums (h : histogram d n) : 1 ≤ n.toInt ∧ n.toInt < 65536 ∧ 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ 53 := ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.1, h.2.2.2.1⟩
theorem tally_log (h : histogram d n) (ha : logOf (conv n) a) (hb : logOf (conv (d.symbolLen - 1)) b) (h5 : 5 ≤ t.toNat) (h9 : t.toNat ≤ 9) (w : (conv (a + 1) : UInt8).toNat ≤ t.toNat ∨ (conv (b + 2) : UInt8).toNat ≤ t.toNat) :
    tally { d with actualTableLog := t } n := by
  obtain ⟨a1, a2⟩ := bits_src ha h.nums.1 h.nums.2.1
  obtain ⟨b1, -, b2⟩ := bits_sym hb h.nums.2.2.1 h.nums.2.2.2
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := h
  refine ⟨⟨h2, h3, h4, h5, h9, by omega, by omega, h8, ?_⟩, h1, by omega⟩
  rcases w with w | w
  · exact Or.inl (Nat.lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by decide) (show _ ≤ t.toNat by omega)))
  · exact Or.inr (Nat.le_trans b2 (Nat.pow_le_pow_right (by decide) (show _ ≤ t.toNat by omega)))
set_option maxHeartbeats 0 in
theorem fseEncoder.optimalTableLog.correct : fseEncoder.optimalTableLog.spec := by
  intro s n m
  vcgen [fseEncoder.optimalTableLog]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try z_some)
  all_goals z_ptr
  all_goals (try have A := bits_src a! (histogram.nums a!).1 (histogram.nums a!).2.1)
  all_goals (try have B := bits_sym a! (histogram.nums a!).2.2.1 (histogram.nums a!).2.2.2)
  all_goals try simp only [Go2Lean.natCast_eq_cast, gt_iff_lt, UInt8.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt8.reduceToNat] at *
  all_goals have F : UInt8.toNat 5 = 5 := rfl
  all_goals first
    | with_reducible assumption
    | omega
    | (with_reducible refine tally_log a! a! a! ?_ ?_ ?_ <;> omega)
    | exact rfl
go_spec fseEncoder.optimalTableLog.correct

/-! ### From the probabilities to the table -/
theorem relogged_ex : relogged d e = ∃ l, e = { d with actualTableLog := l } := propext ⟨fun h => ⟨_, h⟩, fun ⟨l, h⟩ => by subst h; rfl⟩
theorem valid_of {N : Nat} (z : d.norm.data.size = 256) (t : Tally d.count d.symbolLen d.actualTableLog N) (s : Done d.count d.symbolLen d.actualTableLog d.norm) : valid d := by
  have n := t.nums
  have hl : ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).length = d.symbolLen.toNat := by simp; omega
  have at' (j : Nat) (hj : j < d.symbolLen.toNat) : ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat).getD j 0 = pb d.norm j := by
    simp [pb, List.getD_eq_getElem?_getD, hj, show j < d.norm.data.size by omega]
  refine ⟨z, by omega, Shared.valid (f := ct d.count) ?_ ⟨n.2.2.2.1, n.2.2.2.2.1⟩⟩
  rw [hl]
  refine ⟨fun j hj => by dsimp only; rw [at' j hj]; exact s.1 j hj, ?_⟩
  rw [← s.2]; exact upto_congr fun j hj => by dsimp only; rw [at' j hj]
theorem tally_new {ns : Slice Int16} {l : UInt8} (t : tally { d with actualTableLog := l } n) (z : ns.data.size = d.norm.data.size) : tally { d with norm := ns, actualTableLog := l, useRLE := false } n := ⟨t.1, z.trans t.2.1, t.2.2⟩
/-- What `buildCTable` needs, and what it leaves. -/
theorem built {ns : Slice Int16} {l m : UInt8} {N : Nat} (z : ns.data.size = 256) (t : Tally d.count d.symbolLen l N) (s : Done d.count d.symbolLen l ns) :
    valid { d with norm := ns, actualTableLog := l, useRLE := false } ∧ ∀ f, same { d with norm := ns, actualTableLog := l, useRLE := false } f → aside { d with norm := ns, actualTableLog := l, useRLE := false } f →
      (l.toNat : Int) ≤ m.toNat → ¬ d.maxCount = n → normalized d f ∧ 5 ≤ (f.actualTableLog.toNat : Int) ∧ (f.actualTableLog.toNat : Int) ≤ m.toNat ∧ (f.useRLE = true ↔ f.maxCount.toInt = n.toInt) ∧ Done f.count f.symbolLen f.actualTableLog f.norm := by
  refine ⟨valid_of (d := { d with norm := ns, actualTableLog := l, useRLE := false }) z t s, fun f q a u w => ?_⟩
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  have n := t.nums
  cases f; cases d
  dsimp only at *
  subst_vars
  exact ⟨⟨rfl, z⟩, by omega, u, ⟨nofun, fun e => absurd (Int64.toInt_inj.1 e) w⟩, s⟩
set_option Elab.async false
set_option maxErrors 1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem fseEncoder.normalizeCountMax.correct : fseEncoder.normalizeCountMax.spec := by
  intro s n m
  vcgen +jp [fseEncoder.normalizeCountMax]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals z_join
    all_goals (try z_some)
    all_goals (try simp only [relogged_ex, renormed, first1, tells, uncounted, shared, Option.getD_some] at *)
    all_goals z_join
    all_goals z_vars
    all_goals z_ptr
    all_goals (try (
      have T := (a! : tally _ _)
      obtain ⟨T, Z, P⟩ := T
      dsimp only at T Z
      have HA := int_of P))
    all_goals (try s_share)
    all_goals (try have D := first_end a! a! a! a! a! a! (size_of a! a!) a! a!)
    all_goals (try first | have B := built (n := n) (m := m) (size_of a! a!) a! a! | have B := built (n := n) (m := m) (size_of (size_of a! a!) a!) a! a!)
    all_goals (try (have C := B.2 _ a! a! a! a!; obtain ⟨_, _, _, _, _⟩ := C))
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | with_reducible exact B.1
      | s_first
      | s_loops
      | with_reducible exact up_low a! a!
      | with_reducible exact up_high a! a!
      | with_reducible exact up_less a! a!
      | exact ⟨rfl, Z⟩
      | exact ⟨_, rfl, rfl⟩
      | exact ⟨_, rfl, a!⟩
      | exact ⟨_, rfl, Eq.trans a! a!⟩
      | exact tally_new a! a!
      | (rw [rtbTable.size_eq]; exact (share_index a! a!).2)
      | (have := T.nums; c_num)
      | skip
go_spec fseEncoder.normalizeCountMax.correct
end encgo
