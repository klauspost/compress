import zstdgo.zstdgo_proofs
open Go2Lean Std.WP
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace zstdgo

/-! Counts: what the bits that are read can be. -/

theorem and_mask (x m : Int32) (k : Nat) (hk : k ≤ 30) (hm : m.toInt = 2 ^ k - 1) :
    0 ≤ (x &&& m).toInt ∧ (x &&& m).toInt < 2 ^ k ∧ (x &&& m).toInt = (x.toBitVec.toNat % 2 ^ k : Nat) := by
  have hp : (2:Nat) ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hp' : ((2:Nat) ^ k : Int) = (2:Int) ^ k := by simp
  have h1 : 0 < (2:Nat) ^ k := Nat.two_pow_pos k
  have hmn : m.toBitVec.toNat = 2 ^ k - 1 := by
    have h := hm
    rw [← Int32.toInt_toBitVec, BitVec.toInt_eq_toNat_cond] at h
    have := m.toBitVec.isLt
    split at h <;> omega
  have hn : (x &&& m).toBitVec.toNat = x.toBitVec.toNat % 2 ^ k := by
    rw [Int32.toBitVec_and, BitVec.toNat_and, hmn, Nat.and_two_pow_sub_one_eq_mod]
  have hl : x.toBitVec.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ h1
  have ht : (x &&& m).toInt = (x.toBitVec.toNat % 2 ^ k : Nat) := by
    rw [← Int32.toInt_toBitVec, BitVec.toInt_eq_toNat_cond, hn]
    split <;> omega
  refine ⟨?_, ?_, ht⟩ <;> rw [ht] <;> omega

theorem width_facts {t : Int32} {nb : UInt64} (h : width t nb) :
    1 ≤ nb.toNat ∧ nb.toNat ≤ 10 ∧ 1 ≤ t.toInt ∧ t.toInt ≤ 512 ∧ (2 ≤ t.toInt → 2 ≤ nb.toNat) := by
  obtain ⟨h1, h2, h3⟩ := h
  have : nb.toNat = 1 ∨ nb.toNat = 2 ∨ nb.toNat = 3 ∨ nb.toNat = 4 ∨ nb.toNat = 5 ∨ nb.toNat = 6 ∨ nb.toNat = 7 ∨ nb.toNat = 8 ∨ nb.toNat = 9 ∨ nb.toNat = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> rw [h] at h3 <;> simp at h3 <;> omega

theorem max_int {t r : Int32} (h1 : 1 ≤ t.toInt) (h1' : t.toInt ≤ 512) (h2 : t.toInt ≤ r.toInt) (h3 : r.toInt < 2 * t.toInt) :
    ((2 : Int32) * t - 1 - r).toInt = 2 * t.toInt - 1 - r.toInt := by
  simp only [Int32.toInt_sub, Int32.toInt_mul]
  have e2 : (2 : Int32).toInt = 2 := rfl
  have e1 : (1 : Int32).toInt = 1 := rfl
  rw [e1, e2, Int.bmod_eq_of_le (n := 2 * t.toInt), Int.bmod_eq_of_le (n := 2 * t.toInt - 1), Int.bmod_eq_of_le] <;> omega

/-- The three ways to read a count: it is at most `r`. -/
theorem count_short {t r : Int32} {nb : UInt64} (x : Int32) (hw : width t nb) (h2 : t.toInt ≤ r.toInt) (h3 : r.toInt < 2 * t.toInt)
    (_h : x &&& (t - 1) < 2 * t - 1 - r) : 0 ≤ (x &&& (t - 1)).toInt ∧ (x &&& (t - 1)).toInt ≤ r.toInt := by
  have hf := width_facts hw
  have hm : (t - 1).toInt = 2 ^ (nb.toNat - 1) - 1 := by
    rw [Int32.toInt_sub, show (1 : Int32).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega), hw.2.2]
  have := and_mask x (t - 1) _ (by omega) hm
  rw [← hw.2.2] at this
  omega

theorem mask2 {t : Int32} {nb : UInt64} (hw : width t nb) : ((2 : Int32) * t - 1).toInt = 2 ^ nb.toNat - 1 ∧ (2 : Int) ^ nb.toNat = 2 * t.toInt := by
  have hf := width_facts hw
  have hp : (2 : Int) ^ nb.toNat = 2 * t.toInt := by
    rw [hw.2.2, show nb.toNat = (nb.toNat - 1) + 1 by omega, Int.pow_succ, Nat.add_sub_cancel]; omega
  refine ⟨?_, hp⟩
  rw [hp, Int32.toInt_sub, Int32.toInt_mul, show (1 : Int32).toInt = 1 from rfl, show (2 : Int32).toInt = 2 from rfl, Int.bmod_eq_of_le (n := 2 * t.toInt),
    Int.bmod_eq_of_le] <;> omega

theorem count_low {t r : Int32} {nb : UInt64} (x : Int32) (hw : width t nb) (h2 : t.toInt ≤ r.toInt) (_h3 : r.toInt < 2 * t.toInt)
    (h : ¬ t ≤ x &&& (2 * t - 1)) : 0 ≤ (x &&& (2 * t - 1)).toInt ∧ (x &&& (2 * t - 1)).toInt ≤ r.toInt := by
  have hf := width_facts hw
  have hm := mask2 hw
  have := and_mask x (2 * t - 1) _ (by omega) hm.1
  rw [Int32.le_iff_toInt_le] at h
  omega

theorem count_high {t r : Int32} {nb : UInt64} (x : Int32) (hw : width t nb) (h2 : t.toInt ≤ r.toInt) (h3 : r.toInt < 2 * t.toInt)
    (h : t ≤ x &&& (2 * t - 1)) : (0 ≤ ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt ∧ ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt ≤ r.toInt) ∧
      1 ≤ ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt := by
  have hf := width_facts hw
  have hm := mask2 hw
  have := and_mask x (2 * t - 1) _ (by omega) hm.1
  rw [Int32.le_iff_toInt_le] at h
  rw [Int32.toInt_sub, max_int (by omega) (by omega) h2 h3, Int.bmod_eq_of_le] <;> omega

theorem halve {t : Int32} {nb : UInt64} (hw : width t nb) (h : 2 ≤ t.toInt) :
    width (t >>> 1) (nb - 1) ∧ t.toInt = 2 * (t >>> 1).toInt := by
  have hf := width_facts hw
  have hs : (t >>> 1).toInt = t.toInt / 2 := by
    rw [← Int32.toInt_toBitVec, Int32.toBitVec_shiftRight, ← Int32.toInt_toBitVec]
    simp [BitVec.sshiftRight', BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hn : (nb - 1).toNat = nb.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le]; omega
  have hp : (2 : Int) ^ (nb.toNat - 1) = 2 * 2 ^ (nb.toNat - 1 - 1) := by
    rw [show nb.toNat - 1 = (nb.toNat - 1 - 1) + 1 by omega, Int.pow_succ, Nat.add_sub_cancel]; omega
  have := hw.2.2
  refine ⟨⟨by omega, by omega, ?_⟩, ?_⟩ <;> rw [hs]
  · rw [hn, this, hp]; omega
  · rw [this, hp]; omega

/-! Probabilities: one more symbol. -/
def cellsOf (p : Int16) : Nat := if p.toInt = -1 then 1 else p.toInt.toNat

theorem sum_cast (c : List Int16) :
    (c.map fun p => if p.toInt = -1 then (1 : Int) else (p.toInt.toNat : Int)).sum = ((c.map cellsOf).sum : Nat) := by
  induction c with
  | nil => rfl
  | cons p c ih => simp only [List.map_cons, List.sum_cons, ih, cellsOf, Int.natCast_add]; split <;> rfl

theorem take_succ_of_update {a b : Array Int16} {n : Nat} (hs : b.size = a.size) (hn : n < a.size) {v : Int16}
    (h : ∀ k : Nat, b[k]! = if k = n then v else a[k]!) : b.toList.take (n + 1) = a.toList.take n ++ [v] := by
  apply List.ext_getElem?
  intro i
  have hi := h i
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at hi
  by_cases h1 : i < n
  · rw [if_neg (by omega)] at hi
    have ha : i < a.size := by omega
    have hb : i < b.size := by omega
    simp [Array.getElem?_eq_getElem, ha, hb] at hi
    simp [List.getElem?_take, List.getElem?_append, h1, show i < n + 1 by omega, ha, hb, hi, Nat.min_eq_left (Nat.le_of_lt hn)]
  · by_cases h2 : i = n
    · subst h2
      have hb : i < b.size := by omega
      simp [Array.getElem?_eq_getElem, hb] at hi
      simp [List.getElem?_take, List.getElem?_append, hb, hi, Nat.min_eq_left (Nat.le_of_lt hn)]
    · have : ¬ i < n + 1 := by omega
      simp [List.getElem?_take, List.getElem?_append, this, h1, Nat.min_eq_left (Nat.le_of_lt hn), show i - n ≠ 0 by omega]

theorem filled_succ {a b : Slice Int16} {n n' : UInt16} {tot tot' : Int32} {v : Int16} (h : filled a n tot) (hs : b.data.size = a.data.size)
    (hn : n.toNat < 256) (hn' : n'.toNat = n.toNat + 1)
    (hu : ∀ k : Nat, b.data[k]! = if k = n.toNat then v else a.data[k]!)
    (hv : -1 ≤ v.toInt) (ht : tot'.toInt = tot.toInt + cellsOf v) : filled b n' tot' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e := take_succ_of_update (a := a.data) (b := b.data) (n := n.toNat) hs (by omega) hu
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hn', e]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h3 p hp
    · simp at hp; subst hp; exact hv
  · rw [sum_cast] at h4 ⊢
    rw [hn', e, List.map_append, List.sum_append, ht, ← h4]
    simp

theorem filled_zero {a : Slice Int16} (h : a.data.size = 256) : filled a 0 0 := by
  refine ⟨h, by decide, ?_, ?_⟩ <;> simp

theorem valid_of_filled {a : Slice Int16} {n : UInt16} {tot : Int32} {l : UInt8} (h : filled a n tot) (h1 : 5 ≤ l.toNat) (h2 : l.toNat ≤ 9)
    (ht : tot = if l.toNat < 32 then (1 : Int32) <<< Int32.ofNat l.toNat else 0) : valid a n l := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  rw [sum_cast] at g4
  refine ⟨h1, h2, g2, g1, g3, ?_⟩
  change ((a.data.toList.take n.toNat).map cellsOf).sum = _
  have : l.toNat = 5 ∨ l.toNat = 6 ∨ l.toNat = 7 ∨ l.toNat = 8 ∨ l.toNat = 9 := by omega
  rcases this with h | h | h | h | h <;> rw [h] at ht ⊢ <;> subst ht <;> simp at g4 ⊢ <;> omega

/-- No more "less than 1" counts than the table has cells: what `buildDtable_asm` does not check. -/
theorem lows_le {a : Slice Int16} {n : UInt16} {l : UInt8} (h : valid a n l) :
    ((a.data.toList.take n.toNat).filter fun p => p.toInt = -1).length ≤ 2 ^ l.toNat := by
  rw [← h.2.2.2.2.2]
  generalize a.data.toList.take n.toNat = c
  induction c with
  | nil => simp
  | cons p c ih =>
    by_cases hp : p.toInt = -1
    · simp only [List.filter_cons, hp, decide_true, if_true, List.length_cons, List.map_cons, List.sum_cons]; omega
    · simp only [List.filter_cons, hp, decide_false, List.map_cons, List.sum_cons, Bool.false_eq_true, if_false]; omega

theorem maxSymbol_le (t : UInt8) (h : (t.toNat : Int) ≤ 2) : (conv maxTableSymbol.data[(conv t : Int64).toInt.toNat]! : UInt16).toNat ≤ 52 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 := by
    have : t.toNat = 0 ∨ t.toNat = 1 ∨ t.toNat = 2 := by omega
    simpa [← UInt8.toNat_inj] using this
  rcases this with h | h | h <;> subst h <;> decide

/-! One count: `p` is what is left after `count--`. -/
theorem count_step {r tot p : Int32} (h1 : 1 < r.toInt) (h2 : 0 ≤ tot.toInt) (h3 : tot.toInt + r.toInt ≤ 513) (h4 : -1 ≤ p.toInt) (h5 : p.toInt < r.toInt) :
    (r + p).toInt = r.toInt + p.toInt ∧ (r - p).toInt = r.toInt - p.toInt ∧ (tot - p).toInt = tot.toInt - p.toInt ∧
      (tot + p).toInt = tot.toInt + p.toInt ∧ (conv p : Int16).toInt = p.toInt := by
  rw [Int32.toInt_add, Int32.toInt_sub, Int32.toInt_sub, Int32.toInt_add, conv_int32_int16]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Int.bmod_eq_of_le] <;> omega

theorem less_one {c r : Int32} (h : 0 ≤ c.toInt ∧ c.toInt ≤ r.toInt) : (c - 1).toInt = c.toInt - 1 := by
  have := r.toInt_lt
  rw [Int32.toInt_sub, show (1 : Int32).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega

/-! The two bit loops. -/
theorem threes_refl (n : UInt16) (c : UInt64) (b : UInt32) : threes n n c c b b := ⟨0, by simp⟩

theorem threes_facts {n0 n : UInt16} {c0 c : UInt64} {b0 b : UInt32} (h : threes n0 n c0 c b0 b) :
    n0.toNat ≤ n.toNat ∧ n.toNat ≤ n0.toNat + 48 ∧ 3 * c.toNat + 2 * n0.toNat = 3 * c0.toNat + 2 * n.toNat := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hb := b0.toNat_lt
  have hk : k ≤ 16 := by
    refine Nat.le_of_not_lt fun hk => ?_
    have : 4 ^ 17 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  omega

theorem and3 (b : UInt32) : (b &&& 3).toNat = b.toNat % 4 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
theorem shr2 (b : UInt32) : (b >>> 2).toNat = b.toNat / 4 := by rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem threes_succ {n0 n : UInt16} {c0 c : UInt64} {b0 b : UInt32} (h : threes n0 n c0 c b0 b) (hb : b &&& 3 = 3)
    (hn : n0.toNat ≤ 1000) (hc : c0.toNat ≤ 1000000) : threes n0 (n + 3) c0 (c + 2) b0 (b >>> 2) ∧ (b >>> 2).toNat < b.toNat := by
  have hf := threes_facts h
  obtain ⟨k, h1, h2, h3⟩ := h
  have hb' : b.toNat % 4 = 3 := by rw [← and3, hb]; rfl
  have e1 : (n + 3).toNat = n.toNat + 3 := by rw [UInt16.toNat_add]; simp; omega
  have e2 : (c + 2).toNat = c.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  have hp : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
  have h0 : 0 < 4 ^ k := Nat.pow_pos (by omega)
  refine ⟨⟨k + 1, by omega, by omega, ?_⟩, by rw [shr2]; omega⟩
  rw [shr2, hp, ← h3, show b.toNat / 4 * (4 * 4 ^ k) = (4 * (b.toNat / 4)) * 4 ^ k by ac_rfl]
  have : b.toNat * 4 ^ k = (4 * (b.toNat / 4)) * 4 ^ k + 3 * 4 ^ k := by rw [← Nat.add_mul]; congr 1; omega
  omega

/-! Values of 64 bits. -/
theorem and7 (c : UInt64) : (c &&& 7).toNat = c.toNat % 8 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
theorem shr3 (c : UInt64) : (c >>> 3).toNat = c.toNat / 8 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
theorem conv_shr3 (c : UInt64) : (conv (c >>> 3) : Int64).toInt = c.toNat / 8 := by
  have := c.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, Int64.toInt_ofInt, shr3]
  rw [Int.bmod_eq_of_le] <;> simp [Int64.size] <;> omega
theorem index_ff (c : UInt16) : (conv (c &&& 255) : Int64).toInt = c.toNat % 256 := by
  have : (c &&& 255).toNat = c.toNat % 256 := by rw [UInt16.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have := c.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, Int64.toInt_ofInt, *]
  rw [Int.bmod_eq_of_le] <;> simp [Int64.size] <;> omega
theorem index_u8 (c : UInt16) : (conv (conv c : UInt8) : Int64).toInt = c.toNat % 256 := by
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt, Int64.size]
  rw [Int.bmod_eq_of_le] <;> omega
/-- How far the reader is from the last 4 bytes, in bits. -/
theorem gap {b : byteReader} (h1 : 0 ≤ b.off.toInt) (h2 : 4 ≤ (b.b.data.size : Int) - b.off.toInt) (h3 : (b.b.data.size : Int) < 4611686018427387904) (h4 : (b.b.data.size : Int) - b.off.toInt ≤ 100) :
    ((conv ((8 : Int64) * (b.b.len - 4 - b.off)) : UInt64).toNat : Int) = 8 * (b.b.data.size - 4 - b.off.toInt) ∧ (b.b.len - 4).toInt = b.b.data.size - 4 := by
  have e8 : (8 : Int64).toInt = 8 := rfl
  have e4 : (4 : Int64).toInt = 4 := rfl
  have a : (b.b.len - 4).toInt = b.b.data.size - 4 := by rw [Int64.toInt_sub, Slice.toInt_len, e4, Int.bmod_eq_of_le] <;> simp only [Slice.size] <;> omega
  refine ⟨?_, a⟩
  have c : ((8 : Int64) * (b.b.len - 4 - b.off)).toInt = 8 * (b.b.data.size - 4 - b.off.toInt) := by
    have d : (b.b.len - 4 - b.off).toInt = b.b.data.size - 4 - b.off.toInt := by rw [Int64.toInt_sub, a, Int.bmod_eq_of_le] <;> omega
    rw [Int64.toInt_mul, d, e8, Int.bmod_eq_of_le] <;> omega
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt, c]
  simp
  omega

/-! The same facts, in the form in which the proof of `readNCount` meets them: first the hypothesis that says which values are meant. -/
theorem use_short {t r x : Int32} (h : (x &&& (t - 1)).toInt < (2 * t - 1 - r).toInt) {nb : UInt64} (h3 : r.toInt < 2 * t.toInt) (h2 : t.toInt ≤ r.toInt)
    (hw : width t nb) : 0 ≤ (x &&& (t - 1)).toInt ∧ (x &&& (t - 1)).toInt ≤ r.toInt := count_short x hw h2 h3 (Int32.lt_iff_toInt_lt.2 h)
theorem use_low {t x : Int32} (h : (x &&& (2 * t - 1)).toInt < t.toInt) {r : Int32} {nb : UInt64} (h3 : r.toInt < 2 * t.toInt) (h2 : t.toInt ≤ r.toInt)
    (hw : width t nb) : 0 ≤ (x &&& (2 * t - 1)).toInt ∧ (x &&& (2 * t - 1)).toInt ≤ r.toInt :=
  count_low x hw h2 h3 (by rw [Int32.le_iff_toInt_le]; omega)
theorem use_high {t x : Int32} (h : t.toInt ≤ (x &&& (2 * t - 1)).toInt) {r : Int32} {nb : UInt64} (h3 : r.toInt < 2 * t.toInt) (h2 : t.toInt ≤ r.toInt)
    (hw : width t nb) : (0 ≤ ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt ∧ ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt ≤ r.toInt) ∧
      1 ≤ ((x &&& (2 * t - 1)) - (2 * t - 1 - r)).toInt :=
  count_high x hw h2 h3 (Int32.le_iff_toInt_le.2 h)
theorem use_high' {a b : Prop} {c : Int32} (h : (a ∧ b) ∧ 1 ≤ c.toInt) : a ∧ b := h.1
theorem use_step {c r : Int32} (h : 0 ≤ c.toInt ∧ c.toInt ≤ r.toInt) {tot : Int32} (h3 : tot.toInt + r.toInt ≤ 513) (h1 : 1 < r.toInt) (h2 : 0 ≤ tot.toInt) :
    (c - 1).toInt = c.toInt - 1 ∧ (r + (c - 1)).toInt = r.toInt + (c.toInt - 1) ∧ (r - (c - 1)).toInt = r.toInt - (c.toInt - 1) ∧
      (tot - (c - 1)).toInt = tot.toInt - (c.toInt - 1) ∧ (tot + (c - 1)).toInt = tot.toInt + (c.toInt - 1) ∧ (conv (c - 1) : Int16).toInt = c.toInt - 1 := by
  have e := less_one h
  have := count_step (p := c - 1) h1 h2 h3 (by omega) (by omega)
  rw [e] at this
  exact ⟨e, this⟩
theorem use_halve {t r : Int32} (h : r.toInt < t.toInt) {nb : UInt64} (hw : width t nb) (h1 : 1 ≤ r.toInt) :
    width (t >>> 1) (nb - 1) ∧ t.toInt = 2 * (t >>> 1).toInt := halve hw (by omega)
theorem use_moved {a b : Int64} {n : UInt64} (h : moved a b n) : b.toInt = a.toInt + n.toNat := h
theorem use_filled {a b : Slice Int16} {i : Nat} {v : Int16} (hu : ∀ k : Nat, b.data[k]! = if k = i then v else a.data[k]!) {n : UInt16} {tot tot' : Int32}
    (h : filled a n tot) (hs : b.data.size = a.data.size) (hn : n.toNat < 256) (hi : i = n.toNat) (hv : -1 ≤ v.toInt)
    (ht : tot'.toInt = tot.toInt + if v.toInt = -1 then 1 else v.toInt) : filled b (n + 1) tot' := by
  subst hi
  have hn' : (n + 1).toNat = n.toNat + 1 := by rw [UInt16.toNat_add]; simp; omega
  refine filled_succ h hs hn hn' hu hv ?_
  rw [ht, cellsOf]
  split <;> omega
theorem use_size {a : Slice Int16} {n : UInt16} {tot : Int32} (h : filled a n tot) : a.data.size = 256 ∧ n.toNat ≤ 256 := ⟨h.1, h.2.1⟩
theorem use_nb {t : Int32} {nb : UInt64} (h : width t nb) :
    1 ≤ nb.toNat ∧ nb.toNat ≤ 10 ∧ 1 ≤ t.toInt ∧ t.toInt ≤ 512 ∧ (2 ≤ t.toInt → 2 ≤ nb.toNat) ∧ (nb - 1).toNat = nb.toNat - 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := width_facts h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le]; omega
theorem index_t (t : UInt8) : (conv t : Int64).toInt = t.toNat := by
  have := t.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, Int64.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> simp [Int64.size] <;> omega
theorem use_start {x : UInt32} : 5 ≤ (conv ((x &&& 15) + 5) : UInt64).toNat := by
  have h : (x &&& 15).toNat = x.toNat % 16 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [conv_uint32_uint64, UInt32.toNat_add, h]
  simp
  omega
theorem width_start {n : UInt64} (h1 : 5 ≤ n.toNat) (h2 : n.toNat ≤ 9) :
    width (if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0) (n + 1) ∧
      ((if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0) + 1).toInt = (if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0).toInt + 1 ∧
      (conv n : UInt8).toNat = n.toNat ∧ 32 ≤ (if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0).toInt := by
  have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    have : n.toNat = 5 ∨ n.toNat = 6 ∨ n.toNat = 7 ∨ n.toNat = 8 ∨ n.toNat = 9 := by omega
    simpa [← UInt64.toNat_inj] using this
  rcases this with h | h | h | h | h <;> subst h <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide

theorem use_init {x : UInt32} (h : (conv ((x &&& 15) + 5) : UInt64).toNat ≤ 9) :
    let n : UInt64 := conv ((x &&& 15) + 5)
    width (if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0) (n + 1) ∧
      ((if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0) + 1).toInt = (if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0).toInt + 1 ∧
      ((conv n : UInt8).toNat = n.toNat ∧ 32 ≤ (if n.toNat < 32 then (1 : Int32) <<< Int32.ofNat n.toNat else 0).toInt) ∧ 5 ≤ n.toNat := by
  have h5 := use_start (x := x)
  have := width_start h5 h
  exact ⟨this.1, this.2.1, this.2.2, h5⟩
theorem use_threes {b : UInt32} (hb : b &&& 3 = 3) {n0 n : UInt16} {c0 c : UInt64} {b0 : UInt32} (h : threes n0 n c0 c b0 b)
    (hn : n0.toNat ≤ 1000) (hc : c0.toNat ≤ 1000000) : threes n0 (n + 3) c0 (c + 2) b0 (b >>> 2) ∧ (b >>> 2).toNat < b.toNat := threes_succ h hb hn hc
/-- When the loop over 16 ones has ended, at most 7 pairs of ones follow. -/
theorem use_few {b0 : UInt32} {n0 : UInt16} (h : ¬(b0 &&& 65535 = 65535 ∧ n0.toNat ≤ 255)) {n : UInt16} {c0 c : UInt64} {b : UInt32}
    (ht : threes n0 n c0 c b0 b) (hn : n0.toNat ≤ 255) : c.toNat ≤ c0.toNat + 14 := by
  obtain ⟨k, h1, h2, h3⟩ := ht
  suffices k ≤ 7 by omega
  refine Nat.le_of_not_lt fun hk => h ⟨?_, hn⟩
  have e : 4 ^ k = 65536 * 4 ^ (k - 8) := by rw [show (65536 : Nat) = 4 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
  have hp : 0 < 4 ^ (k - 8) := Nat.pow_pos (by omega)
  have : b0.toNat % 65536 = 65535 := by
    rw [← h3, e, show b.toNat * (65536 * 4 ^ (k - 8)) = 65536 * (b.toNat * 4 ^ (k - 8)) by ac_rfl]
    omega
  rw [← UInt32.toNat_inj, UInt32.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 16).trans this
/-- How many bits the run of zeros takes, by the symbols that it steps over. -/
theorem use_bound {c n n0 : UInt16} {bc bc0 : UInt64} (h : 3 * bc.toNat + 2 * n0.toNat = 3 * bc0.toNat + 2 * n.toNat)
    (h0 : (bc0.toNat : Int) ≤ 7 + 48 * (c.toNat : Int) + 16 * (n0.toNat : Int)) (hc : (c.toNat : Int) ≤ n0.toNat) (hn : n0.toNat ≤ n.toNat) :
    bc.toNat ≤ 7 + 64 * n.toNat := by omega
/-- What is left after `advance`. -/
theorem use_left {b b' : byteReader} {k : Nat} (h : b'.off.toInt = b.off.toInt + (k : Int)) (hs : (b'.b.data.size : Int) = b.b.data.size)
    (h0 : 0 ≤ b.off.toInt) (h1 : (4 : Int) ≤ b.b.data.size - b.off.toInt - k) : 4 ≤ (b'.b.data.size : Int) - b'.off.toInt ∧ 0 ≤ b'.off.toInt := by omega
theorem use_gap {b : byteReader} (h2 : 4 ≤ (b.b.data.size : Int) - b.off.toInt) (h1 : 0 ≤ b.off.toInt) (h3 : (b.b.data.size : Int) < 4611686018427387904)
    (h4 : (b.b.data.size : Int) - b.off.toInt ≤ 100) :
    ((conv ((8 : Int64) * (b.b.len - 4 - b.off)) : UInt64).toNat : Int) = 8 * (b.b.data.size - 4 - b.off.toInt) ∧ (b.b.len - 4).toInt = b.b.data.size - 4 :=
  gap h1 h2 h3 h4
theorem sub_conv (a : UInt64) (b : Int64) : (a - conv b).toNat = (18446744073709551616 - (conv b : UInt64).toNat + a.toNat) % 18446744073709551616 := by
  rw [UInt64.toNat_sub]
theorem sub_gap {x g : Nat} (h : g ≤ x) (hx : x < 18446744073709551616) : (18446744073709551616 - g + x) % 18446744073709551616 = x - g := by omega
theorem conv_u8 (c : UInt16) : (conv c : UInt8).toNat = c.toNat % 256 := by
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  omega

/-! The run of pairs of ones in the shipped code, without names for the values before the loop. -/
theorem run_refl {c n : UInt16} {bc : UInt64} {b : UInt32} {buf : Slice UInt8} {off : Int64} (hb : ¬ (b &&& 65535 = 65535)) (hc : c.toNat ≤ n.toNat)
    (hn : n.toNat ≤ 255) (hl : bc.toNat ≤ 7 ∨ (buf.data.size : Int) - off.toInt ≤ 5) (ht : bc.toNat ≤ 7 + 48 * c.toNat + 16 * n.toNat) :
    run c n bc b buf off := ⟨n, bc, b, threes_refl _ _ _, hb, hc, hn, hl, ht⟩
theorem run_succ {c n : UInt16} {bc : UInt64} {b : UInt32} {buf : Slice UInt8} {off : Int64} (hb : b &&& 3 = 3) (h : run c n bc b buf off)
    (hc : c.toNat ≤ 1000) : run c (n + 3) (bc + 2) (b >>> 2) buf off ∧ (b >>> 2).toNat < b.toNat := by
  obtain ⟨n0, bc0, b0, h1, h2, h3, h4, h5, h6⟩ := h
  have := threes_succ h1 hb (by omega) (by omega)
  exact ⟨⟨n0, bc0, b0, this.1, h2, h3, h4, h5, h6⟩, this.2⟩
theorem use_run {c n : UInt16} {bc : UInt64} {b : UInt32} {buf : Slice UInt8} {off : Int64} (h : run c n bc b buf off) :
    c.toNat ≤ n.toNat ∧ n.toNat ≤ 303 ∧ (bc.toNat ≤ 21 ∨ (buf.data.size : Int) - off.toInt ≤ 5) ∧ bc.toNat ≤ 7 + 64 * n.toNat := by
  obtain ⟨n0, bc0, b0, h1, h2, h3, h4, h5, h6⟩ := h
  have a := threes_facts h1
  have b := use_few (n0 := n0) (by intro h; exact h2 h.1) h1 (by omega)
  omega
/-- After a loop whose body can return: it did not. -/
theorem ret_none {α : Type} {o : Option α} (h : ¬ o.isSome = true) : o = none := by cases o <;> simp_all
theorem ret_some {α : Type} {o : Option α} (h : o.isSome = true) : ¬ o = none := by cases o <;> simp_all

/-! Inputs with less than 4 bytes left: `readNCount` reads a copy of 4 bytes. -/
theorem zeros_size {n : Nat} (h : (List.replicate n (0 : UInt8)).length < 2 ^ 63) : (Slice.ofList (List.replicate n (0 : UInt8)) h).data.size = n := by
  simp [Slice.ofList]
theorem use_conv {x : Int64} (h : 0 ≤ x.toInt) : ((conv x : UInt64).toNat : Int) = x.toInt := by
  have := x.toInt_lt
  simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
/-- The other inputs have 4 bytes. -/
theorem use_long {r : Int64} {b : byteReader} (h : r.toInt = (b.b.data.size : Int) - b.off.toInt) (h4 : 4 ≤ r.toInt) :
    4 ≤ (b.b.data.size : Int) - b.off.toInt := h ▸ h4

open Lean Elab Tactic Meta in
/-- Fails unless the condition is about the copy, which starts as four zeros. -/
elab "z_copy" : tactic => withMainContext do
  for d in ← getLCtx do
    if !d.isImplementationDetail && ((← instantiateMVars d.type).find? (·.isConstOf ``List.replicate)).isSome then return
  throwError "not about the copy"

open Lean Elab Tactic Meta in
/-- A path that returns an error says nothing of a result without one: close it if some hypothesis says that the error is `none`. Lean 4.37 puts that in the
context. Then forget the definitions that `vcgen` keeps for itself. -/
elab "z_dead" : tactic => do
  let dead ← withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some (_, a, b) := ty.eq? then
        if b.isAppOf ``Option.none && (a.isAppOf ``Go2Lean.errorf || a.isAppOf ``Go2Lean.errorsNew) then return some d.fvarId
    return none
  match dead with
  | some h =>
    let gs ← (← getMainGoal).cases h
    unless gs.isEmpty do throwError "z_dead: the error can be none"
    replaceMainGoal []
  | none => liftMetaTactic fun g => do
    let ds := (← g.getDecl).lctx.foldl (init := #[]) fun a d => if d.isImplementationDetail && d.isLet then a.push d.fvarId else a
    return [← ds.foldrM (init := g) fun h g => g.tryClear h]

open Lean Elab Tactic Meta in
/-- Take apart each `a ∧ b` of the context. -/
elab "z_ands" : tactic => do
  for _ in [0:300] do
    let done ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if (← instantiateMVars d.type).isAppOfArity ``And 2 then
          liftMetaTactic fun g => do return (← g.cases d.fvarId).toList.map (·.mvarId)
          return true
      return false
    unless done do return

open Lean Elab Tactic Meta in
/-- For each `a ∨ b` of the context with 255 in `a`: `omega` disproves `a`, which leaves `b`. -/
elab "z_ors" : tactic => do
  for _ in [0:20] do
    let done ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``Or 2 then
          let a := ty.getAppArgs[0]!
          if (a.find? fun e => e.rawNatLit? == some 255).isSome then
            let s ← saveState
            try
              liftMetaTactic fun g => do
                let na := mkNot a
                let m ← mkFreshExprSyntheticOpaqueMVar na
                let g' ← g.assert `hor ty.getAppArgs[1]! (← mkAppM ``Or.resolve_left #[d.toExpr, m])
                let (_, g') ← g'.intro1P
                return [m.mvarId!, ← g'.clear d.fvarId]
              let gs ← getGoals
              let rest ← evalTacticAt (← `(tactic| (intro _; omega))) gs.head!
              unless rest.isEmpty do throwError "no"
              setGoals gs.tail!
              return true
            catch _ => s.restore
      return false
    unless done do return

open Lean Elab Tactic Meta in
/-- `z_use thm`: for each hypothesis that fits the first explicit argument of `thm`, add what `thm` says. The other arguments are in the
context, or `omega` proves them. -/
elab "z_use " id:ident : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap (·.map (·.fvarId))
  for fv in ds do
    let s ← saveState
    try
      withMainContext do
        let d ← fv.getDecl
        if d.isImplementationDetail then throwError "no"
        let c ← mkConstWithFreshMVarLevels n
        let (ms, bs, _) ← forallMetaTelescope (← inferType c)
        let some i := bs.findIdx? (·.isExplicit) | throwError "no"
        unless ← withReducibleAndInstances (isDefEq (← inferType ms[i]!) (← instantiateMVars d.type)) do throwError "no"
        ms[i]!.mvarId!.assign d.toExpr
        for m in ms do
          let m := m.mvarId!
          unless ← m.isAssigned do
            if ← isProp (← m.getType) then
              try withReducibleAndInstances m.assumption catch _ =>
                let r ← evalTacticAt (← `(tactic| omega)) m
                unless r.isEmpty do throwError "no"
        let pf ← instantiateMVars (mkAppN c ms)
        let new := (← instantiateMVars (← inferType pf)).headBeta
        if (← getLCtx).any fun d => d.type == new then throwError "no"
        if pf.hasExprMVar then throwError "no"
        liftMetaTactic fun g => do
          let (_, g') ← (← g.assert `huse (← instantiateMVars (← inferType pf)) pf).intro1P
          return [g']
    catch _ => s.restore

open Lean Elab Tactic Meta in
/-- `z_one tac` proves one condition as a theorem of its own, and forgets all else that `tac` made, which keeps the memory for hundreds of
conditions small. It shows what `tac` leaves. -/
elab "z_one " t:tacticSeq : tactic => do
  let g ← getMainGoal
  let gs' := (← getGoals).tail!
  let m ← getThe Meta.State
  let t0 ← IO.monoMsNow
  let gs ← withEnableInfoTree false (evalTacticAt t g)
  if gs.isEmpty then
    let pf ← instantiateMVars (mkMVar g)
    let ty ← instantiateMVars (← g.getType)
    let t1 ← IO.monoMsNow
    let e ← g.withContext <| mkAuxTheorem ty pf
    if (← IO.getEnv "ZTIME").isSome then IO.eprintln s!"time {← g.getTag} tactic {t1 - t0} kernel {(← IO.monoMsNow) - t1}"
    set m
    modifyThe Core.State fun c => { c with cache := {} }
    g.assign e
  else
    for h in gs do logError m!"open: {← h.getTag}\n{h}"
    set m
    g.admit
  setGoals gs'

open Lean Elab Tactic Meta in
/-- Forget how the bits were read: name each value of `bitStream` that a count is taken from. -/
elab "z_bits" : tactic => do
  for _ in [0:5] do
    let done ← withMainContext do
      let isBits (e : Expr) := e.isAppOf ``conv && !e.hasLooseBVars && (e.getAppArgs.toList.take 2 == [mkConst ``UInt32, mkConst ``Int32]) && !e.appArg!.isFVar
      let mut found : Option Expr := (← instantiateMVars (← getMainTarget)).find? isBits
      for d in ← getLCtx do
        if found.isNone && !d.isImplementationDetail then found := (← instantiateMVars d.type).find? isBits
      let some e := found | return true
      liftMetaTactic fun g => do
        let hs := (← getLCtx).foldl (init := #[]) fun a d => if d.isImplementationDetail then a else a.push d.fvarId
        let (_, _, g') ← g.generalizeHyp #[{ expr := e, xName? := `x }] hs
        return [g']
      return false
    if done then return

open Lean Elab Tactic Meta in
/-- `z_use use_init`, only for a goal about the first values. -/
elab "z_init" : tactic => do
  let ty ← instantiateMVars (← getMainTarget)
  if (ty.find? fun e => e.rawNatLit? == some 15).isSome then evalTactic (← `(tactic| (z_use use_init; (try dsimp only at *); z_ands)))

open Lean Elab Tactic Meta in
/-- For work on the proof: keep the goals from `a` on, each `n`th, and give up the rest. -/
elab "z_sample " a:num n:num : tactic => do
  let gs ← getGoals
  logInfo m!"{gs.length} goals"
  let mut keep := #[]
  for g in gs, i in [0:gs.length] do
    if i ≥ a.getNat && (i - a.getNat) % n.getNat == 0 then keep := keep.push g else g.admit
  setGoals keep.toList

open Lean Elab Tactic Meta in
/-- Leave out each `a ∨ b` and `a → b` of the context, on which `omega` would split. -/
elab "z_noors" : tactic => liftMetaTactic fun g => g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.filterMap id do
    let ty ← instantiateMVars d.type
    if !d.isImplementationDetail && (ty.isAppOfArity ``Or 2 || ty.isArrow || ty.isAppOf ``ite) then g ← g.tryClear d.fvarId
  return [g]

open Lean Elab Tactic Meta in
/-- Keep each `a ∨ b`, and leave out the rest on which `omega` would split: `a → b`, `¬ a`, and subtraction of natural numbers. -/
elab "z_split" : tactic => liftMetaTactic fun g => g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.filterMap id do
    let ty ← instantiateMVars d.type
    let sub := ty.find? fun e => e.isAppOfArity ``HSub.hSub 6 && e.getAppArgs[0]!.isConstOf ``Nat
    if !d.isImplementationDetail && (ty.isArrow || ty.isAppOf ``Not || sub.isSome) then g ← g.tryClear d.fvarId
  return [g]

open Lean Elab Tactic Meta in
/-- `omega`, which says when it is slow. -/
elab "z_omega" : tactic => do
  let t0 ← IO.monoMsNow
  let ty ← instantiateMVars (← getMainTarget)
  let say (w : String) : TacticM Unit := do
    let t := (← IO.monoMsNow) - t0
    if t > 150 then IO.eprintln s!"slow {w} {t} {((← ppExpr ty).pretty 400).take 300}"
  try evalTactic (← `(tactic| omega)); say "ok" catch e => say "FAIL"; throw e

open Lean Elab Tactic Meta in
/-- For work on the proof: keep the goals with these names, and give up the rest. -/
elab "z_pick " ids:str : tactic => do
  let ids := ids.getString.splitOn " "
  let mut keep := #[]
  for g in ← getGoals do
    if ids.contains (← g.getTag).eraseMacroScopes.toString then keep := keep.push g else g.admit
  logInfo m!"{keep.size} goals"
  setGoals keep.toList

end zstdgo
