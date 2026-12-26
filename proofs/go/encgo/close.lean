import encgo.lemmasd
import Bridge.Split
/-! How the conditions of `buildCTable` are closed, zstd's and fse's: what both have in common. -/
open Go2Lean Bridge
namespace encgo
/-- Something in the context. -/
macro "t!" : term => `((by with_reducible assumption))
/-! A loop that counts to `n`. -/
theorem up_int {i n : Int64} (hi : i < n) (h0 : 0 ≤ i.toInt) : (i + 1).toInt = i.toInt + 1 ∧ i.toInt < n.toInt := by
  rw [Int64.lt_iff_toInt_lt] at hi; have := n.toInt_lt
  have o : (1 : Int64).toInt = 1 := rfl
  exact ⟨by rw [Int64.toInt_add, o, Int.bmod_eq_of_le] <;> omega, hi⟩
theorem up_low {i n : Int64} (hi : i < n) (h0 : 0 ≤ i.toInt) : 0 ≤ (i + 1).toInt := by have := up_int hi h0; omega
theorem up_high {i n : Int64} (hi : i < n) (h0 : 0 ≤ i.toInt) : (i + 1).toInt ≤ n.toInt := by have := up_int hi h0; omega
theorem up_less {i n : Int64} (hi : i < n) (h0 : 0 ≤ i.toInt) : (n.toInt - (i + 1).toInt).toNat < (n.toInt - i.toInt).toNat := by have := up_int hi h0; omega
macro "c_num" : tactic => `(tactic| (
  try simp only [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int16.lt_iff_toInt_lt, Int16.le_iff_toInt_le, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, len_int, conv8_i, conv16_i, conv32_i, conv32_8, conv16i_i, Int64.reduceToInt, Int16.reduceToInt,
    UInt32.reduceToNat, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bridge.shr32, encgo.same_size, UInt16.pred_nat, Go2Lean.natCast_eq_cast] at *
  try omega
  done))
macro "b_facts" : tactic => `(tactic| (
  z_get encgo.valid hv
  z_add (encgo.valid_same hv)
  z_add @encgo.valid.nums
  z_add @encgo.same.nums
  z_add @encgo.pow_le
  z_add @encgo.sized.size
  z_add @encgo.sums.size
  z_add @encgo.placed.size
  z_ands))
/-- The lemmas about the loops, each for the conditions of its form. -/
macro "t_loops" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible contradiction
  | with_reducible exact encgo.up_low t! t!
  | with_reducible exact encgo.up_high t! t!
  | with_reducible exact encgo.up_less t! t!
  | with_reducible exact encgo.sums_start t! (by decide) t!
  | with_reducible exact encgo.lows_start t! t! t!
  | with_reducible exact encgo.going_start (encgo.valid_same t! t!) t!
  | with_reducible exact encgo.free_start
  | with_reducible exact (encgo.table_of t! t! t! t! t! t! t! t! t!).2
  | with_reducible exact encgo.placed_begin t! t! t! t! t! t!
  | with_reducible exact encgo.filed_end t! t! t! t! t! t! t!
  | with_reducible exact encgo.placed_next t! t! (encgo.table_of t! t! t! t! t! t! t! t! t!).2 t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact (encgo.next_of t! t! t! t! t! t! t! t! t! t! t! t!).1
  | with_reducible exact (encgo.next_of t! t! t! t! t! t! t! t! t! t! t! t!).2
  | with_reducible exact encgo.pos_lt t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact encgo.put_of t! t! t! t! t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact (encgo.end_of t! t! t! t! t! (encgo.same_ct t!) t! t! t! t! t!).1
  | with_reducible exact (encgo.end_of t! t! t! t! t! (encgo.same_ct t!) t! t! t! t! t!).2
  | with_reducible exact (encgo.on_of t! t! t! t! t! (encgo.same_ct t!) t! t! t! t! t! t!).1
  | with_reducible exact (encgo.on_of t! t! t! t! t! (encgo.same_ct t!) t! t! t! t! t! t!).2
  | with_reducible exact (encgo.loop_low t! t! t! t! t! t! t! t! t! t! t! t! t! t!).1
  | with_reducible exact (encgo.loop_low t! t! t! t! t! t! t! t! t! t! t! t! t! t!).2
  | with_reducible exact (encgo.loop_other t! t! t! t! t! t! t! t! t! t! t! t!).1
  | with_reducible exact (encgo.loop_other t! t! t! t! t! t! t! t! t! t! t! t!).2
  | with_reducible exact encgo.loop_high t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact encgo.last_high t! t! t! t! t! t! t! t! t! t!
  | with_reducible exact absurd (encgo.check_of t! t! t!) t!
  | with_reducible exact absurd (encgo.table_of t! t! t! t! t! t! t! t! t!).1 t!
  | with_reducible exact (encgo.zero_of t! t! t! t! t! t!).1
  | with_reducible exact (encgo.zero_of t! t! t! t! t! t!).2.1
  | with_reducible exact (encgo.zero_of t! t! t! t! t! t!).2.2.1
  | with_reducible exact (encgo.zero_of t! t! t! t! t! t!).2.2.2.1
  | with_reducible exact (encgo.zero_of t! t! t! t! t! t!).2.2.2.2
  | (exact Or.inr rfl)
  | with_reducible exact encgo.ts_le t!
  | with_reducible exact (encgo.high_lt t! t! t! t! t! t! t! t!).1
  | with_reducible exact (encgo.high_lt t! t! t! t! t! t! t! t!).2
  | (have r := encgo.count_of t! t! t! t! t! t! t! t!; obtain ⟨r1, r2, r3⟩ := r; first | exact r1 | exact Or.inl r2 | exact r3))
/-- What is left is about numbers. -/
macro "t_nums" : tactic => `(tactic| (
  all_goals (try (have r := encgo.place_idx' t! t! (encgo.table_of t! t! t! t! t! t! t! t! t!).2 t! t! t! t! t! t!))
  all_goals b_facts
  all_goals z_add @Bridge.next_lt
  all_goals first
    | c_num
    | (simp only [Bridge.next16] at *; c_num)
    | (refine Int.lt_of_lt_of_le (Bridge.byte_lt _) ?_; c_num)
    | skip))
end encgo
