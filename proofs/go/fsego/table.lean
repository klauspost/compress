import fsego.lemmas
import Bridge.Tac
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fsego
local macro "a!" : term => `((by with_reducible assumption))
macro "c_num" : tactic => `(tactic| (
  simp only [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, len_int, conv8_i, conv16_i, conv32_i, Int64.reduceToInt, UInt32.reduceToNat, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, shr32,
    Go2Lean.natCast_eq_cast] at *
  try omega
  done))
theorem highBits.correct : highBits.spec := by
  intro v
  vcgen [highBits, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | (exfalso; c_num)
    | (show UInt32.toNat _ = _; with_reducible exact log_low a! a!)
    | (show UInt32.toNat _ = _; with_reducible exact log_high (UInt32.not_le.1 a!) a!)
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; rw [Go2Lean.Bits.len8tab.size_eq]; decide)
go_spec highBits.correct
theorem tableStep.correct : tableStep.spec := by
  intro t
  vcgen [tableStep]
  all_goals go_zeta
  all_goals z_ptr
  exact step_nat a!
go_spec tableStep.correct
theorem head.correct : head.spec := by
  intro a n
  vcgen [head]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | c_num
    | exact begins_of a! a! a! a!
go_spec head.correct

attribute [local irreducible] valid kept lows counts small smalls going gone rest built table sole steps begins log2
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem Scratch.buildDtable.correct : Scratch.buildDtable.spec := by
  intro s
  vcgen +jp [Scratch.buildDtable]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals (try subst_vars)
    all_goals (try dsimp only at *)
    -- Before a store there is nothing yet that `loop_other` speaks of.
    all_goals (first | with_reducible assumption | with_reducible exact next_idx a! a! a! a! a! | skip)
    all_goals (try
      z_or Scratch.actualTableLog o
      obtain ⟨m1, m2, m3, m4, m5⟩ := loop_other o a! a! a! a! a! a! a! a! a! a! a! a! a!)
    all_goals (try
      have k := at_none a!
      z_ands)
    all_goals (try have hn := same_len a! a! a! a!)
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | with_reducible exact kept_both
      | with_reducible exact kept_table a!
      | with_reducible exact kept_zero a!
      | with_reducible exact shift_pos a!
      | with_reducible exact ts_le a!
      | with_reducible exact byte_pos _
      | with_reducible exact word_pos _
      | with_reducible exact lows_start a! a!
      | with_reducible exact counts_start a!
      | with_reducible exact small_start
      | with_reducible exact loop_high a! a! a! a! kept_refl a! a! a! a!
      | with_reducible exact (loop_low a! a! a! a! kept_refl a! a! a! a! a! a! a! a! a! a!).1
      | with_reducible exact (loop_low a! a! a! a! kept_refl a! a! a! a! a! a! a! a! a! a!).2.1
      | with_reducible exact (loop_low a! a! a! a! kept_refl a! a! a! a! a! a! a! a! a! a!).2.2
      | with_reducible exact going_start a! a! a! a! kept_refl a! a! a!
      | with_reducible exact smalls_of a! a! a! a! kept_refl a! a! a!
      | with_reducible exact smalls_table a!
      | with_reducible exact size_256 a!
      | exact (show ¬ _ = none → sole _ by with_reducible assumption) a!
      | with_reducible exact pos_lt a!
      | with_reducible exact put_of a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (on_of a! a! a! a! a! a! a! a! (kept_table a!) a! a! a!).1
      | with_reducible exact (on_of a! a! a! a! a! a! a! a! (kept_table a!) a! a! a!).2
      | with_reducible exact (end_of a! a! a! a! a! a! a! (kept_table a!) a! a! a!).1
      | with_reducible exact (count_of a! a!).1
      | with_reducible exact Or.inr (count_of a! a!).2.1
      | with_reducible exact (count_of a! a!).2.2
      | with_reducible exact Or.inl rfl
      | with_reducible exact next_of a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact absurd (table_of a! a! a! a! a! a! a! a!).1 a!
      | with_reducible exact built_start a! a! a! a! a! a! a! a! kept_refl a! a! a! a! a! a!
      | with_reducible exact (high_arg a! a! a! a! a! a!).1
      | with_reducible exact (high_arg a! a! a! a! a! a!).2
      | with_reducible exact (no_state a! a! a! a! a! a! a! a! a!).elim
      | with_reducible exact sole_of a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact built_next a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact table_end a! a! a! a! a! a!
      | with_reducible exact Int.le_refl _
      | with_reducible exact (norm_len a! kept_refl).1
      | with_reducible exact (norm_len a! kept_refl).2
      | with_reducible exact (norm_len a! a!).1
      | with_reducible exact (norm_len a! a!).2
      | with_reducible exact len_pos _
      | with_reducible exact (len_int _).symm
      | with_reducible exact idx_lt a!
      | with_reducible exact idx_of a! a!
      | with_reducible exact idx_same a! a! a!
      | with_reducible exact (next_ok a! a!).1
      | with_reducible exact (next_ok a! a!).2.1
      | with_reducible exact (next_ok a! a!).2.2
      | with_reducible exact next_idx a! a! a! a! a!
      | with_reducible exact byte_idx _ (built_len a!)
      | with_reducible exact same_256 a! a!
      | decide
      | skip
go_spec Scratch.buildDtable.correct
end fsego
