import treego.lemmass
/-! huff0's `huffSort` puts the symbols in order, highest count first. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace treego
set_option Elab.async false
set_option maxErrors 1000
set_option maxHeartbeats 0 in
theorem Scratch.huffSort.correct : Scratch.huffSort.spec := by
  intro s
  vcgen [Scratch.huffSort]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals first
      | with_reducible assumption
      | with_reducible exact encgo.up_low a! a!
      | with_reducible exact encgo.up_high a! a!
      | with_reducible exact encgo.up_less a! a!
      | exact Option.some_ne_none _
      | exact Int64.zero_le_toInt_len _
      | with_reducible exact len_int _
      | with_reducible exact count_256 a!
      | with_reducible exact len_256 a!
      | with_reducible exact n512 a!
      | exact kept.refl
      | with_reducible exact kept.nodes a!
      | with_reducible exact at_pos _
      | with_reducible exact sym_in a! a! a!
      | with_reducible exact no_zero a! a! a! a! a! a!
      | with_reducible exact at31_lt _ (tallied.size a!)
      | with_reducible exact at31_lt _ (sorting.size a!).1
      | with_reducible exact at31_lt _ (moving.size a!).1
      | with_reducible exact at511_lt _ (sorting.size a!).2
      | with_reducible exact at511_lt _ (moving.size a!).2
      | with_reducible exact tallied_start
      | with_reducible exact tallied_next a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact summed_from a! a! a! a! a! a!
      | with_reducible exact summed_next a! a! a! a! a!
      | with_reducible exact copied_start a! a! a!
      | with_reducible exact copied_next a! a! a! a! a!
      | with_reducible exact sorting_start a! a! a! a! a!
      | with_reducible exact sorted_from a! a! a! a! a! a! a!
      | with_reducible exact moving_start a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact moving_next a! a! a! a! a! a! a!
      | with_reducible exact sorting_next a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact pos_less a!
      | with_reducible exact down_low a!
      | with_reducible exact down_less a!
      | with_reducible exact down_high a! a!
      | with_reducible exact at_high a!
      | with_reducible exact to_high a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq (encgo.up_less a! a!) a!
      | with_reducible exact Nat.lt_of_lt_of_eq (pos_less a!) a!
      | with_reducible exact Nat.lt_of_lt_of_eq (down_less a!) a!
      | with_reducible exact at511_lt _ (Eq.trans a! (moving.size a!).2)
      | c_num
      | skip
go_spec Scratch.huffSort.correct
end treego
