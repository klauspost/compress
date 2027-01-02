import treego.lemmasu
/-! huff0's `setMaxHeight` limits the lengths of the codes. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace treego
set_option Elab.async false
set_option maxErrors 1000
set_option maxHeartbeats 0 in
theorem nearest.correct : nearest.spec := by
  intro a r n
  vcgen [nearest]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals try obtain rfl : ret = none := by with_reducible assumption
    all_goals try simp only [true_implies] at *
    all_goals z_ands
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | with_reducible exact Int.le_refl _
      | with_reducible exact pos_u8 _
      | with_reducible exact at_pos _
      | with_reducible exact picked_low a! a! a!
      | with_reducible exact picked_here a! a! a!
      | with_reducible exact ranked.high a! a! a!
      | with_reducible exact ranked.high1 a! a! a! a!
      | with_reducible exact ranked.node a! a! a! a! a!
      | with_reducible exact ranked.node1 a! a! a! a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq (near_less a!) a!
      | with_reducible exact near_low a!
      | with_reducible exact near_high a! a!
      | skip
go_spec nearest.correct
set_option maxHeartbeats 0 in
theorem Scratch.setMaxHeight.correct : Scratch.setMaxHeight.spec := by
  intro s k
  vcgen [Scratch.setMaxHeight]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals try first
      | have C := chosen_same a! a! a! a! a! a! a! a!
      | have C := chosen_set a! a! a! a! a! a! a! a! a! a!
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | exact Int.le_refl _
      | with_reducible exact pos_u8 _
      | with_reducible exact at_pos _
      | with_reducible exact kept.refl
      | with_reducible exact kept.nodes a!
      | with_reducible exact len_int _
      | exact Int64.zero_le_toInt_len _
      | with_reducible exact (uneven.nums a!).2.2.2.1
      | with_reducible exact uneven.last a!
      | with_reducible exact levelled_short a! a! a!
      | with_reducible exact relined.refl a!
      | with_reducible exact relined.set a! a! a! a!
      | with_reducible exact cutting_start a! a! a!
      | with_reducible exact skipping_start a! a! a! a! a! a!
      | with_reducible exact blank_start
      | with_reducible exact blank_len0
      | with_reducible exact blank_size
      | exact (by decide : (0 : Int) ≤ (1 : Int64).toInt)
      | with_reducible exact pos_int a!
      | with_reducible exact rank_at a! a! a! a! a! a!
      | with_reducible exact finding_start a! a! a! blank_len a! a!
      | with_reducible exact paying_start a! a! a! a! a! a! a! a! a!
      | with_reducible exact levelled_of a! a! a! a! a!
      | with_reducible exact paying.first a!
      | with_reducible exact paying.skipping a! a! a!
      | with_reducible exact at_new a! a! a!
      | with_reducible exact at_old a! a! a! a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq (up_cost_less a!) a!
      | with_reducible exact up_cost_le a!
      | with_reducible exact cost_le a!
      | with_reducible exact back_new a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact back_old a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact at_node (j := 0) a! a! (skipping.lt a!) (by decide)
      | with_reducible exact at_node (j := 0) a! a! (cutting.lt a!) (by decide)
      | with_reducible exact Nat.lt_of_lt_of_eq (less_one (skipping_next a! a! a!).1) a!
      | with_reducible exact (skipping_next a! a! a!).2
      | with_reducible exact Nat.lt_of_lt_of_eq (less_one (cutting_next a! a! a! a! a! a! a! a!).1) a!
      | with_reducible exact (cutting_next a! a! a! a! a! a! a! a!).2
      | with_reducible exact cost_some a! a! a!
      | with_reducible exact (first_rank a! a! a! a!).1
      | with_reducible exact (first_rank a! a! a! a!).2.1
      | with_reducible exact ranked_of a! a! a!
      | with_reducible exact seeking_start a! a! a! a! a!
      | with_reducible exact seeking.rank a! (paying.size a!)
      | with_reducible exact seeking.low a! (paying.size a!)
      | with_reducible exact stop_of a!
      | with_reducible exact stop_at a!
      | with_reducible exact Nat.lt_of_lt_of_eq (seeking_less a!) a!
      | with_reducible exact seeking_next a! a! a!
      | with_reducible exact finding.lt a! a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq (finding_less a!) a!
      | with_reducible exact finding_skip a! a! a! a! a! a! a! a! a!
      | with_reducible exact finding_put a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact blank_in a! a!
      | with_reducible exact blank_next a! a! a! a! a!
      | with_reducible exact encgo.up_low a! a!
      | with_reducible exact encgo.up_high a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq (encgo.up_less a! a!) a!
      | with_reducible exact C.rank
      | with_reducible exact C.rank2 a!
      | with_reducible exact C.node
      | with_reducible exact C.low a! a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq C.less a!
      | with_reducible exact C.pay_first a! a! a! a! a! a!
      | with_reducible exact C.pay_on a! a! a! a! a! a! a! a! a!
      | with_reducible exact C.pay_last a! a! a! a! a! a! a! a! a! a! a!
      | skip
go_spec Scratch.setMaxHeight.correct
end treego
