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
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | with_reducible exact Int.le_refl _
      | with_reducible exact at_pos8 _
      | with_reducible exact at_pos _
      | with_reducible exact picked_low t! t! t!
      | with_reducible exact picked_here t! t! t!
      | with_reducible exact ranked.high t! t! t!
      | with_reducible exact ranked.high1 t! t! t! t!
      | with_reducible exact ranked.node t! t! t! t! t!
      | with_reducible exact ranked.node1 t! t! t! t! t!
      | with_reducible exact Nat.lt_of_lt_of_eq (near_less t!) t!
      | with_reducible exact near_low t!
      | with_reducible exact near_high t! t!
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
      | have C := chosen_same t! t! t! t! t! t! t! t!
      | have C := chosen_set t! t! t! t! t! t! t! t! t! t!
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | exact Int.le_refl _
      | with_reducible exact at_pos8 _
      | with_reducible exact at_pos _
      | with_reducible exact kept.refl
      | with_reducible exact kept.nodes t!
      | with_reducible exact len_int _
      | exact Int64.zero_le_toInt_len _
      | with_reducible exact (uneven.nums t!).2.2.2.1
      | with_reducible exact uneven.last t!
      | with_reducible exact levelled_short t! t! t!
      | with_reducible exact relined.refl t!
      | with_reducible exact relined.set t! t! t! t!
      | with_reducible exact cutting_start t! t! t!
      | with_reducible exact skipping_start t! t! t! t! t! t!
      | with_reducible exact blank_start
      | with_reducible exact blank_len0
      | with_reducible exact blank_size
      | exact (by decide : (0 : Int) ≤ (1 : Int64).toInt)
      | with_reducible exact pos_int t!
      | with_reducible exact rank_at t! t! t! t! t! t!
      | with_reducible exact finding_start t! t! t! blank_len t! t!
      | with_reducible exact paying_start t! t! t! t! t! t! t! t! t!
      | with_reducible exact levelled_of t! t! t! t! t!
      | with_reducible exact paying.first t!
      | with_reducible exact paying.skipping t! t! t!
      | with_reducible exact at_new t! t! t!
      | with_reducible exact at_old t! t! t! t! t!
      | with_reducible exact Nat.lt_of_lt_of_eq (up_cost_less t!) t!
      | with_reducible exact up_cost_le t!
      | with_reducible exact cost_le t!
      | with_reducible exact back_new t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact back_old t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact at_node (j := 0) t! t! (skipping.lt t!) (by decide)
      | with_reducible exact at_node (j := 0) t! t! (cutting.lt t!) (by decide)
      | with_reducible exact Nat.lt_of_lt_of_eq (less_one (skipping_next t! t! t!).1) t!
      | with_reducible exact (skipping_next t! t! t!).2
      | with_reducible exact Nat.lt_of_lt_of_eq (less_one (cutting_next t! t! t! t! t! t! t! t!).1) t!
      | with_reducible exact (cutting_next t! t! t! t! t! t! t! t!).2
      | with_reducible exact cost_some t! t! t!
      | with_reducible exact (first_rank t! t! t! t!).1
      | with_reducible exact (first_rank t! t! t! t!).2.1
      | with_reducible exact ranked_of t! t! t!
      | with_reducible exact seeking_start t! t! t! t! t!
      | with_reducible exact seeking.rank t! (paying.size t!)
      | with_reducible exact seeking.low t! (paying.size t!)
      | with_reducible exact stop_of t!
      | with_reducible exact stop_at t!
      | with_reducible exact Nat.lt_of_lt_of_eq (seeking_less t!) t!
      | with_reducible exact seeking_next t! t! t!
      | with_reducible exact finding.lt t! t! t!
      | with_reducible exact Nat.lt_of_lt_of_eq (finding_less t!) t!
      | with_reducible exact finding_skip t! t! t! t! t! t! t! t! t!
      | with_reducible exact finding_put t! t! t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact blank_in t! t!
      | with_reducible exact blank_next t! t! t! t! t!
      | with_reducible exact encgo.up_low t! t!
      | with_reducible exact encgo.up_high t! t!
      | with_reducible exact Nat.lt_of_lt_of_eq (encgo.up_less t! t!) t!
      | with_reducible exact C.rank
      | with_reducible exact C.rank2 t!
      | with_reducible exact C.node
      | with_reducible exact C.low t! t! t!
      | with_reducible exact Nat.lt_of_lt_of_eq C.less t!
      | with_reducible exact C.pay_first t! t! t! t! t! t!
      | with_reducible exact C.pay_on t! t! t! t! t! t! t! t! t!
      | with_reducible exact C.pay_last t! t! t! t! t! t! t! t! t! t! t!
      | skip
go_spec Scratch.setMaxHeight.correct
end treego
