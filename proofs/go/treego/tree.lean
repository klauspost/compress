import treego.lemmasw
/-! huff0's `buildCTableLog` makes the code for a histogram. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace treego
set_option Elab.async false
set_option maxErrors 1000
set_option maxHeartbeats 0 in
theorem Scratch.buildCTableLog.correct : Scratch.buildCTableLog.spec := by
  intro s
  vcgen [Scratch.buildCTableLog]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals try have U := used_of t! t! t! t!
    all_goals try first
      | have P := pick_ll t! t! t! t! t! t! t! t! t! t! t!
      | have P := pick_ln t! t! t! t! t! t! t! t! t! t! t!
      | have P := pick_nl t! t! t! t! t! t! t! t! t! t! t!
      | have P := pick_nn t! t! t! t! t! t! t! t! t! t! t!
    all_goals try have M := limited_of t! t! t! t! t!
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | with_reducible exact Int.le_refl _
      | with_reducible exact len_int _
      | with_reducible exact (len_int _).symm
      | exact Int64.zero_le_toInt_len _
      | with_reducible exact low16u _
      | with_reducible exact at_pos8 _
      | with_reducible exact encgo.up_low t! t!
      | with_reducible exact encgo.up_high t! t!
      | with_reducible exact .inl (encgo.up_high t! t!)
      | with_reducible exact Nat.lt_of_lt_of_eq (encgo.up_less t! t!) t!
      | exact .inr rfl
      | exact (by decide : (0 : Int) ≤ Int64.toInt 0)
      | with_reducible exact zero_len _
      | with_reducible exact emptied.nodes t!
      | with_reducible exact emptied_of t! t! t! t!
      | with_reducible exact ending_start t! t! t!
      | with_reducible exact ending_at t! t! t!
      | with_reducible exact ending_at' t! t! t!
      | with_reducible exact (ending_next t! t! t! t!).2
      | with_reducible exact Nat.lt_of_lt_of_eq (ending_less (ending_next t! t! t! t!).1) t!
      | with_reducible exact U.low.1
      | with_reducible exact U.low.2.1
      | with_reducible exact U.low.2.2.1
      | with_reducible exact U.low.2.2.2
      | with_reducible exact (U.idx rfl).1
      | with_reducible exact (U.idx rfl).2.1
      | with_reducible exact (U.idx rfl).2.2
      | with_reducible exact (U.idx t!).2.1
      | with_reducible exact (U.idx t!).2.2
      | with_reducible exact (U.idx (Eq.trans t! t!)).2.1
      | with_reducible exact (U.idx (Eq.trans t! t!)).2.2
      | with_reducible exact filling_start U t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact (filling_at t! U t! t!).1
      | with_reducible exact (filling_at t! U t! t!).2
      | with_reducible exact Nat.lt_of_lt_of_eq (filling_next t! U t! t! t! t! t!).1 t!
      | with_reducible exact (filling_next t! U t! t! t! t! t!).2
      | with_reducible exact growing_start U t! t! t!
      | with_reducible exact (growing.at_l t!).1
      | with_reducible exact (growing.at_l t!).2.1
      | with_reducible exact (growing.at_l t!).2.2.1
      | with_reducible exact (growing.at_l t!).2.2.2
      | with_reducible exact (first_low t! t! t! t! t! t! t! t!).2.1
      | with_reducible exact (first_low t! t! t! t! t! t! t! t!).2.2
      | with_reducible exact (second_low t!).1
      | with_reducible exact (second_low t!).2
      | with_reducible exact P.low.1
      | with_reducible exact P.low.2.1
      | with_reducible exact P.low.2.2.1
      | with_reducible exact P.low.2.2.2
      | with_reducible exact (P.idx rfl).1
      | with_reducible exact (P.idx rfl).2.1
      | with_reducible exact (P.idx rfl).2.2
      | with_reducible exact (P.idx t!).2.1
      | with_reducible exact (P.idx t!).2.2
      | with_reducible exact (P.idx (Eq.trans t! t!)).2.1
      | with_reducible exact (P.idx (Eq.trans t! t!)).2.2
      | with_reducible exact Nat.lt_of_lt_of_eq P.less t!
      | with_reducible exact grown t! t! P t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact (growing.at_root t!).1
      | with_reducible exact (growing.at_root t!).2
      | with_reducible exact falling_start t! t! t! t! t! t! t!
      | with_reducible exact (falling_at t! U t! t!).2.1
      | with_reducible exact (falling_at t! U t! t!).2.2.1
      | with_reducible exact Nat.lt_of_lt_of_eq (falling_at t! U t! t!).2.2.2.1 t!
      | with_reducible exact falling_parent t! U t! t! t!
      | with_reducible exact falling_next t! U t! t! t! t! t! t! t!
      | with_reducible exact landing_start U t! t! t!
      | with_reducible exact (landing_at t! t!).1
      | with_reducible exact Nat.lt_of_lt_of_eq (landing_less t! t!) t!
      | with_reducible exact landing_parent t! t! t!
      | with_reducible exact landing_next t! t! t! t! t! t! t!
      | with_reducible exact uneven_of t! t! t! t!
      | exact (log_ok t! t! t! t!).elim
      | with_reducible exact M
      | with_reducible exact coding_of t! t! t! t!
      | with_reducible exact ranking_start
      | with_reducible exact limited.at t! t! t!
      | with_reducible exact M.at t! t!
      | with_reducible exact ranking_at M t! t! t! t!
      | with_reducible exact ranking_next M t! t! t! t! t! t!
      | with_reducible exact starting_start
      | with_reducible exact (starting_at M t!).1
      | with_reducible exact starting_at' M t! t!
      | with_reducible exact Nat.lt_of_lt_of_eq (starting_less t!) t!
      | with_reducible exact starting_next M t! t! t! t! t! t! t! t!
      | with_reducible exact started_of t! t!
      | with_reducible exact given_start t! t!
      | with_reducible exact coding.table t!
      | with_reducible exact limited.table t!
      | with_reducible exact started.table t!
      | with_reducible exact given_at t! t! t! t! t!
      | with_reducible exact given_next t! t! t! t! t! t! t! t!
      | with_reducible exact valued_start t! t! t! t! t!
      | with_reducible exact (valued.at t! t! t! t!).1
      | with_reducible exact (valued.at t! t! t! t!).2
      | with_reducible exact valued.val t!
      | with_reducible exact valued_next t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact coded_of t! t! t! t! t! t! t!
      | skip
go_spec Scratch.buildCTableLog.correct
end treego
