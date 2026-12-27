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
    all_goals try have U := used_of a! a! a! a!
    all_goals try first
      | have P := pick_ll a! a! a! a! a! a! a! a! a! a! a!
      | have P := pick_ln a! a! a! a! a! a! a! a! a! a! a!
      | have P := pick_nl a! a! a! a! a! a! a! a! a! a! a!
      | have P := pick_nn a! a! a! a! a! a! a! a! a! a! a!
    all_goals try have M := limited_of a! a! a! a! a!
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | with_reducible exact Int.le_refl _
      | with_reducible exact len_int _
      | with_reducible exact (len_int _).symm
      | exact Int64.zero_le_toInt_len _
      | with_reducible exact pos_u16 _
      | with_reducible exact pos_u8 _
      | with_reducible exact encgo.up_low a! a!
      | with_reducible exact encgo.up_high a! a!
      | with_reducible exact .inl (encgo.up_high a! a!)
      | with_reducible exact Nat.lt_of_lt_of_eq (encgo.up_less a! a!) a!
      | exact .inr rfl
      | exact (by decide : (0 : Int) ≤ Int64.toInt 0)
      | with_reducible exact zero_len _
      | with_reducible exact emptied.nodes a!
      | with_reducible exact emptied_of a! a! a! a!
      | with_reducible exact ending_start a! a! a!
      | with_reducible exact ending_at a! a! a!
      | with_reducible exact ending_at' a! a! a!
      | with_reducible exact (ending_next a! a! a! a!).2
      | with_reducible exact Nat.lt_of_lt_of_eq (ending_less (ending_next a! a! a! a!).1) a!
      | with_reducible exact U.low.1
      | with_reducible exact U.low.2.1
      | with_reducible exact U.low.2.2.1
      | with_reducible exact U.low.2.2.2
      | with_reducible exact (U.idx rfl).1
      | with_reducible exact (U.idx rfl).2.1
      | with_reducible exact (U.idx rfl).2.2
      | with_reducible exact (U.idx a!).2.1
      | with_reducible exact (U.idx a!).2.2
      | with_reducible exact (U.idx (Eq.trans a! a!)).2.1
      | with_reducible exact (U.idx (Eq.trans a! a!)).2.2
      | with_reducible exact filling_start U a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (filling_at a! U a! a!).1
      | with_reducible exact (filling_at a! U a! a!).2
      | with_reducible exact Nat.lt_of_lt_of_eq (filling_next a! U a! a! a! a! a!).1 a!
      | with_reducible exact (filling_next a! U a! a! a! a! a!).2
      | with_reducible exact growing_start U a! a! a!
      | with_reducible exact (growing.at_l a!).1
      | with_reducible exact (growing.at_l a!).2.1
      | with_reducible exact (growing.at_l a!).2.2.1
      | with_reducible exact (growing.at_l a!).2.2.2
      | with_reducible exact (first_low a! a! a! a! a! a! a! a!).2.1
      | with_reducible exact (first_low a! a! a! a! a! a! a! a!).2.2
      | with_reducible exact (second_low a!).1
      | with_reducible exact (second_low a!).2
      | with_reducible exact P.low.1
      | with_reducible exact P.low.2.1
      | with_reducible exact P.low.2.2.1
      | with_reducible exact P.low.2.2.2
      | with_reducible exact (P.idx rfl).1
      | with_reducible exact (P.idx rfl).2.1
      | with_reducible exact (P.idx rfl).2.2
      | with_reducible exact (P.idx a!).2.1
      | with_reducible exact (P.idx a!).2.2
      | with_reducible exact (P.idx (Eq.trans a! a!)).2.1
      | with_reducible exact (P.idx (Eq.trans a! a!)).2.2
      | with_reducible exact Nat.lt_of_lt_of_eq P.less a!
      | with_reducible exact grown a! a! P a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (growing.at_root a!).1
      | with_reducible exact (growing.at_root a!).2
      | with_reducible exact falling_start a! a! a! a! a! a! a!
      | with_reducible exact (falling_at a! U a! a!).2.1
      | with_reducible exact (falling_at a! U a! a!).2.2.1
      | with_reducible exact Nat.lt_of_lt_of_eq (falling_at a! U a! a!).2.2.2.1 a!
      | with_reducible exact falling_parent a! U a! a! a!
      | with_reducible exact falling_next a! U a! a! a! a! a! a! a!
      | with_reducible exact landing_start U a! a! a!
      | with_reducible exact (landing_at a! a!).1
      | with_reducible exact Nat.lt_of_lt_of_eq (landing_less a! a!) a!
      | with_reducible exact landing_parent a! a! a!
      | with_reducible exact landing_next a! a! a! a! a! a! a!
      | with_reducible exact uneven_of a! a! a! a!
      | exact (log_ok a! a! a! a!).elim
      | with_reducible exact M
      | with_reducible exact coding_of a! a! a! a!
      | with_reducible exact ranking_start
      | with_reducible exact limited.at a! a! a!
      | with_reducible exact M.at a! a!
      | with_reducible exact ranking_at M a! a! a! a!
      | with_reducible exact ranking_next M a! a! a! a! a! a!
      | with_reducible exact starting_start
      | with_reducible exact (starting_at M a!).1
      | with_reducible exact starting_at' M a! a!
      | with_reducible exact Nat.lt_of_lt_of_eq (starting_less a!) a!
      | with_reducible exact starting_next M a! a! a! a! a! a! a! a!
      | with_reducible exact started_of a! a!
      | with_reducible exact given_start a! a!
      | with_reducible exact coding.table a!
      | with_reducible exact limited.table a!
      | with_reducible exact started.table a!
      | with_reducible exact given_at a! a! a! a! a!
      | with_reducible exact given_next a! a! a! a! a! a! a! a!
      | with_reducible exact valued_start a! a! a! a! a!
      | with_reducible exact (valued.at a! a! a! a!).1
      | with_reducible exact (valued.at a! a! a! a!).2
      | with_reducible exact valued.val a!
      | with_reducible exact valued_next a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact coded_of a! a! a! a! a! a! a!
      | skip
go_spec Scratch.buildCTableLog.correct
end treego
