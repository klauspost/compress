import fencgo.lemmast
import encgo.close
/-! fse's `buildCTable` makes a table that encodes for the decoding table of RFC 8878. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
theorem highBits.correct : highBits.spec := encgo.highBit.correct
go_spec highBits.correct
theorem tableStep.correct : tableStep.spec := by
  intro t
  vcgen [tableStep]
  all_goals go_zeta
  all_goals z_ptr
  rw [steps_e]; exact Bridge.step_nat a!
go_spec tableStep.correct
theorem head.correct : head.spec := by
  intro a n
  vcgen [head]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | c_num
    | (intro k hk; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
go_spec head.correct
theorem Scratch.allocCtable.correct : Scratch.allocCtable.spec := by
  intro s
  vcgen [Scratch.allocCtable]
  all_goals go_zeta
  all_goals (rcases s with _ | s)
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact absurd True.intro a!
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl⟩
    | exact rfl
    | (rw [Bridge.shift_int a!]; exact Int.natCast_nonneg _)
    | decide
    | exact sized_of a! a! a! a!
go_spec Scratch.allocCtable.correct
attribute [local irreducible] encgo.valid encgo.same encgo.sized encgo.encodes encgo.sums encgo.lows encgo.going encgo.gone encgo.free encgo.rest encgo.spread encgo.placed encgo.filed encgo.begins encgo.logOf encgo.steps entries ready two
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.buildCTable.correct : Scratch.buildCTable.spec := by
  intro s
  vcgen +jp [Scratch.buildCTable]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals (try subst_vars)
    all_goals (try dsimp only at *)
    all_goals (try simp only [eq, counted, valid_e, same_e, sized_e, sums_e, lows_e, going_e, gone_e, free_e, rest_e, spread_e, placed_e, filed_e, begins_e, logOf_e, steps_e] at *)
    all_goals try
      z_or Scratch.symbolLen o
      obtain ⟨m0, mc, m1, m2, m3, m4⟩ := mid_of a! o a! a! a! a! a! a! a! a! a!
      clear o
    all_goals first
      | with_reducible exact going_start a! a! a!
      | with_reducible exact free_start
      | with_reducible exact placed_begin a! a! a! a! a! a!
      | with_reducible exact same_tt a!
      | with_reducible exact placed_next a! a! a! a! (spread_of a! a! a! a! a! a! a! a! a!) a! a! a! a! a! a! a! a!
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).1
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).2.1
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).2.2.1
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).2.2.2.1
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).2.2.2.2.1
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).2.2.2.2.2.1
      | with_reducible exact (zero_of a! a! a! a! a! a! a! a!).2.2.2.2.2.2
      | with_reducible exact filed_tt a!
      | with_reducible exact sized_tt a! (Eq.trans a! a!)
      | (intro e
         z_or Scratch.symbolLen o
         rcases o with ⟨-, _, _, -, _, -, _, -, h, -⟩ | ⟨-, _, _, -, h, -⟩ <;> rw [e] at h <;> cases h)
      | skip
    all_goals (try simp only [shl_e, shl_sub_e, put_sym, put_st, put_zero, made_e] at *)
    all_goals (try simp only [norm_e, len_e, log_e, sym_e, st_e] at *)
    all_goals first
      | t_loops
      | with_reducible exact going_start a! a! a!
      | with_reducible exact encgo.same_ct a!
      | with_reducible exact encgo.sized_symbol a! a!
      | with_reducible exact encgo.sized_state a! a!
      | with_reducible exact encgo.spread_state a!
      | with_reducible exact tt_lt a! a! a! a! a!
      | with_reducible exact tt_lt' a! a! a! a! a! a!
      | with_reducible exact entries_start
      | with_reducible exact Eq.trans a! a!
      | with_reducible exact kept_trans a! a!
      | with_reducible exact skip_of a! a! a! a! a! a! a! a! a!
      | with_reducible exact one_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact more_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact ready_of a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact absurd (total_of a! a! a! a! a! a! a! a!) a!
      | skip
    t_nums
go_spec Scratch.buildCTable.correct
end fencgo
