import fencgo.lemmast
import encgo.close
/-! fse's `buildCTable` makes a table that encodes for the decoding table of RFC 8878. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
theorem highBits.correct : highBits.spec := by
  intro v
  vcgen [highBits, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals try simp only [logOf_e]
  all_goals first
    | (exfalso; c_num)
    | (show UInt32.toNat _ = _; with_reducible exact Bridge.log_low t! t!)
    | (show UInt32.toNat _ = _; with_reducible exact Bridge.log_high (UInt32.not_le.1 t!) t!)
    | (rw [Bridge.conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (Bridge.byte_lt _) ?_; rw [Go2Lean.Bits.len8tab.size_eq]; decide)
go_spec highBits.correct
theorem tableStep.correct : tableStep.spec := by
  intro t
  vcgen [tableStep]
  all_goals go_zeta
  all_goals z_ptr
  rw [steps_e]; exact Bridge.step_nat t!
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
    | exact absurd True.intro t!
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl⟩
    | exact rfl
    | (rw [Bridge.shift_int t!]; exact Int.natCast_nonneg _)
    | decide
    | exact sized_of t! t! t! t!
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
      obtain ⟨m0, mc, m1, m2, m3, m4⟩ := mid_of t! o t! t! t! t! t! t! t! t! t!
      clear o
    all_goals first
      | with_reducible exact going_start t! t! t!
      | with_reducible exact free_start
      | with_reducible exact placed_begin t! t! t! t! t! t!
      | with_reducible exact same_tt t!
      | with_reducible exact placed_next t! t! t! t! (spread_of t! t! t! t! t! t! t! t! t!) t! t! t! t! t! t! t! t!
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).1
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).2.1
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).2.2.1
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).2.2.2.1
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).2.2.2.2.1
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).2.2.2.2.2.1
      | with_reducible exact (zero_of t! t! t! t! t! t! t! t!).2.2.2.2.2.2
      | with_reducible exact filed_tt t!
      | with_reducible exact sized_tt t! (Eq.trans t! t!)
      | (intro e
         z_or Scratch.symbolLen o
         rcases o with ⟨-, _, _, -, _, -, _, -, h, -⟩ | ⟨-, _, _, -, h, -⟩ <;> rw [e] at h <;> cases h)
      | skip
    all_goals (try simp only [shl_e, shl_sub_e, put_sym, put_st, put_zero, made_e] at *)
    all_goals (try simp only [norm_e, len_e, log_e, sym_e, st_e] at *)
    all_goals first
      | t_loops
      | with_reducible exact going_start t! t! t!
      | with_reducible exact encgo.same_ct t!
      | with_reducible exact encgo.sized_symbol t! t!
      | with_reducible exact encgo.sized_state t! t!
      | with_reducible exact encgo.spread_state t!
      | with_reducible exact tt_lt t! t! t! t! t!
      | with_reducible exact tt_lt' t! t! t! t! t! t!
      | with_reducible exact entries_start
      | with_reducible exact Eq.trans t! t!
      | with_reducible exact kept_trans t! t!
      | with_reducible exact skip_of t! t! t! t! t! t! t! t! t!
      | with_reducible exact one_of t! t! t! t! t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact more_of t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact ready_of t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact absurd (total_of t! t! t! t! t! t! t! t!) t!
      | skip
    t_nums
go_spec Scratch.buildCTable.correct
end fencgo
