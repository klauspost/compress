import encgo.close
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
local macro "a!" : term => `((by with_reducible assumption))
theorem highBit.correct : highBit.spec := by
  intro v
  vcgen [highBit, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals first
    | (exfalso; c_num)
    | (show UInt32.toNat _ = _; with_reducible exact log_low a! a!)
    | (show UInt32.toNat _ = _; with_reducible exact log_high (UInt32.not_le.1 a!) a!)
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; rw [Go2Lean.Bits.len8tab.size_eq]; decide)
go_spec highBit.correct
theorem tableStep.correct : tableStep.spec := by
  intro t
  vcgen [tableStep]
  all_goals go_zeta
  all_goals z_ptr
  first | exact step_nat a! | skip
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
theorem fseEncoder.allocCtable.correct : fseEncoder.allocCtable.spec := by
  intro s
  vcgen [fseEncoder.allocCtable]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact ⟨rfl, rfl, rfl⟩
    | (rw [shift_int a!]; exact Int.natCast_nonneg _)
    | decide
    | (rename_i hs _ _ _ _ _; exact sized_of a! a! a! a!)
go_spec fseEncoder.allocCtable.correct

attribute [local irreducible] valid same sized encodes sums lows going gone free rest spread placed filed entries begins logOf steps
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem fseEncoder.buildCTable.correct : fseEncoder.buildCTable.spec := by
  intro s
  vcgen +jp [fseEncoder.buildCTable]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals (try subst_vars)
    all_goals (try dsimp only at *)
    all_goals try
      z_or fseEncoder.symbolLen o
      obtain ⟨m1, m2, m3, m4⟩ := mid_of a! o a! a! a! a! a! a! a! a! a!
      clear o
    all_goals first
      | t_loops
      | with_reducible exact same_ct a!
      | with_reducible exact same_zero a!
      | with_reducible exact sized_zero a!
      | with_reducible exact sized_symbol a! a!
      | with_reducible exact sized_state a! a!
      | with_reducible exact sized_tt a! (Eq.trans a! a!)
      | with_reducible exact entries_start
      | with_reducible exact filed_tt a!
      | with_reducible exact spread_state a!
      | with_reducible exact skip_of a! a! a! a! a! a! a! a! a!
      | with_reducible exact one_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact more_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact done_of a! a! a! a! a! a! a! a! a!
      | with_reducible exact absurd (total_of a! a! a! a! a! a! a! a!) a!
      | (intro e
         z_or fseEncoder.symbolLen o
         rcases o with ⟨-, _, _, -, _, -, _, -, h, -⟩ | ⟨-, _, _, -, h, -⟩ <;> rw [e] at h <;> cases h)
      | skip
    t_nums
end encgo
