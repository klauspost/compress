import huffgo.main4
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff
attribute [local irreducible] within full same started bad left eq eqr peeked advanced inside valid done' codes back gone split4 prepared4 asked4 looped4 mid4 outer4 inner4 decodes4 nothing4 filling
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Decoder.Decompress4X.correct : Decoder.Decompress4X.spec := by
  intro d dst src
  vcgen +jp [Decoder.Decompress4X]
  z_all
    z_dead
    all_goals go_zeta
    all_goals z_dead
    all_goals rcases d with _ | d
    all_goals z_ptr
    all_goals simp only [Go2Lean.natCast_eq_cast] at *
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | with_reducible exact consts.1
      | with_reducible exact consts.2.1
      | with_reducible exact consts.2.2.1
      | with_reducible exact consts.2.2.2.1
      | with_reducible exact consts.2.2.2.2.1
      | with_reducible exact consts.2.2.2.2.2.1
      | with_reducible exact consts.2.2.2.2.2.2.1
      | with_reducible exact consts.2.2.2.2.2.2.2
      | skip
    all_goals z_none
    all_goals try simp only [true_implies, forall_const, not_true_eq_false, false_implies, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, not_false_eq_true] at *
    all_goals try with_reducible contradiction
    all_goals z_ands
    all_goals z_dead
    all_goals first
      | with_reducible assumption
      | with_reducible exact absurd a! (no_table a!)
      -- returns from inside
      | with_reducible exact and_l a! a! a!
      | with_reducible exact and_r a! a! a!
      | with_reducible exact and_f a! a! a!
      | with_reducible exact not_small a! a!
      | with_reducible exact eq_rfl
      | with_reducible exact equal_rfl
      -- the jump table
      | with_reducible exact not_long a!
      | with_reducible exact split_start a! a!
      | with_reducible exact (index3 a! a! a!).1
      | with_reducible exact (index3 a! a! a!).2.1
      | with_reducible exact (index3 a! a! a!).2.2.1
      | with_reducible exact (index3 a! a! a!).2.2.2.1
      | with_reducible exact (index3 a! a! a!).2.2.2.2.1
      | with_reducible exact (index3 a! a! a!).2.2.2.2.2.1
      | with_reducible exact (index3 a! a! a!).2.2.2.2.2.2.1
      | with_reducible exact split_over a! a! a! a! a!
      | with_reducible exact (step_int a! a! a!).2.2
      | with_reducible exact split_step a! a! a! a! a! a! a! ⟨⟨⟨a!, a!⟩, a!⟩, a!⟩ a! a!
      -- before the assembly
      | with_reducible exact one_le a!
      | with_reducible exact one_le (can_use a! a! a! a! trivial not_false).1
      | with_reducible exact table_size a!
      | with_reducible exact (prepared_at a! (lt_len a! a!)).1
      | with_reducible exact (prepared_at a! (lt_len a! a!)).2.1
      | with_reducible exact (prepared_at a! (lt_len a! a!)).2.2.1
      | with_reducible exact (prepared_at a! (lt_len a! a!)).2.2.2
      | with_reducible exact prepared_step a! (lt_len a! a!) a! a! a! a! a!
      | with_reducible exact (step_int a! a! a!).1
      | with_reducible exact (step_int a! a! a!).2.1
      | with_reducible exact log_11 a!
      | with_reducible exact log_le.1 (syms_14 a!)
      | with_reducible exact log_le.2 (of_decide_eq_true (syms_7 a!))
      | with_reducible exact lt_size a! a!
      -- after the assembly
      | with_reducible exact mid_pre a! (lt_len a! a!) a!
      | with_reducible exact mid_gone a! a! a! (lt_len a! a!) a! a! a!
      | with_reducible exact mid_step a! a! a! (lt_len a! a!) a! a! a! a! a!
      -- the rest of each stream
      | with_reducible exact lt_four (outer_def a!).1 a!
      | with_reducible exact inner_start a! a! (by omega) a! a!
      | with_reducible exact inner_fill a!
      | with_reducible exact inner_over a! a! a! a! a! a! a! a!
      | with_reducible exact inner_short a! a! a! a! a! a! a! a! a!
      | with_reducible exact inner_leave a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact mask_2048.1
      | with_reducible exact mask_2048.2
      | with_reducible exact (mask_int a! a!).1
      | with_reducible exact (mask_int a! a!).2
      | with_reducible exact (inner_at a! a! a! a! a! a! a!).1
      | with_reducible exact (inner_at a! a! a! a! a! a! a!).2.1
      | with_reducible exact inner_less a! a! a! a! a! a! a! a! a!
      | with_reducible exact inner_push a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (outer_whole a! a! a!).1
      | with_reducible exact size_len _
      | with_reducible exact len_pos _
      | with_reducible exact size_trans a! a!
      | with_reducible exact same_size' a!
      | with_reducible exact (four_lt a! rfl).2.2.2
      | with_reducible exact (four_lt a! a!).1
      | with_reducible exact (four_lt a! a!).2.1
      | with_reducible exact (four_lt a! a!).2.2.1
      | with_reducible exact (four_lt a! a!).2.2.2
      | with_reducible exact (last_slice (a := default) a!).1
      | with_reducible exact (last_slice (a := default) a!).2.1
      | with_reducible exact (last_slice (a := default) a!).2.2.1
      | with_reducible exact (last_slice a!).2.2.2 a! a!
      | with_reducible exact last_bad a! a! a! a! (ret_err a! a!)
      | with_reducible exact (next_slice (a := default) a! a! a! a! a!).1
      | with_reducible exact (next_slice (a := default) a! a! a! a! a!).2.1
      | with_reducible exact (next_slice a! a! a! a! a!).2.2 a!
      | with_reducible exact split_bad a! a! a! a! a! a! a! (ret_err a! a!)
      | with_reducible exact prepared_start (split_all a! a! a! a! ⟨⟨⟨a!, a!⟩, a!⟩, a!⟩ a! a!) (can_use a! a! a! a! trivial not_false).2
      | with_reducible exact (asked_of a! (not_lt_len a! a!) a! (by decide) (can_use a! a! a! a! trivial not_false).1).1
      | with_reducible exact (asked_of a! (not_lt_len a! a!) a! (syms a!) (can_use a! a! a! a! trivial not_false).1).1
      | (z_or looped4 l; with_reducible exact (mid_start a! (not_lt_len a! a!) a! (syms a!) (can_use a! a! a! a! trivial not_false).1 (looped_any l)).2.2)
      | (z_or looped4 l; with_reducible exact size_trans (mid_start a! (not_lt_len a! a!) a! (syms a!) (can_use a! a! a! a! trivial not_false).1 (looped_any l)).2.1 (size_len _))
      | with_reducible exact mid_gone a! a! a! (lt_len a! a!) a! a! (ret_err a! a!)
      | with_reducible exact inner_start a! a! (size_small a! a!) a! a!
      | with_reducible exact (inner_lt a! a! rfl rfl).1
      | with_reducible exact (inner_lt a! a! a! rfl).2.1
      | with_reducible exact (inner_lt a! a! a! a!).2.2
      | with_reducible exact closed_none a! a! a! a! a! a!
      | with_reducible exact outer_all a! a! a! a!
      -- with the assembly, or without
      | (z_or prepared4 big
         rcases big with ⟨-, br1, i2, ⟨-, q1, q2, q3⟩, -, y1, y2, y3, l, ret, br2, i4, ⟨-, r1, r2, -, r3⟩, e0, e⟩ | e
         · subst e0; z_ands; subst_vars
           obtain ⟨r4, r5⟩ := r2 rfl
           first
             | with_reducible rfl
             | with_reducible trivial
             | with_reducible exact r4
             | with_reducible exact outer_mid r5 (not_lt_len r1 (r3 rfl)) (size_small r4 a!)
         · z_ands; subst_vars
           first
             | with_reducible rfl
             | with_reducible trivial
             | with_reducible exact size_len _
             | with_reducible exact outer_start (split_all a! a! a! a! ⟨⟨⟨a!, a!⟩, a!⟩, a!⟩ a! a!) a!)
      | skip
go_spec Decoder.Decompress4X.correct
end huffgo
