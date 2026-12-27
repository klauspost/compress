import huffgo.main
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff

attribute [local irreducible] going within full same started bad left looped decodes nothing eq eqr peeked advanced inside valid done'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Decoder.Decompress1X.correct : Decoder.Decompress1X.spec := by
  intro d room src
  vcgen [Decoder.Decompress1X]
  all_goals go_zeta
  all_goals z_dead
  all_goals rcases d with _ | d
  all_goals z_ptr
  all_goals try obtain rfl : ret = none := by with_reducible assumption
  all_goals simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | (exact absurd (show d.dt.single.len = 0 by with_reducible assumption) (no_table (by with_reducible assumption)))
    | skip
  all_goals try
    have hret := err_some (by with_reducible assumption)
    subst hret
  all_goals try simp only [true_implies, forall_const, not_true_eq_false, false_implies] at *
  all_goals z_ands
  all_goals first
    | with_reducible assumption
    | exact .inl (by with_reducible apply_assumption; with_reducible assumption)
    | skip
  all_goals first
    | with_reducible exact short_in (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
    | with_reducible exact (out_size (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).1
    | with_reducible exact (out_size (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).2
    | with_reducible exact (ready (by with_reducible assumption) (by with_reducible assumption) (by simp_all)).1
    | with_reducible exact (ready (by with_reducible assumption) (by with_reducible assumption) (by simp_all)).2.1
    | with_reducible exact (ready (by with_reducible assumption) (by with_reducible assumption) (by simp_all)).2.2
    | with_reducible exact log_le.1 (by with_reducible assumption)
    | with_reducible exact log_le.2 (by with_reducible assumption)
    | with_reducible exact log_11 (by with_reducible assumption)
    | with_reducible exact Int.le_refl 0
    | with_reducible exact (looped_len (by with_reducible assumption)).1
    | with_reducible exact (looped_len (by with_reducible assumption)).2
    | with_reducible exact (mask_lt (by with_reducible assumption)).1
    | with_reducible exact (mask_lt (by with_reducible assumption)).2
    | with_reducible exact going_fill (by with_reducible assumption)
    | with_reducible exact (push_ok (by with_reducible assumption) (by with_reducible assumption)).1
    | with_reducible exact (less (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).1
    | with_reducible exact going_filled (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
    | with_reducible exact .inr (going_full (by with_reducible assumption) (by with_reducible assumption) (more (by with_reducible assumption)))
    | with_reducible exact (going_done (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).1
    | with_reducible exact (going_done (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)).2.1
    | with_reducible exact ret_err (by with_reducible assumption) (by with_reducible assumption)
    | with_reducible exact close_ok (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
    | with_reducible exact slice_all
    | with_reducible exact eq_rfl
    | with_reducible exact equal_rfl
    | exact going_step (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (push_ok (by with_reducible assumption) (by with_reducible assumption)).2 (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
    | exact going_loop (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
    | exact going_start (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (slice_empty (by with_reducible assumption))
    | (simp_all; done)
    | skip
go_spec Decoder.Decompress1X.correct
end huffgo
