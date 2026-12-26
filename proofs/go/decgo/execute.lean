import decgo.lemmasx
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace decgo
open Zstd.Exe Zstd.Seq
attribute [local irreducible] able sized inside slack start runs fails nothing whole
local macro "a!" : term => `((by with_reducible assumption))
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem sequenceDecs.executeSimple.correct : sequenceDecs.executeSimple.spec := by
  intro s seqs hist window
  vcgen [sequenceDecs.executeSimple]
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals rcases s with _ | s
    all_goals z_ptr
    all_goals try simp only [Go2Lean.natCast_eq_cast] at *
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | skip
    all_goals obtain ⟨g0, g1, g2, g3, l32, l0⟩ := sums (s := s) a! a! (by omega) a!
    all_goals try simp only [Bool.not_eq_true, Bool.not_eq_false, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at *
    all_goals try subst_vars
    all_goals try simp only [true_implies, false_implies, not_true_eq_false, Bool.false_eq_true, not_false_eq_true] at *
    all_goals z_ands
    all_goals try
      have gr := grown a! a! a! a! a! (by omega) (by omega)
      subst gr
    all_goals simp only [g0, g1, g2, g3, len_int, Int64.lt_iff_toInt_lt] at *
    all_goals first
      | with_reducible assumption
      | omega
      | exact (rfl : _ = _)
      | with_reducible exact nothing_of a! a!
      | with_reducible exact inside_ok a! a! a!
      | exact (shrink a! a! (sums (s := s) a! a! (by omega) a!).1 (by omega) (by omega)).1
      | exact (shrink a! a! (sums (s := s) a! a! (by omega) a!).1 (by omega) (by omega)).2
      | exact slack_ok a! a! (by rw [len_int, (sums (s := s) a! a! (by omega) a!).2.2.1]; omega)
      | exact slack_len a! a! a! (by omega) a!
      | with_reducible exact (runs_sizes a! a! a! a! a! a! a! a!).1
      | with_reducible exact (runs_sizes a! a! a! a! a! a! a! a!).2.1
      | with_reducible exact whole_of a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | skip
end decgo
