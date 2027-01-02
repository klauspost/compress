import fencgo.steps
/-! What fse's `compress` writes before its loops. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
attribute [local irreducible] clean moved added closed lands landed goes gone pre ready known held halfway heldN coded flushed eq
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.first.correct : Scratch.first.spec := by
  intro s src w
  -- Before `vcgen`, whose proof the kernel refuses otherwise.
  rcases s with _ | s
  all_goals vcgen +jp [Scratch.first]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first | exact absurd True.intro a! | with_reducible contradiction | with_reducible assumption | skip
  z_all
    have hr : ready _ := a!
    have hk : known _ src := a!
    have small : (src.data.size : Int) < 1073741824 := a!
    have nine := (log_le hr).1
    unfold lg at nine
    obtain ⟨l0, l1, l2, l3, l4⟩ := ends small
    first
      | -- behind the first `if`, or the second
        (z_or landed o
         have q := first_if hr hk small (by simp only [Int64.le_iff_toInt_le, Int64.reduceToInt]; omega) a! a! a! a! o
         clear o
         try
           z_or gone o
           have q := second_if hr hk small q o
         z_noors
         obtain ⟨q1, q2, q3, g, q5, q6, q7⟩ := q
         obtain ⟨n1, n2⟩ := ends2 q5 (by omega)
         have hp := pre_self (src := src)
         try simp only [and_two q5, Int64.reduceToInt, tmod4] at *
         c_run hr hk hp g
         first | c_end hr hk hp g | (rw [Int.tmod_eq_emod_of_nonneg q5]; exact q7))
      | -- at the beginning
        (have hp := pre_self (src := src)
         try simp only [Int64.le_iff_toInt_le, Int64.reduceToInt] at *
         first
           | with_reducible assumption
           | c_omega
           | with_reducible exact (tt_idx hr _).1
           | with_reducible exact (tt_idx hr _).2
           | exact lands_i hr hk (by omega) (by omega)
           | exact clean_zero a! a!
           | (have g := heldN_start hr hk (i := src.len - 2) (j := src.len - 1) (by omega) (by omega) (by omega) a! a! a! a! a!
              exact g.goes hr hk hp (by omega) (by omega) (by omega))
           | skip)
go_spec Scratch.first.correct
end fencgo
