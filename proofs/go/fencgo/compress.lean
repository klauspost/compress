import fencgo.first
import fencgo.fours
/-! fse's `compress` writes a stream that is decoded to its input. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
theorem unwritten.refl {d : Scratch} : unwritten d d := rfl
attribute [local irreducible] clean moved added closed lands landed goes gone pre ready known held halfway heldN coded flushed eq unwritten
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.compress.correct : Scratch.compress.spec := by
  intro s src w
  vcgen [Scratch.compress]
  all_goals z_dead
  all_goals go_zeta
  all_goals (rcases s with _ | s)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first | exact absurd True.intro a! | with_reducible assumption | with_reducible exact unwritten.refl | skip
  z_all
    have hr : ready s := a!
    have small : (src.data.size : Int) < 1073741824 := a!
    have nine := (log_le hr).1
    unfold lg at nine
    have l := (ends small).1
    try simp only [Int64.le_iff_toInt_le, UInt8.le_iff_toNat_le, UInt8.reduceToNat, Int64.reduceToInt, decide_eq_true_eq] at *
    first
      | with_reducible assumption
      | c_omega
      | exact clean_zero a! a!
      | (have g := halfway.toN (a! : halfway s src 0 _ _ _)
         have := g.size
         z_add @flushed.size
         first | c_omega | exact coded_of g (by rfl) a! a! a!)
go_spec Scratch.compress.correct
end fencgo
