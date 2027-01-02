import fencgo.steps
/-! The four loops of fse's `compress`. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
/-- What is written so far, symbol by symbol. -/
macro "f_run" hr:ident hk:ident hp:ident h:ident a:ident b:ident c:ident d:ident g:ident : tactic => `(tactic| repeat first
  | (have q := heldN.move $g a!; clear $g; have $g:ident := q; clear q)
  | (have q := step1 $hr $hk $hp $h $a $g a!; clear $g; obtain ⟨$g:ident, b1⟩ := q)
  | (have q := step2 $hr $hk $hp $h $b $g a!; clear $g; obtain ⟨$g:ident, b2⟩ := q)
  | (have q := step3 $hr $hk $hp $h $c $g a!; clear $g; obtain ⟨$g:ident, b3⟩ := q)
  | (have q := step4 $hr $hk $hp $h $d $g a!; clear $g; obtain ⟨$g:ident, b4⟩ := q))
macro "f_end" hr:ident hk:ident hp:ident h:ident a:ident b:ident c:ident d:ident g:ident : tactic => `(tactic| first
  | with_reducible exact (tt_idx $hr _).1
  | with_reducible exact (tt_idx $hr _).2
  | with_reducible exact goes1 $hr $hk $hp $h $a $g
  | with_reducible exact goes2 $hr $hk $hp $h $b $g
  | with_reducible exact goes3 $hr $hk $hp $h $c $g
  | with_reducible exact goes4 $hr $hk $hp $h $d $g
  | c_omega
  | (have := ($g).size; c_omega)
  | exact ($g).held (by omega)
  | exact pre_of $hp a! (by omega) a! (by rfl) (by rfl))
macro "f_loop" s:ident q:ident : tactic => `(tactic| (
  all_goals z_dead
  all_goals go_zeta
  all_goals (rcases $s:ident with _ | $s:ident)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first | exact absurd True.intro a! | with_reducible assumption | skip
  z_all
    have hr : ready $s := a!
    have hk : known $s $q := a!
    have small : (($q).data.size : Int) < 1073741824 := a!
    have nine := (log_le hr).1
    unfold lg at nine
    first
      | (have g := held.toN (a! : held $s $q _ _ _ _)
         have hp : pre _ $q := a!
         obtain ⟨k, k0, k1, k2, k3, k4⟩ := ends_pre hp small
         try simp only [Int64.le_iff_toInt_le, UInt8.le_iff_toNat_le, UInt8.reduceToNat, Int64.reduceToInt, tmod4] at *
         first
           | with_reducible assumption
           | (have h4 := four_le k0 a!
              f_run hr hk hp h4 k1 k2 k3 k4 g
              f_end hr hk hp h4 k1 k2 k3 k4 g)
           | exact g.halfway (none_left k0 a! a!))
      | (have g := halfway.toN (a! : halfway $s $q _ _ _ _)
         have hp := pre_self (src := $q)
         try simp only [Int64.reduceToInt, tmod4] at *
         first | c_end hr hk hp g | exact by4 a! a! (by omega))))
attribute [local irreducible] clean moved added closed lands landed goes gone pre ready known held halfway heldN coded flushed eq
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.fours.correct : Scratch.fours.spec := by
  intro s q i w c1 c2
  vcgen [Scratch.fours]
  f_loop s q
go_spec Scratch.fours.correct
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.foursTwice.correct : Scratch.foursTwice.spec := by
  intro s q i w c1 c2
  vcgen [Scratch.foursTwice]
  f_loop s q
go_spec Scratch.foursTwice.correct
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.foursZero.correct : Scratch.foursZero.spec := by
  intro s q i w c1 c2
  vcgen [Scratch.foursZero]
  f_loop s q
go_spec Scratch.foursZero.correct
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.foursZeroTwice.correct : Scratch.foursZeroTwice.spec := by
  intro s q i w c1 c2
  vcgen [Scratch.foursZeroTwice]
  f_loop s q
go_spec Scratch.foursZeroTwice.correct
end fencgo
