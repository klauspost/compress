import fencgo.state
import fencgo.lemmasg
import Bridge.Split
/-! fse's `compress` writes a stream that is decoded to its input. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
local macro "a!" : term => `((by with_reducible assumption))
open Lean Elab Tactic Meta in
/-- `omega`, only for numbers: on another goal it would look at all cases of the context before it fails. -/
elab "c_omega" : tactic => do
  let ty ← whnfR (← instantiateMVars (← getMainTarget))
  let some a := if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 then ty.getAppArgs[0]? else ty.eq?.map (·.1) | throwError "no comparison: {ty}"
  unless (← whnfR a).isConstOf ``Int || (← whnfR a).isConstOf ``Nat do throwError "no numbers: {a}"
  evalTactic (← `(tactic| omega))
/-- The end: each kind of condition. -/
macro "c_end" hr:ident hk:ident hp:ident g:ident : tactic => `(tactic| first
  | with_reducible assumption
  | c_omega
  | with_reducible exact (tt_idx $hr _).1
  | with_reducible exact (tt_idx $hr _).2
  | exact lands_i $hr $hk (by omega) (by omega)
  | exact ($g).goes $hr $hk $hp (by omega) (by omega) (by omega)
  | exact ($g).held (by omega)
  | exact clean_zero a! a!
  | exact pre_of $hp a! (by omega) a! (by rfl) (by rfl)
  | exact coded_of $g (by omega) a! a! a!)
/-- What is written so far, symbol by symbol. -/
macro "c_run" hr:ident hk:ident hp:ident g:ident : tactic => `(tactic| (
  repeat first
    | (have q := heldN.move $g a!; clear $g; have $g:ident := q; clear q)
    | (have q := heldN.step $hr $hk $hp $g a! (by omega) (by omega) (by omega); clear $g; obtain ⟨$g:ident, b⟩ := q)
  have := ($g).size
  z_add @flushed.size))
attribute [local irreducible] clean moved added closed lands landed goes gone pre ready known held heldN coded flushed eq
set_option Elab.async false
set_option maxRecDepth 8000 in
theorem unwritten.refl {d : Scratch} : unwritten d d := rfl
set_option maxHeartbeats 0 in
theorem Scratch.compress.correct : Scratch.compress.spec := by
  intro s src w
  vcgen +jp [Scratch.compress]
  all_goals z_dead
  all_goals go_zeta
  all_goals (rcases s with _ | s)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first | exact absurd True.intro a! | with_reducible assumption | with_reducible exact unwritten.refl | skip
  z_all
    have hr : ready s := a!
    have hk : known s src := a!
    have small : (src.data.size : Int) < 1073741824 := a!
    have nine := (log_le hr).1
    unfold lg at nine
    obtain ⟨l0, l1, l2, l3, l4⟩ := ends small
    first
      | -- behind the loops
        (z_or held o
         have q := left_all small o
         z_noors
         obtain ⟨q1, q2, q3, g⟩ := q
         have hp := pre_self (src := src)
         c_run hr hk hp g
         c_end hr hk hp g)
      | -- in a loop
        (try
           z_or Scratch.zeroBits o
           have := log8 o
         z_noors
         have g := held.toN (a! : held s src _ _ _ _)
         have hp : pre _ src := a!
         obtain ⟨k, k0, k1, k2, k3, k4⟩ := ends_pre hp small
         try simp only [Int64.le_iff_toInt_le, UInt8.le_iff_toNat_le, UInt8.reduceToNat, Int64.reduceToInt, tmod4] at *
         c_run hr hk hp g
         c_end hr hk hp g)
      | -- behind the first `if`, or the second
        (z_or landed o
         have q := first_if hr hk small a! a! a! a! a! o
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
         c_end hr hk hp g)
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
go_spec Scratch.compress.correct
end fencgo
