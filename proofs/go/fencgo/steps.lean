import fencgo.state
import fencgo.lemmasg
/-! The tactics for the pieces of fse's `compress`. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedSimpArgs false
namespace fencgo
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
  | exact ($g).halfway (by first | with_reducible rfl | (simp only [Int64.reduceToInt]; omega))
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
end fencgo
