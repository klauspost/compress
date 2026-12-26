import fsego.lemmasw
import fsego.table
import fsego.decompress
import fsego.ncount
/-! fse's `Decompress` reads the weights that the input has, and an error means that it has none. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace fsego
local macro "a!" : term => `((by with_reducible assumption))
attribute [local irreducible] valid table sole few read low6 decoded nothing weighs weightless behind
theorem unread.correct : unread.spec := by
  intro b
  vcgen [unread]
  all_goals try go_auto
  all_goals exact behind_of a! a!
go_spec unread.correct
/-- What is left of the conditions: `fsego/lemmasw.lean` has a lemma for each. -/
macro "w_end" : tactic => `(tactic| (
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | with_reducible exact Int.le_refl _
    | with_reducible exact size0
    | with_reducible rfl
    | with_reducible exact kept.valid a! a!
    | with_reducible exact kept.log6 a! a!
    | with_reducible exact out_zero a! a! a!
    | with_reducible exact limit_eq a! a! a!
    | with_reducible exact behind_lt a! eq_rfl a!
    | with_reducible exact weighs_of a! a! a! a! a! eq_rfl a! a! a!
    | with_reducible exact weightless_err a! a! a!
    | with_reducible exact weightless_nothing a! a! a! eq_rfl a! ((a! : ¬ _ = none → nothing _ _) a!)
    | with_reducible exact weightless_long a! a! a! eq_rfl a! a! a!
    | with_reducible exact weightless_sole a! a! a! (kept.sole a! ((a! : ¬ _ = none → sole _) a!))
    | (show Int64.toInt 0 = 0; decide)
    | (show 0 ≤ Int64.toInt 0; decide)
    | trace_state))
theorem Decompress.correct : Decompress.spec := by
  intro b s
  vcgen [Decompress]
  all_goals z_dead
  all_goals go_zeta
  z_all
    z_ptr
    all_goals try simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none, ne_eq] at *
    all_goals z_ptr
    all_goals z_none
    all_goals try simp only [Option.isSome_none, Bool.false_eq_true, eq_self, true_implies, not_true_eq_false, false_and, false_implies] at *
    all_goals z_ands
    all_goals w_end
end fsego
