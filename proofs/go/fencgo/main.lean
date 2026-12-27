import fencgo.lemmasm
import fencgo.compress
import fencgo.table
import fencgo.count
import fencgo.share
/-! fse's `Compress` writes a table and a stream that the format allows, and that are read as its input. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
theorem Scratch.countSimple.correct : Scratch.countSimple.spec := by
  intro s l
  vcgen [Scratch.countSimple]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try subst_vars
  all_goals first
    | with_reducible assumption
    | with_reducible exact encgo.up_low a! a!
    | with_reducible exact encgo.up_high a! a!
    | with_reducible exact encgo.up_less a! a!
    | exact fun h => nomatch h
    | c_num
    | with_reducible exact byte_in a!
    | trace_state
go_spec Scratch.countSimple.correct
theorem Scratch.minTableLog.correct : Scratch.minTableLog.spec := by
  intro s
  vcgen [Scratch.minTableLog]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals (try have a := rem_nat a! a! a! a!)
  all_goals (try have b := sym_nat a! a!)
  all_goals first
    | with_reducible assumption
    | with_reducible exact (min_log a! a! a b).1 a!
    | with_reducible exact (min_log a! a! a b).2
    | omega
    | trace_state
go_spec Scratch.minTableLog.correct
theorem Scratch.optimalTableLog.correct : Scratch.optimalTableLog.spec := by
  intro s
  vcgen [Scratch.optimalTableLog]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *
  all_goals (try have a := rem_nat a! a! a! a!)
  all_goals first
    | with_reducible assumption
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | omega
    | trace_state
go_spec Scratch.optimalTableLog.correct
set_option maxHeartbeats 1000000 in
theorem Compress.correct : Compress.spec := by
  intro src s
  vcgen [Compress]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try exact (never a! a!).elim
  all_goals try exact (not_short a! a!).elim
  all_goals try exact (not_long a! a!).elim
  all_goals try exact absurd a! incompressible
  all_goals try exact absurd a! one_value
  all_goals try exact absurd a! none_some
  all_goals (try have T := begun a! a! a! a! a!)
  all_goals (try have I := unlogged.input a!)
  all_goals (try have S := kept_sizes T.2 a!)
  all_goals (try have J := uncounted.input a! I)
  all_goals (try have R := ready_shared T.1 T.2 a! I ((a! : _ = none → shared _) (no_error a!)))
  all_goals (try have R2 := R.to a! a!)
  all_goals (try have R3 := R2.to a! a!)
  all_goals (try have R4 := R3.kept a!)
  all_goals (try have H := gathered.hist a!)
  all_goals first
    | with_reducible assumption
    | exact rfl
    | exact fun h => absurd h a!
    | exact fun _ => rfl
    | exact fun _ => R4.input
    | exact fun _ => R3.input
    | exact fun _ => R2.input
    | exact fun _ => J
    | exact R4.input
    | exact R3.input
    | exact R2.input
    | exact J
    | with_reducible exact S.1
    | with_reducible exact S.2
    | with_reducible exact R4.count
    | with_reducible exact R4.norm
    | with_reducible exact T.2
    | with_reducible exact R.valid
    | with_reducible exact R.weights
    | with_reducible exact R2.valid
    | with_reducible exact R2.two
    | with_reducible exact R2.count
    | with_reducible exact R2.norm
    | with_reducible exact R3.known
    | with_reducible exact R3.count
    | with_reducible exact R3.norm
    | with_reducible exact tabled.small a! a!
    | with_reducible exact written_of R3 a! a! a! a! ((a! : _ = none → coded _ _ _) (no_error a!))
    | with_reducible exact H.sizes.1
    | with_reducible exact H.sizes.2
    | with_reducible exact two_in a!
    | with_reducible exact (codes_of a! a!).1
    | with_reducible exact (codes_of a! a!).2
    | decide
    | omega
    | trace_state
end fencgo
