import fencgo.lemmasw
import encgo.close
import zstdgo.count
/-! fse's `writeCount` writes the probabilities as RFC 8878, 4.1.1, says. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
theorem room.correct : room.spec := by
  intro n
  vcgen [room]
  all_goals go_zeta
  all_goals z_ptr
  all_goals c_num
go_spec room.correct
set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.writeCount.correct : Scratch.writeCount.spec := by
  intro s
  vcgen +jp [Scratch.writeCount]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals z_ret
    all_goals (try
      z_or zeros o
      z_join
      all_goals first
        | have M := mid_flush a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
        | have M := mid_stay a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
        | have M := mid_none a! a! a! a! a! a! a! a! a! a! a! a! a! a!)
    all_goals (try
      have S := step_of (by with_reducible assumption : mid _ _ _ _ _ _ _) a! a! a! a! a! a! a! a! a!
      z_ands)
    all_goals (try have R := last_room a! a! a! a! a! a! a! a! a!)
    all_goals (try first
      | have R := room_of a! a! (by with_reducible assumption : counting _ (_ + 1) _ _ _ _ _ _) a! a! a!
      | (have E := end_nums a! a! a! a! a! a! a! a!; z_ands))
    all_goals (try (have F := flush_of' a! a! (by with_reducible assumption : counting _ (_ + 1) _ _ _ _ _ _) a! a! a! a! a! a! a! a!; z_ands))
    all_goals (try (have H := halve (by with_reducible assumption : _ < _) a! a!; z_ands))
    all_goals (try have N := small_nums a!)
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals first
      | with_reducible assumption
      | (exfalso; with_reducible contradiction)
      | with_reducible exact counting_start a! a!
      | with_reducible exact space_start a! a!
      | with_reducible exact power_start a! a!
      | with_reducible exact roomy_of a! a! a!
      | with_reducible exact zeros_none a! a! a!
      | with_reducible exact zeros_next a! a! a! a! a! a!
      | with_reducible exact (three_of a! a! a! a! a! a! a!).1
      | with_reducible exact (three_of a! a! a! a! a! a! a!).2.1
      | with_reducible exact (three_of a! a! a! a! a! a! a!).2.2
      | with_reducible exact (no_24 a! a! a! a!).elim
      | with_reducible exact (flush_of' a! a! a! a! a! a! a! a! a! a! a!).1
      | with_reducible exact (flush_of' a! a! a! a! a! a! a! a! a! a! a!).2.1
      | with_reducible exact (flush_of' a! a! a! a! a! a! a! a! a! a! a!).2.2.1
      | with_reducible exact (halve a! a! a!).1
      | with_reducible exact (halve a! a! a!).2.1
      | with_reducible exact (halve a! a! a!).2.2
      | with_reducible exact tabled_of a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact same_refl
      | with_reducible exact same_out
      | with_reducible exact counted_out
      | with_reducible exact idx0_ge a!
      | with_reducible exact (idx0 a!).2
      | with_reducible exact idx1_ge a!
      | with_reducible exact idx1' a! a!
      | with_reducible exact (mid.index a! a! a!).1
      | with_reducible exact (mid.index a! a! a!).2
      | with_reducible exact (zeros.index a! a! a! a! a!).1
      | with_reducible exact (zeros.index a! a! a! a! a!).2
      | (try subst_vars
         with_reducible first
           | exact zeros.less a! a! a! a! a!
           | exact three_less a! a! a!
           | exact next_less a!)
      | with_reducible exact next_less' a! a! a!
      | with_reducible exact next_less1 a! a!
      | with_reducible exact (three_sum a! a! a! a! a!).1
      | with_reducible exact (three_sum a! a! a! a! a!).2
      | with_reducible exact owed_sum a! a! a!
      | with_reducible exact header_ge a! a!
      | with_reducible exact header_lt a! a!
      | with_reducible exact (start_nums a! a!).1
      | with_reducible exact (start_nums a! a!).2
      | with_reducible exact absurd a! a!
      | with_reducible exact small_int a!
      | with_reducible exact halve_lt a! a! a!
      | decide
      | (exfalso; have := Int16.lt_iff_toInt_lt.1 a!; change _ < (1 : Int) at this; omega)
      | (have := mt Int16.lt_iff_toInt_lt.2 a!; omega)
      | omega
      | skip
go_spec Scratch.writeCount.correct
end fencgo
