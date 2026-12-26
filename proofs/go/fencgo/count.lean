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
        | have M := mid_flush t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t!
        | have M := mid_stay t! t! t! t! t! t! t! t! t! t! t! t! t! t! t! t!
        | have M := mid_none t! t! t! t! t! t! t! t! t! t! t! t! t! t!)
    all_goals (try
      have S := step_of (by with_reducible assumption : mid _ _ _ _ _ _ _) t! t! t! t! t! t! t! t! t!
      z_ands)
    all_goals (try have R := last_room t! t! t! t! t! t! t! t! t!)
    all_goals (try first
      | have R := room_of t! t! (by with_reducible assumption : counting _ (_ + 1) _ _ _ _ _ _) t! t! t!
      | (have E := end_nums t! t! t! t! t! t! t! t!; z_ands))
    all_goals (try (have F := flush_of' t! t! (by with_reducible assumption : counting _ (_ + 1) _ _ _ _ _ _) t! t! t! t! t! t! t! t!; z_ands))
    all_goals (try (have H := halve (by with_reducible assumption : _ < _) t! t!; z_ands))
    all_goals (try have N := small_nums t!)
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals first
      | with_reducible assumption
      | (exfalso; with_reducible contradiction)
      | with_reducible exact counting_start t! t!
      | with_reducible exact space_start t! t!
      | with_reducible exact power_start t! t!
      | with_reducible exact roomy_of t! t! t!
      | with_reducible exact zeros_none t! t! t!
      | with_reducible exact zeros_next t! t! t! t! t! t!
      | with_reducible exact (three_of t! t! t! t! t! t! t!).1
      | with_reducible exact (three_of t! t! t! t! t! t! t!).2.1
      | with_reducible exact (three_of t! t! t! t! t! t! t!).2.2
      | with_reducible exact (no_24 t! t! t! t!).elim
      | with_reducible exact (flush_of' t! t! t! t! t! t! t! t! t! t! t!).1
      | with_reducible exact (flush_of' t! t! t! t! t! t! t! t! t! t! t!).2.1
      | with_reducible exact (flush_of' t! t! t! t! t! t! t! t! t! t! t!).2.2.1
      | with_reducible exact (halve t! t! t!).1
      | with_reducible exact (halve t! t! t!).2.1
      | with_reducible exact (halve t! t! t!).2.2
      | with_reducible exact tabled_of t! t! t! t! t! t! t! t! t! t! t! t! t! t!
      | with_reducible exact same_refl
      | with_reducible exact same_out
      | with_reducible exact counted_out
      | with_reducible exact idx0_ge t!
      | with_reducible exact (idx0 t!).2
      | with_reducible exact idx1_ge t!
      | with_reducible exact idx1' t! t!
      | with_reducible exact (mid.index t! t! t!).1
      | with_reducible exact (mid.index t! t! t!).2
      | with_reducible exact (zeros.index t! t! t! t! t!).1
      | with_reducible exact (zeros.index t! t! t! t! t!).2
      | (try subst_vars
         with_reducible first
           | exact zeros.less t! t! t! t! t!
           | exact three_less t! t! t!
           | exact next_less t!)
      | with_reducible exact next_less' t! t! t!
      | with_reducible exact next_less1 t! t!
      | with_reducible exact (three_sum t! t! t! t! t!).1
      | with_reducible exact (three_sum t! t! t! t! t!).2
      | with_reducible exact owed_sum t! t! t!
      | with_reducible exact header_ge t! t!
      | with_reducible exact header_lt t! t!
      | with_reducible exact (start_nums t! t!).1
      | with_reducible exact (start_nums t! t!).2
      | with_reducible exact absurd t! t!
      | with_reducible exact small_int t!
      | with_reducible exact halve_lt t! t! t!
      | decide
      | (exfalso; have := Int16.lt_iff_toInt_lt.1 t!; change _ < (1 : Int) at this; omega)
      | (have := mt Int16.lt_iff_toInt_lt.2 t!; omega)
      | omega
      | skip
go_spec Scratch.writeCount.correct
end fencgo
