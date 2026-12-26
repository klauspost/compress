import fsego.table
import fsego.lemmasb
/-! fse's `bitReader`, as its contracts say. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fsego
local macro "a!" : term => `((by with_reducible assumption))
macro "s_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip))
attribute [local irreducible] reads starts empty first64 filled filling can got loaded64 within log2
theorem bitReader.getBitsFast.correct : bitReader.getBitsFast.spec := by
  intro b n
  vcgen [bitReader.getBitsFast]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible exact got_fast a! a! a! a! a!
    | skip
go_spec bitReader.getBitsFast.correct
theorem bitReader.getBits.correct : bitReader.getBits.spec := by
  intro b n
  vcgen [bitReader.getBits]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | with_reducible exact got_none a! a! (.inl rfl)
    | with_reducible exact got_none a! a! (.inr (of_decide_eq_true a!))
    | with_reducible exact n_pos a!
    | with_reducible exact used_lt a!
    | skip
go_spec bitReader.getBits.correct
theorem bitReader.fillFast.correct : bitReader.fillFast.spec := by
  intro b
  vcgen [bitReader.fillFast]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | with_reducible exact filled_self a! a!
    | with_reducible exact filled_four a! a! a! ⟨a!, a!⟩ ⟨a!, a!⟩
    | with_reducible exact (back_ok a! a!).1
    | with_reducible exact (back_ok a! a!).2
    | with_reducible exact back_four a! a! a!
    | with_reducible exact len_le _
    | with_reducible exact (four_idx a! (by decide)).1
    | with_reducible exact (four_idx a! (by decide)).2
    | decide
    | skip
go_spec bitReader.fillFast.correct
theorem bitReader.fill.correct : bitReader.fill.spec := by
  intro b
  vcgen [bitReader.fill]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | with_reducible exact filled_self a! a!
    | with_reducible exact filled_four a! a! (four_of a!) ⟨a!, a!⟩ ⟨a!, a!⟩
    | with_reducible exact (back_ok a! (four_of a!)).1
    | with_reducible exact (back_ok a! (four_of a!)).2
    | with_reducible exact back_four a! (four_of a!) a!
    | with_reducible exact len_le _
    | with_reducible exact (four_idx a! (by decide)).1
    | with_reducible exact (four_idx a! (by decide)).2
    | with_reducible exact filling_first a! a! a!
    | with_reducible exact filling_next a! a!
    | with_reducible exact filling_last a! a!
    | with_reducible exact (one_idx a! a!).1
    | with_reducible exact (one_idx a! a!).2
    | exact one_less a! a! a!
    | decide
    | skip
go_spec bitReader.fill.correct
theorem bitReader.finished.correct : bitReader.finished.spec := by
  intro b
  vcgen [bitReader.finished]
  all_goals go_zeta
  all_goals s_ptr b
  · exact (and_iff_left a!).symm.trans ends_iff
  · exact ⟨False.elim, fun q => (a! : ¬ _) (ends_iff.2 q).2⟩
go_spec bitReader.finished.correct
theorem bitReader.close.correct : bitReader.close.spec := by
  intro b
  vcgen [bitReader.close]
  all_goals go_zeta
  all_goals s_ptr b
  · exact ⟨nofun, fun q => absurd q (over_iff.1 a!)⟩
  · exact ⟨fun _ => Classical.not_not.1 fun q => (a! : ¬ _) (over_iff.2 q), fun _ => trivial⟩
go_spec bitReader.close.correct
theorem bitReader.fillFastStart.correct : bitReader.fillFastStart.spec := by
  intro b
  vcgen [bitReader.fillFastStart]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible exact first_in a! a!
    | with_reducible exact first_of a! a! a!
go_spec bitReader.fillFastStart.correct
theorem bitReader.init.correct : bitReader.init.spec := by
  intro b s
  vcgen [bitReader.init]
  all_goals go_zeta
  all_goals s_ptr b
  all_goals first
    | with_reducible assumption
    | with_reducible exact empty_of a!
    | with_reducible exact empty_last a! a!
    | with_reducible exact (last_ok a!).1
    | with_reducible exact (last_ok a!).2
    | with_reducible exact byte_ne a!
    | with_reducible exact byte_16 _
    | with_reducible exact starts_long a! a! a! a!
    | with_reducible exact starts_short a! a! a! a! a! a!
    | with_reducible exact reads_new _
    | with_reducible exact within_new _
    | with_reducible exact long_ok a!
    | with_reducible exact filled_reads a!
    | skip
go_spec bitReader.init.correct
end fsego
