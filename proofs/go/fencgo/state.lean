import fencgo.writer
import fencgo.lemmass
/-! fse's `cState`: one state of the encoder. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
local macro "a!" : term => `((by with_reducible assumption))
theorem cState.init.correct : cState.init.spec := by
  intro c t f
  vcgen [cState.init]
  all_goals w_ptr c
  · exact (lands.at a!).1
  · exact (lands.at a!).2.1
  · exact (lands.at a!).2.2
go_spec cState.init.correct
/-- What is left of a call with a state and a bit writer. -/
macro "s_end" : tactic => `(tactic| first
  | with_reducible assumption
  | exact Int.le_trans (goes.at a!).1 (by decide)
  | (have := (goes.at a!).1; omega)
  | exact (goes.at a!).2.1
  | exact (goes.at a!).2.2.1
  | exact (goes.at a!).2.2.2 _ _ a!)
theorem cState.encode.correct : cState.encode.spec := by
  intro c w t f
  vcgen [cState.encode]
  all_goals w_ptr c
  all_goals (rcases w with _ | w)
  all_goals z_ptr
  all_goals first | exact absurd True.intro a! | s_end
go_spec cState.encode.correct
theorem cState.encodeZero.correct : cState.encodeZero.spec := by
  intro c w t f
  vcgen [cState.encodeZero]
  all_goals w_ptr c
  all_goals (rcases w with _ | w)
  all_goals z_ptr
  all_goals first | exact absurd True.intro a! | s_end
go_spec cState.encodeZero.correct
theorem cState.flush.correct : cState.flush.spec := by
  intro c w n
  vcgen [cState.flush]
  all_goals w_ptr c
  all_goals (rcases w with _ | w)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals first
    | exact absurd True.intro a!
    | with_reducible assumption
    | exact flushed_of a! a! a!
    | omega
    | (have := moved.out a! a!; have := added_out a!; omega)
go_spec cState.flush.correct
end fencgo
