import decgo.lemmas
open Go2Lean Std.WP
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace decgo
theorem bitReader.close.correct : bitReader.close.spec := by
  intro b
  vcgen [bitReader.close, bitReader.finished, bitReader.remain]
  all_goals go_zeta
  all_goals z_dead
  all_goals z_ptr
  all_goals simp only [Go2Lean.natCast_eq_cast] at *
  all_goals simp_all [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, Io.errUnexpectedEOF]
  all_goals omega
go_spec bitReader.close.correct
attribute [local irreducible] good few gives refused done'
local macro "a!" : term => `((by with_reducible assumption))
theorem sequenceDecs.decode.correct : sequenceDecs.decode.spec := by
  intro s seqs
  vcgen [sequenceDecs.decode]
  all_goals go_zeta
  all_goals z_dead
  all_goals rcases s with _ | s
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | with_reducible exact good_zero a!
    | with_reducible exact few_zero a! a! a! a! a!
    | with_reducible exact (index a! a! a! a!).1
    | with_reducible exact (index a! a! a! a!).2
    | with_reducible exact (index a! a! a! (by decide)).1
    | with_reducible exact (index a! a! a! (by decide)).2
    | with_reducible exact refused_ret a! a! a!
    | with_reducible exact refused_ret a! a! (by decide)
    | with_reducible exact refused_lits a! a! a!
    | with_reducible exact refused_size a! a! a! a! a! a! a!
    | exact refused_used a! a! ((by with_reducible assumption : ¬ _ = none → ¬ _) a!)
    | with_reducible exact done_all a! a! a! a! a! a! a! a! a!
    | rfl
end decgo
