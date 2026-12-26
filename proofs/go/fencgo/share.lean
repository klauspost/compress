import fencgo.lemmash
import encgo.close
import zstdgo.count
/-! fse's `normalizeCount` gives each symbol that is used a probability, and they add up to the size of the table. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
theorem headCount.correct : headCount.spec := by
  intro a n
  vcgen [headCount]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | c_num
    | (intro k hk; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
go_spec headCount.correct
theorem byteReader.remain.correct : byteReader.remain.spec := by
  intro b
  vcgen [byteReader.remain]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (have := len_sub t! t!; simp only [Go2Lean.natCast_eq_cast] at *; exact this)
go_spec byteReader.remain.correct
set_option Elab.async false
set_option maxErrors 1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.normalizeCount2.correct : Scratch.normalizeCount2.spec := by
  intro s
  vcgen +jp [Scratch.normalizeCount2]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals z_ret
    all_goals z_join
    all_goals z_ptr
    all_goals (try s_facts)
    all_goals first
      | with_reducible assumption
      | s_loops
      | s_nums
      | skip
go_spec Scratch.normalizeCount2.correct
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem Scratch.normalizeCount.correct : Scratch.normalizeCount.spec := by
  intro s
  vcgen +jp [Scratch.normalizeCount]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals z_ret
    all_goals z_join
    all_goals z_vars
    all_goals z_ptr
    all_goals (try s_share)
    all_goals first
      | with_reducible assumption
      | s_first
      | s_loops
      | s_nums
      | skip
go_spec Scratch.normalizeCount.correct
end fencgo
