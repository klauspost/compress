import encgo.close
import zstdgo.count
/-! zstd's `normalizeCount2` gives each symbol that is used a probability, and they add up to the size of the table. It never fails. -/
open Go2Lean Std.WP Bridge Bridge.Sharing
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
theorem headCount.correct : headCount.spec := by
  intro a n
  vcgen [headCount]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | c_num
    | (refine ⟨by c_num, fun k hk => ?_⟩; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
go_spec headCount.correct
set_option Elab.async false
set_option maxErrors 1000
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem fseEncoder.normalizeCount2.correct : fseEncoder.normalizeCount2.spec := by
  intro s n
  vcgen +jp [fseEncoder.normalizeCount2]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals z_ret
    all_goals z_join
    all_goals (try z_some)
    all_goals (try simp only [uncounted, tells, rare, second, rest1, rounds, turns, shared, Option.getD_some] at *)
    all_goals z_join
    all_goals z_ptr
    all_goals (
      z_get encgo.tally T
      obtain ⟨T, Z, P⟩ := T
      have HA := int_of P
      z_add (size_of Z))
    all_goals (try s_facts)
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | s_loops
      | with_reducible exact up_low a! a!
      | with_reducible exact up_high a! a!
      | with_reducible exact up_less a! a!
      | exact ⟨_, rfl, by omega⟩
      | exact ⟨_, rfl, rfl⟩
      | (have := T.nums; c_num)
      | skip
go_spec fseEncoder.normalizeCount2.correct
end encgo
