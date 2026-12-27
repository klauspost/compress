import fencgo.lemmash
import encgo.close
import zstdgo.count
/-! fse's `normalizeCount` gives each symbol that is used a probability, and they add up to the size of the table. -/
open Go2Lean Std.WP Bridge Bridge.Sharing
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
    | (refine ⟨by c_num, fun k hk => ?_⟩; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
go_spec headCount.correct
theorem byteReader.remain.correct : byteReader.remain.spec := by
  intro b
  vcgen [byteReader.remain]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (have := len_sub a! a!; simp only [Go2Lean.natCast_eq_cast] at *; exact this)
go_spec byteReader.remain.correct
set_option hygiene false in
/-- What `T : tally d` says, for the lemmas of `ShareNums.lean`. -/
macro "f_tally" : tactic => `(tactic| (
  z_get fencgo.tally H
  have T := H
  obtain ⟨T, Z, P, -⟩ := T
  (try simp only [vals_is P] at *)
  (try subst_vars)
  have HA := of_vals P
  z_add (size_of Z)))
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
    all_goals (try z_some)
    all_goals (try simp only [uncounted, tells, rare, second, rest1, rounds, turns, shared, Option.getD_some] at *)
    all_goals z_join
    all_goals z_ptr
    all_goals f_tally
    all_goals (try s_facts)
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | s_loops
      | with_reducible exact encgo.up_low a! a!
      | with_reducible exact encgo.up_high a! a!
      | with_reducible exact encgo.up_less a! a!
      | exact ⟨_, rfl, by omega⟩
      | exact ⟨_, rfl, rfl⟩
      | (have := T.nums; c_num)
      | exact P.1
      | exact P.2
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
    all_goals z_join
    all_goals (try z_some)
    all_goals (try simp only [first1, tells, uncounted, shared, Option.getD_some] at *)
    all_goals z_join
    all_goals z_vars
    all_goals z_ptr
    all_goals f_tally
    all_goals (try s_share)
    all_goals first
      | with_reducible assumption
      | with_reducible contradiction
      | s_first
      | s_loops
      | with_reducible exact encgo.up_low a! a!
      | with_reducible exact encgo.up_high a! a!
      | with_reducible exact encgo.up_less a! a!
      | exact ⟨_, rfl, rfl⟩
      | exact ⟨_, rfl, a!⟩
      | exact ⟨_, rfl, Eq.trans a! a!⟩
      | (rw [rtbTable.size_eq]; exact (share_index a! a!).2)
      | (have := T.nums; c_num)
      | exact P.1
      | exact P.2
      | with_reducible exact tally.norm H a!
      | exact fun _ => a!
      | skip
go_spec Scratch.normalizeCount.correct
end fencgo
