import fencgo.lemmask
import encgo.close
/-! huff0's `appendHeader` writes a header that the format allows, for the weights of the table that it gets, if fse's `Compress` keeps its contract.
`main.lean` proves that it does, and `All.lean` puts the two together. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
/-- A loop over a list, which counts to its end. -/
macro "h_loop" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact encgo.up_low a! a!
  | with_reducible exact encgo.up_high a! a!
  | with_reducible exact encgo.up_less a! a!
  | with_reducible exact Option.some_ne_none _)
theorem Scratch.Histogram.correct : Scratch.Histogram.spec := by
  intro s
  vcgen [Scratch.Histogram]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | c_num | trace_state
go_spec Scratch.Histogram.correct
theorem Scratch.HistogramFinished.correct : Scratch.HistogramFinished.spec := by
  intro s m c
  vcgen [Scratch.HistogramFinished]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | with_reducible assumption | with_reducible exact Option.some_ne_none _ | exact finished_of
go_spec Scratch.HistogramFinished.correct
theorem Scratch.SetHistogram.correct : Scratch.SetHistogram.spec := by
  intro s h
  vcgen [Scratch.SetHistogram]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try subst_vars
  all_goals first
    | h_loop
    | exact ⟨Int.ofNat.inj (by with_reducible assumption : (Scratch.count _ |>.data.size : Int) = 256), fun k hk => absurd hk (Nat.not_lt_zero k), rfl⟩
    | with_reducible exact holding.lt a! a! a! a! a!
    | with_reducible exact holding.next a! a! a! a! a!
    | with_reducible exact holding.done a! a! a! a! a!
    | c_num
    | trace_state
go_spec Scratch.SetHistogram.correct
theorem front.correct : front.spec := by
  intro w n
  vcgen [front]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try subst_vars
  all_goals first
    | c_num
    | (have := n.toNat_lt; rw [Bridge.conv8_i]; omega)
    | (intro k hk; have := (show ∀ k : Nat, k < _ → _ = _ by assumption) k hk; rw [this]; congr 1; exact Nat.zero_add k)
    | trace_state
go_spec front.correct
theorem huffScratch.setWeights.correct : huffScratch.setWeights.spec := by
  intro s h
  vcgen [huffScratch.setWeights]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try subst_vars
  all_goals first
    | h_loop
    | exact ⟨rfl, fun k => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | with_reducible exact restoring.lt a! a! a! a! a! a!
    | with_reducible exact restoring.next a! a! a! a! a!
    | with_reducible exact restoring.done a! a! a! a!
    | c_num
    | trace_state
go_spec huffScratch.setWeights.correct
set_option maxHeartbeats 2000000 in
theorem huffTable.appendHeader'.of (compress : Compress.spec) : huffTable.appendHeader'.spec := by
  intro c dst s l n
  vcgen [huffTable.appendHeader', compress]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals try subst_vars
    all_goals try simp only [Option.getD_some] at *
    all_goals (try have A := back_able a! a! a! a! a! a!)
    all_goals (try have O := back_others a! a! a!)
    all_goals (try have W := back_weighed a! a! a!)
    all_goals first
      | h_loop
      | exact rfl
      | with_reducible exact converts_start a! a!
      | with_reducible exact converts_next a! a! a! a! a! a!
      | with_reducible exact (able.some a!).1
      | with_reducible exact (able.some a!).2.1
      | with_reducible exact (able.some a!).2.2.2
      | with_reducible exact pos_u8 _
      | with_reducible exact pos_u16 _
      | with_reducible exact at_bits a! a! a!
      | with_reducible exact (bits_count a! a!).1
      | with_reducible exact (bits_count a! a!).2.1
      | with_reducible exact (bits_count a! a!).2.2
      | with_reducible exact emptied_start a!
      | with_reducible exact emptied_next a! a! a! a! a!
      | with_reducible exact weighed_start
      | with_reducible exact others.refl
      | with_reducible exact others.weights a!
      | with_reducible exact tallied.size a!
      | with_reducible exact tallied.lt a! a!
      | with_reducible exact emptied.lt a! a!
      | with_reducible exact absurd a! no_header
      | with_reducible exact tallied_start a! a! a!
      | with_reducible exact at_code a! a!
      | with_reducible exact code_lt a! a! a!
      | with_reducible exact hist_lt a! a! a! a! a!
      | with_reducible exact (code_count a!).1
      | with_reducible exact (code_count a!).2
      | with_reducible exact weighed_next a! a! a! a! a! a!
      | with_reducible exact tallied_next a! a! a! a! (able.size a!) a! a! a! a! a!
      | with_reducible exact able_set a! a!
      | with_reducible exact topped_start
      | with_reducible exact topped_none a! a! a! a!
      | with_reducible exact topped_more a! a! a! a! a!
      | with_reducible exact topped_less a! a! a! a! a!
      | with_reducible exact gathered_of a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact (size_le a!).1
      | with_reducible exact (size_le a!).2
      | with_reducible exact grow a!
      | with_reducible exact grow_by a! a! a!
      | with_reducible exact packed.grow a! a!
      | with_reducible exact too_many a! a!
      | exact own_error
      | with_reducible exact headed_fse a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact at_weight a! _
      | with_reducible exact packed_start a! a! a! a!
      | with_reducible exact packed_next a! a! a! a! (able.some a!).2.2.2 a! a! a! a! a! a! a! a!
      | with_reducible exact headed_raw a! a! a! a! (able.some a!).2.2.2 a! a! a! a! a!
      | with_reducible exact (at_pair a! a! a!).1
      | with_reducible exact (at_pair a! a! a!).2
      | with_reducible exact (pair_count a! a!).1
      | with_reducible exact (pair_count a! a!).2.1
      | with_reducible exact (pair_count a! a!).2.2
      | decide
      | c_num
      | skip
end fencgo
