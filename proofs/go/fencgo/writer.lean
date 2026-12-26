import fencgo.lemmasb
import Bridge.Tac
/-! fse's `bitWriter`, as its contracts say. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace fencgo
macro "w_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals go_zeta
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *))
local macro "a!" : term => `((by with_reducible assumption))
theorem bitWriter.addBits16NC.correct : bitWriter.addBits16NC.spec := by
  intro b v n
  vcgen [bitWriter.addBits16NC]
  all_goals w_ptr b
  · exact (mask_at a!).2.1
  · exact (mask_at a!).2.2
  · exact (add_of a! a! (mask_val a!)).1
  · exact (add_of a! a! (mask_val a!)).2
go_spec bitWriter.addBits16NC.correct
theorem bitWriter.addBits16ZeroNC.correct : bitWriter.addBits16ZeroNC.spec := by
  intro b v n
  vcgen [bitWriter.addBits16ZeroNC]
  all_goals w_ptr b
  · assumption
  · exact zero_add
  · exact (add_of a! a! (cut_val a! a!)).1
  · exact (add_of a! a! (cut_val a! a!)).2
go_spec bitWriter.addBits16ZeroNC.correct
theorem bitWriter.addBits16Clean.correct : bitWriter.addBits16Clean.spec := by
  intro b v n
  vcgen [bitWriter.addBits16Clean]
  all_goals w_ptr b
  all_goals have room : (b.nBits.toNat : Int) + n.toNat ≤ 64 := by omega
  · exact (add_of a! room (one_val a! a!)).1
  · exact (add_of a! room (one_val a! a!)).2
go_spec bitWriter.addBits16Clean.correct
theorem bitWriter.reset.correct : bitWriter.reset.spec := by
  intro b o
  vcgen [bitWriter.reset]
  all_goals w_ptr b
go_spec bitWriter.reset.correct
/-- The bytes that are written so far, one after another. -/
macro "w_grown" : tactic => `(tactic| (
  (try simp only [UInt8.reduceToNat])
  repeat (with_reducible refine Grown.more ?_ a! a! rfl (by decide))
  first | exact Grown.first a! a! | exact grown_zero))
theorem bitWriter.flush32.correct : bitWriter.flush32.spec := by
  intro b
  vcgen [bitWriter.flush32]
  all_goals w_ptr b
  all_goals first
    | with_reducible assumption
    | exact moved_self
    | exact Int.ofNat_le.2 (Nat.le_of_lt_succ (UInt8.lt_iff_toNat_lt.1 a!))
    | omega
    | (refine (flush32_of ?_ a! a! a!).1; w_grown)
    | exact less32 a! a!
    | (refine (flush32_of ?_ a! a! a!).2.2; w_grown)
go_spec bitWriter.flush32.correct
theorem bitWriter.flush.correct : bitWriter.flush.spec := by
  intro b
  vcgen [bitWriter.flush]
  all_goals w_ptr b
  all_goals first
    | omega
    | (refine (flush_of a! ?_ a!).1; w_grown)
    | exact and7_le _
    | (refine (flush_of a! ?_ a!).2.2; w_grown)
    | exact flush_over a! a! a! a! a! a! a! a! a! a!
go_spec bitWriter.flush.correct
theorem bitWriter.flushAlign.correct : bitWriter.flushAlign.spec := by
  intro b
  vcgen [bitWriter.flushAlign]
  all_goals w_ptr b
  all_goals first
    | with_reducible assumption
    | exact aligning_zero
    | exact Int.natCast_nonneg _
    | exact aligning_all a! a! a! a!
    | exact aligning_room a! a! a! a!
    | exact aligning_next a! a! a! a! a! a!
    | (have q := next_nat a!; have l := UInt8.lt_iff_toNat_lt.1 (a! : _ < (b.nBits + 7) >>> 3); omega)
go_spec bitWriter.flushAlign.correct
theorem bitWriter.close.correct : bitWriter.close.spec := by
  intro b
  vcgen [bitWriter.close]
  all_goals w_ptr b
  all_goals first
    | with_reducible assumption
    | exact closed_of a! a!
    | (have := added_out a!; omega)
go_spec bitWriter.close.correct
end fencgo
