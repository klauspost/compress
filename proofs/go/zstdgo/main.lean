import zstdgo.lemmas
open Go2Lean Std.WP
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace zstdgo

/-- Undo the pairs that `vcgen` leaves, and name the values behind the pointers. -/
macro "z_ptr" : tactic => `(tactic| (
  (try dsimp only at *) <;> (try subst_vars) <;>
  (try simp only [Option.getD_some, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and, and_true] at *) <;> (try subst_vars) <;>
  (try simp only [Std.WP.Variant.evalsTo_ofMeasure, Std.WP.Assertion.NondetFun.evalsTo_pure, Std.WP.Variant.evalsBelow_ofMeasure_nat, Lean.Order.meet_prop_eq_and,
    Lean.Order.CompleteLattice.ofProp_prop_eq, true_implies, false_implies, true_and, and_true, Classical.not_not, ne_eq, not_true_eq_false,
    Bool.false_and, Bool.false_eq_true, not_false_eq_true] at *) <;>
  z_ands))
/-- There was no return: open what the loops say in that case. -/
macro "z_ret" : tactic => `(tactic| (
  z_use ret_none <;> z_use ret_some <;> (try subst_vars) <;>
  (try simp only [eq_self, true_implies, forall_const, reduceCtorEq, false_implies, implies_true, true_and, and_true] at *) <;> (try subst_vars) <;>
  (try simp only [eq_self, true_implies, forall_const, reduceCtorEq, false_implies, implies_true, true_and, and_true] at *) <;> z_ands))
/-- Comparisons and arithmetic of Go's integers, as numbers. -/
macro "z_num" : tactic => `(tactic| (
  (try simp only [Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le, UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
    Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, UInt16.toNat_add, UInt64.toNat_add, and7, shr3, conv_shr3, index_ff, index_u8, index_t, conv_u8, sub_conv, maxTableSymbol.size_eq, conv_uint32_uint16, and3,
    Int64.toInt_sub, Slice.size_eq, Slice.toInt_len, natCast_eq_cast, Nat.reduceMod, Nat.reducePow, Int.reducePow, UInt16.reduceToNat, UInt64.reduceToNat, UInt32.reduceToNat, UInt8.reduceToNat,
    Int64.reduceToInt, Int32.reduceToInt, Int.not_lt, Int.not_le, Nat.not_lt, Nat.not_le, not_or] at *) <;>
  go_bounds <;>
  (try simp (disch := omega) only [bmod_of_range, bmod_of_range'] at *) <;>
  z_ands))
macro "z_facts" : tactic => `(tactic| (
  z_ors; z_ands
  z_init; z_use run_succ; z_ands; z_use use_run; z_ands; z_use use_left; z_ands; z_use use_left; z_ands
  z_use use_nb; z_use use_size; z_use use_gap; (try simp (disch := omega) only [sub_gap])
  z_use use_short; z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
macro "z_atom" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine use_filled (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ <;> first | with_reducible assumption | (z_noors; omega) | (z_noors; z_num <;> split <;> omega) | (simp; done))
  | (with_reducible refine filled_zero ?_; omega)
  | (with_reducible refine valid_of_filled (by assumption) ?_ ?_ (by assumption) <;> omega)
  | (with_reducible refine valid_of_filled (by assumption) ?_ ?_ rfl <;> omega)
  | (z_noors; omega)
  | (z_split; omega)
  | omega)

macro "z_close" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible assumption
    | (refine run_refl ?_ ?_ ?_ ?_ ?_ <;> z_atom)
    | (with_reducible apply Or.inr; (repeat' with_reducible apply And.intro) <;> z_atom)
    | (with_reducible apply Or.inl; omega)
    | z_atom
    | (intro h; cases h; done)
    | (intro h; exact absurd h (by assumption))
    | (intro _; z_atom)
    | skip))

set_option Elab.async false
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
/-- By induction on the measure: for less than 4 bytes, `readNCount` calls itself once, on a copy of 4 bytes. -/
theorem fseDecoder.readNCount.correct_below (bound : Nat) : fseDecoder.readNCount.specBelow bound := by
  induction bound with
  | zero => intros; omega
  | succ bound ih =>
    intro s b t below
    rw [fseDecoder.readNCount]
    vcgen [ih]
    all_goals z_one
      go_zeta
      all_goals z_dead
      all_goals z_ptr
      all_goals z_ret
      all_goals first
        | (z_copy
           z_num
           z_use use_moved; z_use use_conv; z_ands
           (try simp only [zeros_size] at *)
           first | with_reducible assumption | (z_noors; omega))
        | (z_bits
           z_use use_moved
           have hT := maxSymbol_le t (by omega)
           z_num
           all_goals z_use use_long
           all_goals z_facts
           all_goals first | exact absurd True.intro (by with_reducible assumption) | (exfalso; z_noors; omega) | z_close)

theorem fseDecoder.readNCount.correct : fseDecoder.readNCount.spec := fun s b t =>
  fseDecoder.readNCount.correct_below (fseDecoder.readNCount.measure s b t + 1) s b t (Nat.lt_succ_self _)
go_spec fseDecoder.readNCount.correct
end zstdgo
