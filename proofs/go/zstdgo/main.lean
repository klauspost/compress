import zstdgo.lemmas
open Go2Lean Std.WP
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace zstdgo

open Lean in
/-- Whether `e` says what a variable is. -/
def says (e : Expr) : Bool := (e.find? fun e => e.isAppOfArity ``Eq 3 && e.appFn!.appArg!.isFVar && !e.appArg!.isAppOf ``Option.none).isSome
open Lean Meta in
/-- Take apart what `vcgen` says where two paths meet: each `∃`, each `∧`, and each `∨` that has an `∃`, into a goal for each side. With `vars`,
each `∨` that says on both sides what a variable is, instead. -/
partial def joined (vars : Bool) (g : MVarId) : MetaM (List MVarId) := do
  let h ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``And 2 || (ty.isAppOfArity ``Or 2 && (if vars then ty.getAppArgs.all says else (ty.find? (·.isConstOf ``Exists)).isSome)) then return some d.fvarId
    return none
  let some h := h | return [g]
  return (← (← g.cases h).toList.mapM fun s => joined vars s.mvarId).flatten
open Lean Elab Tactic in
elab "z_join" : tactic => liftMetaTactic (joined false)
open Lean Elab Tactic in
/-- Comes after `z_facts`, which costs the most and so runs once for both sides. -/
elab "z_vars" : tactic => liftMetaTactic (joined true)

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
/-- What the bounds of a count give. `z_vars` brings some of them. -/
macro "z_count" : tactic => `(tactic| (z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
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
    | (with_reducible refine known_of ?_ ?_ <;> omega)
    | with_reducible exact allowed_start (by assumption) (by assumption) (by assumption)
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
    vcgen +jp [ih]
    z_all
      z_dead
      all_goals go_zeta
      all_goals z_dead
      all_goals z_ptr
      all_goals z_join
      all_goals z_one
        try subst_vars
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
             all_goals z_vars
             all_goals try subst_vars
             all_goals z_count
             all_goals first | exact absurd True.intro (by with_reducible assumption) | (exfalso; z_noors; omega) | z_close)

theorem fseDecoder.readNCount.correct : fseDecoder.readNCount.spec := fun s b t =>
  fseDecoder.readNCount.correct_below (fseDecoder.readNCount.measure s b t + 1) s b t (Nat.lt_succ_self _)
go_spec fseDecoder.readNCount.correct
end zstdgo
