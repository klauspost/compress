import zstdgo.lemmasn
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
macro "z_got" : tactic => `(tactic| (z_use use_got1; z_use use_got2; z_use use_got3))
/-- All other names for the bytes of the input are the same as its first one. -/
macro "z_same" : tactic => `(tactic| (z_use use_trans; z_use use_trans))
macro "z_facts" : tactic => `(tactic| (
  z_ors; z_ands; z_same; z_use use_same
  z_init; z_use run_succ; z_ands; z_use use_run; z_ands; z_use use_left; z_ands; z_use use_left; z_ands
  z_use use_nb; z_use use_size; z_use use_gap; (try simp (disch := omega) only [sub_gap])
  z_use use_short; z_got; z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
/-- What the bounds of a count give. `z_vars` brings some of them. -/
macro "z_count" : tactic => `(tactic| (z_use use_word; z_got; z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
macro "z_atom" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine use_filled (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ <;> first | with_reducible assumption | (z_noors; omega) | (z_noors; z_num <;> split <;> omega) | (simp; done))
  | (with_reducible refine filled_zero ?_; omega)
  | (with_reducible refine valid_of_filled (by assumption) ?_ ?_ (by assumption) <;> omega)
  | (with_reducible refine valid_of_filled (by assumption) ?_ ?_ rfl <;> omega)
  | (z_noors; omega)
  | (z_split; omega)
  | omega)

/-- What the lemmas about the input ask for. -/
macro "z_side" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible rfl
  | (simp only [Int32.reduceToInt]; done)
  | with_reducible exact Bool.eq_false_of_ne_true (by assumption)
  | ((try simp only [UInt64.toNat_add, UInt16.toNat_add, and7, and31, and3, and65535, shr3, conv_uint32_uint16, sub_conv, UInt64.reduceToNat, UInt16.reduceToNat, UInt32.reduceToNat, Int32.reduceToInt, Nat.reducePow, Nat.reduceMod, true_and])
     first
       | (z_noors; omega)
       | omega
       | (intro _; omega)
       | (split <;> z_noors <;> omega)))
open Lean Elab Tactic in
/-- Try `tac` with each hypothesis about `n`, the latest first. -/
def withEach (n : Name) (tac : Term → TacticM Unit) : TacticM Unit := withMainContext do
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail || !(← instantiateMVars d.type).isAppOf n then continue
    let s ← saveState
    try tac (← Term.exprToSyntax d.toExpr); return catch _ => s.restore
  throwError "none fits"
open Lean Elab Tactic in
elab "z_win" : tactic => do
  try withEach ``window fun h => do evalTactic (← `(tactic| with_reducible first | exact win_of $h | exact win_shift2 (win_of $h) | exact win_shift16 (win_of $h)))
  catch _ => withEach ``word fun h => do evalTactic (← `(tactic| (with_reducible refine win_load $h ?_ ?_ <;> z_side)))
open Lean Elab Tactic in
/-- An error, with the reason in what the reader knows. -/
elab "z_refused" : tactic => withEach ``follows fun h => do evalTactic (← `(tactic| first
  | (with_reducible refine refused_of $h (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine refused_more $h (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible exact absurd (total_eq $h (by assumption)) (by assumption))))
macro "z_input" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact (rfl : _ = _)
  | with_reducible exact same_refl
  | with_reducible exact same_trans (by assumption) (by assumption)
  | with_reducible exact window_start (by assumption)
  | (with_reducible refine of_win (k := ?wk) ?ww ?_; case ww => z_win
     all_goals z_side)
  | (with_reducible refine follows_start' (by assumption) (by assumption) ?_ rfl; z_side)
  | (with_reducible refine follows_zero (by assumption) ?_ (by assumption) ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_ones (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_three (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_last (by assumption) (by assumption) (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine follows_number (by assumption) ?_ ?_ (k := ?qk) (b := ?qb) (buf2 := ?qbuf) (off := ?qoff) ?qw ?_ ?_ ?_ (by assumption : Got _ _ _ _) ?_ ?_ ?_ ?_ (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_; case qw => z_win
     all_goals z_side)
  | (with_reducible refine follows_moved (by assumption) ?_ ?_ ?_ <;> z_side)
  | (with_reducible refine read_of (by assumption) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> z_side)
  | with_reducible exact refused_imp (by assumption) (by assumption)
  | (with_reducible refine refused_log' (by assumption) ?_ ?_ (by assumption) <;> z_side)
  | z_refused)
/-- What the copy says about an input of less than 4 bytes. -/
macro "z_short" : tactic => `(tactic| (
  have hc := copy_is (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption)
  first
    | exact refused_short hc ((by with_reducible assumption : ¬ _ = none → refused _ _ _) (by with_reducible assumption)) (by omega)
    | exact refused_past hc (by with_reducible assumption) (by omega) (by with_reducible assumption) (by with_reducible assumption) (by omega)
    | exact read_short hc (by with_reducible assumption) (by with_reducible assumption) (by with_reducible assumption) (by omega) (by omega) (by omega)))
macro "z_close" : tactic => `(tactic| (
  repeat' with_reducible apply And.intro
  all_goals first
    | with_reducible assumption
    | z_input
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
             first | z_short | with_reducible assumption | ((try simp only [zeros_size] at *); first | with_reducible assumption | (z_noors; omega)))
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
