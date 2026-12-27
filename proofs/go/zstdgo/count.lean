import zstdgo.lemmasn
/-! The tactics for the two `readNCount`, zstd's and fse's. -/
open Go2Lean Std.WP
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
open Lean Elab Tactic Meta in
/-- Where `taken` holds, given by its name, it says all that is needed: forget which way each path before it went. A path is before it if it has no
variable that is newer, because the order of the hypotheses changes. That the loop gets on, and has not returned, comes from the first place where paths
meet, or from what is said of the variables that get smaller, so there keep that. -/
elab "z_past " f:ident : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo f
  liftMetaTactic fun g => g.withContext do
    let c ← getLCtx
    let newest (e : Expr) : Nat := (collectFVars {} e).fvarIds.foldl (fun n v => max n ((c.find? v).elim 0 (·.index))) 0
    let mut ors := #[]; let mut last := none
    for d in c do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      let has := (ty.find? (·.isConstOf n)).isSome
      if has then last := some (max (newest ty) (last.getD 0))
      if ty.isAppOfArity ``Or 2 && (ty.find? (·.isConstOf ``Exists)).isSome then ors := ors.push (newest ty, has, d.fvarId)
    let some m := last | return [g]
    let ty ← instantiateMVars (← g.getType)
    let keep := (ty.find? fun e => e.isConst && e.constName!.getPrefix == ``Std.WP.Variant).isSome || ty.isAppOfArity ``Eq 3 && ty.appArg!.isAppOf ``Option.none
    let vars := if ty.isAppOfArity ``LT.lt 4 && ty.getAppArgs[0]!.isConstOf ``Nat then (collectFVars {} ty).fvarIds else #[]
    let first := ors.foldl (fun n o => min n o.1) m
    return [← ors.foldrM (init := g) fun (k, has, h) g => do
      let ty ← instantiateMVars (← h.getType)
      if k > m || k == m && has || keep && k == first || ty.hasAnyFVar vars.contains then pure g else g.tryClear h]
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
/-- What the bounds of a count give. `z_vars` brings some of them. -/
macro "z_count" : tactic => `(tactic| (z_use use_word; z_got; z_use use_low; z_use use_high; z_use use_high'; z_use use_step; z_ands; z_use use_halve; z_ands))
macro "z_atom" : tactic => `(tactic| first
  | with_reducible assumption
  | (refine use_filled (by assumption) (by assumption) ?_ ?_ ?_ ?_ ?_ <;> first | with_reducible assumption | z_omega | (z_noors; z_num <;> split <;> omega) | (simp; done))
  | (with_reducible refine filled_zero ?_; omega)
  | (with_reducible refine valid_of_filled (by assumption) ?_ ?_ (by assumption) <;> omega)
  | (with_reducible refine valid_of_filled (by assumption) ?_ ?_ rfl <;> omega)
  | z_omega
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
       | z_omega
       | omega
       | (intro _; omega)
       | (split <;> z_omega)))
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
theorem index_low (c : UInt16) : 0 ≤ (conv (c &&& 255) : Int64).toInt := by rw [index_ff]; omega
theorem index_lt {a : Slice Int16} {n : UInt16} {tot : Int32} (h : filled a n tot) (c : UInt16) : (conv (c &&& 255) : Int64).toInt < a.data.size := by rw [index_ff, h.1]; omega
theorem some_ne {α : Type _} (x : α) : ¬ some x = none := nofun
/-- What needs no facts about the numbers, before `z_facts` looks for them. -/
macro "z_easy" : tactic => `(tactic| first | with_reducible assumption | with_reducible exact some_ne _ | with_reducible exact index_low _ | with_reducible exact index_lt (by assumption) _)
end zstdgo
