import Go2Lean
/-! Tactics for the conditions that `vcgen` makes, which both packages use. -/

open Lean Elab Tactic Meta in
/-- A path that returns an error says nothing of a result without one: close it if some hypothesis says that the error is `none`. Lean 4.37 puts that in the
context. Then forget the definitions that `vcgen` keeps for itself. -/
elab "z_dead" : tactic => do
  let dead ← withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some (_, a, b) := ty.eq? then
        if b.isAppOf ``Option.none && (a.isAppOf ``Go2Lean.errorf || a.isAppOf ``Go2Lean.errorsNew) then return some d.fvarId
    return none
  match dead with
  | some h =>
    let gs ← (← getMainGoal).cases h
    unless gs.isEmpty do throwError "z_dead: the error can be none"
    replaceMainGoal []
  | none => liftMetaTactic fun g => do
    let ds := (← g.getDecl).lctx.foldl (init := #[]) fun a d => if d.isImplementationDetail && d.isLet then a.push d.fvarId else a
    return [← ds.foldrM (init := g) fun h g => g.tryClear h]

open Lean Elab Tactic Meta in
/-- Take apart each `a ∧ b` of the context. -/
elab "z_ands" : tactic => do
  for _ in [0:300] do
    let done ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if (← instantiateMVars d.type).isAppOfArity ``And 2 then
          liftMetaTactic fun g => do return (← g.cases d.fvarId).toList.map (·.mvarId)
          return true
      return false
    unless done do return

open Lean Elab Tactic Meta in
/-- `z_one tac` proves one condition as a theorem of its own, and forgets all else that `tac` made, which keeps the memory for hundreds of
conditions small. It shows what `tac` leaves. -/
elab "z_one " t:tacticSeq : tactic => do
  let g ← getMainGoal
  let gs' := (← getGoals).tail!
  let m ← getThe Meta.State
  let t0 ← IO.monoMsNow
  let gs ← withEnableInfoTree false (evalTacticAt t g)
  if gs.isEmpty then
    let pf ← instantiateMVars (mkMVar g)
    let ty ← instantiateMVars (← g.getType)
    let t1 ← IO.monoMsNow
    let e ← g.withContext <| mkAuxTheorem ty pf
    if (← IO.getEnv "ZTIME").isSome then IO.eprintln s!"time {← g.getTag} tactic {t1 - t0} kernel {(← IO.monoMsNow) - t1}"
    set m
    modifyThe Core.State fun c => { c with cache := {} }
    g.assign e
  else
    for h in gs do logError m!"open: {← h.getTag}\n{h}"
    set m
    g.admit
  setGoals gs'

open Lean Elab Tactic Meta in
/-- For work on the proof: keep the goals with these names, and give up the rest. -/
elab "z_pick " ids:str : tactic => do
  let ids := ids.getString.splitOn " "
  let mut keep := #[]
  for g in ← getGoals do
    if ids.contains (← g.getTag).eraseMacroScopes.toString then keep := keep.push g else g.admit
  logInfo m!"{keep.size} goals"
  setGoals keep.toList

/-- Undo the pairs that `vcgen` leaves, and name the values behind the pointers. -/
macro "z_ptr" : tactic => `(tactic| (
  (try dsimp only at *) <;> (try subst_vars) <;>
  (try simp only [Option.getD_some, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and, and_true] at *) <;> (try subst_vars) <;>
  (try simp only [Std.WP.Variant.evalsTo_ofMeasure, Std.WP.Assertion.NondetFun.evalsTo_pure, Std.WP.Variant.evalsBelow_ofMeasure_nat, Lean.Order.meet_prop_eq_and,
    Lean.Order.CompleteLattice.ofProp_prop_eq, true_implies, false_implies, true_and, and_true, Classical.not_not, ne_eq, not_true_eq_false,
    Bool.false_and, Bool.false_eq_true, not_false_eq_true] at *) <;>
  z_ands))

open Lean Elab Tactic Meta in
/-- Replace each variable that the context says is `none`. -/
elab "z_none" : tactic => do
  for _ in [0:20] do
    let done ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let hit ← do
          if let some (_, a, b) := ty.eq? then
            if a.isFVar && b.isAppOf ``Option.none then pure (some d.toExpr) else pure none
          else match ty.not? >>= (·.eq?) with
            | some (_, a, _) =>
              if a.isAppOf ``Option.isSome && a.appArg!.isFVar then
                pure (some (← mkAppM ``Iff.mp #[← mkAppOptM ``Option.not_isSome_iff_eq_none #[none, some a.appArg!], d.toExpr]))
              else pure none
            | none => pure none
        if let some pf := hit then
          liftMetaTactic fun g => do
            let g ← g.assert `h (← inferType pf) pf
            let (h, g) ← g.intro1
            return [← subst g h]
          return true
      return false
    unless done do return

open Lean Elab Tactic Meta in
/-- `z_or c h` gives the name `h` to the alternatives in the context that speak of `c`. -/
elab "z_or " c:ident n:ident : tactic => do
  let cn ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  let f ← withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Or 2 && (ty.find? (·.isConstOf cn)).isSome then return d.fvarId
    throwError "z_or: no alternatives with {cn}"
  liftMetaTactic fun g => return [← g.rename f n.getId]
