import Go2Lean
import Zstd.TCB.Short
/-! Tactics for the conditions that `vcgen` makes, which all packages use. -/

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

open Lean in
/-- What `e` uses that is not in `base`, as the lemmas are that a tactic makes on the way: `ds` and then these, each after those that it uses itself. -/
partial def made (base : Environment) (e : Expr) (ds : Array (Name × Declaration)) : CoreM (Array (Name × Declaration)) := do
  -- Lean can log an error, leave a gap in the place of a part, and go on. In `z_all` nobody would see what it logged.
  if e.hasSorry then throwError "Lean gave up on a part:{(← Core.getMessageLog).toList.map (·.data)}"
  e.getUsedConstants.foldlM (init := ds) fun ds n => do
    if base.contains n || ds.any (·.1 == n) then return ds
    let (d, v) ← match (← getEnv).find? n with
      | some (.thmInfo i) => pure (Declaration.thmDecl { i with }, i.value)
      | some (.defnInfo i) => pure (Declaration.defnDecl { i with }, i.value)
      | _ => throwError "z_all: {n} is not a theorem or a definition"
    return (← made base v ds).push (n, d)

open Lean Elab Tactic Meta in
/-- `z_all tac` proves each condition with `tac`, on all cores, as a theorem of its own, and forgets all else that `tac` made, which keeps the
memory for hundreds of conditions small. It shows what `tac` leaves, and then fails. -/
elab "z_all " t:tacticSeq : tactic => do
  let base ← getEnv
  let one (g : MVarId) : TacticM (Except (Array MessageData) (Closure.MkValueTypeClosureResult × Array (Name × Declaration))) := g.withContext do
    let left ← try withoutRecover <| withEnableInfoTree false (evalTacticAt t g)
      catch e => return .error #[← addMessageContextFull m!"failed: {← g.getTag}\n{e.toMessageData}"]
    unless left.isEmpty do return .error (← left.toArray.mapM fun h => h.withContext do addMessageContextFull m!"open: {← h.getTag}\n{h}")
    let pf ← instantiateMVars (mkMVar g)
    if pf.hasExprMVar then return .error #[← addMessageContextFull m!"unfinished: {← g.getTag}"]
    let r ← Closure.mkValueTypeClosure (← instantiateMVars (← g.getType)) pf false
    -- `omega` writes equal parts again and again: kept once each, a proof is a tenth of the size.
    try return .ok (ShareCommon.shareCommon' (r, ← made base r.value #[])) catch e => return .error #[m!"unfinished: {← g.getTag}\n{e.toMessageData}"]
  let start (g : MVarId) : TacticM (Task (Except Exception _)) := do
    let a : TermElabM _ := one g (← read) |>.run' (← get)
    let a : MetaM _ := a.run' (← readThe Term.Context) (← getThe Term.State)
    let a : CoreM _ := a.run' (← readThe Meta.Context) (← getThe Meta.State)
    EIO.asTask ((← Core.wrapAsync (fun () => a) none) ())
  let mut todo ← getGoals
  let mut running : List (MVarId × Task _) := []
  let mut bad : Nat := 0
  while !todo.isEmpty || !running.isEmpty do
    -- More than 8 at a time would add up in memory.
    while running.length < 8 && !todo.isEmpty do
      running := running ++ [(todo.head!, ← start todo.head!)]
      todo := todo.tail!
    let (g, task) :: rest := running | break
    running := rest
    match ← IO.wait task with
    | .error e => logException e; bad := bad + 1
    | .ok (.error ms) => ms.forM fun m => logError m
                         bad := bad + 1
    | .ok (.ok (r, ds)) =>
      for (n, d) in ds do
        unless (← getEnv).contains n do addDecl d
      g.assign (mkAppN (mkConst (← mkAuxLemma (cache := false) r.levelParams.toList r.type r.value) r.levelArgs.toList) r.exprArgs)
  -- So a condition that is left is an error here too, and never a gap that only a message shows.
  unless bad == 0 do throwError "z_all: {bad} conditions are not proved"
  setGoals []

open Lean Elab Tactic Meta in
/-- `z_one tac` proves one condition as a theorem of its own, and forgets all else that `tac` made. Inside `z_all`, it does so for each part of a
condition that falls apart into many. It fails if `tac` leaves something. -/
elab "z_one " t:tacticSeq : tactic => do
  let g :: gs := (← getGoals) | throwError "no goals"
  let m ← getThe Meta.State
  let left ← withEnableInfoTree false (evalTacticAt t g)
  unless left.isEmpty do throwError "open: {goalsToMessageData left}"
  let e ← g.withContext do mkAuxTheorem (← instantiateMVars (← g.getType)) (← instantiateMVars (mkMVar g))
  set m
  g.assign e
  setGoals gs

open Lean Elab Tactic Meta in
/-- `subst_vars`, but only for what says `x = e` or `e = x` of a variable, as it stands or by one definition. `subst_vars` computes both sides of each equation in the context first, to see if that
gives a variable, which took most of the time in some proofs. -/
elab "z_subst" : tactic => do
  repeat
    let done ← withMainContext do
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        let some (_, a, b) := t.eq? <|> ((← unfoldDefinition? t).bind (·.headBeta.eq?)) | continue
        -- A `let` is no variable: to put something in its place would lose what it stands for.
        let free (e : Expr) : MetaM Bool := do if e.isFVar then return !(← e.fvarId!.getDecl).isLet else return false
        unless (← free a) || (← free b) do continue
        if let some (_, g) ← substCore? (← getMainGoal) d.fvarId (symm := ← free b) (tryToSkip := true) then
          replaceMainGoal [g]
          return false
      return true
    if done then return

/-- Undo the pairs that `vcgen` leaves, and name the values behind the pointers. -/
macro "z_ptr" : tactic => `(tactic| (
  (try dsimp only at *) <;> (try z_subst) <;>
  (try simp only [Option.getD_some, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and, and_true] at *) <;> (try z_subst) <;>
  (try simp only [Std.WP.Variant.evalsTo_ofMeasure, Std.WP.Assertion.NondetFun.evalsTo_pure, Std.WP.Variant.evalsBelow_ofMeasure_nat, Lean.Order.meet_prop_eq_and,
    Lean.Order.CompleteLattice.ofProp_prop_eq, true_implies, false_implies, true_and, and_true, Classical.not_not, ne_eq, not_true_eq_false,
    Bool.false_and, Bool.false_eq_true, not_false_eq_true] at *) <;>
  z_ands))
/-- A condition for a function with a pointer receiver `b`: the cases of `b`, the first of which can't happen. -/
macro "s_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip))
/-- The same for a function that writes through `b`, whose local definitions are opened first. -/
macro "w_ptr" b:ident : tactic => `(tactic| (
  z_dead
  all_goals go_zeta
  all_goals rcases $b:ident with _ | $b:ident
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *))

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
