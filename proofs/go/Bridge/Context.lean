import Go2Lean
/-! Tactics that take what a lemma needs from the context. -/
open Lean Elab Tactic Meta in
/-- `f` with each argument that is a proof from the context, in the order of `f`: what one fixes, the next must fit. Those that aren't there are left. -/
def fromContext (f : Term) (goal : Option Expr) : TacticM (Expr × Array MVarId) := do
  let e ← elabTerm f none
  let (ms, _, ty) ← forallMetaTelescope (← inferType e)
  if let some g := goal then
    unless ← withReducible (isDefEq ty g) do throwError "it is not of the form{indentExpr ty}"
  let mut left := #[]
  for m in ms do
    let m := m.mvarId!
    if ← m.isAssigned then continue
    unless ← isProp (← m.getType) do continue
    unless ← withReducible m.assumptionCore <||> tryCatchRuntimeEx m.assumptionCore fun _ => pure false do
      try m.refl catch _ => left := left.push m
  return (← instantiateMVars (mkAppN e ms), left)
open Lean Elab Tactic Meta in
/-- `z_fact x := f` proves what `f` says from the context, and calls it `x`. It fails if something isn't there. -/
elab "z_fact " x:ident " := " f:term : tactic => withMainContext do
  let (p, left) ← withoutRecover <| fromContext f none
  if left.size != 0 || p.hasExprMVar then throwError "z_fact: not in the context:{left.toList.map (·)}"
  liftMetaTactic fun g => do
    let (_, g) ← (← g.assert x.getId (← instantiateMVars (← inferType p)) p).intro1P
    return [g]
open Lean Elab Tactic Meta in
/-- `z_use f` proves the goal with `f` and the context, and leaves what isn't there. -/
elab "z_use " f:term : tactic => withMainContext do
  let g ← getMainGoal
  let (p, left) ← withoutRecover <| fromContext f (some (← g.getType))
  g.assign p
  replaceMainGoal left.toList
open Go2Lean Std.WP in
theorem of_false {α : Type} {P : Prop} {f : GoM α} {Q : α → Prop} (h : ¬ P) : ⦃P⦄ f ⦃Q⦄ := ⟨fun p => absurd p h⟩
