import Lean
/-! A tactic for proofs that go forward, one call of Go after the other. -/
open Lean Elab Tactic Meta in
/-- `z_get h := f` gives the name `h` to what `f` says, with hypotheses of the context for what `f` needs, in its order. It fails if one is missing. -/
elab "z_get " n:ident " := " f:term : tactic => withMainContext do
  let e ← withoutRecover <| elabTerm f none
  let (ms, _, _) ← forallMetaTelescope (← inferType e)
  for m in ms do
    let m := m.mvarId!
    unless ← m.isAssigned do
      if ← isProp (← instantiateMVars (← m.getType)) then withReducible m.assumption
  let r ← instantiateMVars (mkAppN e ms)
  if r.hasExprMVar then throwError "z_get: {f} is not about this context"
  let ty ← instantiateMVars (← inferType r)
  liftMetaTactic fun g => do
    let (_, g) ← (← g.assert n.getId ty r).intro n.getId
    return [g]
