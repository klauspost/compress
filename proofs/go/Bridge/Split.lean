import Bridge.Tac
/-! More tactics for what `vcgen +jp` leaves: alternatives, and facts by their form. -/
open Lean Elab Tactic Meta in
/-- Take apart each `a ∨ b`, `∃ x, p` and `a ∧ b` of the context. -/
elab "z_cases" : tactic => do
  for _ in [0:300] do
    let mut done := true
    for g in ← getGoals do
      let h ← g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Exists 2 then return some d.fvarId
        return none
      if let some h := h then
        done := false
        let r ← g.cases h
        let gs := (← getGoals).filter (· != g)
        setGoals (r.toList.map (·.mvarId) ++ gs)
    if done then return

open Lean Elab Tactic Meta in
/-- `z_get c h` gives the name `h` to the first hypothesis that `c` makes. -/
elab "z_get " c:ident n:ident : tactic => do
  let cn ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo c
  let f ← withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isAppOf cn then return d.fvarId
    throwError "z_get: no {cn}"
  liftMetaTactic fun g => return [← g.rename f n.getId]

open Lean Elab Tactic Meta in
/-- `z_add t` adds `t h` for each hypothesis `h` that `t` takes. -/
elab "z_add " t:term : tactic => withMainContext do
  let mut new := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let s ← saveState
    try
      let f ← elabTerm t none
      let e ← mkAppM' f #[d.toExpr]
      let ty ← instantiateMVars (← inferType e)
      if ty.hasExprMVar then s.restore else new := new.push (← instantiateMVars e, ty)
    catch _ => s.restore
  for (e, ty) in new do
    liftMetaTactic fun g => do
      let g ← g.assert `h ty e
      return [(← g.intro1).2]

open Lean Elab Tactic Meta in
/-- Leave out each `a ∨ b` and `a → b` of the context, on which `omega` would split. -/
elab "z_noors" : tactic => liftMetaTactic fun g => g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.filterMap id do
    let ty ← instantiateMVars d.type
    if !d.isImplementationDetail && (ty.isAppOfArity ``Or 2 || ty.isArrow || ty.isAppOf ``ite) then g ← g.tryClear d.fvarId
  return [g]

open Lean Meta in
/-- What `omega` would take as the variables of `e`. -/
partial def numAtoms (e : Expr) (s : Std.HashSet Expr := {}) : Std.HashSet Expr :=
  let e := e.consumeMData
  let a := e.getAppArgs
  match e.getAppFn.constName? with
  | some n =>
    if n == ``OfNat.ofNat then s
    else if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne, ``And, ``Iff, ``Min.min, ``Max.max].contains n && a.size ≥ 2 then
      numAtoms a.back! (numAtoms a[a.size - 2]! s)
    else if [``Not, ``Neg.neg, ``Nat.cast, ``Int.toNat].contains n && a.size ≥ 1 then numAtoms a.back! s
    else s.insert e
  | none => if e.isRawNatLit then s else s.insert e
open Lean Meta in
/-- Is `ty` about whole numbers? -/
partial def aboutNums (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  let a := ty.getAppArgs
  match ty.getAppFn.constName? with
  | some n =>
    if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne].contains n then a.size ≥ 1 && (a[0]!.isConstOf ``Int || a[0]!.isConstOf ``Nat)
    else if n == ``Not then aboutNums a[0]! else if n == ``And then aboutNums a[0]! || aboutNums a[1]! else false
  | none => false
open Lean Elab Tactic Meta in
/-- `omega` with what the context says of the numbers in the goal: first the facts that share a number with it, then also those that share one with these. In a long context
this is much faster. If that isn't enough, it takes all facts, but for the alternatives. -/
elab "z_omega" : tactic => do
  let g0 ← getMainGoal
  let s ← saveState
  let done ← g0.withContext do
    if (← instantiateMVars (← g0.getType)).hasExprMVar then return false
    let old := (← getLCtx).decls.size
    let some g ← g0.falseOrByContra | return true
    g.withContext do
      let mut core := #[]
      let mut atoms : Std.HashSet Expr := {}
      let mut facts := #[]
      for d in (← getLCtx).decls.toArray.filterMap id do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        unless aboutNums ty do continue
        let xs := numAtoms ty
        if d.index ≥ old then
          core := core.push d.toExpr
          atoms := xs.fold (·.insert ·) atoms
        else if (ty.find? (·.isAppOf ``ite)).isNone then facts := facts.push (d.toExpr, xs)
      if core.isEmpty then return false
      for _ in [0:3] do
        let (near, far) := facts.partition (·.2.any atoms.contains)
        if near.isEmpty then return false
        facts := far
        for (e, xs) in near do
          core := core.push e
          atoms := xs.fold (·.insert ·) atoms
        try
          let g' ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
          Lean.Elab.Tactic.Omega.omega core.toList g'.mvarId!
          g.assign (← mkAuxTheorem (← g.getType) (← instantiateMVars g') (zetaDelta := true))
          return true
        catch _ => pure ()
      return false
  if done then replaceMainGoal [] else
    s.restore
    evalTactic (← `(tactic| (z_noors; omega)))
