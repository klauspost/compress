"""Finds gaps in proofs, also in those that no theorem on the lists of the two check.py uses, and theorems that state something else."""
import re,subprocess
def warned(out):
    """What Lean says of a gap while it builds: the only trace of one in an `example`. Lake repeats it for a file that it doesn't build again."""
    return re.findall(r'^.*declaration uses .?sorry.*$',out,re.M)
LEAN='''open Lean Elab
/-- The axioms that `n` uses, directly or not. -/
partial def axiomsOf (env : Environment) (n : Name) : StateM (NameMap (Array Name)) (Array Name) := do
  if let some a := (← get).find? n then return a
  modify (·.insert n #[])
  let some c := env.find? n | return #[]
  let mut r := if c matches .axiomInfo _ then #[n] else #[]
  for m in c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do
    for a in ← axiomsOf env m do
      unless r.contains a do r := r.push a
  modify (·.insert n r)
  return r
run_cmd
  let env ← getEnv
  let mut seen : NameMap (Array Name) := {}
  let mut k := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless mods.contains m do continue
    for n in d.constNames do
      let (as, s) := (axiomsOf env n).run seen
      seen := s; k := k + 1
      for a in as do unless allowed.contains a do logError m!"{n} depends on {a}"
  -- What a file prints about its own theorems could say anything, so this asks Lean what each one states and uses.
  for (n, kind, as) in claims do
    let some c := env.find? n | logError m!"there is no {n}"
    unless c matches .thmInfo _ do logError m!"{n} is not a theorem"
    let bad ← Command.liftTermElabM <| Meta.forallTelescope c.type fun xs t => do
      let spec := t == mkConst (n.getPrefix ++ `spec)
      match kind with
      | "spec" => return !(spec && xs.isEmpty)
      | "contract" => return !(spec && xs.size == 1 && (← xs.allM fun x => return (← Meta.inferType x) == mkConst (n.getPrefix ++ `IsAsm)))
      | "run" => return !(t.getAppFn.constName?.any (·.getString! == "VRun") && t.getUsedConstants.any (·.getString!.endsWith "Post") &&
          (← xs.anyM fun x => return (← Meta.inferType x).getAppFn.constName?.any (·.getString!.endsWith "Pre")))
      | _ => return false
    if bad then logError m!"{n} states something else: {c.type}"
    let (has, s) := (axiomsOf env n).run seen
    seen := s
    unless has.all as.contains && as.all has.contains do logError m!"{n} depends on {has}, and not on {as}"
  logInfo m!"looked at {k}"
'''
def audit(mods,allowed,claims):
    """Whether every declaration of these modules uses only these axioms, and what Lean says. claims: theorem -> (what it must state, its axioms). It must state
    'spec', the contract that go2lean wrote, 'contract', the same if the function is a run of the assembly, or 'run', that a run from Pre ends in Post. '' is anything."""
    name=lambda x:'`'+x; names=lambda xs:'['+', '.join(map(name,xs))+']'
    t='import Lean\n'+''.join(f'import {m}\n' for m in mods)+f'def mods : List Lean.Name := {names(mods)}\ndef allowed : List Lean.Name := {names(allowed)}\n'+\
      'def claims : List (Lean.Name × String × List Lean.Name) := ['+',\n'.join(f'({name(n)}, "{k}", {names(a)})' for n,(k,a) in claims.items())+']\n'+LEAN
    r=subprocess.run(['lake','env','lean','--stdin'],input=t,capture_output=True,text=True); out=r.stdout+r.stderr
    n=re.search(r'looked at (\d+)',out)
    return (int(n[1]) if n and not r.returncode else 0),out
