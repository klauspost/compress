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
/-- Whether `t`, behind the binders `xs`, says that a run of `code` from `pre` ends in `post`, for every kind of it, and assumes nothing but what the machine may touch,
where the stack is and, for xxhash, where the constants are. `off` is how far the arguments are from the stack pointer. -/
def isRun (a : Name) (names : List Name) (off : Nat) (xs : Array Expr) (t : Expr) : MetaM Bool := do
  let (pre :: rd :: wr :: post :: code :: more) := names | return false
  unless t.isAppOfArity `Zstd.Asm.VRun 10 do return false
  let as := t.getAppArgs; let v := as[9]!
  let .const st _ ← Meta.inferType v | return false
  let get (f : Name) (s : Expr) := mkApp (mkConst (st ++ f)) s
  let sp (s : Expr) := if a == `Zstd.AMD64 then mkApp (get `gpr s) (mkConst `VG.X86_64.Reg.rsp) else get `sp s
  let hs ← (← xs.filterM Meta.isProof).mapM Meta.inferType; let vars ← xs.filterM fun x => return !(← Meta.isProof x)
  -- Each kind of a value has one, but for the machine, which `hs` limits.
  let types := [`Bool, `Zstd.Huff.Z, `Zstd.Dec.Fills, `Zstd.Copy.Slack, `Zstd.Sync.Kind, `VG.Addr, st, pre.getPrefix ++ `Given]
  unless ← vars.allM fun x => return types.any (← Meta.inferType x).isConstOf do return false
  -- `pre` is of all these values, or of a name, and `rd` and `wr` don't speak of the machine.
  let plain (e : Expr) := e.isFVar && e != v || !e.hasFVar || e.isAppOfArity `Zstd.AMD64.kind 1 && e.appArg!.isFVar
  let is (e : Expr) (l : Expr) (r : Name) := e.isAppOfArity ``Eq 3 && e.getArg! 1 == l && (e.getArg! 2).isAppOf r && (e.getArg! 2).getAppArgs.all plain
  let some h := hs[0]? | return false
  unless h.isAppOf pre && h.appArg! == get `mem v && h.appFn!.getAppArgs.all plain do return false
  unless hs.size == 4 + more.length && is hs[1]! (get `rd v) rd && is hs[2]! (get `wr v) wr do return false
  let e := hs[3]!
  unless e.isAppOfArity ``Eq 3 && (e.getArg! 1).isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 2).isAppOfArity ``BitVec.toNat 2 && (e.getArg! 2).appArg!.isFVar do return false
  let s := (e.getArg! 1).getArg! 4
  unless s.isAppOfArity ``BitVec.toNat 2 && s.appArg! == sp v && ((e.getArg! 1).getArg! 5).nat? == some off do return false
  for (m, i) in more.zipIdx do unless is hs[4 + i]! (mkApp (get `syms v) (mkStrLit "primes")) m do return false
  let c := as[6]!
  unless as[4]! == mkConst (a ++ `vexec) && as[5]! == mkConst (st.getPrefix ++ `eval) && c.isAppOf code && c.getAppArgs.all (·.isFVar) && c.getAppArgs.toList.eraseDups.length == c.getAppNumArgs do return false
  unless as[8]!.isApp && as[8]!.appFn! == c && as[8]!.appArg!.constName?.any (·.getString! == "entry") do return false
  Meta.lambdaTelescope as[7]! fun us q => do
    unless us.size == 1 && q.isAppOfArity ``And 2 do return false
    let u := us[0]!; let p := q.getArg! 0; let k := q.getArg! 1
    unless p.isAppOf post && p.appArg! == get `mem u && p.appFn!.appArg! == get `mem v && p.appFn!.appFn!.getAppArgs.all plain do return false
    return if a == `Zstd.AMD64 then k.isAppOfArity ``Eq 3 && k.getArg! 1 == sp u && k.getArg! 2 == sp v else k == mkApp2 (mkConst `Zstd.ARM64.Kept) v u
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
  for (n, kind, is, off, as) in claims do
    let some c := env.find? n | logError m!"there is no {n}"
    unless c matches .thmInfo _ do logError m!"{n} is not a theorem"
    let bad ← Command.liftTermElabM <| Meta.forallTelescope c.type fun xs t => do
      let spec := t == mkConst (n.getPrefix ++ `spec)
      match kind with
      | "spec" => return !(spec && xs.isEmpty)
      | "contract" => return !(spec && xs.size == 1 && (← xs.allM fun x => return (← Meta.inferType x) == mkConst (n.getPrefix ++ `IsAsm)))
      | "run" => return !(← isRun n.getPrefix is off xs t)
      | _ => return false
    if bad then logError m!"{n} states something else: {c.type}"
    let (has, s) := (axiomsOf env n).run seen
    seen := s
    unless has.all as.contains && as.all has.contains do logError m!"{n} depends on {has}, and not on {as}"
  logInfo m!"looked at {k}"
'''
def audit(mods,allowed,claims):
    """Whether every declaration of these modules uses only these axioms, and what Lean says. claims: theorem -> (what it must state, its axioms, names, a number). It must state
    'spec', the contract that go2lean wrote, 'contract', the same if the function is a run of the assembly, or 'run', the names say of what: see `isRun`. '' is anything."""
    name=lambda x:'`'+x; names=lambda xs:'['+', '.join(map(name,xs))+']'
    t='import Lean\n'+''.join(f'import {m}\n' for m in mods)+f'def mods : List Lean.Name := {names(mods)}\ndef allowed : List Lean.Name := {names(allowed)}\n'+\
      'def claims : List (Lean.Name × String × List Lean.Name × Nat × List Lean.Name) := ['+',\n'.join(f'({name(n)}, "{k}", {names(i)}, {o}, {names(a)})' for n,(k,a,i,o) in claims.items())+']\n'+LEAN
    r=subprocess.run(['lake','env','lean','--stdin'],input=t,capture_output=True,text=True); out=r.stdout+r.stderr
    n=re.search(r'looked at (\d+)',out)
    return (int(n[1]) if n and not r.returncode else 0),out
