"""Finds gaps in proofs, also in those that no theorem on the lists of the two check.py uses, and theorems that state something else."""
import re,subprocess
def warned(out):
    """What Lean says of a gap while it builds: the only trace of one in an `example`. Lake repeats it for a file that it doesn't build again."""
    return re.findall(r'^.*declaration uses .?sorry.*$',out,re.M)
LEAN='''open Lean Elab
/-- The axioms that `n` uses, directly or not. Inductive types that are declared together count as one with their constructors: Lean's `collectAxioms` forgets
what only a constructor uses (leanprover/lean4#15226). Nothing else that a proof can use goes round in a circle, so what is kept of `n` is complete. -/
partial def axiomsOf (env : Environment) (n : Name) : StateM (NameMap (Array Name)) (Array Name) := do
  let some c := env.find? n | return #[]
  let types := match c with
    | .inductInfo v => v.all
    | .ctorInfo v => match env.find? v.induct with | some (.inductInfo t) => t.all | _ => [n]
    | _ => [n]
  let key := types.headD n
  if let some a := (← get).find? key then return a
  modify (·.insert key #[])
  let all := types ++ types.flatMap fun t => match env.find? t with | some (.inductInfo v) => v.ctors | _ => []
  let mut r := if c matches .axiomInfo _ then #[n] else #[]
  for c in all.filterMap env.find? do
    for m in c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) do
      for a in ← axiomsOf env m do
        unless r.contains a do r := r.push a
  modify (·.insert key r)
  return r
/-- Whether `t`, behind the binders `xs`, says that a run of `code` from `pre` ends in `post`, for every kind of it, and assumes nothing but what the machine may touch,
where the stack is and, for xxhash, where the constants are. `off` is how far the arguments are from the stack pointer. -/
def isRun (a : Name) (names : List Name) (off : Nat) (xs : Array Expr) (t : Expr) : MetaM Bool := do
  let (pre :: rd :: wr :: post :: code :: more) := names | return false
  unless t.isAppOfArity `Zstd.Asm.VRun 10 do return false
  let as := t.getAppArgs; let v := as[9]!
  unless v.isFVar do return false
  let .const st _ ← Meta.inferType v | return false
  let get (f : Name) (s : Expr) := mkApp (mkConst (st ++ f)) s
  let sp (s : Expr) := if a == `Zstd.AMD64 then mkApp (get `gpr s) (mkConst `VG.X86_64.Reg.rsp) else get `sp s
  let hs ← (← xs.filterM Meta.isProof).mapM Meta.inferType; let vars ← xs.filterM fun x => return !(← Meta.isProof x)
  -- Each kind of a value has one, but for the machine, which `hs` limits.
  let types := [`Bool, `Zstd.Huff.Z, `Zstd.Dec.Fills, `Zstd.Copy.Slack, `Zstd.Sync.Kind, `VG.Addr, st, pre.getPrefix ++ `Given]
  unless ← vars.allM fun x => return types.any (← Meta.inferType x).isConstOf do return false
  -- What the definitions are applied to: a parameter of one name is the same variable everywhere, and another name is another variable. So no theorem is
  -- only about one value, or about two that are equal. A parameter `v` is the processor, which is fixed, or on amd64 depends on `bmi2`.
  let known ← IO.mkRef ([] : List (Name × Expr))
  let var (n : Name) (x : Expr) : MetaM Bool := do
    let l ← known.get
    known.set ((n, x) :: l)
    return x.isFVar && x != v && vars.contains x && l.all fun (m, y) => (m == n) == (y == x)
  let all (e : Expr) (args : Array Expr) : MetaM Bool := do
    let ns ← Meta.forallTelescope (← Meta.inferType e.getAppFn) fun ys _ => ys.mapM (·.fvarId!.getUserName)
    (ns.zip args).allM fun (n, x) => do
      if n == `v && x.isAppOfArity `Zstd.AMD64.kind 1 then return a == `Zstd.AMD64 && (← var `bmi2 x.appArg!)
      if n == `v && x.isConst then return (if a == `Zstd.AMD64 then [`Zstd.Asm.Arch.amd64] else [`Zstd.Asm.Arch.arm64, `Zstd.Huff.V.arm64]).any x.isConstOf
      var (if n == `self then `g else n) x
  let is (e : Expr) (l : Expr) (r : Name) : MetaM Bool := do
    return e.isAppOfArity ``Eq 3 && e.getArg! 1 == l && (e.getArg! 2).isAppOf r && (← all (e.getArg! 2) (e.getArg! 2).getAppArgs)
  let some h := hs[0]? | return false
  unless h.isAppOf pre && h.appArg! == get `mem v && (← all h h.appFn!.getAppArgs) do return false
  unless hs.size == 4 + more.length && (← is hs[1]! (get `rd v) rd) && (← is hs[2]! (get `wr v) wr) do return false
  let e := hs[3]!
  unless e.isAppOfArity ``Eq 3 && (e.getArg! 1).isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 2).isAppOfArity ``BitVec.toNat 2 && (← var `P (e.getArg! 2).appArg!) do return false
  let s := (e.getArg! 1).getArg! 4
  unless s.isAppOfArity ``BitVec.toNat 2 && s.appArg! == sp v && ((e.getArg! 1).getArg! 5).nat? == some off do return false
  for (m, i) in more.zipIdx do unless ← is hs[4 + i]! (mkApp (get `syms v) (mkStrLit "primes")) m do return false
  let c := as[6]!
  unless as[4]! == mkConst (a ++ `vexec) && as[5]! == mkConst (st.getPrefix ++ `eval) && c.isAppOf code && (← all c c.getAppArgs) do return false
  unless as[8]!.isApp && as[8]!.appFn! == c && as[8]!.appArg!.constName?.any (·.getString! == "entry") do return false
  Meta.lambdaTelescope as[7]! fun us q => do
    unless us.size == 1 && q.isAppOfArity ``And 2 do return false
    let u := us[0]!; let p := q.getArg! 0; let k := q.getArg! 1
    unless p.isAppOf post && p.appArg! == get `mem u && p.appFn!.appArg! == get `mem v && (← all p p.appFn!.appFn!.getAppArgs) do return false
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
    -- A contract looks proved to a reader, and go2lean says nothing of one that is not. Where nobody wrote one, go2lean's says only that the function doesn't panic.
    if models.contains m then for n in d.constNames do
      let .str p "spec" := n | continue
      let some v := (env.find? n).bind (·.value?) | continue
      let t := v.getForallBody
      if t.isAppOfArity `Std.WP.Triple 11 && t.getArg! 8 == mkConst ``True && (t.getArg! 9 matches .lam _ _ (.const ``True _) _) then continue
      unless match env.find? (p ++ `trusted), env.find? (p ++ `correct) with
        | some (.axiomInfo a), _ => a.type == mkConst n
        | _, some (.thmInfo t) => t.type == mkConst n
        | _, _ => false
      do logError m!"nobody proves the contract of {p}"
  -- What a file prints about its own theorems could say anything, so this asks Lean what each one states and uses.
  for (n, kind, is, off, as) in claims do
    let some c := env.find? n | logError m!"there is no {n}"
    unless c matches .thmInfo _ do logError m!"{n} is not a theorem"
    let bad ← Command.liftTermElabM <| Meta.forallTelescope c.type fun xs t => do
      let spec := t == mkConst (n.getPrefix ++ `spec)
      match kind with
      | "spec" => return !(spec && xs.isEmpty)
      | "contract" => return !(spec && xs.size == 1 && (← xs.allM fun x => do let a ← Meta.inferType x; return [`IsAsm, `IsCall].any fun h => a == mkConst (n.getPrefix ++ h)))
      | "is" => return !(xs.isEmpty && is.any fun x => t == mkConst x)
      | "run" => return !(← isRun n.getPrefix is off xs t)
      | _ => return false
    if bad then logError m!"{n} states something else: {c.type}"
    let (has, s) := (axiomsOf env n).run seen
    seen := s
    unless has.all as.contains && as.all has.contains do logError m!"{n} depends on {has}, and not on {as}"
  logInfo m!"looked at {k}"
'''
def audit(mods,allowed,claims,models=[]):
    """Whether every declaration of these modules uses only these axioms, and what Lean says. claims: theorem -> (what it must state, its axioms, names, a number). It must state
    'spec', the contract that go2lean wrote, 'contract', the same if the function is a run of the assembly, 'is', the definition that has the one name, or 'run', the names
    say of what: see `isRun`. '' is anything. Each contract in go2lean's `models` must have a theorem `correct`, or be trusted."""
    name=lambda x:'`'+x; names=lambda xs:'['+', '.join(map(name,xs))+']'
    t='import Lean\n'+''.join(f'import {m}\n' for m in mods)+f'def mods : List Lean.Name := {names(mods)}\ndef allowed : List Lean.Name := {names(allowed)}\ndef models : List Lean.Name := {names(models)}\n'+\
      'def claims : List (Lean.Name × String × List Lean.Name × Nat × List Lean.Name) := ['+',\n'.join(f'({name(n)}, "{k}", {names(i)}, {o}, {names(a)})' for n,(k,a,i,o) in claims.items())+']\n'+LEAN
    r=subprocess.run(['lake','env','lean','--stdin'],input=t,capture_output=True,text=True); out=r.stdout+r.stderr
    n=re.search(r'looked at (\d+)',out)
    return (int(n[1]) if n and not r.returncode else 0),out
TRUST='''open Lean Elab
/-- What a definition says something with: what its type, its value and its constructors use. -/
def uses (c : ConstantInfo) : Array Name := c.type.getUsedConstants ++ (c.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) ++
  match c with | .inductInfo v => v.ctors.toArray | _ => #[]
/-- What a file outside a folder TCB can have: what Lean notes about the definitions of the file itself, or uses only for proofs or to compile, and four that are looked at below. A function in the place of
one of another file (`csimp`) is not here, because `audit` runs what these files import. Anything else could change
what the text of another file means, such as a second name for a definition (`export`), so a kind that is not here has to be read about first. -/
def known (e : Name) : Bool := privateToUserName e != `Lean.Compiler.CSimp.ext && ([`Lean.Compiler, `Lean.IR, `Lean.Linter, `Lean.Meta.Grind].any (·.isPrefixOf (privateToUserName e)) || ((toString e).splitOn "._@.Go2Lean.SimpAttr.").length > 1 ||
  [`Lean.Parser.parserExtension, `Lean.Elab.macroAttribute, `Lean.Elab.Tactic.tacticElabAttribute, `Lean.Meta.instanceExtension, `Lean.Meta.instanceExtension.moduleSummary,
   `Lean.declRangeExt, `Lean.docStringExt, `Lean.moduleDocExt, `Lean.modPkgExt, `Lean.extraModUses, `Lean.indirectModUseExt, `Lean.deprecatedModuleExt, `Lean.metaExt, `Lean.namespacesExt, `Lean.protectedExt, `Lean.exportedAxiomsExt,
   `Lean.structureExt, `Lean.projectionFnInfoExt, `Lean.auxRecExt, `Lean.noConfusionExt, `Lean.sparseCasesOnExt, `Lean.Meta.sparseCasesOnInfoExt, `Lean.Meta.Match.Extension.extension, `recExt, `reducibilityCore,
   `Lean.Elab.Structural.eqnInfoExt, `Lean.Elab.WF.eqnInfoExt, `Lean.Meta.structuralRecArgPosExt, `Lean.Elab.Term.elabAsElim, `Lean.Meta.completionBlackListExt,
   `Lean.Meta.simpExtension, `Lean.Meta.simpExtension.moduleSummary, `Lean.Meta.congrKindsExt, `Lean.backwardDefeqAttr, `Lean.defeqAttr, `internalSpecMap].contains (privateToUserName e))
/-- The classes that such a file can have instances of. If a claim uses one of these instances, it has its name. One of a coercion would leave no name behind. -/
def classes : List Name := [`Decidable, `DecidableEq, `Repr, `Inhabited, `SizeOf]
/-- What module `i` adds to `x`. -/
def entries (env : Environment) (i : Nat) {α β σ : Type} (x : ScopedEnvExtension α β σ) : Array α := (x.ext.getModuleEntries env i).map fun | .global a => a | .scoped _ a => a
run_cmd
  -- The modules are only read here, and not imported, so that nothing in them changes what this text means.
  let env ← importModules (mods.toArray.map fun m => { module := m }) {}
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if fetched.contains m.getRoot || spec.contains m || (`TCB).isPrefixOf m || (`Zstd.TCB).isPrefixOf m then continue
    let here (n : Name) := env.getModuleIdxFor? n == some i
    let bad (x : MessageData) := logError m!"changes what other files mean: {m} has {x}"
    for (e, xs) in env.header.moduleData[i]!.entries do
      unless xs.isEmpty || known e do bad m!"something of {e}"
    -- A macro or an elaborator for a syntax of another file. One for its own is right, because that is a tactic: these prove, and don't say what.
    for e in entries env i macroAttribute.ext ++ entries env i Tactic.tacticElabAttribute.ext do
      unless here e.key do bad m!"a macro or an elaborator for {e.key}"
    for e in entries env i Parser.parserExtension do
      if let .parser c n .. := e then unless c == `tactic do bad m!"new syntax for a {c}: {n}"
    for e in entries env i Meta.instanceExtension do
      let some n := e.globalName? | bad m!"an instance without a name"
      unless here n do bad m!"an instance of another file: {n}"
      let some c := (env.find? n).bind (·.type.getForallBody.getAppFn.constName?) | bad m!"an instance of no class: {n}"
      unless classes.contains c do bad m!"an instance of {c}: {n}"
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut k := 0
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | logError m!"there is no {n}"
    let some i := env.getModuleIdxFor? n | logError m!"{n} is of no module"
    let m := env.header.moduleNames[i]!
    -- Of a listing only itself is left out, and the labels, which are the constructors of a type: a name that is only like one of theirs is not.
    if fetched.contains m.getRoot || spec.contains m || stops.contains (match c with | .ctorInfo v => v.induct | _ => n) then continue
    k := k + 1
    let go := goModels.contains m
    let told (f : Name) := do return (((← findDocString? env f).getD "").splitOn ".go:").head!.endsWith "(contracts"
    if c matches .axiomInfo _ && !(← told n.getPrefix) then logError m!"to be trusted, but not in contracts.go: {n}"
    -- Of a theorem or an axiom only what it states has to be right. Of a Go function only its name is used here: go2lean wrote its body.
    if c matches .thmInfo _ | .axiomInfo _ || go && env.contains (n ++ `spec) then
      if !(c matches .thmInfo _) || roots.contains n then todo := c.type.getUsedConstants.toList ++ todo
      continue
    if go then
      if (((← findDocString? env n).getD "").splitOn "`//lean:def`").length > 1 && !(← told n) then logError m!"to be trusted, but not in contracts.go: {n}"
    else unless (`TCB).isPrefixOf m || (`Zstd.TCB).isPrefixOf m do logError m!"to be trusted, but in {m}: {n}"
    todo := (uses c).toList ++ todo
  logInfo m!"looked at {k}"
'''
def trusted(mods,roots,stops,fetched,spec,models):
    """Whether everything that the statements of `roots` are made of is in a folder TCB or in a contracts.go, and what Lean says. It follows each definition to all that it uses, but for proofs,
    the bodies of Go functions in go2lean's `models`, `stops`, the libraries `fetched` and the modules `spec`, which are upstream's. It sees what Lean made of a file and not the text, so no other file may have what can change what the text
    means: a second name for something (`export`), a coercion, an instance of another file, or syntax for anything but tactics."""
    names=lambda xs:'['+', '.join('`'+x for x in xs)+']'
    t='import Lean\n'+''.join(f'def {k} : List Lean.Name := {names(v)}\n' for k,v in dict(mods=mods,roots=roots,stops=stops,fetched=fetched,spec=spec,goModels=models).items())+TRUST
    r=subprocess.run(['lake','env','lean','--stdin'],input=t,capture_output=True,text=True); out=r.stdout+r.stderr
    n=re.search(r'looked at (\d+)',out)
    return (int(n[1]) if n and not r.returncode else 0),out
