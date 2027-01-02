set_option autoImplicit false
/-! How code runs: the rules for jumps, and what it is to return. -/
namespace Zstd.Asm
/-- A line of code whose instructions are `J` and whose conditions are `C`. -/
inductive Vn (J C Lab : Type) | i (x : J) | jcc (c : C) (l : Lab) | jmp (l : Lab) | ret
/-- A finite run to `RET`, without a fault, to a state in `Q`. `step` and `cond` are the machine's: `none` is a fault. -/
inductive VRun {S J C Lab : Type} (step : J → S → Option S) (cond : C → S → Option Bool) (code : Lab → List (Vn J C Lab))
    (Q : S → Prop) : List (Vn J C Lab) → S → Prop
  | ret {s c} : Q s → VRun step cond code Q (.ret :: c) s
  | i {s s' x c} : step x s = some s' → VRun step cond code Q c s' → VRun step cond code Q (.i x :: c) s
  | jmp {s l c} : VRun step cond code Q (code l) s → VRun step cond code Q (.jmp l :: c) s
  | taken {s k l c} : cond k s = some true → VRun step cond code Q (code l) s → VRun step cond code Q (.jcc k l :: c) s
  | not {s k l c} : cond k s = some false → VRun step cond code Q c s → VRun step cond code Q (.jcc k l :: c) s

end Zstd.Asm
