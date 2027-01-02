import Zstd.Machine
import Zstd.TCB.Variants
/-! The code that copies the bytes of sequences, which `executeSimple` and `decodeSync` share. The two, and the kinds of processor, keep things in
different registers. That these blocks are the ones of a function is for its own proof to say. -/
namespace Zstd.Copy
open Zstd.Asm
open Zstd.Huff (V)

/-- Which function. The first has no variant for BMI2; here it would be plain amd64's. -/
inductive U | exe | sync
/-- What is copied: the literals; a match that lies before the output; the first part of one that begins there; and one in the output. -/
inductive C | lit | all | part | plain
  deriving DecidableEq

/-! The registers: where the output goes on, and how long it is; the literals; the three numbers of a sequence; and one for the work. -/
def rq : U → V → R | .exe, _ => .bx | .sync, .bmi2 => .r9 | .sync, _ => .r10
def ro : U → V → R | .exe, _ => .di | .sync, .bmi2 => .r11 | .sync, _ => .r12
def rl : U → V → R | .exe, _ => .si | .sync, .bmi2 => .r10 | .sync, _ => .r11
def nl : U → V → R | .exe, _ => .r11 | .sync, .amd64 => .cx | .sync, .bmi2 => .r12 | .sync, .arm64 => .f0
def nm : U → V → R | .exe, _ => .r13 | .sync, .amd64 => .ax | .sync, .bmi2 => .cx | .sync, .arm64 => .f2
def no : U → V → R | .exe, _ => .r12 | .sync, .arm64 => .f1 | .sync, _ => .r13
def rx : U → V → R | .exe, _ => .r11 | .sync, .bmi2 => .r12 | .sync, _ => .cx
/-- The register that a match's offset is in is free after its last use, but on arm64 it is another one than the one that gets free. -/
def ry : U → R | .exe => .r12 | .sync => .r13
/-- For each copy: where it is from, how long it is, and three registers for the bytes; the first is also for what is left of a long one. -/
def rp (u : U) (v : V) : C → R | .lit => rl u v | .plain => rx u v | _ => .r14
def rn (u : U) (v : V) : C → R | .lit => nl u v | .part => rx u v | _ => nm u v
def b1 (u : U) (v : V) : C → R | .lit => .r14 | .all => rx u v | .part => .r15 | .plain => ry u
def b2 (u : U) (v : V) : C → R | .lit => .r15 | .all => ry u | .part => (match v with | .arm64 => .t3 | _ => .bp) | .plain => .r14
def b3 (u : U) (v : V) : C → R | .all => (match u, v with | .sync, .arm64 => .f1 | u, _ => ry u) | c => b2 u v c
/-- The regions: the output, what lies before it, and the literals. -/
def ko : U → K | .exe => .k2 | .sync => .k7
def kh : U → K | .exe => .k3 | .sync => .k9
def kl : U → K | .exe => .k4 | .sync => .k8
def kc (u : U) : C → K | .lit => kl u | .plain => ko u | _ => kh u

/-- The registers of a copy from `p` to `q`, of `n` bytes: `a`, `b` and `e` are for the bytes, and `a` also for what is left of a long copy. `k` and `o`
are the regions of `p` and `q`. -/
structure Rs where
  (p q n a b e : R)
  (k o : K)
def rs (u : U) (v : V) (c : C) : Rs := ⟨rp u v c, rq u v, rn u v c, b1 u v c, b2 u v c, b3 u v c, kc u c, ko u⟩
def arm : V → Bool | .arm64 => true | _ => false

variable {Lab : Type}
/-! ### Copies that write no byte too many -/
/-- Long or short? -/
def bgn (u : U) (v : V) (c : C) (loop small : Lab) : List (Ln Lab) := (match u, v, c with
  | .exe, .arm64, _ | .sync, .arm64, .part => [.i (.subs (b1 u v c) (rn u v c) (.i 16))]
  | _, _, _ => [.i (.mov (b1 u v c) (.r (rn u v c))), .i (.subs (b1 u v c) (b1 u v c) (.i 16))]) ++ [.jcc .b small, .jmp loop]
/-- 16 bytes at a time, and then the last 16. -/
def ltc (m : Bool) (g : Rs) (fin : Lab) : List (Ln Lab) := (match m with
  | true => [.i (.add g.p g.p (.r g.a)), .i (.add g.p g.p (.i 16)), .i (.add g.q g.q (.r g.a)), .i (.add g.q g.q (.i 16))]
  | false => [.i (.lea g.p ⟨.k0, g.p, some g.a, 16, 0, .x1⟩), .i (.lea g.q ⟨.k0, g.q, some g.a, 16, 0, .x1⟩)]) ++
  [.i (.ld 16 .v0 ⟨g.k, g.p, none, 0, 16, .x1⟩), .i (.st 16 ⟨g.o, g.q, none, 0, 16, .x1⟩ .v0), .jmp fin]
def lpc (m : Bool) (g : Rs) (loop fin : Lab) : List (Ln Lab) :=
  .i (.ld 16 .v0 ⟨g.k, g.p, none, 0, 0, .x1⟩) :: .i (.st 16 ⟨g.o, g.q, none, 0, 0, .x1⟩ .v0) :: .i (.add g.p g.p (.i 16)) :: .i (.add g.q g.q (.i 16)) ::
    .i (.subs g.a g.a (.i 16)) :: .jcc .ae loop :: ltc m g fin
/-- By length. A whole match, for which `m1` is false, has 3 bytes or more. -/
def smc (g : Rs) (m1 : Bool) (m3 m12 m47 m816 : Lab) : List (Ln Lab) := .i (.cmp g.n (.i 3)) :: .jcc .e m3 :: ((match m1 with
  | true => [.jcc .b m12] | false => []) ++ [.i (.cmp g.n (.i 8)), .jcc .b m47, .jmp m816])
/-- After a short copy. -/
def edc (g : Rs) (fin : Lab) : List (Ln Lab) := [.i (.add g.p g.p (.r g.n)), .i (.add g.q g.q (.r g.n)), .jmp fin]
/-- The first `w` bytes, and the last `w`. -/
def mvc (m : Bool) (g : Rs) (w : Nat) (fin : Lab) : List (Ln Lab) := (match m with
  | true => [.i (.ld w g.a ⟨g.k, g.p, none, 0, 0, .x1⟩), .i (.add .t1 g.p (.r g.n)), .i (.ld w g.b ⟨g.k, .t1, none, 0, w, .x1⟩),
      .i (.st w ⟨g.o, g.q, none, 0, 0, .x1⟩ g.a), .i (.add .t1 g.q (.r g.n)), .i (.st w ⟨g.o, .t1, none, 0, w, .x1⟩ g.b)]
  | false => [.i (.ld w g.a ⟨g.k, g.p, none, 0, 0, .x1⟩), .i (.ld w g.b ⟨g.k, g.p, some g.n, 0, w, .x1⟩),
      .i (.st w ⟨g.o, g.q, none, 0, 0, .x1⟩ g.a), .i (.st w ⟨g.o, g.q, some g.n, 0, w, .x1⟩ g.b)]) ++ edc g fin
def m1c (m : Bool) (g : Rs) (fin : Lab) : List (Ln Lab) := (match m with
  | true => [.i (.ld 1 .t2 ⟨g.k, g.p, none, 0, 0, .x1⟩), .i (.mov8 g.a .t2), .i (.add .t1 g.p (.r g.n)), .i (.ld 1 .t2 ⟨g.k, .t1, none, 0, 1, .x1⟩),
      .i (.mov8 g.b .t2), .i (.st 1 ⟨g.o, g.q, none, 0, 0, .x1⟩ g.a), .i (.add .t1 g.q (.r g.n)), .i (.st 1 ⟨g.o, .t1, none, 0, 1, .x1⟩ g.b)]
  | false => [.i (.ld8 g.a ⟨g.k, g.p, none, 0, 0, .x1⟩), .i (.ld8 g.b ⟨g.k, g.p, some g.n, 0, 1, .x1⟩),
      .i (.st 1 ⟨g.o, g.q, none, 0, 0, .x1⟩ g.a), .i (.st 1 ⟨g.o, g.q, some g.n, 0, 1, .x1⟩ g.b)]) ++ edc g fin
def m3c (m : Bool) (g : Rs) (fin : Lab) : List (Ln Lab) := .i (.ld 2 g.a ⟨g.k, g.p, none, 0, 0, .x1⟩) :: ((match m with
  | true => [.i (.ld 1 .t2 ⟨g.k, g.p, none, 2, 0, .x1⟩), .i (.mov8 g.e .t2)]
  | false => [.i (.ld8 g.e ⟨g.k, g.p, none, 2, 0, .x1⟩)]) ++
  (.i (.st 2 ⟨g.o, g.q, none, 0, 0, .x1⟩ g.a) :: .i (.st 1 ⟨g.o, g.q, none, 2, 0, .x1⟩ g.e) :: edc g fin))
/-- The blocks of a copy, by the names of its labels. -/
structure Exact (code : Lab → List (Ln Lab)) (m : Bool) (g : Rs) (one : Bool) (loop small m3 m12 m47 m816 fin : Lab) : Prop where
  loop : code loop = lpc m g loop fin
  small : code small = smc g one m3 m12 m47 m816
  m3 : code m3 = m3c m g fin
  m12 : one = true → code m12 = m1c m g fin
  m47 : code m47 = mvc m g 4 fin
  m816 : code m816 = mvc m g 8 fin

/-! ### Copies that may write too many bytes, and those of a match that runs into itself -/
/-- Literals: 16 bytes at first, and then, if there are more, 16 at a time. -/
def lit1 (u : U) (v : V) (loop fin : Lab) : List (Ln Lab) := [.i (.ld 16 .v0 ⟨kl u, rl u v, none, 0, 0, .x1⟩), .i (.st 16 ⟨ko u, rq u v, none, 0, 0, .x1⟩ .v0),
  .i (.cmp (nl u v) (.i 16)), .jcc .be fin, .i (.mov .r14 (.i 16)), .jmp loop]
def lit2 (u : U) (v : V) (loop fin : Lab) : List (Ln Lab) := (match v with
  | .arm64 => [.i (.add .t1 (rl u v) (.r .r14)), .i (.ld 16 .v0 ⟨kl u, .t1, none, 0, 0, .x1⟩), .i (.add .t1 (rq u v) (.r .r14)), .i (.st 16 ⟨ko u, .t1, none, 0, 0, .x1⟩ .v0)]
  | _ => [.i (.ld 16 .v0 ⟨kl u, rl u v, some .r14, 0, 0, .x1⟩), .i (.st 16 ⟨ko u, rq u v, some .r14, 0, 0, .x1⟩ .v0)]) ++
  [.i (.add .r14 .r14 (.i 16)), .i (.cmp .r14 (.r (nl u v))), .jcc .b loop, .jmp fin]
/-- 32 bytes to where `d` points. -/
def two (u : U) (v : V) (d : R) : List (Ln Lab) := match v with
  | .arm64 => [.i (.ldp .v0 .v1 ⟨ko u, rx u v, none, 0, 0, .x1⟩), .i (.stp ⟨ko u, d, none, 0, 0, .x1⟩ .v0 .v1)]
  | _ => [.i (.ld 16 .v0 ⟨ko u, rx u v, none, 0, 0, .x1⟩), .i (.ld 16 .v1 ⟨ko u, rx u v, none, 16, 0, .x1⟩), .i (.st 16 ⟨ko u, d, none, 0, 0, .x1⟩ .v0),
      .i (.st 16 ⟨ko u, d, none, 16, 0, .x1⟩ .v1)]
/-- A match in the output that does not run into itself: 32 bytes at first, and then 32 at a time. -/
def pl1 (u : U) (v : V) (long fin : Lab) : List (Ln Lab) :=
  two u v (rq u v) ++ [.i (.cmp (nm u v) (.i 32)), .jcc .a long, .i (.add (rq u v) (rq u v) (.r (nm u v))), .jmp fin]
def pl2 (u : U) (v : V) (loop : Lab) : List (Ln Lab) := (match v with
  | .arm64 => .i (.add (ry u) (rq u v) (.i 32))
  | _ => .i (.lea (ry u) ⟨.k0, rq u v, none, 32, 0, .x1⟩)) ::
  [.i (.add (rq u v) (rq u v) (.r (nm u v))), .i (.add (rx u v) (rx u v) (.i 32)), .i (.sub (nm u v) (nm u v) (.i 32)), .jmp loop]
def pl3 (u : U) (v : V) (loop fin : Lab) : List (Ln Lab) :=
  two u v (ry u) ++ [.i (.add (rx u v) (rx u v) (.i 32)), .i (.add (ry u) (ry u) (.i 32)), .i (.subs (nm u v) (nm u v) (.i 32)), .jcc .a loop, .jmp fin]
/-- One that does, from 16 bytes back or more. -/
def ov3 (u : U) (v : V) (loop fin : Lab) : List (Ln Lab) := [.i (.ld 16 .v0 ⟨ko u, rx u v, none, 0, 0, .x1⟩), .i (.st 16 ⟨ko u, ry u, none, 0, 0, .x1⟩ .v0),
  .i (.add (rx u v) (rx u v) (.i 16)), .i (.add (ry u) (ry u) (.i 16)), .i (.subs (nm u v) (nm u v) (.i 16)), .jcc .a loop, .jmp fin]
/-- The same, without a byte too many: the rest goes one at a time. -/
def ovb (u : U) (v : V) (loop slow fin : Lab) : List (Ln Lab) := [.i (.ld 16 .v0 ⟨ko u, rx u v, none, 0, 0, .x1⟩), .i (.st 16 ⟨ko u, rq u v, none, 0, 0, .x1⟩ .v0),
  .i (.add (rx u v) (rx u v) (.i 16)), .i (.add (rq u v) (rq u v) (.i 16)), .i (.sub (nm u v) (nm u v) (.i 16)), .i (.cmp (nm u v) (.i 16)), .jcc .ae loop,
  .i (.tst (nm u v)), .jcc .e fin, .jmp slow]
/-- One byte at a time. -/
def ov1 (u : U) (v : V) (loop fin : Lab) : List (Ln Lab) := [.i (.ld 1 (ry u) ⟨ko u, rx u v, none, 0, 0, .x1⟩), .i (.st 1 ⟨ko u, rq u v, none, 0, 0, .x1⟩ (ry u))] ++ ((match v with
  | .arm64 => [.i (.add (rx u v) (rx u v) (.i 1)), .i (.add (rq u v) (rq u v) (.i 1)), .i (.subs (nm u v) (nm u v) (.i 1))]
  | _ => [.i (.inc (rx u v)), .i (.inc (rq u v)), .i (.decs (nm u v))]) ++ [.jcc .ne loop, .jmp fin])

/-! ### A whole sequence -/
/-- The names of the blocks. For a match before the output, `a3` and `a12` are the same, as it has 3 bytes or more. -/
structure Labs (Lab : Type) where
  (end1 check bad all4 end4 part end5 same over long slow blocks done : Lab)
  (l1 s1 a1 b1 c1 d1 l4 s4 a4 c4 d4 l5 s5 a5 b5 c5 d5 l2 s2 a2 b2 c2 d2 end2 : Lab)
  (lit pl ov : Lab)
/-- The literals. -/
def lits (u : U) (v : V) (L : Labs Lab) : Slack → List (Ln Lab)
  | .over => lit1 u v L.lit L.end1
  | .exact => .i (.tst (nl u v)) :: .jcc .e L.check :: bgn u v .lit L.l1 L.s1
/-- Is there so much output to go back to, and does the window allow it? -/
def rng (u : U) (v : V) (L : Labs Lab) : List (Ln Lab) := (match u, v with
  | .exe, .arm64 => [.i (.add .r11 .di (.r .r10)), .i (.cmp .r12 (.r .r11)), .jcc .gt L.bad, .i (.cmp .r12 (.r .r8)), .jcc .gt L.bad]
  | .exe, _ => [.i (.lea .r11 ⟨.k0, .di, some .r10, 0, 0, .x1⟩), .i (.cmp .r12 (.r .r11)), .jcc .gt L.bad, .i (.cmp .r12 (.r .r8)), .jcc .gt L.bad]
  | .sync, .arm64 => [.i (.add .cx .r12 (.r .f6)), .i (.cmp .f1 (.r .cx)), .jcc .gt L.bad, .i (.mov .t2 (.r .f10)), .i (.cmp .f1 (.r .t2)), .jcc .gt L.bad]
  | .sync, _ => [.i (.mov (rx .sync v) (.r (ro .sync v))), .i (.add (rx .sync v) (rx .sync v) (.r .f9)), .i (.cmp .r13 (.r (rx .sync v))), .jcc .gt L.bad,
      .i (.cmp .r13 (.r .f11)), .jcc .gt L.bad])
/-- Does the match begin in the output, and if not, how much of it is before that? -/
def spl (u : U) (v : V) (L : Labs Lab) : List (Ln Lab) := (match u, v with
  | .exe, .arm64 => [.i (.subs .r11 .r12 (.r .di)), .jcc .be L.same, .i (.sub .r14 .r9 (.r .r11))]
  | .exe, _ => [.i (.mov .r11 (.r .r12)), .i (.subs .r11 .r11 (.r .di)), .jcc .be L.same, .i (.mov .r14 (.r .r9)), .i (.sub .r14 .r14 (.r .r11))]
  | .sync, v => [.i (.mov (rx .sync v) (.r (no .sync v))), .i (.subs (rx .sync v) (rx .sync v) (.r (ro .sync v))), .jcc .be L.same,
      .i (.mov .r14 (.r (match v with | .arm64 => .f7 | _ => .f10))), .i (.sub .r14 .r14 (.r (rx .sync v)))]) ++
  (.i (.cmp (nm u v) (.r (rx u v))) :: .jcc .gt L.part :: bgn u v .all L.l4 L.s4)
/-- A match in the output that does not run into itself. -/
def sm2 (u : U) (v : V) (L : Labs Lab) : Slack → List (Ln Lab)
  | .over => pl1 u v L.long L.done
  | .exact => bgn u v .plain L.l2 L.s2
/-- Does a match in the output run into itself? -/
def smt (u : U) (v : V) (L : Labs Lab) (z : Slack) : List (Ln Lab) := (match v with
  | .arm64 => [.i (.sub (rx u v) (rq u v) (.r (no u v)))]
  | _ => [.i (.mov (rx u v) (.r (rq u v))), .i (.sub (rx u v) (rx u v) (.r (no u v)))]) ++
  (.i (.cmp (nm u v) (.r (no u v))) :: .jcc .a L.over :: .i (.add (ro u v) (ro u v) (.r (nm u v))) :: sm2 u v L z)
def ovr (u : U) (v : V) (L : Labs Lab) (z : Slack) : List (Ln Lab) :=
  .i (.add (ro u v) (ro u v) (.r (nm u v))) :: .i (.cmp (no u v) (.i 16)) :: .jcc .b L.slow :: match z with
    | .over => [.i (.mov (ry u) (.r (rq u v))), .i (.add (rq u v) (rq u v) (.r (nm u v))), .jmp L.ov]
    | .exact => [.jmp L.blocks]
/-- The blocks of a function that executes sequences. -/
structure Blocks (code : Lab → List (Ln Lab)) (u : U) (v : V) (z : Slack) (L : Labs Lab) : Prop where
  all : Exact code (arm v) (rs u v .all) false L.l4 L.s4 L.a4 L.a4 L.c4 L.d4 L.end4
  part : Exact code (arm v) (rs u v .part) true L.l5 L.s5 L.a5 L.b5 L.c5 L.d5 L.end5
  slow : code L.slow = ov1 u v L.slow L.done
  same : code L.same = smt u v L z
  over : code L.over = ovr u v L z
  bgn5 : code L.part = bgn u v .part L.l5 L.s5
  end5 : code L.end5 = [.i (.add (ro u v) (ro u v) (.r (rx u v))), .i (.sub (nm u v) (nm u v) (.r (rx u v))), .jmp L.same]
  end4 : code L.end4 = .i (.add (ro u v) (ro u v) (.r (nm u v))) :: match u with | .exe => code L.done | .sync => [.jmp L.done]
  rest : match z with
    | .over => code L.end1 = .i (.add (rl u v) (rl u v) (.r (nl u v))) :: .i (.add (rq u v) (rq u v) (.r (nl u v))) :: .i (.add (ro u v) (ro u v) (.r (nl u v))) ::
          (rng u v L ++ spl u v L) ∧
        code L.lit = lit2 u v L.lit L.end1 ∧ code L.long = pl2 u v L.pl ∧ code L.pl = pl3 u v L.pl L.done ∧ code L.ov = ov3 u v L.ov L.done
    | .exact => code L.end1 = [.i (.add (ro u v) (ro u v) (.r (nl u v))), .jmp L.check] ∧ code L.check = rng u v L ++ spl u v L ∧
        Exact code (arm v) (rs u v .lit) true L.l1 L.s1 L.a1 L.b1 L.c1 L.d1 L.end1 ∧ Exact code (arm v) (rs u v .plain) true L.l2 L.s2 L.a2 L.b2 L.c2 L.d2 L.end2 ∧
        code L.end2 = [.jmp L.done] ∧ code L.blocks = ovb u v L.blocks L.slow L.done
end Zstd.Copy
