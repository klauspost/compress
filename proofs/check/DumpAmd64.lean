import Zstd.AMD64.Fse
import VerifiedGarbage.TCB.X86_64.Print
/-! The Intel text of each proved instruction, by Verified Garbage but for the ones that it lacks, for check/match.py. -/
open Zstd.AMD64 VG.X86_64
open Zstd.Asm hiding Cond
variable {L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def ins : VI → String
  | .vg i => "; ".intercalate (i.ins.map Ins.intel)
  | .bts d n => s!"bts {d.name}, {n.name}"
  | .movsx16 d m => s!"movsx {d.name}, {Opnd.intel (.mem m 16)}"
  | .bzhi d n m => s!"bzhi {d.name}, {n.name}, {m.name}"
  | .bextr d n m => s!"bextr {d.name}, {n.name}, {m.name}"
  | .rolCl d => s!"rol {d.name}, cl"
  | .movzxAh d => s!"movzx {d.name32}, ah"
  | .addM m r => s!"add {Opnd.intel (.mem m 64)}, {r.name}"
  | .subM m r => s!"sub {Opnd.intel (.mem m 64)}, {r.name}"
  | .decM m => s!"dec {Opnd.intel (.mem m 64)}"
  | .cmpMi m n => s!"cmp {Opnd.intel (.mem m 64)}, {n.toInt}"
  | .prefetcht0 m => s!"prefetcht0 {Opnd.intel (.mem m 8)}"
  | .movupsLoad d m => s!"movups {Opnd.intel (.vec d.num 128)}, {Opnd.intel (.mem m 128)}"
  | .movupsStore m n => s!"movups {Opnd.intel (.mem m 128)}, {Opnd.intel (.vec n.num 128)}"
  | .cmpwi a n => s!"cmp {a.name16}, {n.toInt}"
  | .movSym .. | .addSym .. | .imulSym .. => "BAD"
def cc : VC → String | .vg c => c.name | .s => "s" | .ns => "ns"
def line : Vn VI VC L → String
  | .i (.movSym d x o) => s!"g mov {x} {o} {d.name}" | .i (.addSym d x o) => s!"g add {x} {o} {d.name}" | .i (.imulSym d x o) => s!"g imul {x} {o} {d.name}"
  | .i x => "i " ++ ins x | .jcc c l => s!"jcc {cc c} {name l}" | .jmp l => s!"jmp {name l}" | .ret => "ret"
def dump (f : String) (all : List L) (code : L → List (Vn VI VC L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (all.map fun l => s!"L {name l}\n" ++ String.join ((code l).map (line · ++ "\n"))))
#eval dump "zstd.buildDtable_asm" Zstd.Fse.Lab.all fse
