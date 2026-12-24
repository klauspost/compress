import Zstd.ARM64.Fse
import VerifiedGarbage.TCB.AArch64.Encode
/-! The encoding of each proved instruction, by Verified Garbage but for the ones that it lacks, for check/match.py. -/
open Zstd.ARM64 VG.AArch64
open Zstd.Asm hiding Cond
variable {L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def words : VI → Option (List Nat)
  | .vg i => i.encode
  | .eorImm d n b r i => some [0xD2000000 + b * 2 ^ 22 + r * 2 ^ 16 + i * 2 ^ 10 + n.index * 2 ^ 5 + d.index]
  | .ldrshR t n m => some [0x78A07800 + m.index * 2 ^ 16 + n.index * 2 ^ 5 + t.index]
  | .ldrshU t n o => some [0x79800000 + o / 2 * 2 ^ 10 + n.index * 2 ^ 5 + t.index]
  | .prfm n o => some [0xF9800000 + o / 8 * 2 ^ 10 + n.index * 2 ^ 5]
  | .neg d m => some [0xCB0003E0 + m.index * 2 ^ 16 + d.index]
  | .strbSp t o => some [0x390003E0 + o * 2 ^ 10 + t.index]
  | .ldpPost t u n o => some [0xA8C00000 + o / 8 * 2 ^ 15 + u.index * 2 ^ 10 + n.index * 2 ^ 5 + t.index]
  | .ldpSp t u o => some [0xA94003E0 + o / 8 * 2 ^ 15 + u.index * 2 ^ 10 + t.index]
  | .cselz d n c => some [0x9A9F0000 + Enc.cond c * 2 ^ 12 + n.index * 2 ^ 5 + d.index]
  | .adrSym .. | .ldrSym .. => none
def cc : VC → String | .c c => s!"{Enc.cond c}" | .tbz r k => s!"tbz:{r.index}:{k}" | .cbnz r => s!"cbnz:{r.index}"
def line : Vn VI VC L → String
  | .i (.adrSym x o) => s!"g {x} {o}" | .i (.ldrSym t x o) => s!"g {x} {o} {t.index}"
  | .i x => match words x with | some ws => "i " ++ " ".intercalate (ws.map toString) | none => "BAD"
  | .jcc c l => s!"jcc {cc c} {name l}" | .jmp l => s!"jmp {name l}" | .ret => "ret"
def dump (f : String) (all : List L) (code : L → List (Vn VI VC L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (all.map fun l => s!"L {name l}\n" ++ String.join ((code l).map (line · ++ "\n"))))
#eval dump "zstd.buildDtable_asm" Zstd.Fse.Lab.all fse
