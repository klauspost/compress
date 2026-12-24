import Zstd.ARM64.Fse
import Zstd.ARM64.Huff1
import Zstd.ARM64.Huff4
import Zstd.ARM64.Enc
import Zstd.ARM64.Dec
import Zstd.ARM64.Exe
import Zstd.ARM64.Sync
import Zstd.ARM64.Xxh
import VerifiedGarbage.TCB.AArch64.Encode
/-! The encoding of each proved instruction, by Verified Garbage but for the ones that it lacks, for check/match.py. -/
open Zstd.ARM64 VG.AArch64
open Zstd.Asm hiding Cond
variable {L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def words : VI → Option (List Nat)
  | .vg i => i.encode
  | .prfm n o => some [0xF9800000 + o / 8 * 2 ^ 10 + n.index * 2 ^ 5]
  | .adrSym .. | .ldrSym .. => none
/-- Verified Garbage encodes no branches. -/
def cc : VG.AArch64.Cond → String
  | .bitClear r k => s!"tbz:{r.index}:{k}" | .nonzero .x r => s!"cbnz:{r.index}"
  | .eq => n .eq | .ne => n .ne | .hs => n .hs | .lo => n .lo | .hi => n .hi | .ls => n .ls
  | .ge => n .ge | .lt => n .lt | .gt => n .gt | .le => n .le | .mi => n .mi | .pl => n .pl | _ => "BAD"
where n (c : CondCode) : String := s!"{Enc.cond c}"
def line : Vn VI VG.AArch64.Cond L → String
  | .i (.adrSym x o) => s!"g {x} {o}" | .i (.ldrSym t x o) => s!"g {x} {o} {t.index}"
  | .i x => match words x with | some ws => "i " ++ " ".intercalate (ws.map toString) | none => "BAD"
  | .jcc c l => s!"jcc {cc c} {name l}" | .jmp l => s!"jmp {name l}" | .ret => "ret"
def dump (f : String) (all : List L) (code : L → List (Vn VI VG.AArch64.Cond L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (all.map fun l => s!"L {name l}\n" ++ String.join ((code l).map (line · ++ "\n"))))
#eval dump "zstd.buildDtable_asm" Zstd.Fse.Lab.all fse
#eval dump "huff0.decompress1x_main_loop_arm64" Zstd.Huff1.Lab.all (huff1 .n5)
#eval dump "huff0.decompress1x_8b_main_loop_arm64" Zstd.Huff1.Lab.all (huff1 .n7)
#eval dump "huff0.decompress1x_4b_main_loop_arm64" Zstd.Huff1.Lab.all (huff1 .n14)
#eval dump "huff0.decompress4x_main_loop_arm64" Zstd.Huff4.Lab.all (huff4 .n5)
#eval dump "huff0.decompress4x_8b_main_loop_arm64" Zstd.Huff4.Lab.all (huff4 .n7)
#eval dump "huff0.decompress4x_4b_main_loop_arm64" Zstd.Huff4.Lab.all (huff4 .n14)
#eval dump "zstd.encodeSeqs_arm64" Zstd.Enc.Lab.all enc
#eval dump "zstd.sequenceDecs_decode_arm64" Zstd.Dec.Lab.all (dec .two)
#eval dump "zstd.sequenceDecs_decode_56_arm64" Zstd.Dec.Lab.all (dec .one)
#eval dump "zstd.sequenceDecs_executeSimple_arm64" Zstd.Exe.Lab.all (exe .over)
#eval dump "zstd.sequenceDecs_executeSimple_safe_arm64" Zstd.Exe.Lab.all (exe .exact)
#eval dump "zstd.sequenceDecs_decodeSync_arm64" Zstd.Sync.Lab.all (syn .two)
#eval dump "zstd.sequenceDecs_decodeSync_56_arm64" Zstd.Sync.Lab.all (syn .one)
#eval dump "zstd.sequenceDecs_decodeSync_safe_arm64" Zstd.Sync.Lab.all (syn .safe)
#eval dump "xxhash.Sum64" Zstd.Sum.Lab.all sum
#eval dump "xxhash.writeBlocks" Zstd.Blocks.Lab.all blk
