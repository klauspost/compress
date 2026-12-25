import Zstd.AMD64.Fse
import Zstd.AMD64.Huff1
import Zstd.AMD64.Huff4
import Zstd.AMD64.Enc
import Zstd.AMD64.Dec
import Zstd.AMD64.Exe
import Zstd.AMD64.Sync
import Zstd.AMD64.Xxh
import Zstd.ARM64.Fse
import Zstd.ARM64.Huff1
import Zstd.ARM64.Huff4
import Zstd.ARM64.Enc
import Zstd.ARM64.Dec
import Zstd.ARM64.Exe
import Zstd.ARM64.Sync
import Zstd.ARM64.Xxh
import VerifiedGarbage.TCB.X86_64.Encode
import VerifiedGarbage.TCB.AArch64.Encode
/-! The machine code of each proved listing, for check/match.py: the bytes of each instruction, by Verified Garbage but for the ones that it lacks, and the condition of
each branch. -/
open Zstd VG
variable {I C L : Type} [Repr L]
def name (l : L) : String := ((reprStr l).splitOn ".").getLast!
def code (bs : List Nat) : String := "i " ++ " ".intercalate (bs.map toString)
def sym (op x : String) (o r : Nat) : String := s!"g {op} {x} {o} {r}"
def amd64 : AMD64.VI → String
  | .vg i => (i.encode.map (code ·.flatten)).getD "BAD"
  | .prefetcht0 m => ((X86_64.Enc.legacy [] false [0x0F, 0x18] 1 (.mem m)).map code).getD "BAD"
  | .movSym d x o => sym "mov" x o (X86_64.Enc.reg d) | .addSym d x o => sym "add" x o (X86_64.Enc.reg d) | .imulSym d x o => sym "imul" x o (X86_64.Enc.reg d)
def arm64 : ARM64.VI → String
  | .vg i => (i.encode.map words).getD "BAD"
  | .prfm n o => words [0xF9800000 + o / 8 * 2 ^ 10 + n.index * 2 ^ 5]
  | .adrSym x o => sym "adr" x o 0 | .ldrSym t x o => sym "ldr" x o t.index
where words (ws : List Nat) : String := code (ws.flatMap (X86_64.Enc.le 4))
def ccX (c : X86_64.Cond) : String := s!"{X86_64.Enc.cc c}"
/-- Verified Garbage encodes no branches. -/
def ccA : AArch64.Cond → String
  | .bitClear r k => s!"tbz:{r.index}:{k}" | .nonzero .x r => s!"cbnz:{r.index}"
  | .eq => n .eq | .ne => n .ne | .hs => n .hs | .lo => n .lo | .hi => n .hi | .ls => n .ls
  | .ge => n .ge | .lt => n .lt | .gt => n .gt | .le => n .le | .mi => n .mi | .pl => n .pl | _ => "BAD"
where n (c : AArch64.CondCode) : String := s!"{AArch64.Enc.cond c}"
def line (ins : I → String) (cc : C → String) : Asm.Vn I C L → String
  | .i x => ins x | .jcc c l => s!"jcc {cc c} {name l}" | .jmp l => s!"jmp {name l}" | .ret => "ret"
def dump (f : String) (ins : I → String) (cc : C → String) (all : List L) (lines : L → List (Asm.Vn I C L)) : IO Unit :=
  IO.print (s!"== {f}\n" ++ String.join (all.map fun l => s!"L {name l}\n" ++ String.join ((lines l).map (line ins cc · ++ "\n"))))
#eval dump "amd64 zstd.buildDtable_asm" amd64 ccX Fse.Lab.all AMD64.fse
#eval dump "amd64 huff0.decompress1x_main_loop_amd64" amd64 ccX Huff1.Lab.all (AMD64.huff1 false .n5)
#eval dump "amd64 huff0.decompress1x_8b_main_loop_amd64" amd64 ccX Huff1.Lab.all (AMD64.huff1 false .n7)
#eval dump "amd64 huff0.decompress1x_4b_main_loop_amd64" amd64 ccX Huff1.Lab.all (AMD64.huff1 false .n14)
#eval dump "amd64 huff0.decompress1x_main_loop_bmi2" amd64 ccX Huff1.Lab.all (AMD64.huff1 true .n5)
#eval dump "amd64 huff0.decompress1x_8b_main_loop_bmi2" amd64 ccX Huff1.Lab.all (AMD64.huff1 true .n7)
#eval dump "amd64 huff0.decompress1x_4b_main_loop_bmi2" amd64 ccX Huff1.Lab.all (AMD64.huff1 true .n14)
#eval dump "amd64 huff0.decompress4x_main_loop_amd64" amd64 ccX Huff4.Lab.all (AMD64.huff4 false .n5)
#eval dump "amd64 huff0.decompress4x_8b_main_loop_amd64" amd64 ccX Huff4.Lab.all (AMD64.huff4 false .n7)
#eval dump "amd64 huff0.decompress4x_4b_main_loop_amd64" amd64 ccX Huff4.Lab.all (AMD64.huff4 false .n14)
#eval dump "amd64 huff0.decompress4x_main_loop_bmi2" amd64 ccX Huff4.Lab.all (AMD64.huff4 true .n5)
#eval dump "amd64 huff0.decompress4x_8b_main_loop_bmi2" amd64 ccX Huff4.Lab.all (AMD64.huff4 true .n7)
#eval dump "amd64 huff0.decompress4x_4b_main_loop_bmi2" amd64 ccX Huff4.Lab.all (AMD64.huff4 true .n14)
#eval dump "amd64 zstd.encodeSeqs_amd64" amd64 ccX Enc.Lab.all (AMD64.enc false)
#eval dump "amd64 zstd.encodeSeqs_bmi2" amd64 ccX Enc.Lab.all (AMD64.enc true)
#eval dump "amd64 zstd.sequenceDecs_decode_amd64" amd64 ccX Dec.Lab.all (AMD64.dec false .two)
#eval dump "amd64 zstd.sequenceDecs_decode_bmi2" amd64 ccX Dec.Lab.all (AMD64.dec true .two)
#eval dump "amd64 zstd.sequenceDecs_decode_56_amd64" amd64 ccX Dec.Lab.all (AMD64.dec false .one)
#eval dump "amd64 zstd.sequenceDecs_decode_56_bmi2" amd64 ccX Dec.Lab.all (AMD64.dec true .one)
#eval dump "amd64 zstd.sequenceDecs_executeSimple_amd64" amd64 ccX Exe.Lab.all (AMD64.exe .over)
#eval dump "amd64 zstd.sequenceDecs_executeSimple_safe_amd64" amd64 ccX Exe.Lab.all (AMD64.exe .exact)
#eval dump "amd64 zstd.sequenceDecs_decodeSync_amd64" amd64 ccX Sync.Lab.all (AMD64.syn false .two)
#eval dump "amd64 zstd.sequenceDecs_decodeSync_56_amd64" amd64 ccX Sync.Lab.all (AMD64.syn false .one)
#eval dump "amd64 zstd.sequenceDecs_decodeSync_safe_amd64" amd64 ccX Sync.Lab.all (AMD64.syn false .safe)
#eval dump "amd64 zstd.sequenceDecs_decodeSync_bmi2" amd64 ccX Sync.Lab.all (AMD64.syn true .two)
#eval dump "amd64 zstd.sequenceDecs_decodeSync_56_bmi2" amd64 ccX Sync.Lab.all (AMD64.syn true .one)
#eval dump "amd64 zstd.sequenceDecs_decodeSync_safe_bmi2" amd64 ccX Sync.Lab.all (AMD64.syn true .safe)
#eval dump "amd64 xxhash.Sum64" amd64 ccX Sum.Lab.all AMD64.sum
#eval dump "amd64 xxhash.writeBlocks" amd64 ccX Blocks.Lab.all AMD64.blk
#eval dump "arm64 zstd.buildDtable_asm" arm64 ccA Fse.Lab.all ARM64.fse
#eval dump "arm64 huff0.decompress1x_main_loop_arm64" arm64 ccA Huff1.Lab.all (ARM64.huff1 .n5)
#eval dump "arm64 huff0.decompress1x_8b_main_loop_arm64" arm64 ccA Huff1.Lab.all (ARM64.huff1 .n7)
#eval dump "arm64 huff0.decompress1x_4b_main_loop_arm64" arm64 ccA Huff1.Lab.all (ARM64.huff1 .n14)
#eval dump "arm64 huff0.decompress4x_main_loop_arm64" arm64 ccA Huff4.Lab.all (ARM64.huff4 .n5)
#eval dump "arm64 huff0.decompress4x_8b_main_loop_arm64" arm64 ccA Huff4.Lab.all (ARM64.huff4 .n7)
#eval dump "arm64 huff0.decompress4x_4b_main_loop_arm64" arm64 ccA Huff4.Lab.all (ARM64.huff4 .n14)
#eval dump "arm64 zstd.encodeSeqs_arm64" arm64 ccA Enc.Lab.all ARM64.enc
#eval dump "arm64 zstd.sequenceDecs_decode_arm64" arm64 ccA Dec.Lab.all (ARM64.dec .two)
#eval dump "arm64 zstd.sequenceDecs_decode_56_arm64" arm64 ccA Dec.Lab.all (ARM64.dec .one)
#eval dump "arm64 zstd.sequenceDecs_executeSimple_arm64" arm64 ccA Exe.Lab.all (ARM64.exe .over)
#eval dump "arm64 zstd.sequenceDecs_executeSimple_safe_arm64" arm64 ccA Exe.Lab.all (ARM64.exe .exact)
#eval dump "arm64 zstd.sequenceDecs_decodeSync_arm64" arm64 ccA Sync.Lab.all (ARM64.syn .two)
#eval dump "arm64 zstd.sequenceDecs_decodeSync_56_arm64" arm64 ccA Sync.Lab.all (ARM64.syn .one)
#eval dump "arm64 zstd.sequenceDecs_decodeSync_safe_arm64" arm64 ccA Sync.Lab.all (ARM64.syn .safe)
#eval dump "arm64 xxhash.Sum64" arm64 ccA Sum.Lab.all ARM64.sum
#eval dump "arm64 xxhash.writeBlocks" arm64 ccA Blocks.Lab.all ARM64.blk
