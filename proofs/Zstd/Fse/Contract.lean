import Zstd.TCB.Fse
import Zstd.TCB.Memory
/-! What `buildDtable_asm(s *fseDecoder, ctx *buildDtableAsmContext) int` is given and what it promises, the same for amd64 and arm64.
The theorems, `Zstd.AMD64.buildDtable_vg` and `Zstd.ARM64.buildDtable_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Fse
open VG

variable (g : Given)

structure Pre (P : Addr) (mem : Mem) : Prop where
  /-- Go's `readNCount` checks this, or `initPredefined` has it. -/
  valid : Valid g.L g.c
  few : g.c.length ≤ 256
  args : mem.readW P 64 = g.s ∧ mem.readW (P + 8) 64 = g.ctx
  ptrs : mem.readW g.ctx 64 = g.stateTable ∧ mem.readW (g.ctx + 8) 64 = g.norm ∧ mem.readW (g.ctx + 16) 64 = g.dt ∧ mem.readW (g.ctx + 24) 64 = g.ext
  symbolLen : (mem.readW (g.s + 4096) 16).toNat = g.c.length
  log : (mem (g.s + 4098)).toNat = g.L
  norm : ∀ k, k < g.c.length → (mem.readW (g.norm + BitVec.ofNat 64 (2 * k)) 16).toInt = g.c.getD k 0
  low : g.s.toNat < 2 ^ 48
  places : Places (g.rd P) (g.wr P)

/-- The word of a cell: Go's entry for its symbol, with the number of bits in the low byte and the base in bits 16 to 31. -/
def Given.word (mem : Mem) (u : Nat) : BitVec 64 :=
  let x := cell g.L g.c u
  mem.readW (g.ext + BitVec.ofNat 64 (8 * x.sym)) 64 ||| BitVec.ofNat 64 x.bits ||| BitVec.ofNat 64 x.base <<< 16
/-- `mem` is the memory before, and `mem'` after. -/
structure Post (P : Addr) (mem mem' : Mem) : Prop where
  ret : mem'.readW (P + 16) 64 = 0
  table : ∀ u, u < 2 ^ g.L → mem'.readW (g.dt + BitVec.ofNat 64 (8 * u)) 64 = g.word mem u
  same : ∀ a, ¬ InRegions (g.wr P) a 1 → mem' a = mem a
end Zstd.Fse
