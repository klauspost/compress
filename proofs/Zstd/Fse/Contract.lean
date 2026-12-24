import Zstd.Spec.Fse
import Zstd.Spec.Call
/-! What `buildDtable_asm(s *fseDecoder, ctx *buildDtableAsmContext) int` is given and what it promises, the same for amd64 and arm64.
**Trusted**: the theorems, `Zstd.AMD64.buildDtable_vg` and `Zstd.ARM64.buildDtable_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Fse
open VG

/-- The arguments, the pointers in `ctx`, the table's size as a power of 2, and the probabilities. -/
structure Given where
  (s ctx stateTable norm dt ext : Addr)
  L : Nat
  c : List Int
variable (g : Given)

/-- What the function may read, with its arguments at `P`: these, the four pointers in `ctx`, `s.symbolLen` and `s.actualTableLog`, and one
entry for each symbol of `norm` and `ext`. -/
def Given.rd (P : Addr) : List Region :=
  [⟨P, 16⟩, ⟨g.ctx, 32⟩, ⟨g.s + 4096, 3⟩, ⟨g.norm, 2 * g.c.length⟩, ⟨g.ext, 8 * g.c.length⟩]
/-- What it may write, and read: one entry of `stateTable` for each symbol, one of `dt` for each cell, and the result. -/
def Given.wr (P : Addr) : List Region := [⟨g.stateTable, 2 * g.c.length⟩, ⟨g.dt, 8 * 2 ^ g.L⟩, ⟨P + 16, 8⟩]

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
