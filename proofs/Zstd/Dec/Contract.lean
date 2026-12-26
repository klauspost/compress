import Zstd.Dec.Source
/-! What the sequence decoders `sequenceDecs_decode_…(s *sequenceDecs, br *bitReader, ctx *decodeAsmContext) int` are given and what they promise, the same
for all six. **Trusted**, with `Source.lean` and `Cell.lean`: the theorems, `Zstd.AMD64.decode_vg` and `Zstd.ARM64.decode_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Dec
open VG Zstd.Seq

/-- What `Source.lean` has, and the output. -/
structure Given extends Src where
  seqs : Addr
variable (g : Given)

/-- What a decoder may read, with its arguments at `P`. Go gives it all 512 cells of each table. -/
def Given.rd (P : Addr) : List Region := [⟨P, 24⟩, ⟨g.dt .ll, 4096⟩, ⟨g.dt .ml, 4096⟩, ⟨g.dt .off, 4096⟩, ⟨g.inp, g.len⟩]
/-- The amd64 functions keep five values in their stack frame. -/
def frame : Huff.V → Nat × Nat | .arm64 => (72, 0) | _ => (56, 5)
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr (v : Huff.V) (P : Addr) : List Region := [⟨g.s, 264⟩, ⟨g.br, 41⟩, ⟨g.ctx, 136⟩, ⟨g.seqs, 24 * g.cnt⟩] ++ (stack (frame v) P ++ [⟨P + 24, 8⟩])

/-- What the format says, for the `ctx.litRemain` literals. -/
def Given.result (mem : Mem) : Option (List Seq × State) := g.decoded mem (num mem g.ctx 128)

structure Pre (v : Huff.V) (z : Fills) (P : Addr) (mem : Mem) : Prop where
  args : mem.readW P 64 = g.s ∧ mem.readW (P + 8) 64 = g.br ∧ mem.readW (P + 16) 64 = g.ctx
  src : g.Good z mem
  seqs : mem.readW (g.ctx + 104) 64 = g.seqs
  /-- `ctx.litRemain`, an `int`, is not negative. -/
  lits : num mem g.ctx 128 < 2 ^ 63
  places : Places (g.rd P) (g.wr v P)

/-- The sequence `i` of the output. -/
def Given.seq (mem : Mem) (i : Nat) : Seq := ⟨num mem g.seqs (24 * i), num mem g.seqs (24 * i + 8), num mem g.seqs (24 * i + 16)⟩
/-- What a decoder leaves if the format says that the sequences are `l`, and the state behind them `x`. `mem` is the memory before, and `mem'` after. -/
structure Decoded (mem mem' : Mem) (l : List Seq) (x : State) : Prop where
  seqs : l = (List.range g.cnt).map (g.seq mem')
  left : g.Left mem mem' x
  lits : num mem' g.ctx 128 = x.lits
  /-- `s.seqSize` grows by what the sequences make. Go has it at 0 before. -/
  size : num mem' g.s 256 = (num mem g.s 256 + (l.map fun e => e.ll + e.ml).sum) % 2 ^ 64
/-- And if the format says that the block is not valid: an error, with the number of a sequence in `ctx.iteration`, or none if only the last sequence is
behind the end of the stream. Go then finds that `bitsRead` is above 64, in `br.close`. -/
def Refused (mem' : Mem) (ret : Nat) : Prop :=
  (ret = 1 ∨ ret = 4 ∨ ret = 6) ∧ num mem' g.ctx 96 < g.cnt ∨ ret = 0 ∧ g.cursor mem' = 0 ∧ 64 < g.bitsRead mem'

structure Post (v : Huff.V) (P : Addr) (mem mem' : Mem) : Prop where
  result : match g.result mem with
    | some (l, x) => num mem' P 24 = 0 ∧ Decoded g mem mem' l x
    | none => Refused g mem' (num mem' P 24)
  /-- Nothing else changes: only the repeated offsets and `seqSize` in `s`; `value`, `cursor` and `bitsRead` in `br`; `iteration` and `litRemain` in `ctx`; the output;
  the frame; and the result. -/
  same : ∀ a, ¬ InRegions (⟨g.s + 144, 24⟩ :: ⟨g.s + 256, 8⟩ :: ⟨g.br + 24, 17⟩ :: ⟨g.ctx + 96, 8⟩ :: ⟨g.ctx + 128, 8⟩ :: ⟨g.seqs, 24 * g.cnt⟩ ::
    (stack (frame v) P ++ [⟨P + 24, 8⟩])) a 1 → mem' a = mem a
end Zstd.Dec
