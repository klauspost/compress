import Zstd.Sync.Fn
import Zstd.Dec.Source
import Zstd.Spec.Exec
/-! What the functions `sequenceDecs_decodeSync_…(s *sequenceDecs, br *bitReader, ctx *decodeSyncAsmContext) int` are given and what they promise, the same for all
nine. **Trusted**, with `Dec/Source.lean` and `Dec/Cell.lean`: the theorems, `Zstd.AMD64.decodeSync_vg` and `Zstd.ARM64.decodeSync_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Sync
open VG Zstd.Seq

/-- What `Dec/Source.lean` has; the output, of which `pos` bytes are there, and which has `room` bytes in all; the `llen` literals; and the `hlen` bytes that come
before the output. -/
structure Given extends Dec.Src where
  (out lit his : Addr)
  (pos room llen hlen : Nat)
variable (g : Given)

/-- What a decoder may read, with its arguments at `P`. -/
def Given.rd (k : Kind) (P : Addr) : List Region :=
  [⟨P, 24⟩, ⟨g.dt .ll, 4096⟩, ⟨g.dt .ml, 4096⟩, ⟨g.dt .off, 4096⟩, ⟨g.inp, g.len⟩, ⟨g.lit, g.llen + (slk k).n⟩, ⟨g.his, g.hlen⟩]
/-- The functions keep twelve values in their stack frame, and those for arm64 ten. -/
def frame : Huff.V → Nat × Nat | .arm64 => (96, 10) | _ => (112, 12)
/-- What it may write, and read. `Post` says which of these bytes it leaves as they were. -/
def Given.wr (v : Huff.V) (P : Addr) : List Region := [⟨g.s, 264⟩, ⟨g.br, 41⟩, ⟨g.ctx, 232⟩, ⟨g.out, g.room⟩] ++ (stack (frame v) P ++ [⟨P + 24, 8⟩])

/-- **What the format says**: the sequences, and the state behind them; and what they make, of the literals and of what was decoded before. -/
def Given.result (mem : Mem) : Option ((List Seq × State) × List Byte × List Byte) := do
  let d ← g.decoded mem g.llen
  let e ← exec (num mem g.ctx 200) d.1 (bytes mem g.lit g.llen) (bytes mem g.his g.hlen ++ bytes mem g.out g.pos)
  some (d, e)

structure Pre (v : Huff.V) (k : Kind) (P : Addr) (mem : Mem) : Prop where
  args : mem.readW P 64 = g.s ∧ mem.readW (P + 8) 64 = g.br ∧ mem.readW (P + 16) 64 = g.ctx
  src : g.Good (fls k) mem
  /-- The slices in `ctx`, and the numbers there: all literals are left, the output goes on behind its `pos` bytes, and the
  window and the number of sequences are not negative. They are of type `int`. -/
  ptrs : mem.readW (g.ctx + 112) 64 = g.out ∧ mem.readW (g.ctx + 144) 64 = g.lit ∧ mem.readW (g.ctx + 176) 64 = g.his
  nums : num mem g.ctx 104 = g.llen ∧ num mem g.ctx 128 = g.room ∧ num mem g.ctx 136 = g.pos ∧ num mem g.ctx 184 = g.hlen ∧ num mem g.ctx 200 < 2 ^ 63 ∧ num mem g.ctx 96 < 2 ^ 63
  pos : g.pos ≤ g.room
  /-- Also the bytes behind the literals that a function may read, `Slack.n`, are not in the output. For `DecodeAll` that is up to its caller, as its doc comment says:
  literals that are not compressed are read where they are in the input. -/
  places : Places (g.rd k P) (g.wr v P)

/-- What a decoder leaves if the format says that the sequences are `l`, the state behind them is `x`, the literals `l'` are left, and all that was decoded is `o`. -/
structure Decoded (mem mem' : Mem) (l : List Seq) (x : State) (l' o : List Byte) : Prop where
  left : g.Left mem mem' x
  /-- The output is what the format says, as far as `ctx.outPosition` says. -/
  pos : num mem' g.ctx 136 = g.pos + (l.map fun e => e.ll + e.ml).sum
  out : o = bytes mem g.his g.hlen ++ bytes mem' g.out (num mem' g.ctx 136)
  /-- The literals from `ctx.litPosition` on are left, `ctx.litRemain` of them. Go slices them there. -/
  lits : l' = (bytes mem g.lit g.llen).drop (num mem' g.ctx 168) ∧ num mem' g.ctx 168 ≤ g.llen ∧ num mem' g.ctx 104 = x.lits
  /-- `s.seqSize` grows by what the sequences make. -/
  size : num mem' g.s 256 = (num mem g.s 256 + (l.map fun e => e.ll + e.ml).sum) % 2 ^ 64

structure Post (v : Huff.V) (k : Kind) (P : Addr) (mem mem' : Mem) : Prop where
  result : match g.result mem with
    /- A function that copies too much also wants room for that, and else says "not enough space", which is error 5. -/
    | some ((l, x), l', o) => if g.pos + (l.map fun e => e.ll + e.ml).sum + (slk k).n ≤ g.room then num mem' P 24 = 0 ∧ Decoded g mem mem' l x l' o else num mem' P 24 = 5
    /- The block is not valid: an error, or none if only the last sequence is behind the end of the stream. The caller has to find that `bitsRead` is above 64. -/
    | none => num mem' P 24 ∈ [1, 3, 4, 5, 6] ∨ num mem' P 24 = 0 ∧ g.cursor mem' = 0 ∧ 64 < g.bitsRead mem'
  /-- Nothing else changes, whatever the result: only the repeated offsets and `seqSize` in `s`; `value`, `cursor` and `bitsRead` in `br`; `litRemain`, `outPosition`,
  `litPosition`, `ll`, `ml` and `mo` in `ctx`; the output behind the bytes that were there; the frame; and the result. -/
  same : ∀ a, ¬ InRegions (⟨g.s + 144, 24⟩ :: ⟨g.s + 256, 8⟩ :: ⟨g.br + 24, 17⟩ :: ⟨g.ctx + 104, 8⟩ :: ⟨g.ctx + 136, 8⟩ :: ⟨g.ctx + 168, 8⟩ :: ⟨g.ctx + 208, 24⟩ ::
    ⟨g.out + BitVec.ofNat 64 g.pos, g.room - g.pos⟩ :: (stack (frame v) P ++ [⟨P + 24, 8⟩])) a 1 → mem' a = mem a
end Zstd.Sync
