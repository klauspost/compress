import Zstd.Copy.Fn
import Zstd.Spec.Call
import Zstd.Spec.Exec
/-! What the functions `sequenceDecs_executeSimple_…(ctx *executeAsmContext) bool` are given and what they promise, the same for all four. **Trusted**:
the theorems, `Zstd.AMD64.execute_vg` and `Zstd.ARM64.execute_vg`, say that `Pre` leads to `Post`. -/
namespace Zstd.Exe
open VG Zstd.Seq Zstd.Copy

/-- The argument, the `cnt` sequences, the output, the `hlen` bytes that come before it, and the `llen` literals. Of the output, `pos` bytes are there. It
has `room` bytes in all. -/
structure Given where
  (ctx seqs out his lit : Addr)
  (cnt pos room hlen llen : Nat)
variable (g : Given)

/-- What a function may read, with its argument at `P`. -/
def Given.rd (z : Slack) (P : Addr) : List Region := [⟨P, 8⟩, ⟨g.seqs, 24 * g.cnt⟩, ⟨g.his, g.hlen⟩, ⟨g.lit, g.llen + z.n⟩]
/-- The amd64 functions keep four values in their stack frame. -/
def frame : Asm.Arch → Nat × Nat | .amd64 => (48, 4) | .arm64 => (56, 0)
/-- What it may write, and read. The result is one byte. -/
def Given.wr (v : Asm.Arch) (P : Addr) : List Region := [⟨g.ctx, 136⟩, ⟨g.out, g.room⟩] ++ (stack (frame v) P ++ [⟨P + 8, 1⟩])

/-- The sequences in memory. -/
def Given.seq (mem : Mem) (i : Nat) : Seq := ⟨num mem g.seqs (24 * i), num mem g.seqs (24 * i + 8), num mem g.seqs (24 * i + 16)⟩
def Given.all (mem : Mem) : List Seq := (List.range g.cnt).map (g.seq mem)
/-- **What the format says** that the sequences make. What was decoded so far is what comes before the output, and what is there of it. -/
def Given.result (mem : Mem) : Option (List Byte × List Byte) :=
  exec (num mem g.ctx 120) (g.all mem) (bytes mem g.lit g.llen) (bytes mem g.his g.hlen ++ bytes mem g.out g.pos)

structure Pre (v : Asm.Arch) (z : Slack) (P : Addr) (mem : Mem) : Prop where
  arg : mem.readW P 64 = g.ctx
  /-- The slices in `ctx`, and the numbers there: it begins with the first sequence and the first literal, behind the `pos` bytes of the output. -/
  ptrs : mem.readW g.ctx 64 = g.seqs ∧ mem.readW (g.ctx + 32) 64 = g.out ∧ mem.readW (g.ctx + 56) 64 = g.his ∧ mem.readW (g.ctx + 80) 64 = g.lit
  nums : num mem g.ctx 8 = g.cnt ∧ num mem g.ctx 64 = g.hlen ∧ num mem g.ctx 24 = 0 ∧ num mem g.ctx 104 = g.pos ∧ num mem g.ctx 112 = 0 ∧ num mem g.ctx 120 < 2 ^ 63
  /-- What `decode` ensures of each sequence: a match has 3 bytes or more, and its offset, an `int`, is not 0. -/
  seqs : ∀ q ∈ g.all mem, 3 ≤ q.ml ∧ 1 ≤ q.off ∧ q.off < 2 ^ 63
  /-- And of all: there are enough literals. Go makes sure that the output has room, by the size that `decode` gives. -/
  lits : ((g.all mem).map fun q => q.ll).sum ≤ g.llen
  room : g.pos + ((g.all mem).map fun q => q.ll + q.ml).sum + z.n ≤ g.room
  /-- Also the bytes behind the literals that a function may read, `Slack.n`, are not in the output. For `DecodeAll` that is up to its caller, as its doc comment says:
  literals that are not compressed are read where they are in the input. -/
  places : Places (g.rd z P) (g.wr v P)

structure Post (v : Asm.Arch) (P : Addr) (mem mem' : Mem) : Prop where
  result : match g.result mem with
    /- True. The output is what the format says, as far as `ctx.outPosition` says. The literals from `ctx.litPosition` on are left, for Go to copy, which slices
    them there. -/
    | some (l, o) => mem' (P + 8) = 1 ∧ num mem' g.ctx 24 = g.cnt ∧ o = bytes mem g.his g.hlen ++ bytes mem' g.out (num mem' g.ctx 104) ∧
        l = (bytes mem g.lit g.llen).drop (num mem' g.ctx 112) ∧ num mem' g.ctx 112 ≤ g.llen
    /- False, and `ctx.seqIndex` is the number of a sequence, which Go puts in its error. -/
    | none => mem' (P + 8) = 0 ∧ num mem' g.ctx 24 < g.cnt
  /-- Nothing else changes: only `seqIndex`, `outPosition` and `litPosition` in `ctx`; the output, behind the bytes that were there; the frame; and the result. -/
  same : ∀ a, ¬ InRegions (⟨g.ctx + 24, 8⟩ :: ⟨g.ctx + 104, 16⟩ :: ⟨g.out + BitVec.ofNat 64 g.pos, g.room - g.pos⟩ :: (stack (frame v) P ++ [⟨P + 8, 1⟩])) a 1 → mem' a = mem a
end Zstd.Exe
