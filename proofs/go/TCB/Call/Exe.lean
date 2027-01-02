import TCB.Values
import Zstd.TCB.Memory
import decgo.decgo_gen
/-! Where a call of a `sequenceDecs_executeSimple_…` finds what Go gives it. -/
open Go2Lean Bridge Zstd Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Exe (by8)
open VG (Mem Addr Region InRegions)
namespace decgo
/-- Where the assembly finds what Go gives it. -/
structure WhereX where
  (ctx seqs out his lit : Addr)
/-- The sequences `q`, the output, the history and the literals are in memory. -/
structure HoldsX (w : WhereX) (m : Mem) (q : Slice seqVals) (out hist lits : Slice UInt8) : Prop where
  seqs : ∀ i, i < q.data.size → (m.readW (w.seqs + BitVec.ofNat 64 (24 * i)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 8)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 16)) 64) =
    (q.data[i]!.ll.toBitVec, q.data[i]!.ml.toBitVec, q.data[i]!.mo.toBitVec)
  out : bytes m w.out out.data.size = by8 (nb out)
  his : bytes m w.his hist.data.size = by8 (nb hist)
  lit : bytes m w.lit lits.data.size = by8 (nb lits)
/-- What the assembly's contract calls these. `c` is the capacity of the output. -/
def givenX (w : WhereX) (q : Slice seqVals) (hist lits : Slice UInt8) (t c : Int64) : Exe.Given :=
  ⟨w.ctx, w.seqs, w.out, w.his, w.lit, q.data.size, t.toInt.toNat, c.toInt.toNat, hist.data.size, lits.data.size⟩
/-- What `executeSimple` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. The slack `z` behind the literals is in their capacity. -/
structure AtX (v : Asm.Arch) (z : Slack) (P : Addr) (m : Mem) (w : WhereX) (q : Slice seqVals) (hist lits : Slice UInt8) (t win c : Int64) : Prop where
  arg : m.readW P 64 = w.ctx
  ptrs : m.readW w.ctx 64 = w.seqs ∧ m.readW (w.ctx + 32) 64 = w.out ∧ m.readW (w.ctx + 56) 64 = w.his ∧ m.readW (w.ctx + 80) 64 = w.lit
  nums : num m w.ctx 8 = q.data.size ∧ num m w.ctx 64 = hist.data.size ∧ num m w.ctx 24 = 0 ∧ num m w.ctx 104 = t.toInt.toNat ∧ num m w.ctx 112 = 0 ∧ num m w.ctx 120 = win.toInt.toNat
  places : Places ((givenX w q hist lits t c).rd z P) ((givenX w q hist lits t c).wr v P)

end decgo
