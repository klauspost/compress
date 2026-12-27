import TCB.Values
import Zstd.TCB.Memory
import encgo.encgo_gen
/-! Where a call of an `encodeSeqs_…` finds what Go gives it, and what it returns. -/
open Go2Lean Bridge Zstd Zstd.Enc
open VG (Mem Addr Region InRegions)
namespace encgo
/-- The slices that the loop only reads. -/
structure Given where
  seqs : Slice seq
  tt : Part → Slice symbolTransform
  tb : Part → Slice UInt16
/-- Where the assembly finds what Go gives it. -/
structure Where where
  (ctx out seqs : Addr)
  (tt tb : Part → Addr)
/-- The number and the code of a sequence's part. -/
def num (q : seq) : Part → BitVec 32 | .off => q.offset.toBitVec | .ml => q.matchLen.toBitVec | .ll => q.litLen.toBitVec
def code (q : seq) : Part → BitVec 8 | .off => q.ofCode.toBitVec | .ml => q.mlCode.toBitVec | .ll => q.llCode.toBitVec
/-- They are in memory, and so is the output. -/
structure Holds (w : Where) (m : Mem) (g : Given) (out : Slice UInt8) : Prop where
  seqs : ∀ i, i < g.seqs.data.size → ∀ p : Part, m.readW (w.seqs + BitVec.ofNat 64 (16 * i + (8 - 4 * p.n))) 32 = num g.seqs.data[i]! p ∧ m (w.seqs + BitVec.ofNat 64 (16 * i + (14 - p.n))) = code g.seqs.data[i]! p
  tt : ∀ p c, c < (g.tt p).data.size → m.readW (w.tt p + BitVec.ofNat 64 (c * 8)) 32 = ((g.tt p).data[c]!).deltaNbBits.toBitVec ∧
    m.readW (w.tt p + BitVec.ofNat 64 (c * 8 + 4)) 16 = ((g.tt p).data[c]!).deltaFindState.toBitVec ∧ m (w.tt p + BitVec.ofNat 64 (c * 8 + 6)) = ((g.tt p).data[c]!).outBits.toBitVec
  tb : ∀ p i, i < (g.tb p).data.size → m.readW (w.tb p + BitVec.ofNat 64 (i * 2)) 16 = ((g.tb p).data[i]!).toBitVec
  out : bn m w.out out.data.size = nb out
/-- What the assembly's contract calls these, for the sequences behind number `stop` up to number `last`. -/
def given (w : Where) (g : Given) (stop last : Int64) (cap : Nat) (b : bitState) : Enc.Given :=
  ⟨w.ctx, w.out, w.seqs + BitVec.ofNat 64 (16 * (stop.toInt + 1).toNat), w.tt, w.tb, (last.toInt - stop.toInt).toNat, b.pos.toInt.toNat, cap, b.nb.toNat, fun p => (g.tb p).data.size⟩
/-- What `encodeSeqsChunk` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. `places` has only the sequences to write, and `whole`
says it of all. -/
structure At (v : Huff.V) (P : Addr) (m : Mem) (w : Where) (g : Given) (stop last : Int64) (cap : Nat) (b : bitState) (s : Part → UInt16) : Prop where
  arg : m.readW P 64 = w.ctx
  seqs : m.readW w.ctx 64 = w.seqs + BitVec.ofNat 64 (16 * last.toInt.toNat)
  count : (m.readW (w.ctx + 8) 64).toNat = (last.toInt - stop.toInt).toNat
  out : m.readW (w.ctx + 16) 64 = w.out
  wait : (m.readW (w.ctx + 40) 64).toNat = b.pos.toInt.toNat ∧ (m.readW (w.ctx + 48) 64).toNat = b.c.toNat ∧ (m.readW (w.ctx + 56) 64).toNat = b.nb.toNat
  tt : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (64 + 8 * p.n)) 64 = w.tt p
  tb : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (88 + 8 * p.n)) 64 = w.tb p
  states : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16 = (s p).toBitVec
  places : Places ((given w g stop last cap b).rd P) ((given w g stop last cap b).wr v P)
  whole : w.seqs.toNat + 16 * g.seqs.data.size < 2 ^ 48 ∧ ∀ r ∈ (given w g stop last cap b).wr v P, r.Disjoint ⟨w.seqs, 16 * g.seqs.data.size⟩

/-- The bits that wait and the states that are in memory. -/
def waiting (w : Where) (m : Mem) : bitState := { c := ⟨m.readW (w.ctx + 48) 64⟩, nb := ⟨m.readW (w.ctx + 56) 64⟩, pos := int m (w.ctx + 40) }
def states (w : Where) (m : Mem) (p : Part) : UInt16 := ⟨m.readW (w.ctx + BitVec.ofNat 64 (112 + 2 * p.n)) 16⟩
/-- The arguments of `encodeSeqsChunk` that it only reads. -/
abbrev tabs (seqs : Slice seq) (t1 t2 t3 : Slice symbolTransform) (n1 n2 n3 : Slice UInt16) : Given := ⟨seqs, fun | .off => t1 | .ml => t2 | .ll => t3, fun | .off => n1 | .ml => n2 | .ll => n3⟩
abbrev three (a b c : UInt16) : Part → UInt16 | .off => a | .ml => b | .ll => c
end encgo
