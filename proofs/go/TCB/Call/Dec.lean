import TCB.Values
import Zstd.TCB.Memory
import decgo.decgo_gen
/-! Where a call of a `sequenceDecs_decode_…` finds what Go gives it, and what it returns. `Sync.lean` uses the first part too. -/
open Go2Lean Bridge Zstd Zstd.Seq
open VG (Mem Addr Region InRegions)
namespace decgo
open Zstd.Dec (In)
/-- What the contracts say of the decoder. -/
abbrev inp (s : sequenceDecs) : In := (⟨(s.br.getD default).«in».data.toList.map (·.toNat), (s.br.getD default).value.toNat, (s.br.getD default).cursor.toBitVec.toNat, (s.br.getD default).bitsRead.toNat, fun | .ll => (s.litLengths.fse.getD default).dt.data.toList.map (·.toNat) | .ml => (s.matchLengths.fse.getD default).dt.data.toList.map (·.toNat) | .off => (s.offsets.fse.getD default).dt.data.toList.map (·.toNat), fun | .ll => (s.litLengths.fse.getD default).actualTableLog.toNat | .ml => (s.matchLengths.fse.getD default).actualTableLog.toNat | .off => (s.offsets.fse.getD default).actualTableLog.toNat, fun | .ll => (s.litLengths.fse.getD default).maxBits.toNat | .ml => (s.matchLengths.fse.getD default).maxBits.toNat | .off => (s.offsets.fse.getD default).maxBits.toNat, fun | .ll => s.litLengths.state.state.toNat | .ml => s.matchLengths.state.state.toNat | .off => s.offsets.state.state.toNat, ⟨(s.prevOffset.data[0]!).toBitVec.toNat, (s.prevOffset.data[1]!).toBitVec.toNat, (s.prevOffset.data[2]!).toBitVec.toNat⟩⟩ : Zstd.Dec.In)
/-- Where the assembly of `decode` and `decodeSync` finds what it reads from. -/
structure Source where
  (s br ctx inn : Addr)
  dt : Part → Addr
/-- Where it finds what Go gives it. -/
structure Where extends Source where
  seqs : Addr
/-- The word of a table that a part's `fse.dt` has. -/
def word (s : sequenceDecs) (p : Part) (i : Nat) : Nat := ((inp s).tab p).getD i 0
/-- A number of a sequence, of 64 bits. -/
def vals (q : seqVals) : BitVec 64 × BitVec 64 × BitVec 64 := (q.ll.toBitVec, q.ml.toBitVec, q.mo.toBitVec)
/-- The decoder `s`, with its reader and tables, is in memory. -/
structure Reads (w : Source) (m : Mem) (s : sequenceDecs) : Prop where
  inn : bn m w.inn (s.br.getD default).«in».data.size = (inp s).inn
  value : m.readW (w.br + 24) 64 = (s.br.getD default).value.toBitVec
  cursor : m.readW (w.br + 32) 64 = (s.br.getD default).cursor.toBitVec
  bitsRead : m (w.br + 40) = (s.br.getD default).bitsRead.toBitVec
  tab : ∀ p i, i < 512 → num m (w.dt p) (8 * i) = word s p i
  prev : m.readW (w.s + 144) 64 = (s.prevOffset.data[0]!).toBitVec ∧ m.readW (w.s + 152) 64 = (s.prevOffset.data[1]!).toBitVec ∧ m.readW (w.s + 160) 64 = (s.prevOffset.data[2]!).toBitVec
  seqSize : m.readW (w.s + 256) 64 = s.seqSize.toBitVec
/-- So are the sequences `q`. -/
structure Holds (w : Where) (m : Mem) (s : sequenceDecs) (q : Slice seqVals) : Prop extends Reads w.toSource m s where
  seqs : ∀ i, i < q.data.size → (m.readW (w.seqs + BitVec.ofNat 64 (24 * i)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 8)) 64, m.readW (w.seqs + BitVec.ofNat 64 (24 * i + 16)) 64) = vals q.data[i]!

/-- What the assembly's contracts call these. There are `n` sequences. -/
def src (w : Source) (s : sequenceDecs) (n : Nat) : Dec.Src := ⟨w.s, w.br, w.ctx, w.inn, (s.br.getD default).«in».data.size, n, w.dt, fun p => 2 ^ (inp s).log p⟩
def given (w : Where) (s : sequenceDecs) (q : Slice seqVals) : Dec.Given := ⟨src w.toSource s q.data.size, w.seqs⟩
/-- What `decode` and `decodeSync` put at the start of their contexts. -/
structure Starts (m : Mem) (w : Source) (s : sequenceDecs) (n : Nat) : Prop where
  inn : m.readW w.br 64 = w.inn
  tabs : ∀ p : Part, m.readW (w.ctx + BitVec.ofNat 64 (24 * p.n)) 64 = w.dt p
  states : ∀ p : Part, num m w.ctx (72 + 8 * p.n) = (inp s).state p
  iteration : num m w.ctx 96 + 1 = n
/-- What `decode` puts in the context for the assembly, whose arguments are at `P`, and that Go's objects are apart. -/
structure At (v : Huff.V) (P : Addr) (m : Mem) (w : Where) (s : sequenceDecs) (q : Slice seqVals) : Prop extends Starts m w.toSource s q.data.size where
  args : m.readW P 64 = w.s ∧ m.readW (P + 8) 64 = w.br ∧ m.readW (P + 16) 64 = w.ctx
  seqs : m.readW (w.ctx + 104) 64 = w.seqs
  litRemain : num m w.ctx 128 = s.literals.data.size
  places : Places ((given w s q).rd P) ((given w s q).wr v P)

/-- The decoder that an assembly function leaves in memory: another reader, other repeated offsets and another size. -/
def behind (w : Source) (m : Mem) (s : sequenceDecs) : sequenceDecs := { s with
  br := some { (s.br.getD default) with value := ⟨m.readW (w.br + 24) 64⟩, cursor := int m (w.br + 32), bitsRead := ⟨m (w.br + 40)⟩ }
  prevOffset := ⟨#[int m (w.s + 144), int m (w.s + 152), int m (w.s + 160)], by simp⟩, seqSize := int m (w.s + 256) }
/-- The sequences that are in memory at `a`, as many as `q` has. -/
def seqsOf (m : Mem) (a : Addr) (q : Slice seqVals) : Slice seqVals :=
  ⟨((List.range q.data.size).map fun i => { ll := int m (a + BitVec.ofNat 64 (24 * i)), ml := int m (a + BitVec.ofNat 64 (24 * i + 8)), mo := int m (a + BitVec.ofNat 64 (24 * i + 16)) }).toArray, by simpa using q.size_lt⟩
/-- What the function does not give back is as it was, also the fields of `s` and of its reader that `behind` takes from before the call. -/
def Others (w : Where) (q : Slice seqVals) (v : Huff.V) (P : Addr) (m m' : Mem) : Prop := ∀ a, ¬ InRegions (⟨w.s + 144, 24⟩ :: ⟨w.s + 256, 8⟩ :: ⟨w.br + 24, 17⟩ :: ⟨w.ctx + 96, 8⟩ :: ⟨w.ctx + 128, 8⟩ ::
  ⟨w.seqs, 24 * q.data.size⟩ :: (stack (Dec.frame v) P ++ [⟨P + 24, 8⟩])) a 1 → m' a = m a
end decgo
