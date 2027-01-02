import TCB.Values
import Zstd.TCB.Memory
import huffgo.huffgo_gen
/-! Where a call of a `decompress1x_…main_loop_asm` finds what Go gives it, and what it returns. -/
open Go2Lean Bridge Zstd Zstd.Huff Zstd.Huff1
open VG (Mem Addr Region InRegions)
namespace huffgo
/-- The table of `d`. -/
abbrev tb (d : Decoder) : Table := ⟨d.actualTableLog.toNat, fun x => (d.dt.single.data.toList.map (·.entry.toNat)).getD x 0⟩
/-- Where the assembly finds what Go gives it. -/
structure Where where
  (ctx br tbl out src : Addr)

/-- The decoder `d`, the reader `b` and the output `dst` are in memory. -/
structure Holds (w : Where) (m : Mem) (d : Decoder) (b : bitReaderShifted) (dst : Slice UInt8) : Prop where
  src : bn m w.src b.«in».data.size = nb b.«in»
  off : (m.readW (w.br + 24) 64).toNat = b.off.toNat
  value : (m.readW (w.br + 32) 64).toNat = b.value.toNat
  bitsRead : (m (w.br + 40)).toNat = b.bitsRead.toNat
  out : bn m w.out dst.data.size = nb dst
  tbl : ∀ x, x < d.dt.single.data.size → (m.readW (w.tbl + BitVec.ofNat 64 (2 * x)) 16).toNat = (d.dt.single.data[x]!).entry.toNat

/-- What the assembly's contract calls these. -/
def given (w : Where) (d : Decoder) (b : bitReaderShifted) (dst : Slice UInt8) : Given :=
  ⟨w.ctx, w.br, w.tbl, w.out, w.src, b.«in».data.size, dst.data.size, tb d, b.off.toNat, b.bitsRead.toNat⟩

/-- What `Decompress1X` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. `places` takes the table to have only the
entries that `actualTableLog` says, and `whole` says it of all. -/
structure At (P : Addr) (m : Mem) (w : Where) (d : Decoder) (b : bitReaderShifted) (dst : Slice UInt8) : Prop where
  arg : m.readW P 64 = w.ctx
  ptrs : m.readW w.ctx 64 = w.br ∧ m.readW (w.ctx + 16) 64 = w.out ∧ m.readW (w.ctx + 32) 64 = w.tbl ∧ m.readW (w.ctx + 48) 64 = w.src ∧
    m.readW (w.ctx + 56) 64 = w.src + BitVec.ofNat 64 b.off.toNat ∧ m.readW w.br 64 = w.src
  peekBits : (m (w.ctx + 8)).toNat = 64 - d.actualTableLog.toNat
  outCap : (m.readW (w.ctx + 24) 64).toNat = dst.data.size
  places : Places ((given w d b dst).rd P) (given w d b dst).wr
  whole : 2 * d.dt.single.data.size + w.tbl.toNat < 2 ^ 48 ∧ ∀ r ∈ (given w d b dst).wr, r.Disjoint ⟨w.tbl, 2 * d.dt.single.data.size⟩

/-- The reader that is in memory, with the input of `b`. -/
def reader (w : Where) (m : Mem) (b : bitReaderShifted) : bitReaderShifted :=
  { «in» := b.«in», off := ⟨m.readW (w.br + 24) 64⟩, value := ⟨m.readW (w.br + 32) 64⟩, bitsRead := ⟨m (w.br + 40)⟩ }
/-- What a loop does not give back is as it was, also the slice in the reader, which `reader` takes from before the call. -/
def Others (w : Where) (dst : Slice UInt8) (m m' : Mem) : Prop := ∀ a, ¬ InRegions [⟨w.out, dst.data.size⟩, ⟨w.ctx + 40, 8⟩, ⟨w.br + 24, 17⟩] a 1 → m' a = m a
end huffgo
