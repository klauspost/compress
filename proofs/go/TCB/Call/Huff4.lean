import TCB.Call.Huff1
/-! The same for the `decompress4x_…main_loop_asm`. -/
open Go2Lean Bridge Zstd Zstd.Huff Zstd.Huff4
open VG (Mem Addr Region InRegions)
namespace huffgo
/-- A place in the reader of stream `j`, in the array of four. -/
def rdAt (w : Where) (j d : Nat) : Addr := w.br + BitVec.ofNat 64 (48 * j + d)
/-- The decoder `d`, the readers `br`, the output `dst` and the input `src` are in memory. -/
structure Holds4 (w : Where) (m : Mem) (d : Decoder) (br : Slice bitReaderShifted) (dst src : Slice UInt8) : Prop where
  src : bn m w.src src.data.size = nb src
  off : ∀ j, j < 4 → (m.readW (rdAt w j 24) 64).toNat = (br.data[j]!).off.toNat
  value : ∀ j, j < 4 → (m.readW (rdAt w j 32) 64).toNat = (br.data[j]!).value.toNat
  bitsRead : ∀ j, j < 4 → (m (rdAt w j 40)).toNat = (br.data[j]!).bitsRead.toNat
  out : bn m w.out dst.data.size = nb dst
  tbl : ∀ x, x < d.dt.single.data.size → (m.readW (w.tbl + BitVec.ofNat 64 (2 * x)) 16).toNat = (d.dt.single.data[x]!).entry.toNat

/-- What the assembly's contract calls these. -/
def given4 (w : Where) (d : Decoder) (br : Slice bitReaderShifted) (dst src : Slice UInt8) (ev limit : Int64) : Huff4.Given :=
  ⟨w.ctx, w.br, w.tbl, w.out, w.src, src.data.size, dst.data.size, ev.toInt.toNat, limit.toInt.toNat, tb d, fun i => from4 (nb src) i.n,
    fun i => from4 (nb src) i.n + (br.data[i.n]!).off.toNat, fun i => (br.data[i.n]!).bitsRead.toNat⟩

/-- What `Decompress4X` puts in the context for the assembly, whose argument is at `P`, and that Go's objects are apart. `ip` and `inp` are its pointers into the input: to
the window of each reader, and to its stream. -/
structure At4 (v : V) (P : Addr) (m : Mem) (w : Where) (d : Decoder) (br : Slice bitReaderShifted) (dst src : Slice UInt8) (ev limit : Int64) : Prop where
  arg : m.readW P 64 = w.ctx
  ptrs : m.readW w.ctx 64 = w.br ∧ m.readW (w.ctx + 16) 64 = w.out ∧ m.readW (w.ctx + 32) 64 = w.tbl ∧
    m.readW (w.ctx + 48) 64 = w.out + BitVec.ofNat 64 limit.toInt.toNat ∧ m.readW (w.ctx + 56) 64 = w.src
  peekBits : (m (w.ctx + 8)).toNat = 64 - d.actualTableLog.toNat
  dstEvery : (m.readW (w.ctx + 24) 64).toNat = ev.toInt.toNat
  ip : ∀ j, j < 4 → m.readW (w.ctx + BitVec.ofNat 64 (64 + 8 * j)) 64 = w.src + BitVec.ofNat 64 (from4 (nb src) j + (br.data[j]!).off.toNat)
  inp : ∀ j, j < 4 → m.readW (rdAt w j 0) 64 = w.src + BitVec.ofNat 64 (from4 (nb src) j)
  places : Places ((given4 w d br dst src ev limit).rd P) ((given4 w d br dst src ev limit).wr v P)
  whole : 2 * d.dt.single.data.size + w.tbl.toNat < 2 ^ 48 ∧ ∀ r ∈ (given4 w d br dst src ev limit).wr v P, r.Disjoint ⟨w.tbl, 2 * d.dt.single.data.size⟩

def readers (w : Where) (m : Mem) (br : Slice bitReaderShifted) : Slice bitReaderShifted :=
  ⟨((List.range 4).map fun j => { «in» := (br.data[j]!).«in», off := ⟨m.readW (rdAt w j 24) 64⟩, value := ⟨m.readW (rdAt w j 32) 64⟩, bitsRead := ⟨m (rdAt w j 40)⟩ : bitReaderShifted }).toArray, by simp⟩
/-- What a loop does not give back is as it was, also the slices in the readers, which `readers` takes from before the call. -/
def Others4 (w : Where) (dst : Slice UInt8) (v : V) (P : Addr) (m m' : Mem) : Prop :=
  ∀ a, ¬ InRegions (⟨w.ctx + 40, 8⟩ :: ⟨w.out, dst.data.size⟩ :: (stack (frame v) P ++ (List.range 4).map fun j => ⟨rdAt w j 24, 16⟩)) a 1 → m' a = m a
end huffgo
