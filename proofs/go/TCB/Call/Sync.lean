import TCB.Call.Dec
/-! Where a call of a `sequenceDecs_decodeSync_…` finds what Go gives it, and what it returns. -/
open Go2Lean Bridge Zstd Zstd.Seq
open Zstd.Exe (by8)
open Zstd.Sync (Kind)
open VG (Mem Addr Region InRegions)
namespace decgo
/-- Where the assembly finds what Go gives it. -/
structure WhereS extends Source where
  (out lit his : Addr)
/-- The decoder `s`, with its reader and tables, its output and its literals, and the history are in memory. -/
structure HoldsS (w : WhereS) (m : Mem) (s : sequenceDecs) (hist : Slice UInt8) : Prop extends Reads w.toSource m s where
  out : bytes m w.out s.out.data.size = by8 (nb s.out)
  lit : bytes m w.lit s.literals.data.size = by8 (nb s.literals)
  his : bytes m w.his hist.data.size = by8 (nb hist)
/-- The function that Go calls. -/
def kindOf (useSafe lte56bits : Bool) : Kind := if useSafe then .safe else if lte56bits then .one else .two
/-- What the assembly's contract calls these. The output has `room` bytes in all. -/
def givenS (w : WhereS) (s : sequenceDecs) (hist : Slice UInt8) (room : Nat) : Sync.Given :=
  ⟨src w.toSource s s.nSeqs.toInt.toNat, w.out, w.lit, w.his, s.out.data.size, room, s.literals.data.size, hist.data.size⟩
/-- What `decodeSyncSimple` puts in the context for the assembly, whose arguments are at `P`, and that Go's objects are apart. The slack behind the literals is in their capacity. -/
structure AtS (v : Huff.V) (k : Kind) (P : Addr) (m : Mem) (w : WhereS) (s : sequenceDecs) (hist : Slice UInt8) (room : Nat) (win : Int64) : Prop
    extends Starts m w.toSource s s.nSeqs.toInt.toNat where
  args : m.readW P 64 = w.s ∧ m.readW (P + 8) 64 = w.br ∧ m.readW (P + 16) 64 = w.ctx
  ptrs : m.readW (w.ctx + 112) 64 = w.out ∧ m.readW (w.ctx + 144) 64 = w.lit ∧ m.readW (w.ctx + 176) 64 = w.his
  nums : num m w.ctx 104 = s.literals.data.size ∧ num m w.ctx 128 = room ∧ num m w.ctx 136 = s.out.data.size ∧ num m w.ctx 184 = hist.data.size ∧ num m w.ctx 200 = win.toInt.toNat
  places : Places ((givenS w s hist room).rd k P) ((givenS w s hist room).wr v P)

/-- What the function does not give back is as it was, also the fields of `s` and of its reader that `behind` takes from before the call. -/
def OthersS (w : WhereS) (s : sequenceDecs) (room : Nat) (v : Huff.V) (P : Addr) (m m' : Mem) : Prop := ∀ a, ¬ InRegions (⟨w.s + 144, 24⟩ :: ⟨w.s + 256, 8⟩ :: ⟨w.br + 24, 17⟩ :: ⟨w.ctx + 104, 8⟩ :: ⟨w.ctx + 136, 8⟩ ::
  ⟨w.ctx + 168, 8⟩ :: ⟨w.ctx + 208, 24⟩ :: ⟨w.out + BitVec.ofNat 64 s.out.data.size, room - s.out.data.size⟩ :: (stack (Sync.frame v) P ++ [⟨P + 24, 8⟩])) a 1 → m' a = m a
end decgo
