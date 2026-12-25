import Bridge.Mem
import Bridge.Slice
/-! Memory as go2lean's integers and slices of bytes. -/
namespace Bridge
open Go2Lean Zstd
open VG (Mem Addr Region InRegions)
/-- A word of the memory as Go's `int`. -/
def int (m : Mem) (a : Addr) : Int64 := ⟨⟨m.readW a 64⟩⟩
theorem int_num {m : Mem} {a : Addr} {k n : Nat} (e : num m a k = n) (h : n < 2 ^ 63) : (int m (a + BitVec.ofNat 64 k)).toInt = n := by
  rw [show (int m (a + BitVec.ofNat 64 k)).toInt = (m.readW (a + BitVec.ofNat 64 k) 64).toInt from rfl, BitVec.toInt_eq_toNat_cond, ite_eq_left (by unfold num at e; omega)]
  exact congrArg Int.ofNat e
/-- The `n` bytes from `a` as a slice. -/
def slice (m : Mem) (a : Addr) (n : Nat) (h : n < 2 ^ 63) : Slice UInt8 := ⟨((List.range n).map fun i => (⟨m (a + BitVec.ofNat 64 i)⟩ : UInt8)).toArray, by simpa using h⟩
theorem slice_size {m a n h} : (slice m a n h).data.size = n := by simp [slice]
theorem slice_bn {m a n h} : nb (slice m a n h) = bn m a n := by simp only [bn, nb, slice, List.map_map]; exact List.map_congr_left fun j _ => rfl
end Bridge
