import Go2Lean
import Zstd.TCB.Call
/-! Go's values in memory. -/
open Go2Lean VG

namespace Zstd
/-- `n` numbers of `w` bytes each from `a`. -/
def nums (w : Nat) (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m.read (a + BitVec.ofNat 64 (w * i)) w).toNat
/-- `n` numbers of 16 bits with a sign. -/
def ints (m : Mem) (a : Addr) (n : Nat) : List Int := (List.range n).map fun i => (m.readW (a + BitVec.ofNat 64 (2 * i)) 16).toInt

/-- `n` bytes from `a`, as numbers. -/
def bn (m : Mem) (a : Addr) (n : Nat) : List Nat := (List.range n).map fun i => (m (a + BitVec.ofNat 64 i)).toNat
end Zstd

namespace Bridge
open Zstd
/-- The bytes of a slice. -/
abbrev nb (s : Slice UInt8) : List Nat := s.data.toList.map (·.toNat)
/-- A word of the memory as Go's `int`. -/
def int (m : Mem) (a : Addr) : Int64 := ⟨⟨m.readW a 64⟩⟩
/-- The `n` bytes from `a` as a slice. -/
def slice (m : Mem) (a : Addr) (n : Nat) (h : n < 2 ^ 63) : Slice UInt8 := ⟨((List.range n).map fun i => (⟨m (a + BitVec.ofNat 64 i)⟩ : UInt8)).toArray, by simpa using h⟩
end Bridge
