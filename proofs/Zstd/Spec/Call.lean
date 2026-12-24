import Zstd.Huff.Fn
import VerifiedGarbage.TCB.Mem
/-! What all contracts say about where things are. **Trusted.** -/
namespace Zstd
open VG

/-- `rd` is what a function may read, and `wr` what it may write, and read. -/
structure Places (rd wr : List Region) : Prop where
  /-- Addresses are ones that an operating system gives a program. -/
  low : ∀ r ∈ rd ++ wr, r.base.toNat + r.len < 2 ^ 48
  /-- What it writes overlaps nothing else that it is given. **Callers have to see to that**: nothing is said of what happens otherwise. -/
  apart : wr.Pairwise Region.Disjoint ∧ ∀ w ∈ wr, ∀ r ∈ rd, w.Disjoint r
/-- The part of its stack frame that a function keeps values in: `f.2` of them, of 8 bytes, from `f.1` bytes below its arguments on. These are at `P`.
Above the values are the saved registers that Go's assembler adds, and on arm64 the return address is below them. -/
def stack (f : Nat × Nat) (P : Addr) : List Region := if f.2 = 0 then [] else [⟨P - BitVec.ofNat 64 f.1, 8 * f.2⟩]
/-- The number of 8 bytes that lies `d` bytes behind `a`. -/
def num (mem : Mem) (a : Addr) (d : Nat) : Nat := (mem.readW (a + BitVec.ofNat 64 d) 64).toNat
/-- The `n` bytes from `a` on. -/
def bytes (mem : Mem) (a : Addr) (n : Nat) : List Byte := (List.range n).map fun i => mem (a + BitVec.ofNat 64 i)
end Zstd
