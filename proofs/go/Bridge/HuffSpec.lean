import Zstd.Spec.Huff
import Zstd.Huff.Fn
/-! What Go must give huff0's assembly, and what it gets back, in Go's terms: its slices are lists and its integers numbers, with no memory or addresses. **Trusted.** -/
namespace Zstd.Huff
/-- A Huffman stream as one little-endian number. -/
def stream : List Nat → Nat
  | [] => 0
  | b :: t => b + 256 * stream t
/-- Where a stream starts: at the highest one bit of its last byte, which is not part of it. -/
def start (src : List Nat) : Nat := 8 * (src.length - 1) + Nat.log2 (src.getLastD 0)
/-- `out` is what the stream decodes to from bit `p` down, with no bit left and none missing. -/
def Decodes (T : Table) (N p : Nat) (out : List Nat) : Prop :=
  (∀ i, i < out.length → out.getD i 0 = sym T N p i ∧ T.entry (peek N (pos T N p i) T.L) % 256 ≤ pos T N p i) ∧ pos T N p out.length = 0

/-- The fields of a `bitReaderShifted`: `off`, `bitsRead` and `value`. -/
structure Rd where
  (o c v : Nat)
/-- The next bit to read is just below this one. -/
def Rd.at (r : Rd) : Nat := 8 * r.o + 64 - r.c
/-- `value` is the 8 bytes of the stream at `off`, shifted by the `bitsRead` bits that are consumed. -/
structure Rd.Ok (r : Rd) (src : List Nat) : Prop where
  off : r.o ≤ src.length
  bits : r.c ≤ 64
  value : r.v = stream src / 2 ^ (8 * r.o) % 2 ^ 64 * 2 ^ r.c % 2 ^ 64
/-- What the loops ask of the reader, which `canUseAsm` and `prepareForAsm` see to. -/
structure Rd.Full (r : Rd) (src : List Nat) : Prop extends r.Ok src where
  window : r.o + 8 ≤ src.length
  few : r.c ≤ 7
/-- A `decompress1x_…main_loop_asm` left the reader at `r'` after `k` symbols, and the output `dst'`. -/
structure Looped (T : Table) (src : List Nat) (r r' : Rd) (dst dst' : List Nat) (k : Nat) : Prop where
  size : k ≤ dst.length ∧ dst'.length = dst.length
  out : ∀ i, i < k → dst'.getD i 0 = sym T (stream src) r.at i
  rest : ∀ i, k ≤ i → dst'.getD i 0 = dst.getD i 0
  reader : r'.Full src
  at' : r'.at = pos T (stream src) r.at k
end Zstd.Huff
