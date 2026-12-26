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

/-! Four streams. -/
/-- The entries for a code are all that begin with its bits. `ReadTable` makes such tables. -/
def Table.Prefix (T : Table) : Prop :=
  ∀ x y, x < 2 ^ T.L → y < 2 ^ T.L → x / 2 ^ (T.L - T.entry x % 256) = y / 2 ^ (T.L - T.entry x % 256) → T.entry y = T.entry x
/-- Where stream `i` of four starts: six bytes with the sizes of the first three come before them. RFC 8878, 4.2.2. -/
def from4 (src : List Nat) : Nat → Nat
  | 0 => 6
  | i + 1 => from4 src i + (src.getD (2 * i) 0 + 256 * src.getD (2 * i + 1) 0)
/-- Stream `i`. The last one has all that is left. -/
def part (src : List Nat) (i : Nat) : List Nat := (src.drop (from4 src i)).take ((if i < 3 then from4 src (i + 1) else src.length) - from4 src i)
/-- How many bytes each stream but the last decodes to, if `n` are to come out. -/
def every (n : Nat) : Nat := (n + 3) / 4
/-- What stream `i` puts into the output. -/
def slot (out : List Nat) (i : Nat) : List Nat := (out.drop (every out.length * i)).take (every out.length)
/-- `out` is what the four streams decode to. -/
structure Decodes4 (T : Table) (src out : List Nat) : Prop where
  sizes : from4 src 3 < src.length ∧ 3 * every out.length ≤ out.length
  streams : ∀ i, i < 4 → (part src i).getLastD 0 ≠ 0 ∧ Decodes T (stream (part src i)) (start (part src i)) (slot out i)
/-- The stream `inn` is in the input from byte `s` on. -/
def Within (src inn : List Nat) (s : Nat) : Prop := s + inn.length ≤ src.length ∧ inn = (src.drop s).take inn.length
/-- What a `decompress4x_…main_loop_asm` asks for: the four readers are full, their streams are at `st` in the input, and there is room for `limit` symbols of each. -/
structure Asked4 (src : List Nat) (inn : Nat → List Nat) (r : Nat → Rd) (cap ev limit : Nat) (st : Nat → Nat) : Prop where
  streams : ∀ i, i < 4 → Within src (inn i) (st i) ∧ (r i).Full (inn i)
  room : limit ≤ ev ∧ 3 * ev + limit ≤ cap
/-- It decoded `k` symbols of each stream, and left the readers at `r'` and the output `dst'`. A reader can be below the start of its stream: `o` and `c` say where in the
input. In `value` there is a one bit just below the bits that are left. -/
structure Looped4 (T : Table) (src : List Nat) (r r' : Nat → Rd) (dst dst' : List Nat) (ev limit : Nat) (st : Nat → Nat) (k : Nat) : Prop where
  size : k ≤ limit ∧ dst'.length = dst.length
  out : ∀ i, i < 4 → ∀ j, j < k → dst'.getD (ev * i + j) 0 = sym T (stream src) (8 * st i + (r i).at) j
  readers : ∀ i, i < 4 → ∃ o c, o + 8 ≤ src.length ∧ c ≤ 7 ∧ 8 * o + 64 - c = pos T (stream src) (8 * st i + (r i).at) k ∧
    (r' i).o = (o + 2 ^ 64 - st i) % 2 ^ 64 ∧ (r' i).v = (stream src / 2 ^ (8 * o) % 2 ^ 64 ||| 1) * 2 ^ c % 2 ^ 64
end Zstd.Huff
