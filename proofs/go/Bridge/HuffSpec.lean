import TCB.Huff
/-! What huff0's assembly promises, in Go's terms: its slices are lists and its integers numbers, with no memory or addresses. -/
namespace Zstd.Huff
/-- The next bit to read is just below this one. -/
def Rd.at (r : Rd) : Nat := 8 * r.o + 64 - r.c
/-- A `decompress1x_…main_loop_asm` left the reader at `r'` after `k` symbols, and the output `dst'`. -/
structure Looped (T : Table) (src : List Nat) (r r' : Rd) (dst dst' : List Nat) (k : Nat) : Prop where
  size : k ≤ dst.length ∧ dst'.length = dst.length
  out : ∀ i, i < k → dst'.getD i 0 = sym T (stream src) r.at i
  rest : ∀ i, k ≤ i → dst'.getD i 0 = dst.getD i 0
  reader : r'.Full src
  at' : r'.at = pos T (stream src) r.at k

/-- It decoded `k` symbols of each stream, and left the readers at `r'` and the output `dst'`. A reader can be below the start of its stream: `o` and `c` say where in the
input. In `value` there is a one bit just below the bits that are left. -/
structure Looped4 (T : Table) (src : List Nat) (r r' : Nat → Rd) (dst dst' : List Nat) (ev limit : Nat) (st : Nat → Nat) (k : Nat) : Prop where
  size : k ≤ limit ∧ dst'.length = dst.length
  out : ∀ i, i < 4 → ∀ j, j < k → dst'.getD (ev * i + j) 0 = sym T (stream src) (8 * st i + (r i).at) j
  readers : ∀ i, i < 4 → ∃ o c, o + 8 ≤ src.length ∧ c ≤ 7 ∧ 8 * o + 64 - c = pos T (stream src) (8 * st i + (r i).at) k ∧
    (r' i).o = (o + 2 ^ 64 - st i) % 2 ^ 64 ∧ (r' i).v = (stream src / 2 ^ (8 * o) % 2 ^ 64 ||| 1) * 2 ^ c % 2 ^ 64
end Zstd.Huff
