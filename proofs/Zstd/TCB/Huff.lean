set_option autoImplicit false
/-! What it means to decode Huffman-coded bytes with a table, as RFC 8878, 4.2.2, describes it: the stream is one little-endian number, read from
its highest bits down. -/
namespace Zstd.Huff

/-- The `L` bits of `N` just below bit `p`. If there are fewer, they are the highest of the `L`, and the others are 0. -/
def peek (N p L : Nat) : Nat := N * 2 ^ L / 2 ^ p % 2 ^ L

/-- A table has one entry for each value of the next `L` bits: the length of the code that they begin with in the low byte, and its symbol above. -/
structure Table where
  L : Nat
  entry : Nat → Nat
/-- Every code has at least one bit, and at most `L`. -/
structure Table.Valid (T : Table) : Prop where
  log : 1 ≤ T.L ∧ T.L ≤ 11
  bits : ∀ x, x < 2 ^ T.L → 1 ≤ T.entry x % 256 ∧ T.entry x % 256 ≤ T.L ∧ T.entry x < 65536

variable (T : Table) (N p : Nat)
/-- How many bits of `N` are left after `k` symbols, if `p` were at the start. That none are left at the end of a stream is for the caller to check. -/
def pos : Nat → Nat
  | 0 => p
  | k + 1 => pos k - T.entry (peek N (pos k) T.L) % 256
/-- Symbol `k`, counted from 0. -/
def sym (k : Nat) : Nat := T.entry (peek N (pos T N p k) T.L) / 256
end Zstd.Huff
