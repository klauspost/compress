import TCB.Coded
/-! What huff0's `buildCTableLog` makes for `appendHeader`, and for the functions that write the streams. -/
namespace Zstd.Written
open Zstd.Huff
/-- `lens` and `vals` are the codes for symbols that come `counts` times, up to the last that is used. The lengths are those of a complete code whose longest has
`L` bits, and exactly the used symbols have one. The code of a symbol is the one that a decoder has for it: it fills the entries of the table that begin
with these bits, and `first` of `WeightSpec` says that these are the symbol's. -/
structure Chosen (counts lens vals : List Nat) (L : Nat) : Prop where
  complete : Complete L lens
  size : lens.length = counts.length
  used : ∀ n, n < counts.length → (lens.getD n 0 = 0 ↔ counts.getD n 0 = 0)
  code : ∀ n, n < counts.length → lens.getD n 0 ≠ 0 →
    vals.getD n 0 < 2 ^ lens.getD n 0 ∧ first (lens.map (weight L)) n = vals.getD n 0 * 2 ^ (L - lens.getD n 0)
theorem Chosen.toCode {counts lens vals : List Nat} {L : Nat} (h : Chosen counts lens vals L) : Code lens vals L :=
  ⟨h.complete, fun n q => h.code n (by rw [← h.size]; exact q)⟩
end Zstd.Written
