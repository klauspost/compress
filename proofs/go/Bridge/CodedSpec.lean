import Bridge.TreeSpec
/-! What huff0's `compress1xDo` and `compress4X` write: streams that a decoder turns back into the input. **Trusted.** -/
namespace Zstd.Written
open Zstd.Huff
/-- `lens` and `vals` are the codes of a table whose longest has `L` bits, as `Chosen` has them: a complete code, and a symbol's code is the one that a decoder has. -/
structure Code (lens vals : List Nat) (L : Nat) : Prop where
  complete : Complete L lens
  code : ∀ n, n < lens.length → lens.getD n 0 ≠ 0 →
    vals.getD n 0 < 2 ^ lens.getD n 0 ∧ first (lens.map (weight L)) n = vals.getD n 0 * 2 ^ (L - lens.getD n 0)
/-- Every byte of the input has a code. -/
def Known (lens src : List Nat) : Prop := ∀ b ∈ src, b < lens.length ∧ lens.getD b 0 ≠ 0
/-- `T` is the table that a decoder makes from the lengths. Nothing is said of entries that no code has, and with a complete code there are none. -/
def Reads (T : Table) (lens : List Nat) (L : Nat) : Prop := T.L = L ∧ Entries L (lens.map (weight L)) T.entry
/-- What `compress1xDo` promises: it adds one stream to `dst`. Its last byte is not 0, so a decoder finds where it starts. With the table for these lengths, a decoder gets
`src` from it, and no bit is left or missing. -/
def Streamed (dst new src lens : List Nat) (L : Nat) : Prop := ∃ bs, new = dst ++ bs ∧ (∀ b ∈ bs, b < 256) ∧ bs.getLastD 0 ≠ 0 ∧
  ∀ T, Reads T lens L → Decodes T (stream bs) (start bs) src
/-- What `compress4X` promises, if it returns no error: it adds the sizes of three streams and four streams, as RFC 8878, 4.2.2, wants them. For less than 6 bytes
the format has no four streams (3.1.1.3.1.1, erratum 7297), and other decoders refuse them. -/
def Streamed4 (dst new src lens : List Nat) (L : Nat) : Prop := 6 ≤ src.length ∧ ∃ bs, new = dst ++ bs ∧ (∀ b ∈ bs, b < 256) ∧ ∀ T, Reads T lens L → Decodes4 T bs src
theorem Chosen.toCode {counts lens vals : List Nat} {L : Nat} (h : Chosen counts lens vals L) : Code lens vals L :=
  ⟨h.complete, fun n q => h.code n (by rw [← h.size]; exact q)⟩
end Zstd.Written
