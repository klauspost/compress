import Zstd.Spec.Seq
/-! RFC 8878's Table 18, "Repeated_Offsets". The table's last two rows contradict the RFC's text, and are written here as the text has it: the row
"1, 0, 2221, 2222, 1111", which takes Repeated_Offset1 less 1, is what the text says of the value 3, and the row behind it keeps 1111, and not 3333, as
Repeated_Offset3. -/
namespace Zstd.Seq
def table18 : List ((Nat × Nat) × Prev) := [((1114, 11), ⟨1111, 1, 4⟩), ((1, 22), ⟨1111, 1, 4⟩), ((2225, 22), ⟨2222, 1111, 1⟩), ((1114, 111), ⟨1111, 2222, 1111⟩),
  ((3336, 33), ⟨3333, 1111, 2222⟩), ((2, 22), ⟨1111, 3333, 2222⟩), ((3, 33), ⟨2222, 1111, 3333⟩), ((3, 0), ⟨2221, 2222, 1111⟩), ((1, 0), ⟨2222, 2221, 1111⟩)]
def check : Prev → List ((Nat × Nat) × Prev) → Bool
  | _, [] => true
  | r, ((v, l), r') :: t => let x := offset v l r; decide (x.2 = r' ∧ x.1 = r'.r1) && check r' t
example : check ⟨1, 4, 8⟩ table18 = true := by decide
end Zstd.Seq
