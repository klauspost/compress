import Zstd.Spec.Huff
/-! The example of RFC 8878, 4.2.2: the table that 4.2.1.3 gives, and the bitstream `00010000 00001101`, whose highest one bit is the final-bit flag.
The RFC contradicts itself here. Its Table 25 gives 4 the code 0000 and 5 the code 0001, and Table 26 has them the other way round, to encode "0145".
We take Table 25, which follows the rule in the text above it and is what huff0 does. By that table the same bits are "0154". -/
namespace Zstd.Huff
def example25 : Table := ⟨4, fun x => if x = 0 then 4 + 256 * 4 else if x = 1 then 4 + 256 * 5 else if x < 4 then 3 + 256 * 2 else if x < 8 then 2 + 256 * 1 else 1⟩
example : (List.range 4).map (sym example25 0b0000110100010000 11) = [0, 1, 5, 4] ∧ pos example25 0b0000110100010000 11 4 = 0 := by decide +kernel
/-! Near the start of a stream, fewer bits are left than the longest code has. `1` is 0, and `01` is 1. -/
example : (List.range 1).map (sym example25 0b11 1) = [0] ∧ pos example25 0b11 1 1 = 0 := by decide +kernel
example : (List.range 2).map (sym example25 0b1011 3) = [1, 0] ∧ pos example25 0b1011 3 2 = 0 := by decide +kernel
theorem example25_valid : example25.Valid := ⟨by decide, by decide +kernel⟩
end Zstd.Huff
