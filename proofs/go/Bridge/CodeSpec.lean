import Zstd.Spec.Enc
import Zstd.Spec.Fse
/-! What zstd's `buildCTable` must make: an encoding table that the decoding table of RFC 8878 undoes. **Trusted.** -/
namespace Zstd.Enc
/-- `T` is an encoding table for the decoding table that RFC 8878, 4.1.1, has for the table log `L` and the probabilities `c`. The states count from `2^L` up. In each of them, each
symbol `i` that has a cell leaves at most `L` bits, has its place in the table, and leads to a state whose cell is one for `i`. That cell reads as many bits, and leads back. -/
def Table.For (T : Table) (L : Nat) (c : List Int) : Prop := ∀ i s, i < c.length → c.getD i 0 ≠ 0 → 2 ^ L ≤ s → s < 2 * 2 ^ L →
  T.out s i ≤ L ∧ 0 ≤ T.place s i ∧ (T.place s i).toNat < 2 ^ L ∧ 2 ^ L ≤ T.step s i ∧ T.step s i < 2 * 2 ^ L ∧
  let d := Fse.cell L c (T.step s i - 2 ^ L)
  d.sym = i ∧ d.bits = T.out s i ∧ d.base + s % 2 ^ T.out s i = s - 2 ^ L
end Zstd.Enc
