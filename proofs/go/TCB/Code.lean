import Zstd.TCB.Enc
import Zstd.TCB.Fse
/-! What zstd's `buildCTable` must make: an encoding table that the decoding table of RFC 8878 undoes. -/
namespace Zstd.Enc
variable (T : Table) (L : Nat) (c : List Int)
/-- For the state behind the last code, `i`, `cState.init` counts so many bits, and takes it from this place. -/
abbrev Table.lead (i : Nat) : Nat := (T.bits i + 32768) / 65536
abbrev Table.first (i : Nat) : Int := (((65536 * T.lead i - T.bits i) / 2 ^ T.lead i : Nat) : Int) + T.find i
/-- `init` stays in the table for each symbol `i` that has a cell, and finds a state whose cell is one for `i`. The first line says that Go's numbers of 32 bits are these ones. `Steps` doesn't give this:
it leaves open much of `bits`. -/
def Table.Starts : Prop := ∀ i, i < c.length → c.getD i 0 ≠ 0 →
  T.bits i ≤ 65536 * T.lead i ∧ T.lead i ≤ L ∧
  0 ≤ T.first i ∧ (T.first i).toNat < 2 ^ L ∧ 2 ^ L ≤ T.next (T.first i).toNat ∧ T.next (T.first i).toNat < 2 * 2 ^ L ∧ (Fse.cell L c (T.next (T.first i).toNat - 2 ^ L)).sym = i
/-- `T` steps as the decoding table that RFC 8878, 4.1.1, has for the table log `L` and the probabilities `c`, the other way around. The states count from `2^L` up. In each of them, each
symbol `i` that has a cell leaves at most `L` bits, has its place in the table, and leads to a state whose cell is one for `i`. That cell reads as many bits, and leads back. -/
def Table.Steps : Prop := ∀ i s, i < c.length → c.getD i 0 ≠ 0 → 2 ^ L ≤ s → s < 2 * 2 ^ L →
  T.out s i ≤ L ∧ 0 ≤ T.place s i ∧ (T.place s i).toNat < 2 ^ L ∧ 2 ^ L ≤ T.step s i ∧ T.step s i < 2 * 2 ^ L ∧
  let d := Fse.cell L c (T.step s i - 2 ^ L)
  d.sym = i ∧ d.bits = T.out s i ∧ d.base + s % 2 ^ T.out s i = s - 2 ^ L
/-- `T` is an encoding table for that decoding table. -/
def Table.For : Prop := T.Steps L c ∧ T.Starts L c
end Zstd.Enc
