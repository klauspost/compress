import Bridge.DecSpec
import Bridge.Spec
import Zstd.Spec.Test
/-! What zstd's `bitReader.init` and `initialize` do: they find the start of the bitstream of the sequences, and read the first states. **Trusted.** -/
namespace Zstd.Dec
open Zstd.Seq

/-- The fields of a `bitReader`: `value`, `cursor` and `bitsRead`. -/
structure Bits where
  (value cursor used : Nat)
/-- The next bit to read is just below this one. -/
def Bits.at (r : Bits) : Nat := 8 * r.cursor + 64 - r.used
/-- `value` is the 8 bytes of the stream at `cursor`, and more than its bits are asked for only at the end of the stream. -/
structure Bits.Ok (r : Bits) (inn : List Nat) : Prop where
  value : r.value = Huff.stream inn / 2 ^ (8 * r.cursor) % 2 ^ 64
  cursor : r.cursor ≤ inn.length
  used : r.used ≤ 64 ∨ r.cursor = 0

/-- RFC 8878, 3.1.1.3.2.1.2: "The bitstream starts with initial FSE state values, each using the required number of bits in their respective accuracy, decoded previously from their
normalized distribution. It starts with Literals_Length_State, followed by Offset_State, and finally Match_Length_State." -/
def begin' (T : Part → Nat → Cell) (N : Nat) (log : Part → Nat) (p : Nat) : Option ((Part → Cell) × Nat) := do
  let (l, p) ← take N p (log .ll)
  let (o, p) ← take N p (log .off)
  let (m, p) ← take N p (log .ml)
  some (fun | .ll => T .ll l | .ml => T .ml m | .off => T .off o, p)
/-- The states in `g` are the ones that the stream has at bit `p`, and its reader is behind them. If the stream is too short, the reader says so. -/
def In.Begun (g : In) (p : Nat) : Prop :=
  match begin' g.table (Huff.stream g.inn) g.log p with
  | some (c, q) => g.used ≤ 64 ∧ (∀ k, cell k (g.state k) = c k) ∧ 8 * g.cursor + 64 - g.used = q
  | none => 64 < g.used
/-- What a table must be: `log` and `most` are `actualTableLog` and `maxBits`. -/
structure Usable (p : Part) (tab : List Nat) (log most : Nat) : Prop where
  size : tab.length = 512 ∧ log ≤ 9
  cells : ∀ i, i < 2 ^ log → Valid (2 ^ log) p (cell p (tab.getD i 0)) ∧ (cell p (tab.getD i 0)).extra ≤ most
  most : most ≤ if p = .off then 30 else 16
/-- The bytes `inn` as the bitstream of `n` sequences, for `lits` literals. -/
def sequences (T : Part → Nat → Cell) (log : Part → Nat) (prev : Prev) (inn : List Nat) (n lits : Nat) : Option (List Seq × State) :=
  if inn.getLastD 0 = 0 then none else do
    let (s, p) ← begin' T (Huff.stream inn) log (Huff.start inn)
    all T (Huff.stream inn) n ⟨p, s, prev, lits⟩

/-- What code `c` means: the least number, and how many extra bits. RFC 8878, 3.1.1.3.2.1.1: Table 16, Table 17, and, for offsets, "Offset_Value = (1 << offsetCode) +
readNBits(offsetCode)". Go takes no offset code above 30. -/
def row (p : Part) (c : Nat) : Option (Nat × Nat) :=
  match p with
  | .ll => if c < 16 then some (c, 0) else
      [(16, 1), (18, 1), (20, 1), (22, 1), (24, 2), (28, 2), (32, 3), (40, 3), (48, 4), (64, 6), (128, 7), (256, 8), (512, 9), (1024, 10), (2048, 11), (4096, 12),
        (8192, 13), (16384, 14), (32768, 15), (65536, 16)][c - 16]?
  | .ml => if c < 32 then some (c + 3, 0) else
      [(35, 1), (37, 1), (39, 1), (41, 1), (43, 2), (47, 2), (51, 3), (59, 3), (67, 4), (83, 4), (99, 5), (131, 7), (259, 8), (515, 9), (1027, 10), (2051, 11), (4099, 12),
        (8195, 13), (16387, 14), (32771, 15), (65539, 16)][c - 32]?
  | .off => if c ≤ 30 then some (2 ^ c, c) else none
/-- Go's `tableIndex`. -/
def part (t : Nat) : Part := if t = 0 then .ll else if t = 1 then .off else .ml
/-- How many codes there are. -/
def codes : Part → Nat | .ll => 36 | .ml => 53 | .off => 31
/-- `ext` has the meaning of each code, as a word of a table without the next state. -/
def Rows (p : Part) (ext : List Nat) : Prop := ∀ c r, row p c = some r → cell p (ext.getD c 0) = ⟨0, 0, r.2, r.1⟩
/-- The table log and the probabilities that RFC 8878 gives for Predefined_Mode: 3.1.1.3.2.2. `Zstd/Spec/Test.lean` checks them against its Appendix A. -/
def default' : Part → Nat × List Int | .ll => (6, Fse.literalLengths) | .off => (5, Fse.offsets) | .ml => (6, Fse.matchLengths)
/-- The table is the one of RFC 8878, 4.1.1, for these probabilities, with the meaning of its symbols as codes for `p`. -/
def Made (p : Part) (tab : List Nat) (log : Nat) (probs : List Int) : Prop :=
  ∀ u, u < 2 ^ log → ∃ r, row p (Fse.cell log probs u).sym = some r ∧ cell p (tab.getD u 0) = ⟨(Fse.cell log probs u).bits, (Fse.cell log probs u).base, r.2, r.1⟩
end Zstd.Dec
