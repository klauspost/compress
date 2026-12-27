import TCB.Input
/-! What zstd's encoder may write. The rules are stricter than those of `Input.lean`, which say what Go must be able to read: a reader may refuse
more than Go does, so a file that only Go can read is wrong. -/
namespace Zstd.Written
open Zstd.Input Zstd.Huff
open Zstd.Fse (Cell cell)

/-- The weight of a code of `l` bits, if the longest has `L`. A symbol without a code has 0 bits and weight 0. -/
def weight (L l : Nat) : Nat := if l = 0 then 0 else L + 1 - l

/-- Two states take turns, as in `turns`, and the bits end exactly: none are left when a state needs more. A reader may take a stream that ends
within the bits of a state, but nobody should write one. -/
inductive Exact (t : Nat → Cell) : (state other : Nat) → List Bool → List Nat → Prop
  | last {state other} : 0 < (t state).bits → Exact t state other [] [(t state).sym, (t other).sym]
  | next {state other bs ws} : (t state).bits ≤ bs.length →
      Exact t other ((t state).base + value (t state).bits bs) (bs.drop (t state).bits) ws → Exact t state other bs ((t state).sym :: ws)

/-- Two weights in a byte, the first in the upper half. The half that is left over is 0. -/
def pairs : List Nat → List Nat
  | [] => []
  | [a] => [16 * a]
  | a :: b :: ws => (16 * a + b) :: pairs ws

/-- `out` is a header for the weights `ws`, which are those of all symbols but the last, and nothing comes behind it. -/
inductive Header : (out ws : List Nat) → Prop
  /-- 4 bits each. -/
  | direct {ws} : 1 ≤ ws.length → ws.length ≤ 128 → (∀ w ∈ ws, w ≤ 11) → Header ((127 + ws.length) :: pairs ws) ws
  /-- A table and a stream for it. The table has at most `2^6` cells. A weight is 0 to 11, so it has at most 12 codes, and at least two are used. -/
  | fse {tl ws c L n} : tl.length < 128 → (∀ b ∈ tl, b < 256) → ws.length ≤ 255 → (∀ w ∈ ws, w ≤ 11) →
      L ≤ 6 → c.length ≤ 12 → 2 ≤ (c.filter (· ≠ 0)).length → Probabilities tl L c n → (tl.drop n).getLast?.getD 0 ≠ 0 →
      (let bs := backward (tl.drop n); 2 * L ≤ bs.length ∧ Exact (cell L c) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) ws) →
      Header (tl.length :: tl) ws

/-- What `appendHeader` promises of the bytes, if it returns no error. `lens` are the lengths of the codes of the table that it gets, up to the last
symbol, and `L` is its `huffLog`. `new` is `dst` afterwards.

With and without an error, its contract also says that the table that it gets is unchanged, and all fields of the `Scratch` but `huffWeight` and
`fse`. With an error, the result is `dst`. -/
def Appended (dst new lens : List Nat) (L : Nat) : Prop := ∃ hdr, new = dst ++ hdr ∧ Header hdr (lens.dropLast.map (weight L))

/-- The lengths are those of a complete code whose longest has `L` bits, and the last symbol has a code. -/
def Complete (L : Nat) (lens : List Nat) : Prop := 2 ≤ lens.length ∧ lens.length ≤ 256 ∧ (∀ l ∈ lens, l ≤ L) ∧ L ∈ lens ∧ lens.getLast?.getD 0 ≠ 0 ∧ Whole L (lens.map (weight L))

/-- The length that a reader takes a weight for, in a table of `2^L` entries. -/
def length (L w : Nat) : Nat := if w = 0 then 0 else L + 1 - w

/-- What a reader makes of a header, which `readBack` proves: whatever comes behind the header, there is one list of weights that a reader can take from it, and one table log for them. With these
it has the lengths that the block is written with, and it goes on at the right byte. -/
def ReadBack : Prop := ∀ (dst new lens rest : List Nat) (L : Nat), Complete L lens → Appended dst new lens L → ∃ hdr ws, new = dst ++ hdr ∧
  Taken (hdr ++ rest) ws rest ∧ Whole L ws ∧ ws.map (length L) = lens ∧
  (∀ ws' rest', Taken (hdr ++ rest) ws' rest' → ws' = ws ∧ rest' = rest) ∧ ∀ L', Whole L' ws → L' = L

/-- The bytes of a number, the lowest first. -/
def bytes (c : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => c % 256 :: bytes (c / 256) k
end Zstd.Written
