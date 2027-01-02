import Zstd.TCB.Fse
import TCB.Weight
/-! How the input writes down the numbers that a table is made from: RFC 8878, 4.1.1 for the probabilities of an FSE table, and 4.2.1 for the
weights of a Huffman table. Most of it says how the numbers are written, not how to read them: a reader is right if it returns the
numbers that are written like that at the start of its input. -/
namespace Zstd.Input
open Zstd.Fse (Cell cells cell)

/-- The lowest `n` bits of `v`, the lowest first. "A bitstream is read forward, in little-endian fashion." -/
def low (v n : Nat) : List Bool := (List.range n).map v.testBit
def bits (bytes : List Nat) : List Bool := bytes.flatMap (low · 8)

/-- A number from 0 to `most`, which takes `n` bits. `short` values are left over in `n` bits, so the lowest `short` numbers use one bit less. -/
def number (most v : Nat) : List Bool :=
  let n := most.log2 + 1
  let short := 2 ^ n - 1 - most
  if v < short then low v (n - 1) else if v < 2 ^ (n - 1) then low v n else low (v + short) n

/-- After a probability of 0, two bits say how many more zeros follow. After a 3, two more bits do. -/
def repeats (zeros : Nat) : List Bool := (List.replicate (zeros / 3) [true, true]).flatten ++ low (zeros % 3) 2

/-- The bits write the probabilities `c`, each as the number `p + 1`. `most` is what is left to give out, plus 1, so the list ends when it is
1. A run of zeros can be written in more than one way: behind "no more follow", the next probability can be 0 again. -/
inductive Numbers : (most : Nat) → (c : List Int) → List Bool → Prop
  | done : Numbers 1 [] []
  | count {most : Nat} {p : Int} {c bs} : 1 < most → p ≠ 0 → -1 ≤ p → p < most → Numbers (most - cells p) c bs → Numbers most (p :: c) (number most (p + 1).toNat ++ bs)
  | zeros {most z : Nat} {c bs} : 1 < most → Numbers most c bs → Numbers most (0 :: (List.replicate z 0 ++ c)) (number most 1 ++ (repeats z ++ bs))

/-- `inp` begins with the table of `2^L` cells that has the probabilities `c`, in `used` bytes. "Any remaining bit within the last byte is
simply unused." -/
def Probabilities (inp : List Nat) (L : Nat) (c : List Int) (used : Nat) : Prop :=
  (5 ≤ L ∧ L ≤ 9) ∧ ∃ bs, Numbers (2 ^ L + 1) c bs ∧ low (L - 5) 4 ++ bs <+: bits inp ∧ used = (4 + bs.length + 7) / 8

/-- The input has no such table. -/
def No (inp : List Nat) (log codes : Nat) : Prop := ∀ L c used, Probabilities inp L c used → used < inp.length → ¬ (L ≤ log ∧ c.length ≤ codes)
/-- These are the numbers of the table that the input begins with. That is sure if a byte follows it. -/
def Read (inp : List Nat) (log : Nat) (c : List Int) (used : Nat) : Prop :=
  (∀ L c' used', Probabilities inp L c' used' → used' < inp.length → L = log ∧ c' = c ∧ used' = used) ∧ (used < inp.length → Probabilities inp log c used)

/-! ## The weights of a Huffman table -/

/-- Bits as a number, the highest first. Those that are missing at the end of a stream are 0. -/
def value (n : Nat) (bs : List Bool) : Nat := ((bs ++ List.replicate n false).take n).foldl (fun a b => 2 * a + b.toNat) 0
/-- The bits of an FSE stream, which is read from its end: below the highest one bit of the last byte, which only marks the end. -/
def backward (bytes : List Nat) : List Bool := ((bits bytes).reverse.dropWhile (!·)).drop 1

/-- Two states take turns. Each gives the symbol of its cell, and then reads its next state. If fewer bits are left than it needs, the
other state gives the last symbol. There can be at most `room` symbols. -/
def turns (t : Nat → Cell) (state other : Nat) (bs : List Bool) : Nat → Option (List Nat)
  | 0 | 1 => none
  | room + 2 =>
    let k := t state
    if bs.length < k.bits then some [k.sym, (t other).sym]
    else (turns t other (k.base + value k.bits bs) (bs.drop k.bits) (room + 1)).map (k.sym :: ·)

/-- The first byte is `h`, and `inp` is what comes behind it. The weights `ws`, without the last one, take `used` bytes of `inp`. -/
inductive Weights (h : Nat) (inp : List Nat) : (ws : List Nat) → (used : Nat) → Prop
  /-- 4 bits each, the first in the upper half of a byte. -/
  | direct : 128 ≤ h → (h - 127 + 1) / 2 ≤ inp.length →
      Weights h inp ((inp.flatMap fun b => [b / 16, b % 16]).take (h - 127)) ((h - 127 + 1) / 2)
  /-- A table with at most `2^6` cells, and a stream for it, in `h` bytes. RFC 8878, 4.1.1: a table never has more than 256 codes. A weight is at most 11,
  so the codes behind it have no use. Go reads a table that has them; other readers can refuse it. -/
  | fse {L c n ws} : h < 128 → h ≤ inp.length → L ≤ 6 → c.length ≤ 256 → Probabilities (inp.take h) L c n →
      ((inp.take h).drop n).getLast?.getD 0 ≠ 0 → 2 * L ≤ (backward ((inp.take h).drop n)).length →
      (let bs := backward ((inp.take h).drop n); turns (cell L c) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) 255 = some ws) →
      Weights h inp ws h
end Zstd.Input

namespace Zstd.Huff
open Zstd.Input
/-- The weights of all symbols make a table. The last weight isn't in the input: it is not 0, and fills the table. Some code has all `L` bits. -/
def Codes (ws : List Nat) : Prop := ∃ L, Whole L ws ∧ 1 ∈ ws ∧ ws.getLast?.getD 0 ≠ 0
/-- `ws` are the weights that `inp` begins with, and the last one, and `rest` is what comes behind them. -/
def Taken (inp ws rest : List Nat) : Prop := ∃ h tl used, inp = h :: tl ∧ Codes ws ∧ Weights h tl ws.dropLast used ∧ rest = tl.drop used
/-- `inp` doesn't begin with the weights of a table. -/
def Bad (inp : List Nat) : Prop := ∀ h tl ws last used, inp = h :: tl → Weights h tl ws used → ¬ Codes (ws ++ [last])
end Zstd.Huff
