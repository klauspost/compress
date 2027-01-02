set_option autoImplicit false
/-! What an FSE decoding table must hold: RFC 8878, 4.1.1. The theorems about `buildDtable_asm` say that it builds this
table. `Zstd/Test/Fse.lean` checks it against the three tables that the RFC prints in its Appendix A.

A table has `2^L` cells, one for each state of the decoder. A cell names the symbol to decode, and says how to find the next state:
read `bits` bits, and add `base`. The block gives only how probable each symbol is, as a list `c` of numbers that add up to `2^L`. -/
namespace Zstd.Fse

/-- How many cells a symbol of probability `p` gets. -1 means "less than 1", which still gets one cell. -/
def cells (p : Int) : Nat := if p = -1 then 1 else p.toNat
/-- What `readNCount` has checked. It takes one symbol that has all cells: 4.1.1 wants "two or more symbols with nonzero probability", but 3.1.1.3.2.1 says that one
"will work". The reference decoder takes it up to version 1.6.0. Its later development branch refuses it, and so does the specification in `contrib/verified/spec` there. -/
structure Valid (L : Nat) (c : List Int) : Prop where
  log : 5 ≤ L ∧ L ≤ 9
  least : ∀ p ∈ c, -1 ≤ p
  sum : (c.map cells).sum = 2 ^ L

/-- "Symbols are scanned in their natural order for 'less than 1' probabilities": those symbols. -/
def lows (c : List Int) : List Nat := (List.range c.length).filter fun s => c.getD s 0 = -1
/-- "All remaining symbols are allocated in their natural order": each of them, as many times as it gets cells. -/
def others (c : List Int) : List Nat := (List.range c.length).flatMap fun s => List.replicate (c.getD s 0).toNat s

/-- `position += (tableSize >> 1) + (tableSize >> 3) + 3` -/
def step (T : Nat) : Nat := T / 2 + T / 8 + 3
/-- The order in which the cells below `free` are filled: from position 0 on, always `step` further, modulo the size of the table. "A
position is skipped if it is already occupied by a 'less than 1' probability symbol": those are the cells from `free` up. -/
def order (T free : Nat) : List Nat := ((List.range T).map fun j => j * step T % T).filter (· < free)

/-- The symbol of cell `u`. The symbols of `lows` have a cell each, "starting from the end of the table and retreating". -/
def symbol (T : Nat) (c : List Int) (u : Nat) : Nat :=
  let free := T - (lows c).length
  if u < free then (others c).getD ((order T free).idxOf u) 0 else (lows c).getD (T - 1 - u) 0

structure Cell where
  (sym bits base : Nat)
  deriving DecidableEq, Repr

/-- Cell `u`. Of a symbol with `n` cells, take them in order, and number them from `n` up: `x`. The space of `2^L` states is shared out
among them so that the one numbered `x` leads to those from `x * 2^bits - 2^L` up, `2^bits` of them. `bits` is what makes that a
number from 0 to `2^L - 1`. That is the RFC's rule: the lower cells of a symbol need one bit more than the higher ones, whose ranges
come first. -/
def cell (L : Nat) (c : List Int) (u : Nat) : Cell :=
  let s := symbol (2 ^ L) c u
  let x := cells (c.getD s 0) + ((List.range u).map (symbol (2 ^ L) c)).count s
  let bits := L - x.log2
  ⟨s, bits, x * 2 ^ bits - 2 ^ L⟩
end Zstd.Fse
