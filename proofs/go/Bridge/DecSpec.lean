import Zstd.Dec.Cell
import Bridge.HuffSpec
/-! What Go must give zstd's `decode` functions, and what it gets back, in Go's terms: its slices are lists and its integers numbers, with no memory or addresses.
**Trusted.** -/
namespace Zstd.Dec
open Zstd.Seq

/-- What `sequenceDecs` and its bit reader have. For each part: the words of its table, `fse.dt`; its table log and `fse.maxBits`; and the state it starts from. -/
structure In where
  inn : List Nat
  (value cursor used : Nat)
  tab : Part → List Nat
  (log most state : Part → Nat)
  prev : Prev
variable (g : In)
def In.table (p : Part) (i : Nat) : Cell := cell p ((g.tab p).getD i 0)
def In.start (lits : Nat) : State := ⟨8 * g.cursor + 64 - g.used, fun p => cell p (g.state p), g.prev, lits⟩
/-- What the format says of `n` sequences, for `lits` literals. The reader may already be behind the end of the stream. -/
def In.decoded (n lits : Nat) : Option (List Seq × State) := if 64 < g.used then none else all g.table (Huff.stream g.inn) n (g.start lits)
/-- A cell that the decoder may come to. -/
def In.has (p : Part) (c : Cell) : Prop := c = cell p (g.state p) ∨ ∃ i, i < 2 ^ g.log p ∧ c = g.table p i
/-- `initialize` and `buildDtable` see to this. `max` is `sequenceDecs.maxBits`. -/
structure In.Good (max : Nat) : Prop where
  reader : g.value = Huff.stream g.inn / 2 ^ (8 * g.cursor) % 2 ^ 64 ∧ (g.cursor = 0 ∨ g.cursor + 8 ≤ g.inn.length) ∧ (g.used ≤ 64 ∨ g.cursor = 0) ∧ g.used < 200
  size : ∀ p, (g.tab p).length = 512 ∧ g.log p ≤ 9
  cells : ∀ p c, g.has p c → Valid (2 ^ g.log p) p c ∧ c.extra ≤ g.most p
  max : max = g.most .ll + g.most .off + g.most .ml ∧ max ≤ 62
  prev : (1 ≤ g.prev.r1 ∧ g.prev.r1 < 2 ^ 63) ∧ (1 ≤ g.prev.r2 ∧ g.prev.r2 < 2 ^ 63) ∧ 1 ≤ g.prev.r3 ∧ g.prev.r3 < 2 ^ 63
/-- The `_56` functions, which fill the reader once for a sequence, need this too. -/
def In.Few : Prop := ∃ most : Part → Nat, (∀ p c, g.has p c → c.extra + c.bits ≤ most p) ∧ most .ll + most .ml + most .off ≤ 56

/-- What an assembly function leaves: the number it returns, the reader, the repeated offsets, the sequences, and `iteration`, `litRemain` and `seqSize`. -/
structure Out where
  ret : Int
  (value cursor used : Nat)
  prev : Prev
  seqs : List Seq
  iteration : Int
  litRemain : Int
  seqSize : Int
/-- The size of what the sequences make. -/
def made (l : List Seq) : Nat := (l.map fun q => q.ll + q.ml).sum
/-- What it promises, for `n` sequences and `lits` literals, if `seqSize` was 0. -/
def In.Gives (n lits : Nat) (o : Out) : Prop :=
  match g.decoded n lits with
  | some (l, x) => o.ret = 0 ∧ o.seqs = l ∧ ((o.used ≤ 64 ∧ (o.used < 64 ∨ o.cursor = 0)) ∧ 8 * o.cursor + 64 - o.used = x.p) ∧
      o.value = Huff.stream g.inn / 2 ^ (8 * o.cursor) % 2 ^ 64 ∧ o.prev = x.r ∧ o.litRemain = x.lits ∧ o.seqSize = made l
  | none => (o.ret = 1 ∨ o.ret = 4 ∨ o.ret = 6) ∧ 0 ≤ o.iteration ∧ o.iteration < n ∨ o.ret = 0 ∧ o.cursor = 0 ∧ 64 < o.used
/-- What `decode` makes of it: the sequences that the format says, if they use all of the stream and the block is not larger than `max`. -/
def In.Done (n lits max : Nat) (seqs : List Seq) (prev : Prev) (seqSize : Int) : Prop :=
  ∃ x, g.decoded n lits = some (seqs, x) ∧ x.p = 0 ∧ prev = x.r ∧ seqSize = made seqs + x.lits ∧ made seqs + x.lits ≤ max
def In.Refused (n lits max : Nat) : Prop := ∀ l x, g.decoded n lits = some (l, x) → x.p = 0 → max < made l + x.lits
end Zstd.Dec
