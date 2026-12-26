import Zstd.Dec.Cell
import Zstd.Dec.Fn
import Zstd.Spec.Call
/-! What `decode` and `decodeSync` read sequences from, and what they assume of it. **Trusted**, with `Cell.lean`: it is a part of the contracts of both. -/
namespace Zstd.Dec
open VG Zstd.Seq

/-- Two of the arguments, `sequenceDecs` and `bitReader`; the context, whose first 104 bytes are the same for both functions; the stream and its length; how many
sequences there are; and the tables and how many cells they have. -/
structure Src where
  (s br ctx inp : Addr)
  (len cnt : Nat)
  dt : Part → Addr
  size : Part → Nat
variable (g : Src)
/-- The order in which Go has the three parts in the context and in a sequence. -/
def _root_.Zstd.Seq.Part.n : Part → Nat | .ll => 0 | .ml => 1 | .off => 2

/-! Go's bit reader has a number of 8 bytes, `value`, which lie `cursor` bytes behind the start of the stream. Of their bits, the highest `bitsRead` are used.
If the stream has less than 8 bytes, `value` has zeros above it, and `cursor` is 0. -/
def Src.stream (mem : Mem) : Nat := (mem.read g.inp g.len).toNat
def Src.value (mem : Mem) : Nat := num mem g.br 24
def Src.cursor (mem : Mem) : Nat := num mem g.br 32
def Src.bitsRead (mem : Mem) : Nat := (mem (g.br + 40)).toNat

/-- The tables, and the state that the first sequence starts from, with `lits` literals. -/
def Src.table (mem : Mem) (p : Part) (i : Nat) : Cell := cell p (num mem (g.dt p) (8 * i))
def Src.start (mem : Mem) (lits : Nat) : State where
  p := 8 * g.cursor mem + 64 - g.bitsRead mem
  s p := cell p (num mem g.ctx (72 + 8 * p.n))
  r := ⟨num mem g.s 144, num mem g.s 152, num mem g.s 160⟩
  lits := lits
/-- **What the format says.** Go's reader may already be behind the end of the stream, which it has not checked. Then the block is not valid. -/
def Src.decoded (mem : Mem) (lits : Nat) : Option (List Seq × State) :=
  if 64 < g.bitsRead mem then none else all (g.table mem) (g.stream mem) g.cnt (g.start mem lits)
/-- A cell that a decoder may come to. -/
def Src.has (mem : Mem) (p : Part) (c : Cell) : Prop := c = cell p (num mem g.ctx (72 + 8 * p.n)) ∨ ∃ i, i < g.size p ∧ c = g.table mem p i

structure Src.Good (z : Fills) (mem : Mem) : Prop where
  /-- There is a sequence, and `ctx.iteration` is the number of the last. -/
  cnt : num mem g.ctx 96 + 1 = g.cnt
  inp : mem.readW g.br 64 = g.inp
  tabs : ∀ p : Part, mem.readW (g.ctx + BitVec.ofNat 64 (24 * p.n)) 64 = g.dt p
  /-- The reader is as said above. -/
  reader : g.value mem = g.stream mem / 2 ^ (8 * g.cursor mem) % 2 ^ 64 ∧ (g.cursor mem = 0 ∨ g.cursor mem + 8 ≤ g.len) ∧ (g.bitsRead mem ≤ 64 ∨ g.cursor mem = 0) ∧
    g.bitsRead mem < 200
  size : ∀ p, g.size p ≤ 512
  cells : ∀ p c, g.has mem p c → Valid (g.size p) p c
  /-- The `_56` functions refill the reader once for each sequence. They need that the longest sequence that the tables allow has at most 56 bits. -/
  few : z = .one → ∃ most : Part → Nat, (∀ p c, g.has mem p c → c.extra + c.bits ≤ most p) ∧ most .ll + most .ml + most .off ≤ 56
  /-- The repeated offsets, which are of type `int`, are not 0 and not negative. -/
  prev : ∀ d ∈ [144, 152, 160], 1 ≤ num mem g.s d ∧ num mem g.s d < 2 ^ 63

/-- What a decoder leaves of the reader and of the repeated offsets, if the format says that the state behind the sequences is `x`: the reader is at the bit of `x`,
and is one again. If it has used all its 64 bits, it is at the start of the stream: Go's `br.close` looks only at `bitsRead`, and would miss bits that are left below. -/
structure Src.Left (mem mem' : Mem) (x : State) : Prop where
  bit : (g.bitsRead mem' ≤ 64 ∧ (g.bitsRead mem' < 64 ∨ g.cursor mem' = 0)) ∧ 8 * g.cursor mem' + 64 - g.bitsRead mem' = x.p
  value : g.value mem' = g.stream mem / 2 ^ (8 * g.cursor mem') % 2 ^ 64
  prev : num mem' g.s 144 = x.r.r1 ∧ num mem' g.s 152 = x.r.r2 ∧ num mem' g.s 160 = x.r.r3
end Zstd.Dec
