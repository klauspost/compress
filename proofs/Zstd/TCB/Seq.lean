set_option autoImplicit false
/-! How zstd's sequences are decoded: RFC 8878, 3.1.1.3.2.1.2 and 3.1.1.5. `Zstd/Test/Seq.lean` checks the rule for repeated offsets
against the RFC's Table 18.

The stream is one little-endian number, read from its highest bits down. A sequence is three numbers: how many literals to copy, how long the
match behind them is, and how far back it lies. Each number has an FSE table, whose cells say what to read. -/
namespace Zstd.Seq

inductive Part | ll | ml | off
  deriving DecidableEq
/-- A cell of a decoding table. The number is `base` and the next `extra` bits. The next cell is the one at `next` and the next `bits` bits. -/
structure Cell where
  (bits next extra base : Nat)
  deriving DecidableEq

/-- Reads the `n` bits of `N` just below bit `p`, and says at what bit the reader is then. There may be too few. -/
def take (N p n : Nat) : Option (Nat × Nat) := if n ≤ p then some (N / 2 ^ (p - n) % 2 ^ n, p - n) else none

/-- "Decoding starts by reading the Number_of_Bits required to decode offset. It does the same for Match_Length and then for
Literals_Length." -/
def nums (N : Nat) (s : Part → Cell) (p : Nat) : Option ((Part → Nat) × Nat) := do
  let (o, p) ← take N p (s .off).extra
  let (m, p) ← take N p (s .ml).extra
  let (l, p) ← take N p (s .ll).extra
  some (fun | .ll => (s .ll).base + l | .ml => (s .ml).base + m | .off => (s .off).base + o, p)
/-- "If it is not the last sequence in the block, the next operation is to update states. Using the rules precalculated in the decoding tables,
Literals_Length_State is updated, followed by Match_Length_State, and then Offset_State." -/
def states (T : Part → Nat → Cell) (N : Nat) (s : Part → Cell) (p : Nat) : Option ((Part → Cell) × Nat) := do
  let (l, p) ← take N p (s .ll).bits
  let (m, p) ← take N p (s .ml).bits
  let (o, p) ← take N p (s .off).bits
  some (fun | .ll => T .ll ((s .ll).next + l) | .ml => T .ml ((s .ml).next + m) | .off => T .off ((s .off).next + o), p)

/-- Repeated_Offset1 to 3. -/
structure Prev where
  (r1 r2 r3 : Nat)
  deriving DecidableEq
/-- The offset that Offset_Value means, and the repeated offsets after it. "When the current sequence's literals_length is 0, repeated offsets are
shifted by 1, so an offset_value of 1 means Repeated_Offset2, an offset_value of 2 means Repeated_Offset3, and an offset_value of 3 means
Repeated_Offset1 - 1_byte." -/
def offset (value ll : Nat) (r : Prev) : Nat × Prev :=
  if 3 < value then (value - 3, ⟨value - 3, r.r1, r.r2⟩) else
  match if ll = 0 then value + 1 else value with
  | 1 => (r.r1, r)
  | 2 => (r.r2, ⟨r.r2, r.r1, r.r3⟩)
  | 3 => (r.r3, ⟨r.r3, r.r1, r.r2⟩)
  | _ => (r.r1 - 1, ⟨r.r1 - 1, r.r1, r.r2⟩)

structure Seq where
  (ll ml off : Nat)
/-- Between two sequences: the bit that the reader is at, the cell of each table, the repeated offsets, and how many literals are left. -/
structure State where
  p : Nat
  s : Part → Cell
  r : Prev
  lits : Nat
/-- One sequence. There is none, and the block is not valid, if the stream ends in it, if its offset is 0, or if it wants more literals than are left. -/
def one (T : Part → Nat → Cell) (N : Nat) (last : Bool) (x : State) : Option (Seq × State) := do
  let (v, p) ← nums N x.s x.p
  let (s, p) ← if last then some (x.s, p) else states T N x.s p
  let (o, r) := offset (v .off) (v .ll) x.r
  if o = 0 ∨ x.lits < v .ll then none else some (⟨v .ll, v .ml, o⟩, ⟨p, s, r, x.lits - v .ll⟩)
/-- `n` sequences, the last of a block. "At the end, the bitstream shall be entirely consumed; otherwise, the bitstream is considered corrupted": that is, the last state's
`p` is 0. This gives `p`, and leaves it to the caller to check. -/
def all (T : Part → Nat → Cell) (N : Nat) : Nat → State → Option (List Seq × State)
  | 0, x => some ([], x)
  | n + 1, x => do
    let (q, x) ← one T N (n == 0) x
    let (l, x) ← all T N n x
    some (q :: l, x)
end Zstd.Seq
