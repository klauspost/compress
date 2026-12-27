import TCB.Dec
/-! What zstd's `decode` functions promise, in Go's terms: its slices are lists and its integers numbers, with no memory or addresses. -/
namespace Zstd.Dec
open Zstd.Seq
variable (g : In)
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
/-- What it promises, for `n` sequences and `lits` literals, if `seqSize` was 0. -/
def In.Gives (n lits : Nat) (o : Out) : Prop :=
  match g.decoded n lits with
  | some (l, x) => o.ret = 0 ∧ o.seqs = l ∧ ((o.used ≤ 64 ∧ (o.used < 64 ∨ o.cursor = 0)) ∧ 8 * o.cursor + 64 - o.used = x.p) ∧
      o.value = Huff.stream g.inn / 2 ^ (8 * o.cursor) % 2 ^ 64 ∧ o.prev = x.r ∧ o.litRemain = x.lits ∧ o.seqSize = made l
  | none => (o.ret = 1 ∨ o.ret = 4 ∨ o.ret = 6) ∧ 0 ≤ o.iteration ∧ o.iteration < n ∨ o.ret = 0 ∧ o.cursor = 0 ∧ 64 < o.used
end Zstd.Dec
