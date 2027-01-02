import TCB.Dec
import TCB.Exe
/-! What Go must give zstd's `decodeSync` functions, which decode sequences and execute them at once, and what it gets back, in Go's terms. -/
namespace Zstd.Sync
open Zstd.Seq Zstd.Dec Zstd.Exe
/-- The history, the output that is there, and the literals; how many sequences there are; and the window. -/
structure Block where
  (his out lits : List Nat)
  (n window : Nat)
/-- **What the format says**: the sequences and the state behind them; and the literals that they leave, and everything decoded, with the history in front. -/
def Block.result (b : Block) (g : In) : Option ((List Seq × State) × List (BitVec 8) × List (BitVec 8)) := do
  let d ← g.decoded b.n b.lits.length
  let e ← exec b.window d.1 (by8 b.lits) (by8 b.his ++ by8 b.out)
  some (d, e)
/-- What `decodeSyncSimple` makes of it: the output `out'` is `out`, what the sequences make, and the literals `lits'` that they leave, if they use all of the stream and the block is
not larger than `max`. -/
def Block.Done (b : Block) (g : In) (max : Nat) (out' lits' : List Nat) (prev : Prev) (seqSize : Int) : Prop :=
  ∃ l x l' w, b.result g = some ((l, x), l', w) ∧ x.p = 0 ∧ prev = x.r ∧ seqSize = made l + x.lits ∧ made l + x.lits ≤ max ∧ by8 b.his ++ by8 out' = w ++ l' ∧ l' = by8 lits'
def Block.Refused (b : Block) (g : In) (max : Nat) : Prop := ∀ l x l' w, b.result g = some ((l, x), l', w) → x.p = 0 → max < made l + x.lits
end Zstd.Sync
