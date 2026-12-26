import Bridge.DecSpec
import Bridge.ExeSpec
/-! What Go must give zstd's `decodeSync` functions, which decode sequences and execute them at once, and what it gets back, in Go's terms. **Trusted.** -/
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
/-- What an assembly function leaves: the number it returns, the reader, the repeated offsets, the output with all of its room, and `outPosition`, `litPosition`, `litRemain` and
`seqSize`. -/
structure Out where
  ret : Int
  (value cursor used : Nat)
  prev : Prev
  out : List Nat
  (pos lpos litRemain seqSize : Int)
/-- What it promises if the output has `room` bytes and `seqSize` was 0. A function that copies up to `slack` bytes too many also wants room for these. -/
def Block.Gives (b : Block) (g : In) (room slack : Nat) (o : Out) : Prop :=
  match b.result g with
  | some ((l, x), l', w) => if b.out.length + made l + slack ≤ room then
      o.ret = 0 ∧ ((o.used ≤ 64 ∧ (o.used < 64 ∨ o.cursor = 0)) ∧ 8 * o.cursor + 64 - o.used = x.p) ∧ o.value = Huff.stream g.inn / 2 ^ (8 * o.cursor) % 2 ^ 64 ∧ o.prev = x.r ∧
        o.pos = b.out.length + made l ∧ w = by8 b.his ++ by8 (o.out.take o.pos.toNat) ∧ (0 ≤ o.lpos ∧ o.lpos ≤ b.lits.length) ∧ l' = by8 (b.lits.drop o.lpos.toNat) ∧
        o.litRemain = x.lits ∧ o.seqSize = made l
    else o.ret = 5
  | none => (o.ret = 1 ∨ o.ret = 3 ∨ o.ret = 4 ∨ o.ret = 5 ∨ o.ret = 6) ∨ o.ret = 0 ∧ o.cursor = 0 ∧ 64 < o.used
/-- What `decodeSyncSimple` makes of it: the output `out'` is `out`, what the sequences make, and the literals `lits'` that they leave, if they use all of the stream and the block is
not larger than `max`. -/
def Block.Done (b : Block) (g : In) (max : Nat) (out' lits' : List Nat) (prev : Prev) (seqSize : Int) : Prop :=
  ∃ l x l' w, b.result g = some ((l, x), l', w) ∧ x.p = 0 ∧ prev = x.r ∧ seqSize = made l + x.lits ∧ made l + x.lits ≤ max ∧ by8 b.his ++ by8 out' = w ++ l' ∧ l' = by8 lits'
def Block.Refused (b : Block) (g : In) (max : Nat) : Prop := ∀ l x l' w, b.result g = some ((l, x), l', w) → x.p = 0 → max < made l + x.lits
end Zstd.Sync
