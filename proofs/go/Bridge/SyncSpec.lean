import TCB.Sync
/-! What zstd's `decodeSync` functions promise, in Go's terms. -/
namespace Zstd.Sync
open Zstd.Seq Zstd.Dec Zstd.Exe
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
end Zstd.Sync
