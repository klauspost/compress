import Bridge.SyncSpec
import Bridge.DecFacts
import Bridge.ExeFacts
/-! Facts about `Bridge/SyncSpec.lean`. -/
namespace Zstd.Sync
open Zstd.Seq Zstd.Dec Zstd.Exe
variable {b : Block} {g : In} {room slack m n : Nat} {o : Out} {l : List Seq} {x : State} {l' w : List (BitVec 8)}
theorem Block.decoded_of (q : b.result g = some ((l, x), l', w)) : g.decoded b.n b.lits.length = some (l, x) := by
  unfold Block.result at q
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at q
  obtain ⟨d, h, e, -, r⟩ := q
  simp only [Option.some.injEq, Prod.mk.injEq] at r
  rw [h, r.1]
/-- Nothing overflows. -/
theorem Block.Gives.sums (h : g.Good n) (e : b.Gives g room slack o) (hr : o.ret = 0) (q : b.result g ≠ none) :
    0 ≤ o.seqSize ∧ 0 ≤ o.litRemain ∧ o.seqSize + o.litRemain ≤ b.lits.length + b.n * 131075 := by
  obtain ⟨⟨⟨l, x⟩, l', w⟩, q⟩ := Option.ne_none_iff_exists'.1 q
  have := (h.size_le (decoded_of q)).1
  unfold Gives at e; rw [q] at e; dsimp only at e
  split at e
  · obtain ⟨-, -, -, -, -, -, -, -, s, t⟩ := e; omega
  · omega
/-- Where the output ends, and where the literals that are left begin. -/
theorem Block.Gives.index (e : b.Gives g room slack o) (hr : o.ret = 0) (hu : o.used = 64) : (0 ≤ o.pos ∧ o.pos ≤ room) ∧ 0 ≤ o.lpos ∧ o.lpos ≤ b.lits.length := by
  unfold Gives at e; split at e
  · split at e
    · obtain ⟨-, -, -, -, p, -, q, -⟩ := e; exact ⟨by omega, q⟩
    · omega
  · omega
/-- The end of `decodeSyncSimple`: no error. -/
theorem Block.Gives.done {z : Int} (e : b.Gives g room slack o) (hr : o.ret = 0) (hu : o.used = 64) (hz : b.result g ≠ none → z = o.seqSize + o.litRemain) (hm : z ≤ m) :
    b.Done g m (o.out.take o.pos.toNat ++ b.lits.drop o.lpos.toNat) (b.lits.drop o.lpos.toNat) o.prev z := by
  unfold Gives at e; split at e
  · rename_i l x l' w q
    split at e
    · obtain ⟨-, ⟨⟨-, c⟩, a⟩, -, p, -, i, -, j, s, t⟩ := e
      have := hz (by rw [q]; exact Option.some_ne_none _)
      refine ⟨l, x, l', w, q, by omega, p, by omega, by omega, ?_, j⟩
      rw [i, j]; simp only [by8, List.map_append, List.append_assoc]
    · omega
  · omega
/-- An error. -/
theorem Block.Gives.refused (e : b.Gives g room slack o) (hs : b.out.length + m + slack ≤ room) (hr : b.result g ≠ none → o.ret ≠ 0 ∨ m < o.seqSize + o.litRemain ∨ o.used ≠ 64) :
    b.Refused g m := by
  intro l x l' w q hp
  have hr := hr (by rw [q]; exact Option.some_ne_none _)
  unfold Gives at e; rw [q] at e; dsimp only at e
  split at e
  · obtain ⟨a, ⟨⟨c0, c⟩, d⟩, -, -, -, -, -, -, s, t⟩ := e; omega
  · omega
end Zstd.Sync
