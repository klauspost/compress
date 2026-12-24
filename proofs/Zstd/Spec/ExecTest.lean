import Zstd.Spec.Exec
/-! `exec` on small examples: a match that runs into what it makes, one that begins in what came before the block, and the offsets that are not valid. -/
namespace Zstd.Seq
def run (window : Nat) (s : List (Nat × Nat × Nat)) (l o : List Nat) : Option (List Nat × List Nat) :=
  (exec window (s.map fun e => ⟨e.1, e.2.1, e.2.2⟩) (l.map (BitVec.ofNat 8)) (o.map (BitVec.ofNat 8))).map fun y => (y.1.map (·.toNat), y.2.map (·.toNat))
example : run 100 [(2, 5, 2)] [1, 2, 3] [] = some ([3], [1, 2, 1, 2, 1, 2, 1]) := by decide
example : run 100 [(1, 4, 3), (0, 3, 1)] [9] [5, 6, 7] = some ([], [5, 6, 7, 9, 6, 7, 9, 6, 6, 6, 6]) := by decide
example : run 100 [(1, 3, 4)] [9] [5, 6, 7] = some ([], [5, 6, 7, 9, 5, 6, 7]) := by decide
example : run 100 [(1, 3, 5)] [9] [5, 6, 7] = none := by decide
example : run 3 [(1, 3, 4)] [9] [5, 6, 7] = none := by decide
example : run 100 [(1, 3, 0)] [9] [5, 6, 7] = none := by decide
example : run 100 [(2, 3, 1)] [9] [5, 6, 7] = none := by decide
end Zstd.Seq
