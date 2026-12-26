import Bridge.ExeSpec
/-! Facts about `Bridge/ExeSpec.lean`: how much sequences make. -/
namespace Zstd.Exe
open Zstd.Seq
theorem copy_length (off : Nat) : ∀ n (o : List (BitVec 8)), (copy off n o).length = o.length + n
  | 0, _ => rfl
  | n + 1, o => by rw [copy, copy_length off n]; simp; omega
theorem exec_length {w : Nat} : ∀ {s : List Seq} {l o l' o' : List (BitVec 8)}, exec w s l o = some (l', o') → o'.length = o.length + size s ∧ l'.length + (s.map fun q => q.ll).sum = l.length
  | [], l, o, l', o', h => by simp only [exec, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [size]
  | q :: s, l, o, l', o', h => by
    unfold exec at h
    split at h
    · cases h
    · rename_i c
      have := exec_length h
      simp only [copy_length, List.length_append, List.length_take, List.length_drop, size, List.map_cons, List.sum_cons] at this ⊢
      omega
variable {w t pos lpos : Nat} {s : List Seq} {his out lits out' : List Nat}
theorem Runs.sizes (h : Runs w s his out lits out' t pos lpos) (ht : t ≤ out.length) : pos = t + size s ∧ pos ≤ out'.length ∧ lpos ≤ lits.length ∧ lits.length - lpos = lits.length - (s.map fun q => q.ll).sum := by
  obtain ⟨l, o, e, ho, hl, p1, p2⟩ := h
  have ⟨a, b⟩ := exec_length e
  have c := congrArg List.length ho; have d := congrArg List.length hl
  simp only [by8, List.length_append, List.length_map, List.length_take, List.length_drop] at a b c d
  omega
/-- The end of `executeSimple`. -/
theorem Runs.whole {out0 out2 : List Nat} (h : Runs w s his out lits out' t pos lpos) (hs : out.take t = out0) (h1 : out2.take pos = out'.take pos) (h2 : out2.drop pos = lits.drop lpos) :
    Whole w s his out0 lits out2 (lits.drop lpos) := by
  obtain ⟨l, o, e, ho, hl, p1, p2⟩ := h
  refine ⟨l, o, by rw [← hs]; exact e, ?_, hl⟩
  rw [ho, hl, ← h1, ← h2, List.append_assoc]
  exact congrArg _ (by rw [← List.take_append_drop pos out2]; simp [by8])
end Zstd.Exe
