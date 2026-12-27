import TCB.Header
/-! How many bytes the header of compressed literals has. -/
namespace Zstd.Written
def packLen (n size : Nat) : Nat := if n < 2 ^ 10 ∧ size < 2 ^ 10 then 3 else if n < 2 ^ 14 ∧ size < 2 ^ 14 then 4 else 5
variable {n size : Nat}
theorem packLen_1 (a : n < 2 ^ 10) (b : size < 2 ^ 10) : packLen n size = 3 := ite_eq_left ⟨a, b⟩
theorem packLen_2 (m : ¬ (n < 2 ^ 10 ∧ size < 2 ^ 10)) (a : n < 2 ^ 14) (b : size < 2 ^ 14) : packLen n size = 4 := (ite_eq_right m).trans (ite_eq_left ⟨a, b⟩)
theorem packLen_3 (m : ¬ (n < 2 ^ 14 ∧ size < 2 ^ 14)) : packLen n size = 5 := by
  unfold packLen; rw [ite_eq_right (by omega), ite_eq_right m]
theorem packLen_bounds : 3 ≤ packLen n size ∧ packLen n size ≤ 5 := by unfold packLen; repeat (first | omega | split)
theorem le_length (k n : Nat) : (le k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => show (_ :: le k _).length = _; rw [List.length_cons, ih]
end Zstd.Written
