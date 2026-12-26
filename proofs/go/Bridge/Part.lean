import Bridge.Slice
/-! Pieces of slices, and slices with one new byte. -/
open Go2Lean
namespace Bridge
variable {a b src : Slice UInt8}
/-- What Go's `src[s:e]` has. -/
theorem nb_part {s e : Nat} (hs : (a.data.size : Int) = (e : Int) - s) (he : e ≤ src.data.size) (hx : ∀ k : Nat, k < a.data.size → a.data[k]! = src.data[s + k]!) : nb a = ((nb src).drop s).take (e - s) := by
  apply List.ext_getElem
  · rw [nb_len, List.length_take, List.length_drop, nb_len]; omega
  · intro k h1 h2
    rw [nb_len] at h1
    have := hx k h1
    rw [getElem!_pos a.data k h1, getElem!_pos src.data (s + k) (by omega)] at this
    simp [this]
/-- What `a[j] = x` leaves. -/
theorem nb_set {j : Nat} {x : UInt8} (h : b.data.size = a.data.size) (e : ∀ k : Nat, b.data[k]! = if k = j then x else a.data[k]!) : nb b = (nb a).set j x.toNat := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  rw [nb_len] at h1
  have q := e i
  rw [getElem!_pos b.data i h1] at q
  rw [List.getElem_map, Array.getElem_toList, q, List.getElem_set]
  by_cases c : i = j
  · subst c; simp
  · rw [ite_eq_right c, ite_eq_right (fun h => c h.symm), getElem!_pos a.data i (by omega)]; simp
end Bridge
