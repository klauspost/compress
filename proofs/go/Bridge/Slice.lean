import Go2Lean
/-! go2lean's slices as lists, and sums of its integers that do not overflow. -/
open Go2Lean
namespace Bridge
/-- The bytes of a slice. -/
abbrev nb (s : Slice UInt8) : List Nat := s.data.toList.map (·.toNat)
theorem nb_len {s : Slice UInt8} : (nb s).length = s.data.size := by simp
theorem nb_lt {s : Slice UInt8} : ∀ b ∈ nb s, b < 256 := by
  intro b hb; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb; exact x.toNat_lt
theorem nb_get {s : Slice UInt8} {i : Nat} (h : i < s.data.size) : (nb s).getD i 0 = (s.data[i]!).toNat := by
  simp [List.getD_eq_getElem?_getD, h]
theorem len_int {α} [Inhabited α] (s : Slice α) : s.len.toInt = s.data.size := Slice.toInt_len s
theorem add_ok {a b : Int64} (h : -4611686018427387904 ≤ a.toInt ∧ a.toInt < 4611686018427387904 ∧ -4611686018427387904 ≤ b.toInt ∧ b.toInt < 4611686018427387904) :
    (a + b).toInt = a.toInt + b.toInt := by rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem sub_ok {a b : Int64} (h : -4611686018427387904 ≤ a.toInt ∧ a.toInt < 4611686018427387904 ∧ -4611686018427387904 ≤ b.toInt ∧ b.toInt < 4611686018427387904) :
    (a - b).toInt = a.toInt - b.toInt := by rw [Int64.toInt_sub, Int.bmod_eq_of_le] <;> omega
theorem min_int (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  rw [show min a b = if a ≤ b then a else b from rfl]
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega
theorem max_int (a b : Int64) : (max a b).toInt = max a.toInt b.toInt := by
  rw [show max a b = if a ≤ b then b else a from rfl]
  split <;> rename_i h <;> rw [Int64.le_iff_toInt_le] at h <;> omega
/-- What `append` and `copy` leave begins with what was there. -/
theorem start_of {b c e : Slice UInt8} (h : (b.data.size : Int) ≤ c.data.size) (hc : c.data.size = e.data.size) (g : ∀ k, k < e.data.size → c.data[k]! = if k < b.data.size then b.data[k]! else e.data[k]!) :
    c.data.toList.take b.data.size = b.data.toList := by
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < b.data.size
  · have := g k (by omega); rw [ite_eq_left hk] at this
    rw [List.getElem?_take_of_lt hk]
    simpa [hk, show k < c.data.size by omega] using this
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]
end Bridge
