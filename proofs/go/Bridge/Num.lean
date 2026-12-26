import Bridge.Slice
/-! Go's fixed-size integers as numbers. -/
open Go2Lean
namespace Bridge
theorem conv8_64 (x : UInt8) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
theorem conv32_64 (x : UInt32) : (conv x : UInt64).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]; omega
theorem conv8_32 (x : UInt8) : (conv x : UInt32).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
theorem conv32_8 (x : UInt32) : (conv x : UInt8).toNat = x.toNat % 256 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
theorem conv16_8 (x : UInt16) : (conv x : UInt8).toNat = x.toNat % 256 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
theorem conv64_16 (x : UInt64) : (conv x : UInt16).toNat = x.toNat % 65536 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]; omega
theorem conv16_i (x : UInt16) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem conv64_i {x : UInt64} (h : x.toNat < 2 ^ 63) : (conv x : Int64).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem shl (x : UInt64) (n : Nat) (h : n < 64) : (x <<< UInt64.ofNat n).toNat = x.toNat * 2 ^ n % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
theorem shr (x : UInt64) (n : Nat) (h : n < 64) : (x >>> UInt64.ofNat n).toNat = x.toNat / 2 ^ n := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem and63 (x : UInt8) : (x &&& 63).toNat = x.toNat % 64 := by
  rw [UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
theorem sub8 {a : UInt8} {k : Nat} (hk : k < 256) (h : k ≤ a.toNat) : (a - UInt8.ofNat k).toNat = a.toNat - k := by
  rw [UInt8.toNat_sub_of_le _ _ (by rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]; exact h), UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
theorem sub64 {a : UInt64} {k : Nat} (hk : k < 256) (h : k ≤ a.toNat) : (a - UInt64.ofNat k).toNat = a.toNat - k := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact h), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem small8 {a : UInt8} {k : Nat} (hk : k < 256) : a < UInt8.ofNat k ↔ a.toNat < k := by rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
theorem small64 {a : UInt64} {k : Nat} (hk : k < 256) : UInt64.ofNat k < a ↔ k < a.toNat := by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
theorem conv8_i (x : UInt8) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem idx32 {v : UInt32} (h : v.toNat < 256) : (conv (conv v : UInt8) : Int64).toInt = v.toNat := by rw [conv8_i, conv32_8]; omega
theorem last_of {s : Slice UInt8} (h : 0 < s.data.size) : (nb s).getLastD 0 = (s.data[s.data.size - 1]!).toNat := by
  have : s.data.size - 1 < s.data.size := by omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [this]
theorem size_lt (s : Slice UInt8) : s.data.size < 2 ^ 63 := s.size_lt
theorem last_index {s : Slice UInt8} (h : 0 < s.data.size) : (s.len - 1).toInt = s.data.size - 1 := by
  have := size_lt s; have := len_int s
  rw [Int64.toInt_sub, this, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
/-- An index, as the contracts write it. -/
theorem nat_int {x : Int64} (h : 0 ≤ x.toInt) : (x.toBitVec.toNat : Int) = x.toInt := by
  rw [show x.toInt = x.toBitVec.toInt from rfl] at h ⊢
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢; have := x.toBitVec.isLt; split at h <;> split <;> omega
end Bridge
