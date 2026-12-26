import Bridge.Num
import Go2Lean.Proofs.Bits
import Zstd.Spec.Fse
/-! Go's signed integers as numbers, and the small functions with which fse and zstd build their tables. -/
open Go2Lean
namespace Bridge
theorem conv32_i (x : UInt32) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem convi_8 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 256) : (conv x : UInt8).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem conv16i_i (x : Int16) : (conv x : Int64).toInt = x.toInt := by
  have := x.toInt_lt; have := x.le_toInt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> omega
theorem conv16i_32i (x : Int16) : (conv x : Int32).toInt = x.toInt := by
  have := x.toInt_lt; have := x.le_toInt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int32.toInt_ofInt_of_le] <;> omega
theorem conv16i_32 {x : Int16} (h : 0 ≤ x.toInt) : (conv x : UInt32).toNat = x.toInt.toNat := by
  have := x.toInt_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem conv16i_16 {x : Int16} (h : 0 ≤ x.toInt) : (conv x : UInt16).toNat = x.toInt.toNat := by
  have := x.toInt_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem conv32_16i {x : UInt32} (h : x.toNat < 32768) : (conv x : Int16).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int16.toInt_ofInt_of_le] <;> simp <;> omega
theorem convi_16 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 65536) : (conv x : UInt16).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem convi_32 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 65536) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem add16 {a b : Int16} (h : -32768 ≤ a.toInt + b.toInt) (h' : a.toInt + b.toInt < 32768) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int16.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem sub16 {a b : Int16} (h : -32768 ≤ a.toInt - b.toInt) (h' : a.toInt - b.toInt < 32768) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int16.toInt_sub, Int.bmod_eq_of_le] <;> omega
theorem next_int {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < 1000000) : (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem pred16 {x : UInt16} (h : 1 ≤ x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  rw [UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le]; exact h)]; rfl
theorem int16_eq {x y : Int16} : x = y ↔ x.toInt = y.toInt := Int16.toInt_inj.symm
theorem UInt16.pred_nat (x : UInt16) : (x - 1).toNat = (65535 + x.toNat) % 65536 := by rw [UInt16.toNat_sub]; rfl
theorem next_lt {i n : Int64} (h : i < n) : (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.lt_iff_toInt_lt] at h
  have := n.toInt_lt; have := i.le_toInt
  rw [Int64.toInt_add, show Int64.toInt 1 = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]
theorem next16 (x : UInt16) : (conv x + 1 : Int64).toInt = x.toNat + 1 := by
  have := x.toNat_lt
  rw [next_int] <;> rw [conv16_i] <;> omega
theorem byte_lt (x : UInt8) : (conv x : Int64).toInt < 256 := by have := x.toNat_lt; rw [conv8_i]; omega
theorem tab8 : ∀ i : Fin 256, i.val ≠ 0 → (Go2Lean.Bits.len8tab.data[i.val]!).toNat = Nat.log2 i.val + 1 := by decide +kernel
theorem shr32 (v : UInt32) : (v >>> 8).toNat = v.toNat / 256 := by rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
/-- `math/bits.Len32` less one. -/
theorem log_low {v : UInt32} (h0 : ¬ (v.toNat : Int) = 0) (h : ¬ 256 ≤ v) : UInt32.toNat (conv ((0 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv v : UInt8) : Int64).toInt.toNat]!) - 1)) = Nat.log2 v.toNat := by
  have h : v.toNat < 256 := by rw [UInt32.le_iff_toNat_le] at h; exact Nat.lt_of_not_le h
  have t := tab8 ⟨v.toNat, h⟩ (by dsimp only; omega)
  dsimp only at t
  have g := Nat.log2_lt (n := v.toNat) (k := 8) (by omega) |>.2 h
  show UInt32.toNat _ = _
  rw [idx32 h, Int.toNat_natCast]
  generalize Go2Lean.Bits.len8tab.data[v.toNat]! = w at *
  have e : ((0 : Int64) + conv w - 1).toInt = w.toNat - 1 := by
    have z : Int64.toInt 0 = 0 := rfl; have o : Int64.toInt 1 = 1 := rfl
    have a : ((0 : Int64) + conv w).toInt = w.toNat := by rw [add_ok, conv8_i, z] <;> (try rw [conv8_i]) <;> omega
    rw [sub_ok, a, o]; rw [a, o]; omega
  rw [convi_32 (by omega) (by omega), e]; omega
theorem log_high {v : UInt32} (hv : v < 65536) (h : 256 ≤ v) : UInt32.toNat (conv ((0 : Int64) + (8 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> 8) : UInt8) : Int64).toInt.toNat]!) - 1)) = Nat.log2 v.toNat := by
  have h : 256 ≤ v.toNat := UInt32.le_iff_toNat_le.1 h
  have hv : v.toNat < 65536 := UInt32.lt_iff_toNat_lt.1 hv
  have s := shr32 v
  have t := tab8 ⟨v.toNat / 256, by omega⟩ (by dsimp only; omega)
  dsimp only at t
  have g := Nat.log2_lt (n := v.toNat / 256) (k := 8) (by omega) |>.2 (by omega)
  have l : Nat.log2 v.toNat = Nat.log2 (v.toNat / 256) + 8 := by
    obtain ⟨a, b⟩ := (Nat.log2_eq_iff (n := v.toNat / 256) (k := (v.toNat / 256).log2) (by omega)).1 rfl
    refine (Nat.log2_eq_iff (by omega)).2 ⟨?_, ?_⟩
    · rw [Nat.pow_add]; omega
    · rw [show (v.toNat / 256).log2 + 8 + 1 = (v.toNat / 256).log2 + 1 + 8 by omega, Nat.pow_add]; omega
  show UInt32.toNat _ = _
  rw [idx32 (by omega), Int.toNat_natCast, s, l]
  generalize Go2Lean.Bits.len8tab.data[v.toNat / 256]! = w at *
  have e : ((0 : Int64) + 8 + conv w - 1).toInt = w.toNat + 7 := by
    have z : ((0 : Int64) + 8).toInt = 8 := rfl; have o : Int64.toInt 1 = 1 := rfl
    have a : ((0 : Int64) + 8 + conv w).toInt = w.toNat + 8 := by rw [add_ok, conv8_i, z] <;> (try rw [conv8_i, z]) <;> omega
    rw [sub_ok, a, o] <;> (try rw [a, o]) <;> omega
  rw [convi_32 (by omega) (by omega), e]; omega
theorem step_nat {t : UInt32} (h : (t.toNat : Int) ≤ 512) : (t >>> 1 + t >>> 3 + 3).toNat = Zstd.Fse.step t.toNat := by
  show UInt32.toNat _ = _
  have a : (t >>> 1).toNat = t.toNat / 2 := by rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  have b : (t >>> 3).toNat = t.toNat / 8 := by rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  rw [UInt32.toNat_add, UInt32.toNat_add, a, b, show (3 : UInt32).toNat = 3 from rfl]; unfold Zstd.Fse.step; omega
theorem shift_int {x : UInt8} (h : (x.toNat : Int) ≤ 9) : (if x.toNat < 64 then (1 : Int64) <<< Int64.ofNat x.toNat else 0).toInt = ((2 ^ x.toNat : Nat) : Int) := by
  have k : ∀ n : Fin 10, (if n.val < 64 then (1 : Int64) <<< Int64.ofNat n.val else 0).toInt = ((2 ^ n.val : Nat) : Int) := by decide +kernel
  exact k ⟨x.toNat, by omega⟩
theorem half_int {x : UInt8} (h : 5 ≤ x.toNat ∧ x.toNat ≤ 9) : (if (x - 1).toNat < 16 then (1 : Int16) <<< Int16.ofNat (x - 1).toNat else 0).toInt = 2 ^ (x.toNat - 1) := by
  have k : ∀ n : Fin 9, (if n.val < 16 then (1 : Int16) <<< Int16.ofNat n.val else 0).toInt = 2 ^ n.val := by decide +kernel
  rw [show (x - 1).toNat = x.toNat - 1 from sub8 (k := 1) (by decide) (by omega)]
  exact k ⟨x.toNat - 1, by omega⟩
end Bridge
