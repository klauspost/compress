import Bridge.Num
import Go2Lean.Proofs.Bits
import Zstd.TCB.Fse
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
/-- `math/bits.Len32` less one, of a `v` whose highest byte that is not 0 is `w`. -/
theorem bit_int {v w : UInt32} {s : Int64} {k : Nat} (hs : s.toInt = k) (hk : k ≤ 24) (e : w.toNat = v.toNat / 2 ^ k) (h0 : w.toNat ≠ 0) (h : w.toNat < 256) :
    (s + (conv (Go2Lean.Bits.len8tab.data[(conv (conv w : UInt8) : Int64).toInt.toNat]!) : Int64) - 1).toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32 := by
  have t := tab8 ⟨w.toNat, h⟩ h0
  dsimp only at t
  have g := Nat.log2_lt (n := w.toNat) (k := 8) h0 |>.2 h
  have l : Nat.log2 v.toNat = Nat.log2 w.toNat + k := by
    obtain ⟨a, b⟩ := (Nat.log2_eq_iff (n := w.toNat) (k := w.toNat.log2) h0).1 rfl
    refine (Nat.log2_eq_iff (fun q => h0 (by rw [e, q, Nat.zero_div]))).2 ⟨?_, ?_⟩
    · rw [Nat.pow_add]; rw [e] at a ⊢; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).1 a
    · rw [show w.toNat.log2 + k + 1 = w.toNat.log2 + 1 + k by omega, Nat.pow_add]; rw [e] at b ⊢; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).1 b
  rw [idx32 h, Int.toNat_natCast, l]
  generalize Go2Lean.Bits.len8tab.data[w.toNat]! = z at *
  have o : Int64.toInt 1 = 1 := rfl
  have a : (s + conv z).toInt = z.toNat + k := by rw [add_ok, conv8_i, hs] <;> (try rw [conv8_i, hs]) <;> omega
  refine ⟨?_, by omega⟩
  rw [sub_ok, a, o] <;> (try rw [a, o]) <;> omega
theorem byte_idx (x : UInt8) : 0 ≤ (conv x : Int64).toInt ∧ (conv x : Int64).toInt < (Go2Lean.Bits.len8tab.data.size : Int) := ⟨by rw [conv8_i]; exact Int.natCast_nonneg _, Int.lt_of_lt_of_le (byte_lt x) (by rw [Go2Lean.Bits.len8tab.size_eq]; decide)⟩
theorem shr_nat (v : UInt32) (k : UInt32) (h : k.toNat < 32) : (v >>> k).toNat = v.toNat / 2 ^ k.toNat := by
  rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt h]; exact Nat.shiftRight_eq_div_pow ..
/-- The four ways through `Len32`. -/
theorem bits_4 {v : UInt32} (h : 65536 ≤ v) (g : (256 : UInt32) ≤ v >>> 16) :
    ((16 : Int64) + (8 : Int64) + (conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> 16 >>> 8) : UInt8) : Int64).toInt.toNat]!) : Int64) - 1).toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32 := by
  have g : 256 ≤ (v >>> 16).toNat := UInt32.le_iff_toNat_le.1 g
  have a := shr_nat v 16 (by decide); have b := shr_nat (v >>> 16) 8 (by decide)
  rw [show (16 : UInt32).toNat = 16 from rfl] at a; rw [show (8 : UInt32).toNat = 8 from rfl] at b
  have := v.toNat_lt
  exact bit_int (k := 24) rfl (by decide) (by rw [b, a, Nat.div_div_eq_div_mul]) (by omega) (by omega)
theorem bits_3 {v : UInt32} (h : 65536 ≤ v) (g : ¬ (256 : UInt32) ≤ v >>> 16) :
    ((16 : Int64) + (conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> 16) : UInt8) : Int64).toInt.toNat]!) : Int64) - 1).toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32 := by
  have h : 65536 ≤ v.toNat := UInt32.le_iff_toNat_le.1 h
  have g : (v >>> 16).toNat < 256 := Nat.lt_of_not_le fun q => g (UInt32.le_iff_toNat_le.2 q)
  have a := shr_nat v 16 (by decide)
  rw [show (16 : UInt32).toNat = 16 from rfl] at a
  exact bit_int (k := 16) rfl (by decide) a (by omega) g
theorem bits_2 {v : UInt32} (h : ¬ 65536 ≤ v) (g : 256 ≤ v) :
    ((0 : Int64) + (8 : Int64) + (conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> 8) : UInt8) : Int64).toInt.toNat]!) : Int64) - 1).toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32 := by
  have h : v.toNat < 65536 := Nat.lt_of_not_le fun q => h (UInt32.le_iff_toNat_le.2 q)
  have g : 256 ≤ v.toNat := UInt32.le_iff_toNat_le.1 g
  have a := shr_nat v 8 (by decide)
  rw [show (8 : UInt32).toNat = 8 from rfl] at a
  exact bit_int (k := 8) rfl (by decide) a (by omega) (by omega)
theorem bits_1 {v : UInt32} (h : ¬ (v.toNat : Int) = 0) (g : ¬ 256 ≤ v) :
    ((0 : Int64) + (conv (Go2Lean.Bits.len8tab.data[(conv (conv v : UInt8) : Int64).toInt.toNat]!) : Int64) - 1).toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32 :=
  bit_int (k := 0) rfl (by decide) (by rw [Nat.pow_zero, Nat.div_one]) (by omega) (Nat.lt_of_not_le fun q => g (UInt32.le_iff_toNat_le.2 q))
theorem log_of {v : UInt32} {x : Int64} (h : x.toInt = Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 32) : (conv x : UInt32).toNat = Nat.log2 v.toNat := by rw [convi_32 (by omega) (by omega)]; omega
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
