import fencgo.lemmasb
import Bridge.NumInt
/-! What fse's `cState` needs: the numbers of `lands` and `goes` are those that Go computes. -/
open Go2Lean Bridge Zstd.Written
namespace fencgo
theorem i32_i (x : Int32) : (conv x : Int64).toInt = x.toInt := by
  have h1 := x.toInt_lt; have h2 := x.le_toInt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem u32_i32 {x : UInt32} (h : x.toNat < 2 ^ 31) : (conv x : Int32).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int32.toInt_ofInt_of_le] <;> simp <;> omega
theorem u16_i32 (x : UInt16) : (conv x : Int32).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int32.toInt_ofInt_of_le] <;> simp <;> omega
theorem conv16_32 (x : UInt16) : (conv x : UInt32).toNat = x.toNat := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]; omega
theorem add_i32 {a b : Int32} (h0 : 0 ≤ a.toInt + b.toInt) (h : a.toInt + b.toInt < 2 ^ 31) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem sar_i32 {a : Int32} {n : Nat} (h0 : 0 ≤ a.toInt) (hn : n < 32) : (a >>> Int32.ofNat n).toInt = a.toInt / Int.ofNat (2 ^ n) := by
  have k : ∀ n : Fin 32, ((Int32.ofNat n.val).toBitVec.smod 32).toNat = n.val := by decide +kernel
  have k := k ⟨n, hn⟩
  rw [← Int32.toInt_toBitVec, Int32.toBitVec_shiftRight, BitVec.sshiftRight', k, BitVec.toInt_sshiftRight, Int32.toInt_toBitVec, Int.shiftRight_eq_div_pow]; rfl
theorem get_nat16 {t : Slice UInt16} {k : Nat} (h : k < t.data.size) : (t.data.toList.map (·.toNat)).getD k 0 = (t.data[k]!).toNat := by simp [List.getD_eq_getElem?_getD, h]
/-- The place where a state starts, as Go computes it. -/
def startAt (f : symbolTransform) : Int32 := (if ((f.deltaNbBits + 32768) >>> 16).toNat < 32 then conv ((f.deltaNbBits + 32768) >>> 16 <<< 16 - f.deltaNbBits) >>> Int32.ofNat ((f.deltaNbBits + 32768) >>> 16).toNat
  else if (conv ((f.deltaNbBits + 32768) >>> 16 <<< 16 - f.deltaNbBits) : Int32) < 0 then -1 else 0) + f.deltaFindState
theorem lands.at {t : Slice UInt16} {f : symbolTransform} (h : lands t f) :
    0 ≤ (conv (startAt f) : Int64).toInt ∧ (conv (startAt f) : Int64).toInt < t.data.size ∧ landed t f t.data[(conv (startAt f) : Int64).toInt.toNat]! := by
  unfold lands at h
  dsimp only at h
  unfold landed startAt; dsimp only
  have ho : ((f.deltaNbBits + 32768) >>> 16).toNat = (f.deltaNbBits.toNat + 32768) / 65536 := by
    rw [UInt32.toNat_shiftRight, UInt32.toNat_add]
    show ((f.deltaNbBits.toNat + 32768) % 2 ^ 32) >>> 16 = _
    rw [Nat.shiftRight_eq_div_pow]; omega
  generalize ((f.deltaNbBits + 32768) >>> 16) = o at *
  generalize eo : (f.deltaNbBits.toNat + 32768) / 65536 = n at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hs : (o <<< 16).toNat = 65536 * n := by
    rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, ho]; show n * 2 ^ 16 % 2 ^ 32 = _; omega
  have hm : (o <<< 16 - f.deltaNbBits).toNat = 65536 * n - f.deltaNbBits.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by omega)), hs]
  have q := u32_i32 (x := o <<< 16 - f.deltaNbBits) (by omega)
  have p := Nat.two_pow_pos n
  generalize ed : (65536 * n - f.deltaNbBits.toNat) = d at *
  have r : ((conv (o <<< 16 - f.deltaNbBits) : Int32) >>> Int32.ofNat o.toNat).toInt = (d / 2 ^ n : Nat) := by
    rw [ho, sar_i32 (by omega) (by omega), q, hm]; exact (Int.natCast_ediv _ _).symm
  rw [i32_i, ite_eq_left (by omega), add_i32 (by rw [r]; exact h3) (by rw [r]; generalize d / 2 ^ n = x at *; omega), r]
  refine ⟨h3, by generalize d / 2 ^ n = x at *; omega, (get_nat16 h4).symm⟩
/-- Where a state goes, as Go computes it. -/
def goAt (s : UInt16) (f : symbolTransform) : Int32 :=
  conv (if ((conv s + f.deltaNbBits) >>> 16 &&& 15).toNat < 16 then s >>> UInt16.ofNat ((conv s + f.deltaNbBits) >>> 16 &&& 15).toNat else 0) + f.deltaFindState
theorem goes.at {t : Slice UInt16} {f : symbolTransform} {s : UInt16} (h : goes t f s) :
    ((conv ((conv s + f.deltaNbBits) >>> 16) : UInt8).toNat : Int) ≤ 9 ∧ 0 ≤ (conv (goAt s f) : Int64).toInt ∧ (conv (goAt s f) : Int64).toInt < t.data.size ∧
      ∀ b c : bitWriter, added b c s (conv ((conv s + f.deltaNbBits) >>> 16)) → gone t f s t.data[(conv (goAt s f) : Int64).toInt.toNat]! b c := by
  unfold goes Zstd.Enc.Table.place Zstd.Enc.Table.out at h
  dsimp only at h
  have ho : ((conv s + f.deltaNbBits) >>> 16).toNat = (s.toNat + f.deltaNbBits.toNat) % 2 ^ 32 / 2 ^ 16 := by
    rw [UInt32.toNat_shiftRight, UInt32.toNat_add, conv16_32]; exact Nat.shiftRight_eq_div_pow ..
  unfold goAt gone Zstd.Enc.Table.step Zstd.Enc.Table.place Zstd.Enc.Table.out; dsimp only
  generalize ((conv s + f.deltaNbBits) >>> 16) = o at *
  rw [← ho] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  have o8 : (conv o : UInt8).toNat = o.toNat := by rw [conv32_8]; omega
  have o15 : (o &&& 15).toNat = o.toNat := by
    rw [UInt32.toNat_and, show (15 : UInt32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have r : (conv (s >>> UInt16.ofNat o.toNat) : Int32).toInt = (s.toNat / 2 ^ o.toNat : Nat) := by
    rw [u16_i32, UInt16.toNat_shiftRight, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show o.toNat < 2 ^ 16 by omega), Nat.mod_eq_of_lt (show o.toNat < 16 by omega), Nat.shiftRight_eq_div_pow]
  rw [o15, ite_eq_left (by omega), i32_i, add_i32 (by rw [r]; exact h2) (by rw [r]; omega), r]
  exact ⟨by omega, h2, by omega, fun b c a => ⟨(get_nat16 h3).symm, by unfold added at a; rw [o8] at a; exact a⟩⟩
theorem flushed_of {b c d e : bitWriter} {v : UInt16} {n : UInt8} (h1 : moved b c) (h2 : added c d v n) (h3 : moved d e) : flushed b e v n := ⟨_, ⟨_, _, h1, h2, h3⟩, rfl⟩
theorem moved.out {b c : bitWriter} (h : moved b c) (hb : (b.nBits.toNat : Int) ≤ 63) : (c.out.data.size : Int) ≤ b.out.data.size + 8 := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  have h1 := congrArg List.length h1
  dsimp only at h1 h3
  rw [List.length_append] at h1; simp at h1; omega
end fencgo
