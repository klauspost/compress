import encgo.norm
import encgo.count
/-! What zstd's `chooseComp` calls: the estimates, which only have to say when a table can't be used, and the table for a block with one code. -/
open Go2Lean Std.WP Bridge Bridge.Sharing
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
variable {d e f : fseEncoder} {x : Slice UInt32} {i n : Int64} {a b c hdr nnz zeros sum : UInt32}

theorem log2Fix8.correct : log2Fix8.spec := by
  intro v
  vcgen [log2Fix8, Go2Lean.Bits.Len32]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | trivial
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; rw [Go2Lean.Bits.len8tab.size_eq]; decide)
go_spec log2Fix8.correct

theorem fseEncoder.bitCost.correct : fseEncoder.bitCost.spec := by
  intro s v a
  vcgen [fseEncoder.bitCost]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | trivial
    | with_reducible assumption
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; omega)
go_spec fseEncoder.bitCost.correct

/-- `maxHeaderSize`, for a new table. -/
theorem room_nums {l : UInt16} {t : UInt8} (h : (l.toNat : Int) ≤ 53) (g : (t.toNat : Int) ≤ 9) :
    (((((conv l : UInt32) * (conv t : UInt32)) >>> 3 + 3) * 8 : UInt32).toNat : Int) ≤ 512 ∧ 8 ≤ (((((conv l : UInt32) * (conv t : UInt32)) >>> 3 + 3) * 8 : UInt32).toNat : Int) := by
  have a : (conv l : UInt32).toNat = l.toNat := conv_len32 l
  have b : (conv t : UInt32).toNat = t.toNat := conv8_32 t
  have m : l.toNat * t.toNat ≤ 53 * 9 := Nat.mul_le_mul (by omega) (by omega)
  rw [UInt32.toNat_mul, UInt32.toNat_add, UInt32.toNat_shiftRight, UInt32.toNat_mul, a, b]
  show (((l.toNat * t.toNat % 2 ^ 32) >>> 3 + 3) % 2 ^ 32 * 8 % 2 ^ 32 : Nat) ≤ (512 : Int) ∧ (8 : Int) ≤ (((l.toNat * t.toNat % 2 ^ 32) >>> 3 + 3) % 2 ^ 32 * 8 % 2 ^ 32 : Nat)
  rw [Nat.shiftRight_eq_div_pow]; omega
theorem fseEncoder.maxHeaderSize.correct : fseEncoder.maxHeaderSize.spec := by
  intro s
  vcgen [fseEncoder.maxHeaderSize]
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible exact (room_nums a! a!).1
    | exact (room_nums a! a!).2
    | with_reducible contradiction
    | decide
    | skip
go_spec fseEncoder.maxHeaderSize.correct

/-! ### The table for one code -/
theorem rle_of {st : Slice UInt16} {sy : Slice symbolTransform} {v : UInt8} (q : same d f) (a : aside d f) (z : (d.norm.data.size : Int) = 256) (h1 : (st.data.size : Int) = (1 : Int64).toInt - (0 : Int64).toInt) (h2 : sy.data.size = f.ct.symbolTT.data.size)
    (s : sized f) (h3 : ∀ k : Nat, sy.data[k]! = if k = (conv v : Int64).toInt.toNat then { deltaFindState := 0, deltaNbBits := 0 } else f.ct.symbolTT.data[k]!) :
    remade d { f with actualTableLog := 0, ct := { f.ct with stateTable := st, symbolTT := sy }, rleVal := v, useRLE := true } ∧
      single { f with actualTableLog := 0, ct := { f.ct with stateTable := st, symbolTT := sy }, rleVal := v, useRLE := true } v := by
  have g := h3 v.toNat
  rw [if_pos (by rw [conv8_i]; rfl)] at g
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  have s3 := s.2.2
  cases f; cases d
  dsimp only at *
  subst_vars
  exact ⟨⟨rfl, Int.ofNat.inj z⟩, rfl, rfl, rfl, Int.ofNat.inj h1, h2.trans s3, by dsimp only; rw [g], by dsimp only; rw [g]⟩
theorem state_room (s : sized f) : 1 ≤ f.ct.stateTable.data.size := by rw [s.2.1]; exact Nat.two_pow_pos _
theorem byte_room {v : UInt8} (s : sized f) : (conv v : Int64).toInt < (f.ct.symbolTT.data.size : Int) := by rw [s.2.2, conv8_i]; have := v.toNat_lt; omega
set_option maxRecDepth 8000 in
theorem fseEncoder.setRLE.correct : fseEncoder.setRLE.spec := by
  intro s v
  vcgen [fseEncoder.setRLE]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try z_some)
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | with_reducible exact byte_room a!
    | (rw [conv8_i]; with_reducible exact Int.natCast_nonneg _)
    | exact Int.ofNat_le.2 (state_room a!)
    | decide
    | exact (rle_of a! a! a! a! a! a! a!).1
    | exact (rle_of a! a! a! a! a! a! a!).2
    | skip
go_spec fseEncoder.setRLE.correct

/-! ### The estimates -/
theorem back_int (hi : i < n) (h0 : 0 ≤ i.toInt) (hn : n.toInt ≤ 53) : (n - 1 - i).toInt = n.toInt - 1 - i.toInt := by
  have h := Int64.lt_iff_toInt_lt.1 hi
  have a : (n - 1).toInt = n.toInt - 1 := by rw [Int64.toInt_sub, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
  rw [Int64.toInt_sub, a, Int.bmod_eq_of_le] <;> omega
/-- The number of the highest bit of a number of at most 6 bits. -/
theorem log_small (h : logOf a b) (h1 : 1 ≤ a.toNat) (h2 : a.toNat < 64) : b.toNat ≤ 5 := by
  have z : ¬ a = 0 := fun q => by rw [q] at h1; exact absurd h1 (by decide)
  have h : b.toNat = _ := h
  rw [ite_eq_right z] at h
  have := (Nat.log2_lt (n := a.toNat) (k := 6) (by omega)).2 h2
  omega
theorem plus_one (h : a.toNat ≤ 60) : (a + 1).toNat = a.toNat + 1 := by rw [UInt32.toNat_add]; show (_ + 1) % 2 ^ 32 = _; omega
/-- What `zeros` in a row cost. -/
theorem zeros_cost (h1 : 0 < zeros) (h2 : zeros.toNat ≤ 53) (hc : c.toNat ≤ 5) : (c + 2 + 2 * ((zeros - 1) / 3)).toNat ≤ 45 := by
  have h1 : 0 < zeros.toNat := UInt32.lt_iff_toNat_lt.1 h1
  have e : (zeros - 1).toNat = zeros.toNat - 1 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 h1)
  rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, e, UInt32.toNat_add]
  show ((_ + 2) % 2 ^ 32 + 2 * (_ / 3) % 2 ^ 32) % 2 ^ 32 ≤ _
  omega
theorem hdr_up (H : (hdr.toNat : Int) ≤ 4 + 64 * nnz.toNat) (hn : nnz.toNat ≤ 53) (ha : a.toNat ≤ 45) (hb : b.toNat ≤ 5) : ((hdr + a + b).toNat : Int) ≤ 4 + 64 * ((nnz + 1).toNat : Int) := by
  rw [plus_one (by omega), UInt32.toNat_add, UInt32.toNat_add]; omega
theorem hdr_up1 (H : (hdr.toNat : Int) ≤ 4 + 64 * nnz.toNat) (hn : nnz.toNat ≤ 53) (ha : a.toNat ≤ 45) : ((hdr + a).toNat : Int) ≤ 4 + 64 * ((nnz + 1).toNat : Int) := by
  rw [plus_one (by omega), UInt32.toNat_add]; omega
/-- However large the sums got, the size is below 2^24 and a few thousand. -/
theorem size_small (h : hdr.toNat ≤ 4000) : (((sum >>> 8 + (hdr + 5 + 7 &&& 4294967288) + 5 : UInt32).toNat : Nat) : Int) < 33554432 := by
  have m : (hdr + 5 + 7 &&& 4294967288).toNat ≤ (hdr + 5 + 7).toNat := by rw [UInt32.toNat_and]; exact Nat.and_le_left
  have k : (hdr + 5 + 7).toNat ≤ 4012 := by rw [UInt32.toNat_add, UInt32.toNat_add]; show ((_ + 5) % 2 ^ 32 + 7) % 2 ^ 32 ≤ _; omega
  have s : (sum >>> 8).toNat < 2 ^ 24 := by rw [UInt32.toNat_shiftRight]; show _ >>> 8 < _; have := sum.toNat_lt; rw [Nat.shiftRight_eq_div_pow]; omega
  rw [UInt32.toNat_add, UInt32.toNat_add]; show (((_ + _) % 2 ^ 32 + 5) % 2 ^ 32 : Nat) < (33554432 : Int); omega
theorem end_cost (H : (hdr.toNat : Int) ≤ 4 + 64 * nnz.toNat) (hn : (nnz.toNat : Int) + zeros.toNat ≤ 53) (h1 : 0 < zeros) : (hdr + (2 + 2 * ((zeros - 1) / 3))).toNat ≤ 4000 := by
  have h1 : 0 < zeros.toNat := UInt32.lt_iff_toNat_lt.1 h1
  have e : (zeros - 1).toNat = zeros.toNat - 1 := UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 h1)
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_div, e]
  show (_ + (2 + 2 * (_ / 3) % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 ≤ _
  omega
set_option maxRecDepth 8000 in
theorem minNewSize.correct : minNewSize.spec := by
  intro x n
  vcgen [minNewSize]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals have Z : (0 : Int64).toInt = 0 := rfl
  all_goals (try have U := up_int (show i < x.len from a!) a!)
  all_goals (try have B := back_int (show i < x.len from a!) a! (by omega))
  all_goals (try have P := plus_one (a := nnz) (by omega))
  all_goals (try have Q := plus_one (a := nnz + 1) (by omega))
  all_goals (try have R := plus_one (a := zeros) (by omega))
  all_goals first
    | with_reducible assumption
    | with_reducible exact Int.natCast_nonneg _
    | (rw [Slice.toInt_len]; with_reducible exact Int.natCast_nonneg _)
    | with_reducible exact (Slice.toInt_len _).symm
    | decide
    | with_reducible exact size_small (end_cost a! (by omega) a!)
    | with_reducible exact size_small (by omega)
    | with_reducible exact hdr_up a! (by omega) (zeros_cost a! (by omega) (log_small a! (by omega) (by omega))) (log_small a! (by omega) (by omega))
    | with_reducible exact hdr_up1 a! (by omega) (zeros_cost a! (by omega) (log_small a! (by omega) (by omega)))
    | with_reducible exact hdr_up1 a! (by omega) (Nat.le_trans (log_small a! (by omega) (by omega)) (by decide))
    | (show ((_ : Nat) : Int) + 0 ≤ _; omega)
    | (rw [B]; omega)
    | (rw [Slice.toInt_len]; omega)
    | omega
    | skip
go_spec minNewSize.correct

theorem covers0.step (h : covers0 d x i) (hi : i < n) (h0 : 0 ≤ i.toInt) (g : x.data[i.toInt.toNat]! = 0 ∨ ¬ d.norm.data[i.toInt.toNat]! = 0) : covers0 d x (i + 1) := by
  have u := (up_int hi h0).1
  intro k hk y
  by_cases e : k = i.toInt.toNat
  · subst e; exact g.resolve_left y
  · exact h k (by omega) y
theorem covers0.all (h : covers0 d x i) (r : ¬ d.useRLE = true) (l : ¬ (conv d.symbolLen : Int64) < x.len) (e : ¬ i < x.len) : covers d x := by
  have a := mt Int64.lt_iff_toInt_lt.2 l
  have b := mt Int64.lt_iff_toInt_lt.2 e
  have c : (conv d.symbolLen : Int64).toInt = d.symbolLen.toNat := conv16_i _
  rw [Slice.toInt_len] at a b
  simp only [Slice.size] at a b
  exact ⟨by simpa using r, by omega, fun k hk => h k (by omega)⟩
theorem usable.size (h : usable d) (r : ¬ d.useRLE = true) (l : ¬ (conv d.symbolLen : Int64) < x.len) (o : 1 ≤ (x.data.size : Int)) : (d.ct.symbolTT.data.size : Int) = 256 := by
  have a := mt Int64.lt_iff_toInt_lt.2 l
  rw [Slice.toInt_len, conv16_i] at a
  simp only [Slice.size] at a
  rcases h.2 with h | h | h
  · exact absurd h r
  · rw [h] at a; change ¬ (0 : Int) < _ at a; omega
  · omega
theorem usable.norm (h : usable d) (o : (x.data.size : Int) ≤ 53) (e : (x.data.size : Int) = n.toInt) (l : i < n) : i.toInt < (d.norm.data.size : Int) := by
  have := h.1; have := Int64.lt_iff_toInt_lt.1 l; omega
theorem shifted : ((a >>> 8).toNat : Int) < 16777216 := by have := a.toNat_lt; rw [UInt32.toNat_shiftRight]; show ((_ >>> 8 : Nat) : Int) < _; rw [Nat.shiftRight_eq_div_pow]; omega
theorem fseEncoder.approxSize.correct : fseEncoder.approxSize.spec := by
  intro s x
  vcgen [fseEncoder.approxSize]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first
    | with_reducible assumption
    | exact Or.inl rfl
    | exact fun k hk => absurd hk (Nat.not_lt_zero k)
    | exact Or.inl rfl
    | (rw [Slice.toInt_len]; exact Int.natCast_nonneg _)
    | exact (Slice.toInt_len _).symm
    | with_reducible exact up_low a! a!
    | with_reducible exact up_high a! a!
    | with_reducible exact up_less a! a!
    | with_reducible exact Or.inr ⟨shifted, covers0.all a! a! a! a!⟩
    | with_reducible exact covers0.step a! a! a! (Or.inl a!)
    | with_reducible exact covers0.step a! a! a! (Or.inr a!)
    | with_reducible exact usable.size a! a! a! a!
    | with_reducible exact usable.norm a! a! a! a!
    | (have U := up_int a! a!; omega)
    | decide
    | skip
go_spec fseEncoder.approxSize.correct
end encgo
