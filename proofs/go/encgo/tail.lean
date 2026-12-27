import encgo.frame
import Bridge.WholeFacts
/-! What is behind the blocks of a file. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written fencgo
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace encgo
theorem round_up {w m : Int} (h : 0 ≤ w) (h1 : 0 < m) : (w + (m - w.tmod m)).tmod m = 0 := by
  rw [Int.tmod_eq_emod_of_nonneg h, Int.tmod_eq_emod_of_nonneg (by have := Int.emod_lt_of_pos w h1; omega)]
  have := Int.mul_ediv_add_emod w m
  rw [show w + (m - w % m) = m * (w / m + 1) by rw [Int.mul_add]; omega, Int.mul_emod_right]
theorem one_more {w m : Int} (h : 0 ≤ w) (h1 : 0 < m) (e : w.tmod m = 0) : (w + m).tmod m = 0 := by
  rw [Int.tmod_eq_emod_of_nonneg h] at e; rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.add_emod_right, e]
theorem calcSkippableFrame.correct : calcSkippableFrame.spec := by
  intro w m
  by_cases q : 0 ≤ w.toInt ∧ 0 < m.toInt
  case neg => exact of_false fun h => q h.1.1
  have t1 := Int.tmod_nonneg m.toInt q.1
  have t2 := Int.tmod_lt_of_pos w.toInt q.2
  have r := round_up q.1 q.2
  have o0 : Int64.toInt 0 = 0 := rfl
  have o8 : Int64.toInt 8 = 8 := rfl
  have wm : (w % m).toInt = w.toInt.tmod m.toInt := Int64.toInt_mod ..
  have z : (w % m = 0) ↔ w.toInt.tmod m.toInt = 0 := by rw [← wm, ← o0, Int64.toInt_inj]
  vcgen [calcSkippableFrame]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le] at *)
  all_goals (try have e : (m - w % m).toInt = m.toInt - w.toInt.tmod m.toInt := by rw [sub_ok, wm] <;> omega)
  all_goals (try have e2 := add_ok (a := toAdd) (b := m) ⟨by omega, by omega, by omega, by omega⟩)
  all_goals (try rw [e2]) <;> (try rw [e])
  all_goals first
    | omega
    | (intro h; subst h; omega)
    | (rw [z] at *; omega)
    | (rw [o0, Int.add_zero]; exact z.1 a!)
    | exact r
    | (rw [← Int.add_assoc]; exact one_more (by omega) (by omega) (by assumption))
    | (apply Variant.EvalsBelow.of_lt; omega)
    | skip
go_spec calcSkippableFrame.correct
theorem conv_nat32 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 4294967296) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  rw [UInt32.toNat_ofNat']; omega
theorem skippable_of {n : Int64} {d a1 a2 a3 a4 b1 b2 b3 b4 u r : Slice UInt8} (h1 : a1.data.size = d.data.size + 1 ∧ ∀ k : Nat, a1.data[k]! = if k = d.data.size then 80 else d.data[k]!) (h2 : a2.data.size = a1.data.size + 1 ∧ ∀ k : Nat, a2.data[k]! = if k = a1.data.size then 42 else a1.data[k]!)
    (h3 : a3.data.size = a2.data.size + 1 ∧ ∀ k : Nat, a3.data[k]! = if k = a2.data.size then 77 else a2.data[k]!) (h4 : a4.data.size = a3.data.size + 1 ∧ ∀ k : Nat, a4.data[k]! = if k = a3.data.size then 24 else a3.data[k]!)
    (g1 : b1.data.size = a4.data.size + 1 ∧ ∀ k : Nat, b1.data[k]! = if k = a4.data.size then conv (conv (n - 8) : UInt32) else a4.data[k]!) (g2 : b2.data.size = b1.data.size + 1 ∧ ∀ k : Nat, b2.data[k]! = if k = b1.data.size then conv ((conv (n - 8) : UInt32) >>> 8) else b1.data[k]!)
    (g3 : b3.data.size = b2.data.size + 1 ∧ ∀ k : Nat, b3.data[k]! = if k = b2.data.size then conv ((conv (n - 8) : UInt32) >>> 16) else b2.data[k]!) (g4 : b4.data.size = b3.data.size + 1 ∧ ∀ k : Nat, b4.data[k]! = if k = b3.data.size then conv ((conv (n - 8) : UInt32) >>> 24) else b3.data[k]!)
    (f : r.data.size = b4.data.size + u.data.size ∧ ∀ k : Nat, r.data[k]! = if k < b4.data.size then b4.data[k]! else u.data[k - b4.data.size]!) (z : (u.data.size : Int) = (conv (conv (n - 8) : UInt32) : Int64).toInt) (l : 8 ≤ n.toInt) (m : n.toInt < 2147483648) :
    skipped d r ∧ (r.data.size : Int) = d.data.size + n.toInt := by
  have s : (n - 8).toInt = n.toInt - 8 := sub_ok ⟨by omega, by omega, by decide, by decide⟩
  have c : ((conv (n - 8) : UInt32).toNat : Int) = n.toInt - 8 := by rw [conv_nat32 (by omega) (by omega)]; omega
  rw [conv32_i] at z
  have z2 : (u.data.size : Int) = n.toInt - 8 := z.trans c
  generalize (conv (n - 8) : UInt32) = v at *
  have e : v.toNat = (nats u).length := by simp only [nats, List.length_map, Array.length_toList]; omega
  refine ⟨⟨le 4 0x184D2A50 ++ le 4 (nats u).length ++ nats u, ?_, .inr ⟨nats u, by rw [← e]; omega, rfl⟩⟩, by omega⟩
  show nats r = nats d ++ _
  rw [append_nats f.1 f.2, push_nats g4.1 g4.2, push_nats g3.1 g3.2, push_nats g2.1 g2.2, push_nats g1.1 g1.2, push_nats h4.1 h4.2, push_nats h3.1 h3.2, push_nats h2.1 h2.2, push_nats h1.1 h1.2, ← e,
    conv32_8, byte32 8 rfl (by decide), byte32 16 rfl (by decide), byte32 24 rfl (by decide)]
  simp [le, Nat.div_div_eq_div_mul]
theorem skippableFrame.correct : skippableFrame.spec := by
  intro d n
  have o0 : Int64.toInt 0 = 0 := rfl
  have o8 : Int64.toInt 8 = 8 := rfl
  have o9 : Int64.toInt 4294967295 = 4294967295 := rfl
  have z : (n = 0) ↔ n.toInt = 0 := by rw [← o0, Int64.toInt_inj]
  vcgen [skippableFrame]
  all_goals z_dead
  all_goals go_zeta
  all_goals (try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, z] at *)
  all_goals (try omega)
  all_goals (try (have H := skippable_of a! a! a! a! a! a! a! a! a! a! (by omega) (by omega)))
  all_goals first
    | exact ⟨[], (List.append_nil _).symm, .inl rfl⟩
    | exact H.1
    | exact H.2
    | (rw [conv32_i]; omega)
    | (rw [conv32_i] at *; have s : (n - 8).toInt = n.toInt - 8 := sub_ok ⟨by omega, by omega, by decide, by decide⟩
       have := conv_nat32 (x := n - 8) (by omega) (by omega); omega)
    | skip
go_spec skippableFrame.correct
theorem appendCRC.correct : appendCRC.spec := by
  intro d n
  vcgen [appendCRC]
  all_goals z_dead
  all_goals go_zeta
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals (try have sm : summed _ _ := a!)
  all_goals have s8 := sm.1
  all_goals first
    | (rw [s8]; decide)
    | decide
    | (clear sm s8; omega)
    | omega
    | (show nats _ = nats _ ++ _
       rw [push_nats (And.left a!) (And.right a!), push_nats (And.left a!) (And.right a!), push_nats (And.left a!) (And.right a!), push_nats (And.left a!) (And.right a!), ← sm.2]; simp [show (Int64.toInt 7).toNat = 7 from rfl, show (Int64.toInt 6).toNat = 6 from rfl, show (Int64.toInt 5).toNat = 5 from rfl, show (Int64.toInt 4).toNat = 4 from rfl])
    | skip
go_spec appendCRC.correct
theorem len64_32 (u : UInt32) : Go2Lean.Bits.Len64 u.toUInt64 = Go2Lean.Bits.Len32 u := by
  have l := u.toNat_lt
  have a : ¬ u.toUInt64 ≥ 4294967296 := fun h => by have := UInt64.le_iff_toNat_le.1 h; rw [UInt32.toNat_toUInt64] at this; change 4294967296 ≤ _ at this; omega
  have b : ∀ v : UInt32, (v.toUInt64 ≥ 65536) = (v ≥ 65536) := fun v => propext (by show 65536 ≤ _ ↔ 65536 ≤ _; rw [UInt64.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt32.toNat_toUInt64]; exact Iff.rfl)
  have c : ∀ v : UInt32, (v.toUInt64 ≥ 256) = (v ≥ 256) := fun v => propext (by show 256 ≤ _ ↔ 256 ≤ _; rw [UInt64.le_iff_toNat_le, UInt32.le_iff_toNat_le, UInt32.toNat_toUInt64]; exact Iff.rfl)
  have d : ∀ v : UInt32, v.toUInt64 >>> 16 = (v >>> 16).toUInt64 := fun v => by apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight]; rfl
  have e : ∀ v : UInt32, v.toUInt64 >>> 8 = (v >>> 8).toUInt64 := fun v => by apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight]; rfl
  have f : ∀ v : UInt32, (conv v.toUInt64 : UInt8) = conv v := fun v => by apply UInt8.toNat_inj.1; rw [conv64_8, conv32_8, UInt32.toNat_toUInt64]
  unfold Go2Lean.Bits.Len64 Go2Lean.Bits.Len32
  by_cases p : u ≥ 65536
  · by_cases q : u >>> 16 ≥ 256
    · simp only [a, b, c, d, e, f, p, q, ite_true, ite_false, pure_bind, show (0 : Int64) + 16 = 16 from rfl]
    · simp only [a, b, c, d, e, f, p, q, ite_true, ite_false, pure_bind, show (0 : Int64) + 16 = 16 from rfl]
  · by_cases q : u ≥ 256
    · simp only [a, b, c, d, e, f, p, q, ite_true, ite_false, pure_bind, show (0 : Int64) + 16 = 16 from rfl]
    · simp only [a, b, c, d, e, f, p, q, ite_true, ite_false, pure_bind, show (0 : Int64) + 16 = 16 from rfl]
theorem len_small : ∀ v : UInt64, ⦃v.toNat < 2 ^ 32⦄ Go2Lean.Bits.Len v ⦃fun r => 0 ≤ r.toInt ∧ ∀ k : Nat, k ≤ 32 → (r.toInt ≤ (k : Int) ↔ v.toNat < 2 ^ k)⦄ := by
  intro v
  by_cases h : v.toNat < 2 ^ 32
  · have e : v = v.toUInt32.toUInt64 := by apply UInt64.toNat_inj.1; rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]; omega
    have n : v.toUInt32.toNat = v.toNat := by rw [UInt64.toNat_toUInt32]; omega
    have L := len32 v.toUInt32
    rw [n] at L
    unfold Go2Lean.Bits.Len
    rw [e, len64_32, ← e]
    vcgen [L]
  · exact of_false h
theorem shl_int : ∀ k : Fin 30, ((1 : Int32) <<< Int32.ofNat k.val).toInt = 2 ^ k.val := by decide +kernel
theorem max_int32 (a b : Int32) : (max a b).toInt = max a.toInt b.toInt := by
  rw [show max a b = if a ≤ b then b else a from rfl]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; have := Int32.le_iff_toInt_le.1 h; omega
  · rw [ite_eq_right h]; have := mt Int32.le_iff_toInt_le.2 h; omega
theorem spans_small {most : Int32} {n l : Int64} (W : wide most) (h0 : 0 < n.toInt) (h : n.toInt < most.toInt) (l0 : 0 ≤ l.toInt) (L : ∀ k : Nat, k ≤ 32 → (l.toInt ≤ (k : Int) ↔ (conv n : UInt64).toNat < 2 ^ k)) :
    spans most n (max (if (conv l : UInt64).toNat < 32 then 1 <<< Int32.ofNat (conv l : UInt64).toNat else 0) 1024) := by
  obtain ⟨k, k1, k2, e⟩ := W
  have c : (conv n : UInt64).toNat = n.toInt.toNat := conv_count64 (by omega)
  have cl : (conv l : UInt64).toNat = l.toInt.toNat := conv_count64 l0
  rw [c] at L; rw [cl]
  have e' : most.toInt.toNat = 2 ^ k := by rw [e]; exact Int.toNat_pow_of_nonneg (by decide) k
  have lt : n.toInt.toNat < 2 ^ k := by omega
  have nz : n.toInt.toNat ≠ 0 := by omega
  have g1 := (Nat.log2_lt nz).2 lt
  have p1 := (L (Nat.log2 n.toInt.toNat + 1) (by omega)).2 Nat.lt_log2_self
  have p2 := mt (L (Nat.log2 n.toInt.toNat) (by omega)).1 (Nat.not_lt.2 (Nat.log2_self_le nz))
  have q : l.toInt.toNat = Nat.log2 n.toInt.toNat + 1 := by omega
  have s := shl_int ⟨l.toInt.toNat, by omega⟩
  dsimp only at s
  unfold spans
  rw [ite_eq_left (by omega), max_int32, s, q, ite_eq_left (by omega)]
  have t : Int32.toInt 1024 = 1024 := rfl
  have u : (((2 ^ (Nat.log2 n.toInt.toNat + 1) : Nat)) : Int) = 2 ^ (Nat.log2 n.toInt.toNat + 1) := by simp
  rw [t]
  refine ⟨by rw [← u]; omega, ?_⟩
  by_cases a : Nat.log2 n.toInt.toNat + 1 ≤ 10
  · have : 2 ^ (Nat.log2 n.toInt.toNat + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) a
    exact ⟨10, by omega, by omega, by rw [← u]; omega⟩
  · have : 2 ^ 10 ≤ 2 ^ (Nat.log2 n.toInt.toNat + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨Nat.log2 n.toInt.toNat + 1, by omega, by omega, by rw [← u]; omega⟩
theorem spans_large {most : Int32} {n : Int64} (W : wide most) (h : most.toInt ≤ n.toInt) : spans most n most := by
  obtain ⟨k, k1, k2, e⟩ := W
  have : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  unfold spans
  exact ⟨by rw [ite_eq_right (by omega)]; omega, k, k1, by omega, e⟩
theorem wide_most {w : Int32} (h : wide w) : 1024 ≤ w.toInt ∧ w.toInt ≤ 536870912 := by
  obtain ⟨k, k1, k2, e⟩ := h
  have a : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) k1
  have b : 2 ^ k ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) k2
  have c : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
  omega
theorem conv_i32 (x : Int32) : (conv x : Int64).toInt = x.toInt := by
  have := x.toInt_lt; have := x.le_toInt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> omega
attribute [local irreducible] spans wide in
theorem finder.WindowSize.correct : finder.WindowSize.spec := by
  intro f n
  rcases f with _ | f
  · exact of_false (by simp)
  vcgen [finder.WindowSize, len_small]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [decide_eq_true_eq, Int64.lt_iff_toInt_lt, conv_i32] at *)
  all_goals have o0 : Int64.toInt 0 = 0 := rfl
  all_goals (try have wb := wide_most a!)
  all_goals first
    | exact spans_small a! (by omega) (by omega) (And.left a!) (And.right a!)
    | exact spans_small a! (by omega) (by omega) a! a!
    | exact spans_large a! (by omega)
    | (rw [conv_count64 (by omega)]; omega)
    | (exfalso; omega)
    | skip
go_spec finder.WindowSize.correct
end encgo
