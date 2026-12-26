import huffgo.huffgo_gen
import Bridge.WeightFacts
import Bridge.Num
/-! `ReadTable`: what `vcgen` asks of `highBit32`, `fill` and `histogram`. -/
open Go2Lean Std.WP Bridge
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff
abbrev ns (s : Slice UInt32) : List Nat := s.data.toList.map (·.toNat)
theorem get_ns {t : Slice UInt32} {k : Nat} (h : k < t.data.size) : (ns t).getD k 0 = (t.data[k]!).toNat := by simp [List.getD_eq_getElem?_getD, h]
theorem conv32_i (x : UInt32) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem next_lt {i n : Int64} (h : i < n) : (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.lt_iff_toInt_lt] at h
  have := n.toInt_lt; have := i.le_toInt
  rw [Int64.toInt_add, show Int64.toInt 1 = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega)]

theorem convi_32 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 65536) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega

/-! ### `highBit32` -/
theorem tab8 : ∀ i : Fin 256, i.val ≠ 0 → (Go2Lean.Bits.len8tab.data[i.val]!).toNat = Nat.log2 i.val + 1 := by decide +kernel
/-- The table for the byte at bit `k`, if no higher bit is set. -/
theorem log_at {v : UInt32} {b : UInt8} {x : Int64} (k : Nat) (hk : k ≤ 24) (h0 : 2 ^ k ≤ v.toNat) (h1 : v.toNat < 2 ^ k * 256) (hb : b.toNat = v.toNat / 2 ^ k) (hx : x.toInt = k + (Go2Lean.Bits.len8tab.data[b.toNat]!).toNat - 1) : log2 v (conv x) := by
  have p := Nat.two_pow_pos k
  have q0 : 1 ≤ v.toNat / 2 ^ k := (Nat.le_div_iff_mul_le p).2 (by omega)
  have q1 : v.toNat / 2 ^ k < 256 := (Nat.div_lt_iff_lt_mul p).2 (by omega)
  have t := tab8 ⟨b.toNat, by omega⟩ (by dsimp only; omega)
  dsimp only at t
  rw [hb] at t
  obtain ⟨a, c⟩ := (Nat.log2_eq_iff (n := v.toNat / 2 ^ k) (k := (v.toNat / 2 ^ k).log2) (by omega)).1 rfl
  have g := (Nat.log2_lt (n := v.toNat / 2 ^ k) (k := 8) (by omega)).2 (by omega)
  have l : Nat.log2 v.toNat = Nat.log2 (v.toNat / 2 ^ k) + k := by
    refine (Nat.log2_eq_iff (by omega)).2 ⟨?_, ?_⟩
    · rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le p).1 a
    · rw [show (v.toNat / 2 ^ k).log2 + k + 1 = (v.toNat / 2 ^ k).log2 + 1 + k by omega, Nat.pow_add]; exact (Nat.div_lt_iff_lt_mul p).1 c
  show UInt32.toNat _ = _
  rw [hb, t] at hx
  have e : (conv x : UInt32).toNat = x.toInt.toNat := by
    exact convi_32 (by omega) (by omega)
  rw [e, l]; omega

/-! ### `fill` -/
theorem fill_step {t a b c e : Slice dEntrySingle} {d : dEntrySingle} {i : Int64} (g : repeats t d i) (h0 : 0 ≤ i.toInt) (hi : i.toInt + 3 < 9223372036854775807)
    (ea : ∀ k : Nat, a.data[k]! = if k = i.toInt.toNat then d else t.data[k]!) (eb : ∀ k : Nat, b.data[k]! = if k = (i + 1).toInt.toNat then d else a.data[k]!)
    (ec : ∀ k : Nat, c.data[k]! = if k = (i + 2).toInt.toNat then d else b.data[k]!) (ee : ∀ k : Nat, e.data[k]! = if k = (i + 3).toInt.toNat then d else c.data[k]!) (h4 : (i + 4).toInt = i.toInt + 4)
    (h1 : (i + 1).toInt = i.toInt + 1) (h2 : (i + 2).toInt = i.toInt + 2) (h3 : (i + 3).toInt = i.toInt + 3) : repeats e d (i + 4) := by
  intro k hk
  rw [h4] at hk
  rw [ee, ec, eb, ea, h1, h2, h3]
  by_cases a1 : k = (i.toInt + 3).toNat
  · rw [ite_eq_left a1]
  by_cases a2 : k = (i.toInt + 2).toNat
  · rw [ite_eq_right a1, ite_eq_left a2]
  by_cases a3 : k = (i.toInt + 1).toNat
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3]
  by_cases a4 : k = i.toInt.toNat
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_left a4]
  · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_right a4]; exact g k (by omega)
theorem fill_one {t a : Slice dEntrySingle} {d : dEntrySingle} {i : Int64} (g : repeats t d i) (h0 : 0 ≤ i.toInt) (h1 : (i + 1).toInt = i.toInt + 1) (ea : ∀ k : Nat, a.data[k]! = if k = i.toInt.toNat then d else t.data[k]!) : repeats a d (i + 1) := by
  intro k hk
  rw [h1] at hk; rw [ea]; split
  · rfl
  · exact g k (by omega)
theorem fill_end {t : Slice dEntrySingle} {d : dEntrySingle} {i : Int64} (g : repeats t d i) (h : (t.data.size : Int) ≤ i.toInt) : all t d := fun k hk => g k (by omega)
theorem add_small {i : Int64} {k : Int} {n : Int64} (hk : 0 ≤ k ∧ k ≤ 4) (h : i.toInt + k ≤ 9223372036854775807) (e : n.toInt = k) : (i + n).toInt = i.toInt + k := by
  have := i.le_toInt
  rw [Int64.toInt_add, e, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ### `histogram` -/
abbrev hn (h : Slice (Slice UInt32)) : Nat → Nat → Nat := fun j x => ((h.data[j]!).data[x]!).toNat
/-- The histograms have the weights `p`. -/
def Tl (p : List Nat) (h : Slice (Slice UInt32)) (seen : UInt8) : Prop := Tallied p (hn h) seen.toNat ∧ h.data.size = 4 ∧ ∀ j, j < 4 → (h.data[j]!).data.size = 16
theorem or_le (a b : UInt8) : a.toNat ≤ (a ||| b).toNat ∧ b.toNat ≤ (a ||| b).toNat := by
  rw [UInt8.toNat_or]; exact ⟨Nat.left_le_or, Nat.right_le_or⟩
/-- One more weight, in histogram `j`. -/
theorem Tl.add {p : List Nat} {h h' : Slice (Slice UInt32)} {a : Slice UInt32} {s b : UInt8} {j x : Nat} (t : Tl p h s) (hp : p.length ≤ 255) (hj : j < 4) (hx : x = b.toNat % 16)
    (l1 : h'.data.size = h.data.size) (e1 : ∀ k : Nat, h'.data[k]! = if k = j then a else h.data[k]!) (l2 : a.data.size = (h.data[j]!).data.size) (e2 : ∀ k : Nat, a.data[k]! = if k = x then (h.data[j]!).data[x]! + 1 else (h.data[j]!).data[k]!) :
    Tl (p ++ [b.toNat]) h' (s ||| b) := by
  obtain ⟨⟨t1, t2, t5⟩, t3, t4⟩ := t
  obtain ⟨hs, hv⟩ := or_le s b
  refine ⟨⟨fun r hr => ?_, fun w hw => ?_, fun q => ?_⟩, l1.trans t3, fun k hk => ?_⟩
  · have g := t1 r hr
    have c := cnt_le (a := p.map (· % 16)) (r := r)
    rw [List.length_map] at c
    rw [List.map_append, cnt_append, List.map_singleton, cnt_one, ← g]
    have b : ∀ k, k < 4 → hn h' k r = hn h k r + if k = j ∧ r = x then 1 else 0 := by
      intro k hk
      unfold hn; rw [e1]
      by_cases a1 : k = j
      · subst a1; rw [ite_eq_left rfl, e2]
        by_cases a2 : r = x
        · subst a2
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
          have : hn h k r ≤ 255 := by
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> omega
          unfold hn at this; omega
        · rw [ite_eq_right a2, ite_eq_right (fun q => a2 q.2)]; rfl
      · rw [ite_eq_right a1, ite_eq_right (fun q => a1 q.1)]; rfl
    rw [b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), ← hx]
    by_cases a2 : r = x
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [a2] <;> omega
    · simp [a2]
  · rcases List.mem_append.1 hw with q | q
    · exact Nat.le_trans (t2 w q) hs
    · rw [List.mem_singleton.1 q]; exact hv
  · rw [UInt8.toNat_or]
    exact Nat.or_lt_two_pow (n := 4) (t5 fun v hv => q v (List.mem_append_left _ hv)) (q _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  · rw [e1]; split
    · rename_i q; rw [l2, t4 j hj]
    · exact t4 k hk
theorem and15 (x : UInt8) : (conv (x &&& 15) : Int64).toInt.toNat = x.toNat % 16 := by
  rw [conv8_i, Int.toNat_natCast, UInt8.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
theorem tallied.pr {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} (g : tallied w h s r) : ∃ p, nb w = p ++ nb r ∧ Tl p h s := g
theorem tallies.pr {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n : Int64} (g : tallies w h s r n) : ∃ p, nb w = p ++ nb r ∧ Tl (p ++ (nb r).take n.toInt.toNat) h s := g
theorem four_get {p1 p2} {j : Nat} (hj : j < 4) : (Slice.ofList (List.replicate 4 (Slice.ofList (List.replicate 16 (0 : UInt32)) p1)) p2).data[j]! = Slice.ofList (List.replicate 16 0) p1 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl
theorem tl_zero {p1 p2} : Tl [] (Slice.ofList (List.replicate 4 (Slice.ofList (List.replicate 16 0) p1)) p2) 0 := by
  refine ⟨⟨fun r hr => ?_, fun v hv => absurd hv (List.not_mem_nil), fun _ => by decide⟩, rfl, fun j hj => by rw [four_get hj]; rfl⟩
  have : ∀ j, j < 4 → hn (Slice.ofList (List.replicate 4 (Slice.ofList (List.replicate 16 0) p1)) p2) j r = 0 := by
    intro j hj; unfold hn; rw [four_get hj]; simp only [Slice.ofList]; rw [getElem!_pos _ _ (by simpa using hr)]
    exact (by decide : ∀ r : Fin 16, ((List.replicate 16 (0 : UInt32))[r]).toNat = 0) ⟨r, hr⟩
  rw [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]; rfl
theorem tallied_start {w : Slice UInt8} {p1 p2} : tallied w (Slice.ofList (List.replicate 4 (Slice.ofList (List.replicate 16 0) p1)) p2) 0 w := ⟨[], rfl, tl_zero⟩
theorem tallies_start {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} (g : tallied w h s r) : tallies w h s r 0 := by
  obtain ⟨p, h1, h2⟩ := g.pr
  refine ⟨p, h1, ?_⟩
  change Tl (p ++ (nb r).take 0) _ _
  rw [List.take_zero, List.append_nil]; exact h2
/-- The second loop. -/
theorem tallies_step {w r : Slice UInt8} {h h' : Slice (Slice UInt32)} {a : Slice UInt32} {s : UInt8} {i : Int64} (g : tallies w h s r i) (hw : (w.data.size : Int) ≤ 255) (h0 : 0 ≤ i.toInt) (hi : i < r.len)
    (l1 : h'.data.size = h.data.size) (e1 : ∀ k : Nat, h'.data[k]! = if k = (Int64.toInt 0).toNat then a else h.data[k]!) (l2 : a.data.size = (h.data[(Int64.toInt 0).toNat]!).data.size)
    (e2 : ∀ k : Nat, a.data[k]! = if k = (conv (r.data[i.toInt.toNat]! &&& 15) : Int64).toInt.toNat then (h.data[(Int64.toInt 0).toNat]!).data[(conv (r.data[i.toInt.toNat]! &&& 15) : Int64).toInt.toNat]! + 1 else (h.data[(Int64.toInt 0).toNat]!).data[k]!) :
    tallies w h' (s ||| r.data[i.toInt.toNat]!) r (i + 1) := by
  obtain ⟨p, h1, h2⟩ := g.pr
  have e := next_lt hi
  rw [Int64.lt_iff_toInt_lt, len_int] at hi
  have hl : i.toInt.toNat < (nb r).length := by rw [nb_len]; omega
  have lw := congrArg List.length h1
  rw [nb_len, List.length_append, nb_len] at lw
  refine ⟨p, h1, ?_⟩
  change Tl (p ++ (nb r).take (i + 1).toInt.toNat) _ _
  rw [e, show (i.toInt + 1).toNat = i.toInt.toNat + 1 by omega, List.take_succ_eq_append_getElem hl, ← List.append_assoc]
  have v : (nb r)[i.toInt.toNat] = (r.data[i.toInt.toNat]!).toNat := by rw [← nb_get (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [v]
  exact h2.add (by rw [List.length_append, List.length_take, nb_len]; omega) (by decide) (and15 _) l1 e1 l2 e2
theorem get_four {l : List Nat} {a b c d m : Nat} (h : 4 + m < ([a] ++ ([b] ++ ([c] ++ ([d] ++ l)))).length) (h' : m < l.length) : ([a] ++ ([b] ++ ([c] ++ ([d] ++ l))))[4 + m] = l[m] := by
  rw [List.getElem_eq_iff, show 4 + m = m + 1 + 1 + 1 + 1 by omega]
  simp [h']
/-- The first loop: four at a time. -/
theorem tallied_step {w r r' : Slice UInt8} {h h1 h2 h3 h4 : Slice (Slice UInt32)} {a1 a2 a3 a4 : Slice UInt32} {s : UInt8} (g : tallied w h s r) (hw : (w.data.size : Int) ≤ 255) (hr : 4 ≤ r.len)
    (l1 : h1.data.size = h.data.size) (e1 : ∀ k : Nat, h1.data[k]! = if k = (Int64.toInt 0).toNat then a1 else h.data[k]!) (l2 : h2.data.size = h1.data.size) (e2 : ∀ k : Nat, h2.data[k]! = if k = (Int64.toInt 1).toNat then a2 else h1.data[k]!)
    (l3 : h3.data.size = h2.data.size) (e3 : ∀ k : Nat, h3.data[k]! = if k = (Int64.toInt 2).toNat then a3 else h2.data[k]!) (l4 : h4.data.size = h3.data.size) (e4 : ∀ k : Nat, h4.data[k]! = if k = (Int64.toInt 3).toNat then a4 else h3.data[k]!)
    (lr : (r'.data.size : Int) = r.len.toInt - Int64.toInt 4) (er : ∀ k : Nat, k < r'.data.size → r'.data[k]! = r.data[(Int64.toInt 4).toNat + k]!)
    (m1 : a1.data.size = (h.data[(Int64.toInt 0).toNat]!).data.size) (f1 : ∀ k : Nat, a1.data[k]! = if k = (conv (r.data[(Int64.toInt 0).toNat]! &&& 15) : Int64).toInt.toNat then (h.data[(Int64.toInt 0).toNat]!).data[(conv (r.data[(Int64.toInt 0).toNat]! &&& 15) : Int64).toInt.toNat]! + 1 else (h.data[(Int64.toInt 0).toNat]!).data[k]!)
    (m2 : a2.data.size = (h1.data[(Int64.toInt 1).toNat]!).data.size) (f2 : ∀ k : Nat, a2.data[k]! = if k = (conv (r.data[(Int64.toInt 1).toNat]! &&& 15) : Int64).toInt.toNat then (h1.data[(Int64.toInt 1).toNat]!).data[(conv (r.data[(Int64.toInt 1).toNat]! &&& 15) : Int64).toInt.toNat]! + 1 else (h1.data[(Int64.toInt 1).toNat]!).data[k]!)
    (m3 : a3.data.size = (h2.data[(Int64.toInt 2).toNat]!).data.size) (f3 : ∀ k : Nat, a3.data[k]! = if k = (conv (r.data[(Int64.toInt 2).toNat]! &&& 15) : Int64).toInt.toNat then (h2.data[(Int64.toInt 2).toNat]!).data[(conv (r.data[(Int64.toInt 2).toNat]! &&& 15) : Int64).toInt.toNat]! + 1 else (h2.data[(Int64.toInt 2).toNat]!).data[k]!)
    (m4 : a4.data.size = (h3.data[(Int64.toInt 3).toNat]!).data.size) (f4 : ∀ k : Nat, a4.data[k]! = if k = (conv (r.data[(Int64.toInt 3).toNat]! &&& 15) : Int64).toInt.toNat then (h3.data[(Int64.toInt 3).toNat]!).data[(conv (r.data[(Int64.toInt 3).toNat]! &&& 15) : Int64).toInt.toNat]! + 1 else (h3.data[(Int64.toInt 3).toNat]!).data[k]!) :
    tallied w h4 (s ||| (r.data[(Int64.toInt 0).toNat]! ||| r.data[(Int64.toInt 1).toNat]! ||| r.data[(Int64.toInt 2).toNat]! ||| r.data[(Int64.toInt 3).toNat]!)) r' := by
  obtain ⟨p, q1, q2⟩ := g.pr
  rw [Int64.le_iff_toInt_le, len_int, show Int64.toInt 4 = 4 from rfl] at hr
  rw [len_int, show Int64.toInt 4 = 4 from rfl] at lr
  rw [show (Int64.toInt 4).toNat = 4 from rfl] at er
  rw [show (Int64.toInt 0).toNat = 0 from rfl] at *; rw [show (Int64.toInt 1).toNat = 1 from rfl] at *; rw [show (Int64.toInt 2).toNat = 2 from rfl] at *; rw [show (Int64.toInt 3).toNat = 3 from rfl] at *
  have lw := congrArg List.length q1
  rw [nb_len, List.length_append, nb_len] at lw
  rw [← UInt8.or_assoc, ← UInt8.or_assoc, ← UInt8.or_assoc]
  have t1 := q2.add (by omega) (by decide) (and15 _) l1 e1 m1 f1
  have t2 := t1.add (by simp; omega) (by decide) (and15 _) l2 e2 m2 f2
  have t3 := t2.add (by simp; omega) (by decide) (and15 _) l3 e3 m3 f3
  have t4 := t3.add (by simp; omega) (by decide) (and15 _) l4 e4 m4 f4
  refine ⟨_, ?_, t4⟩
  change nb w = _ ++ nb r'
  rw [q1, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  congr 1
  refine List.ext_getElem (by simp; omega) fun k k1 k2 => ?_
  have k1 : k < r.data.size := by simpa using k1
  have gr : ∀ (x : Slice UInt8) (k : Nat) (hk : k < x.data.size), (nb x)[k]'(by simpa using hk) = (x.data[k]!).toNat := by intro x k hk; simp [hk]
  rw [gr r k k1]
  by_cases a0 : k = 0
  · subst a0; rfl
  by_cases a1 : k = 1
  · subst a1; rfl
  by_cases a2 : k = 2
  · subst a2; rfl
  by_cases a3 : k = 3
  · subst a3; rfl
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 + m := ⟨k - 4, by omega⟩
  rw [← er m (by omega), ← gr r' m (by omega)]
  exact (get_four ..).symm
theorem i0 : Int64.toInt 0 = 0 := rfl
theorem i1 : Int64.toInt 1 = 1 := rfl
theorem i2 : Int64.toInt 2 = 2 := rfl
theorem i3 : Int64.toInt 3 = 3 := rfl
theorem i4 : Int64.toInt 4 = 4 := rfl
theorem i16 : Int64.toInt 16 = 16 := rfl
/-- Numbers for `omega`. -/
macro "zi" : tactic => `(tactic| ((try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, len_int, i0, i1, i2, i3, i4, i16] at *) <;> omega))
/-! ### `highBit32` -/
theorem ge32 {x : UInt32} {k : Nat} (hk : k < 4294967296) : UInt32.ofNat k ≤ x ↔ k ≤ x.toNat := by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]
theorem s8 (v : UInt32) : (v >>> 8).toNat = v.toNat / 256 := by rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
theorem s16 (v : UInt32) : (v >>> 16).toNat = v.toNat / 65536 := by rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
theorem tab_size : Go2Lean.Bits.len8tab.data.size = 256 := by decide +kernel
theorem tab_le : ∀ i : Fin 256, (Go2Lean.Bits.len8tab.data[i.val]!).toNat ≤ 8 := by decide +kernel
theorem byte_ok {x : UInt32} (h : x.toNat < 256) : 0 ≤ (conv (conv x : UInt8) : Int64).toInt ∧ (conv (conv x : UInt8) : Int64).toInt < Go2Lean.Bits.len8tab.data.size := by
  rw [idx32 h, tab_size]; omega
theorem bit_of (k : Nat) {v x : UInt32} {n : Int64} (hk : k ≤ 24) (h0 : 2 ^ k ≤ v.toNat) (h1 : v.toNat < 2 ^ k * 256) (hx : x.toNat = v.toNat / 2 ^ k) (hn : n.toInt = k) :
    log2 v (conv (n + conv Go2Lean.Bits.len8tab.data[(conv (conv x : UInt8) : Int64).toInt.toNat]! - 1)) := by
  have p := Nat.two_pow_pos k
  have q1 : v.toNat / 2 ^ k < 256 := (Nat.div_lt_iff_lt_mul p).2 (by omega)
  have b : (conv x : UInt8).toNat = v.toNat / 2 ^ k := by rw [conv32_8, hx]; omega
  refine log_at (b := conv x) k hk h0 h1 b ?_
  rw [conv8_i, Int.toNat_natCast]
  have t := tab_le ⟨(conv x : UInt8).toNat, (conv x : UInt8).toNat_lt⟩
  dsimp only at t
  rw [Int64.toInt_sub, Int64.toInt_add, conv8_i, hn, i1, Int.bmod_eq_of_le (n := (k : Int) + _) (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
/-! ### `fill` -/
theorem size_lt' {α} (s : Slice α) : s.data.size < 2 ^ 63 := s.size_lt
theorem next4 {i : Int64} {n : Nat} (h0 : 0 ≤ i.toInt) (h : i.toInt + 4 ≤ n) (hn : n < 2 ^ 63) : (i + 1).toInt = i.toInt + 1 ∧ (i + 2).toInt = i.toInt + 2 ∧ (i + 3).toInt = i.toInt + 3 ∧ (i + 4).toInt = i.toInt + 4 :=
  ⟨add_small (by omega) (by omega) i1, add_small (by omega) (by omega) i2, add_small (by omega) (by omega) i3, add_small (by omega) (by omega) i4⟩
theorem room4 {t s : Slice dEntrySingle} {i : Int64} (f : fours t) (h4 : 4 ≤ t.len) (hs : (s.data.size : Int) = t.data.size) (hi : i < s.len) (h0 : 0 ≤ i.toInt) (hm : Int.tmod i.toInt 4 = 0) : i.toInt + 4 ≤ s.data.size := by
  rw [Int.tmod_eq_emod_of_nonneg h0] at hm
  have : t.data.size % 4 = 0 ∨ t.data.size < 4 := f
  zi
theorem repeats_start {t : Slice dEntrySingle} {d : dEntrySingle} : repeats t d 0 := fun k hk => absurd hk (Nat.not_lt_zero k)
theorem mod4 {i : Int64} (h0 : 0 ≤ i.toInt) (hm : Int.tmod i.toInt 4 = 0) (e : (i + 4).toInt = i.toInt + 4) : Int.tmod (i + 4).toInt 4 = 0 := by
  rw [Int.tmod_eq_emod_of_nonneg h0] at hm
  rw [e, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
/-! ### `histogram` -/
theorem ranks_size {p} : (Slice.ofList (List.replicate 16 (0 : UInt32)) p).data.size = 16 := rfl
/-- `zi` with the size of `rankStats`. -/
macro "zr" : tactic => `(tactic| ((try simp only [ranks_size] at *) <;> zi))
theorem and15_ok (x : UInt8) : 0 ≤ (conv (x &&& 15) : Int64).toInt ∧ (conv (x &&& 15) : Int64).toInt < 16 := by
  have := and15 x
  rw [conv8_i] at *; omega
theorem Tl.sizes {p : List Nat} {h : Slice (Slice UInt32)} {s : UInt8} (g : Tl p h s) : h.data.size = 4 ∧ (h.data[0]!).data.size = 16 ∧ (h.data[1]!).data.size = 16 ∧ (h.data[2]!).data.size = 16 ∧ (h.data[3]!).data.size = 16 :=
  ⟨g.2.1, g.2.2 0 (by omega), g.2.2 1 (by omega), g.2.2 2 (by omega), g.2.2 3 (by omega)⟩
theorem tallied.sizes {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} (g : tallied w h s r) : h.data.size = 4 ∧ (h.data[0]!).data.size = 16 ∧ (h.data[1]!).data.size = 16 ∧ (h.data[2]!).data.size = 16 ∧ (h.data[3]!).data.size = 16 := g.pr.elim fun _ q => q.2.sizes
theorem tallies.sizes {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n : Int64} (g : tallies w h s r n) : h.data.size = 4 ∧ (h.data[0]!).data.size = 16 ∧ (h.data[1]!).data.size = 16 ∧ (h.data[2]!).data.size = 16 ∧ (h.data[3]!).data.size = 16 := g.pr.elim fun _ q => q.2.sizes
/-- Each histogram has 16 numbers. -/
def Sz (h : Slice (Slice UInt32)) : Prop := ∀ j, j < 4 → (h.data[j]!).data.size = 16
theorem tallied.sz {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} (g : tallied w h s r) : Sz h := g.pr.elim fun _ q => q.2.2.2
theorem tallies.sz {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n : Int64} (g : tallies w h s r n) : Sz h := g.pr.elim fun _ q => q.2.2.2
theorem Sz.mod {h h' : Slice (Slice UInt32)} {a : Slice UInt32} {j : Nat} (e : ∀ k : Nat, h'.data[k]! = if k = j then a else h.data[k]!) (l : a.data.size = (h.data[j]!).data.size) (hj : j < 4) (g : Sz h) : Sz h' := fun k hk => by
  rw [e]; split
  · rw [l]; exact g j hj
  · exact g k hk
theorem Sz.lt {h : Slice (Slice UInt32)} {x : UInt8} {j : Nat} (g : Sz h) (hj : j < 4) : (conv (x &&& 15) : Int64).toInt < ((h.data[j]!).data.size : Int) := by rw [g j hj]; exact (and15_ok x).2
theorem Sz.lt' {h : Slice (Slice UInt32)} {i : Int64} {n : Int64} {j : Nat} (g : Sz h) (hj : j < 4) (l : i < n) (hn : n.toInt = 16) : i.toInt < ((h.data[j]!).data.size : Int) := by have := Int64.lt_iff_toInt_lt.1 l; rw [g j hj]; omega
theorem ranks_len {p} : (Slice.ofList (List.replicate 16 (0 : UInt32)) p).len.toInt = 16 := by rw [len_int, ranks_size]; rfl
theorem added.lt {h : Slice (Slice UInt32)} {R : Slice UInt32} {i j n : Int64} (g : added h R j) (l : i < n) (hn : n.toInt = 16) : i.toInt < (R.data.size : Int) := by have := Int64.lt_iff_toInt_lt.1 l; rw [g.1]; omega
/-- After the second loop. -/
theorem tallies.full {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n : Int64} (g : tallies w h s r n) (hn : ¬ n < r.len) : Tl (nb w) h s := by
  obtain ⟨p, h1, h2⟩ := g.pr
  rw [Int64.lt_iff_toInt_lt, len_int] at hn
  rw [List.take_of_length_le (by rw [nb_len]; omega), ← h1] at h2; exact h2
theorem Tl.sum {p : List Nat} {h : Slice (Slice UInt32)} {s : UInt8} (g : Tl p h s) (hp : p.length ≤ 255) {x : Nat} (hx : x < 16) : hn h 0 x + hn h 1 x + hn h 2 x + hn h 3 x ≤ 255 ∧ hn h 0 x + hn h 1 x + hn h 2 x + hn h 3 x = cnt (p.map (· % 16)) x := by
  have a := g.1.1 x hx
  have c := cnt_le (a := p.map (· % 16)) (r := x)
  rw [List.length_map] at c
  exact ⟨by omega, a⟩
theorem added_start {h : Slice (Slice UInt32)} {p} : added h (Slice.ofList (List.replicate 16 0) p) 0 := ⟨rfl, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
theorem added_step {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n i : Int64} {R R' : Slice UInt32} (hw : (w.data.size : Int) ≤ 255) (g : tallies w h s r n) (hn' : ¬ n < r.len) (a : added h R i) (h0 : 0 ≤ i.toInt) (hi : i.toInt < 16) (he : (i + 1).toInt = i.toInt + 1)
    (l : R'.data.size = R.data.size) (e : ∀ k : Nat, R'.data[k]! = if k = i.toInt.toNat then (h.data[(Int64.toInt 0).toNat]!).data[i.toInt.toNat]! + (h.data[(Int64.toInt 1).toNat]!).data[i.toInt.toNat]! + (h.data[(Int64.toInt 2).toNat]!).data[i.toInt.toNat]! + (h.data[(Int64.toInt 3).toNat]!).data[i.toInt.toNat]! else R.data[k]!) :
    added h R' (i + 1) := by
  refine ⟨l.trans a.1, fun x hx => ?_⟩
  rw [he] at hx
  rw [e]; split
  · rename_i q; subst q
    have b := ((g.full hn').sum (by rw [nb_len]; omega) (x := i.toInt.toNat) (by omega)).1
    unfold hn at b
    rw [show (Int64.toInt 0).toNat = 0 from rfl, show (Int64.toInt 1).toNat = 1 from rfl, show (Int64.toInt 2).toNat = 2 from rfl, show (Int64.toInt 3).toNat = 3 from rfl]
    simp only [UInt32.toNat_add]; omega
  · exact a.2 x (by omega)
theorem added.small {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n i : Int64} {R : Slice UInt32} (hw : (w.data.size : Int) ≤ 255) (g : tallies w h s r n) (hn' : ¬ n < r.len) (a : added h R i) (hi : ¬ i.toInt < 16) {x : Nat} (hx : x < 16) :
    (R.data[x]!).toNat ≤ 255 ∧ (R.data[x]!).toNat = cnt ((nb w).map (· % 16)) x := by
  rw [a.2 x (by omega)]; exact (g.full hn').sum (by rw [nb_len]; omega) hx
theorem totalled_start {R : Slice UInt32} : totalled R 1 0 := rfl
theorem acc_small {R : Slice UInt32} {n : Nat} (h : ∀ x, x < 16 → (R.data[x]!).toNat ≤ 255) (hn : n ≤ 15) : acc (fun x => (R.data[x]!).toNat) n ≤ 255 * 2 ^ n := by
  rw [acc_congr (Q := fun x => if x < 16 then (R.data[x]!).toNat else 0) (fun r _ _ => (ite_eq_left (by omega)).symm)]
  refine acc_lt fun r => ?_
  split
  · exact h r (by assumption)
  · omega
theorem totalled_step {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n i j : Int64} {R : Slice UInt32} {t : UInt32} (hw : (w.data.size : Int) ≤ 255) (g : tallies w h s r n) (hn' : ¬ n < r.len) (a : added h R i) (hi : ¬ i.toInt < 16)
    (k : totalled R j t) (h1 : 1 ≤ j.toInt) (hj : j < 16) : totalled R (j + 1) (t + if (conv (j - 1) : UInt64).toNat < 32 then R.data[j.toInt.toNat]! <<< UInt32.ofNat (conv (j - 1) : UInt64).toNat else 0) := by
  have e := next_lt hj
  rw [Int64.lt_iff_toInt_lt, i16] at hj
  have small := fun x hx => (added.small hw g hn' a hi (x := x) hx).1
  obtain ⟨m, hm⟩ : ∃ m, j.toInt.toNat = m + 1 := ⟨j.toInt.toNat - 1, by omega⟩
  have c : (conv (j - 1) : UInt64).toNat = m := by
    have : (j - 1).toInt = m := by rw [Int64.toInt_sub, i1, Int.bmod_eq_of_le (by omega) (by omega)]; omega
    have q := nat_int (x := j - 1) (by omega)
    simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt64.ofInt]
    rw [this]; simp; omega
  have k' : t.toNat = acc (fun x => (R.data[x]!).toNat) (j.toInt.toNat - 1) := k
  rw [hm, Nat.add_sub_cancel] at k'
  change UInt32.toNat _ = acc _ ((j + 1).toInt.toNat - 1)
  rw [e, show (j.toInt + 1).toNat - 1 = m + 1 by omega, acc, c, hm, ite_eq_left (by omega), UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', ← k', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (a := m) (by omega)]
  have s1 := small (m + 1) (by omega)
  have s2 := acc_small small (n := m) (by omega)
  rw [← k'] at s2
  have p : 2 ^ m ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have s3 : (R.data[m + 1]!).toNat * 2 ^ m ≤ 255 * 2 ^ 14 := Nat.mul_le_mul s1 p
  rw [Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mod_eq_of_lt (by omega)]
theorem counted_end {w r : Slice UInt8} {h : Slice (Slice UInt32)} {s : UInt8} {n i j : Int64} {R : Slice UInt32} {t : UInt32} (hw : (w.data.size : Int) ≤ 255) (g : tallies w h s r n) (hn' : ¬ n < r.len) (a : added h R i) (hi : ¬ i.toInt < 16)
    (k : totalled R j t) (h1 : j.toInt ≤ 16) (hj : ¬ j < 16) : counted w R t s := by
  refine ⟨a.1, fun x hx => (added.small hw g hn' a hi hx).2, ?_, (g.full hn').1.2⟩
  have k' : t.toNat = acc (fun x => (R.data[x]!).toNat) (j.toInt.toNat - 1) := k
  rw [Int64.lt_iff_toInt_lt, i16] at hj
  rw [k', show j.toInt = 16 by omega]; rfl
/-! ### `weights` -/
theorem firsts_of {w a : Slice UInt8} {n : UInt16} (hw : (w.data.size : Int) = 256) (hn : (n.toNat : Int) ≤ 256) (l : (a.data.size : Int) = n.toNat - Int64.toInt 0) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = w.data[(Int64.toInt 0).toNat + k]!) : firsts w n a := by
  rw [i0] at l
  change a.data.toList = _
  refine List.ext_getElem (by simp; omega) fun k k1 k2 => ?_
  have k1 : k < a.data.size := by simpa using k1
  have := e k k1
  rw [show (Int64.toInt 0).toNat + k = k from Nat.zero_add k] at this
  have k3 : k < w.data.size := by omega
  simp only [k1, k3, getElem!_pos] at this
  simp [this]
/-! ### `after` -/
theorem behind_of {b r : Slice UInt8} {n : Int64} (h0 : 0 ≤ n.toInt) (h : n.toInt ≤ (b.data.size : Int)) (l : (r.data.size : Int) = b.data.size - n.toInt) (e : ∀ k : Nat, k < r.data.size → r.data[k]! = b.data[n.toInt.toNat + k]!) : behind b n r := by
  change r.data.toList = b.data.toList.drop n.toInt.toNat
  generalize hm : n.toInt.toNat = m at *
  refine List.ext_getElem (by rw [List.length_drop, Array.length_toList, Array.length_toList]; omega) fun k k1 k2 => ?_
  have k1 : k < r.data.size := by simpa using k1
  have k3 : m + k < b.data.size := by omega
  have := e k k1
  simp only [k1, k3, getElem!_pos] at this
  simp [this]
theorem front_of {b r : Slice UInt8} {n : Int64} (h0 : 0 ≤ n.toInt) (h : n.toInt ≤ (b.data.size : Int)) (l : (r.data.size : Int) = n.toInt - Int64.toInt 0) (e : ∀ k : Nat, k < r.data.size → r.data[k]! = b.data[(Int64.toInt 0).toNat + k]!) : front b n r := by
  change r.data.toList = b.data.toList.take n.toInt.toNat
  rw [show Int64.toInt 0 = 0 from rfl] at l e
  refine List.ext_getElem (by rw [List.length_take, Array.length_toList, Array.length_toList]; omega) fun k k1 k2 => ?_
  have k1 : k < r.data.size := by simpa using k1
  have k3 : k < b.data.size := by omega
  have := e k k1
  rw [show (0 : Int).toNat + k = k from Nat.zero_add k] at this
  simp only [k1, k3, getElem!_pos] at this
  simp [this]
end huffgo
