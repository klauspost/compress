import encgo.encgo_gen
import encgo.whole
import encgo.pick
import TCB.Whole
/-! The header of a frame. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written fencgo
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
/-! ### Its parts -/
section
variable {c s : Bool} {x y z t : UInt8} {v win : UInt32} {n : UInt64} {a b r i : Slice UInt8}
/-- "Frame_Header_Descriptor" -/
theorem descr (h : c = true ∧ x = 0 ||| 4 ∨ ¬ c = true ∧ x = 0) (g : s = true ∧ y = x ||| 32 ∨ ¬ s = true ∧ y = x) : ∀ d n : Fin 4, ((y ||| UInt8.ofNat d) ||| UInt8.ofNat n <<< 6).toNat = 64 * n.val + 32 * s.toNat + 4 * c.toNat + d.val := by
  cases c <;> cases s <;> simp only [true_and, false_and, reduceCtorEq, not_true_eq_false, not_false_eq_true, or_false, false_or, Bool.false_eq_true] at h g <;> subst g <;> subst h <;> decide
/-- "Dictionary_ID" -/
theorem id_of (h : 0 < v ∧ (v < 256 ∧ z = y ||| 1 ∧ i = Slice.ofList [conv v] ∨ ¬ v < 256 ∧ (v < 65536 ∧ z = y ||| 2 ∧ i = Slice.ofList [conv v, conv (v >>> 8)] ∨
      ¬ v < 65536 ∧ z = y ||| 3 ∧ i = Slice.ofList [conv v, conv (v >>> 8), conv (v >>> 16), conv (v >>> 24)])) ∨ ¬ 0 < v ∧ z = y ∧ i = default) :
    ∃ d : Fin 4, DictId d v.toNat (nats i) ∧ z = y ||| UInt8.ofNat d ∧ i.data.size ≤ 4 ∧ (¬ 0 < v → i = default) := by
  have b0 := conv32_8 v
  have b1 := encgo.byte32 (h := v) (n := 8) 8 rfl (by decide)
  have b2 := encgo.byte32 (h := v) (n := 16) 16 rfl (by decide)
  have b3 := encgo.byte32 (h := v) (n := 24) 24 rfl (by decide)
  have l := v.toNat_lt
  have z0 : (0 < v) ↔ 0 < v.toNat := UInt32.lt_iff_toNat_lt
  have z1 : (v < 256) ↔ v.toNat < 256 := UInt32.lt_iff_toNat_lt
  have z2 : (v < 65536) ↔ v.toNat < 65536 := UInt32.lt_iff_toNat_lt
  rcases h with ⟨p, ⟨q, rfl, rfl⟩ | ⟨q, ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩⟩⟩ | ⟨p, rfl, rfl⟩
  · refine ⟨1, ?_, rfl, by simp [Slice.ofList], fun n => absurd p n⟩
    have : nats (Slice.ofList [(conv v : UInt8)]) = le 1 v.toNat := by simp [nats, Slice.ofList, le, b0]
    rw [this]; exact .one (z0.1 p) (z1.1 q)
  · refine ⟨2, ?_, rfl, by simp [Slice.ofList], fun n => absurd p n⟩
    have : nats (Slice.ofList [(conv v : UInt8), conv (v >>> 8)]) = le 2 v.toNat := by simp [nats, Slice.ofList, le, b0, b1]
    rw [this]; exact .two (z0.1 p) (z2.1 q')
  · refine ⟨3, ?_, rfl, by simp [Slice.ofList], fun n => absurd p n⟩
    have : nats (Slice.ofList [(conv v : UInt8), conv (v >>> 8), conv (v >>> 16), conv (v >>> 24)]) = le 4 v.toNat := by simp [nats, Slice.ofList, le, b0, b1, b2, b3, Nat.div_div_eq_div_mul]
    rw [this]; exact .four (z0.1 p) l
  · refine ⟨0, ?_, by simp, Nat.zero_le _, fun _ => rfl⟩
    have : v.toNat = 0 := by have := mt z0.2 p; omega
    rw [this]; exact .none
theorem shifted_log : ∀ k : Fin 32, 10 ≤ k.val → (conv ((Int64.ofNat k.val - 10) <<< 3) : UInt8).toNat = 8 * (k.val - 10) := by decide +kernel
/-- "Window_Descriptor" -/
theorem window_of {N : Nat} (P : ¬ s = true → windowed win) (h : (!s) = true ∧ (∃ l : Int64, (0 ≤ l.toInt ∧ ∀ k : Nat, k ≤ 32 → (l.toInt ≤ (k : Int) ↔ (win - 1).toNat < 2 ^ k)) ∧ ∃ b' : Slice UInt8, (b'.data.size = a.data.size + 1 ∧
      ∀ k : Nat, b'.data[k]! = if k = a.data.size then conv ((l - 10) <<< 3) else a.data[k]!) ∧ b = b') ∨ ¬ (!s) = true ∧ b = a) :
    ∃ w, nats b = nats a ++ w ∧ w.length ≤ 1 ∧ ∀ size, (s = true → size = some N) → WindowSize s size (if s then N else win.toNat) w := by
  cases s with
  | true =>
    rcases h with ⟨h, -⟩ | ⟨-, rfl⟩
    · cases h
    · exact ⟨[], (List.append_nil _).symm, by simp, fun size e => by rw [e rfl]; exact .single⟩
  | false =>
    rcases h with ⟨-, l, ⟨l0, l1⟩, b', ⟨h1, h2⟩, rfl⟩ | ⟨h, -⟩
    · obtain ⟨k, k1, k2, e⟩ := P (by simp)
      have p : 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
      have p0 : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
      have m : (win - 1).toNat = 2 ^ k - 1 := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by rw [e]; show 1 ≤ _; omega)), e]; rfl
      have q1 := (l1 k (by omega)).2 (by omega)
      have q2 := mt (l1 (k - 1) (by omega)).1 (by omega)
      have le : l = Int64.ofNat k := by
        have : l.toInt = k := by omega
        rw [← Int64.ofInt_toInt l, this]; rfl
      have v := shifted_log ⟨k, by omega⟩ k1
      dsimp only at v
      refine ⟨[8 * (k - 10) + 0], ?_, by simp, fun size _ => ?_⟩
      · rw [push_nats h1 h2, le, v]; rfl
      · have w := WindowSize.window (size := size) (e := k - 10) (m := 0) (by omega) (by decide)
        rw [show 10 + (k - 10) = k by omega, Nat.mul_zero, Nat.add_zero] at w
        show WindowSize false size win.toNat _; rw [e]; exact w
    · simp at h
theorem conv64_8 (x : UInt64) : (conv x : UInt8).toNat = x.toNat % 256 := by
  have := x.toNat_lt; simp [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]; omega
/-- How large the field for the size is. -/
theorem flag_of (h1 : 256 ≤ n ∧ x = 0 + 1 ∨ ¬ 256 ≤ n ∧ x = 0) (h2 : 65792 ≤ n ∧ y = x + 1 ∨ ¬ 65792 ≤ n ∧ y = x) (h3 : 4294967295 ≤ n ∧ z = y + 1 ∨ ¬ 4294967295 ≤ n ∧ z = y) :
    n.toNat < 256 ∧ z = 0 ∨ 256 ≤ n.toNat ∧ n.toNat < 65792 ∧ z = 1 ∨ 65792 ≤ n.toNat ∧ n.toNat < 4294967295 ∧ z = 2 ∨ 4294967295 ≤ n.toNat ∧ z = 3 := by
  have a1 : (256 ≤ n) ↔ 256 ≤ n.toNat := UInt64.le_iff_toNat_le
  have a2 : (65792 ≤ n) ↔ 65792 ≤ n.toNat := UInt64.le_iff_toNat_le
  have a3 : (4294967295 ≤ n) ↔ 4294967295 ≤ n.toNat := UInt64.le_iff_toNat_le
  rw [a1] at h1; rw [a2] at h2; rw [a3] at h3
  rcases h1 with ⟨p1, rfl⟩ | ⟨p1, rfl⟩ <;> rcases h2 with ⟨p2, rfl⟩ | ⟨p2, rfl⟩ <;> rcases h3 with ⟨p3, rfl⟩ | ⟨p3, rfl⟩ <;> first
    | (exfalso; omega) | exact .inl ⟨by omega, rfl⟩ | exact .inr (.inl ⟨by omega, by omega, rfl⟩) | exact .inr (.inr (.inl ⟨by omega, by omega, rfl⟩)) | exact .inr (.inr (.inr ⟨by omega, rfl⟩))
/-- `b` is `a` with the byte `x` behind it. -/
abbrev Push (a b : Slice UInt8) (x : UInt8) : Prop := b.data.size = a.data.size + 1 ∧ ∀ k : Nat, b.data[k]! = if k = a.data.size then x else a.data[k]!
theorem Push.nats {a b : Slice UInt8} {x : UInt8} {m : Nat} (h : Push a b x) (e : x.toNat = m) : nats b = nats a ++ [m] := by rw [push_nats h.1 h.2, e]
/-- "Frame_Content_Size" -/
theorem content_of {p Q : Prop} (fl : n.toNat < 256 ∧ t = 0 ∨ 256 ≤ n.toNat ∧ n.toNat < 65792 ∧ t = 1 ∨ 65792 ≤ n.toNat ∧ n.toNat < 4294967295 ∧ t = 2 ∨ 4294967295 ≤ n.toNat ∧ t = 3)
    (h : t = 0 ∧ ((s = true ∧ ∃ x, Push a x (conv n) ∧ p ∧ r = x) ∨ ¬ s = true ∧ p ∧ r = a) ∨ ¬ t = 0 ∧ ((t = 1 ∧ ∃ x, Push a x (conv (n - 256)) ∧ ∃ y, Push x y (conv ((n - 256) >>> 8)) ∧ Q ∧ r = y) ∨
      ¬ t = 1 ∧ ((t = 2 ∧ ∃ x, Push a x (conv n) ∧ ∃ y, Push x y (conv (n >>> 8)) ∧ ∃ z, Push y z (conv (n >>> 16)) ∧ ∃ w, Push z w (conv (n >>> 24)) ∧ p ∧ r = w) ∨
        ¬ t = 2 ∧ t = 3 ∧ ∃ x, Push a x (conv n) ∧ ∃ y, Push x y (conv (n >>> 8)) ∧ ∃ z, Push y z (conv (n >>> 16)) ∧ ∃ w, Push z w (conv (n >>> 24)) ∧
          ∃ x1, Push w x1 (conv (n >>> 32)) ∧ ∃ y1, Push x1 y1 (conv (n >>> 40)) ∧ ∃ z1, Push y1 z1 (conv (n >>> 48)) ∧ ∃ w1, Push z1 w1 (conv (n >>> 56)) ∧ p ∧ r = w1))) :
    ∃ (k : Fin 4) (l : List Nat), t = UInt8.ofNat k ∧ nats r = nats a ++ l ∧ l.length ≤ 8 ∧ ContentSize s k (if s = false ∧ n.toNat < 256 then none else some n.toNat) l := by
  have l := n.toNat_lt
  have b0 := conv64_8 n
  have b1 := byte64 (h := n) (n := 8) 8 rfl (by decide)
  have b2 := byte64 (h := n) (n := 16) 16 rfl (by decide)
  have b3 := byte64 (h := n) (n := 24) 24 rfl (by decide)
  have b4 := byte64 (h := n) (n := 32) 32 rfl (by decide)
  have b5 := byte64 (h := n) (n := 40) 40 rfl (by decide)
  have b6 := byte64 (h := n) (n := 48) 48 rfl (by decide)
  have b7 := byte64 (h := n) (n := 56) 56 rfl (by decide)
  rcases h with ⟨rfl, ⟨rfl, x, h1, -, rfl⟩ | ⟨g, -, rfl⟩⟩ | ⟨t0, ⟨rfl, x, h1, y, h2, -, rfl⟩ | ⟨t1, ⟨rfl, x, h1, y, h2, z, h3, w, h4, -, rfl⟩ | ⟨t2, rfl, x, h1, y, h2, z, h3, w, h4, x1, h5, y1, h6, z1, h7, w1, h8, -, rfl⟩⟩⟩
  · have fl : n.toNat < 256 := by rcases fl with h | h | h | h <;> simp_all
    refine ⟨0, le 1 n.toNat, rfl, by rw [h1.nats b0]; rfl, by simp [le], ?_⟩
    rw [ite_eq_right (by simp)]; exact .one rfl fl
  · have fl : n.toNat < 256 := by rcases fl with h | h | h | h <;> simp_all
    have g : s = false := by simpa using g
    refine ⟨0, [], rfl, (List.append_nil _).symm, by simp, ?_⟩
    rw [ite_eq_left ⟨g, fl⟩]; exact .none g
  · have fl : 256 ≤ n.toNat ∧ n.toNat < 65792 := by rcases fl with h | h | h | h <;> simp_all
    have m : (n - 256).toNat = n.toNat - 256 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 fl.1)
    have c0 := conv64_8 (n - 256)
    have c1 := byte64 (h := n - 256) (n := 8) 8 rfl (by decide)
    refine ⟨1, le 2 (n.toNat - 256), rfl, by rw [h2.nats c1, h1.nats c0, m]; simp [le], by simp [le], ?_⟩
    rw [ite_eq_right (by omega)]
    have q := ContentSize.two (single := s) (n := n.toNat - 256) (by omega)
    rwa [Nat.sub_add_cancel fl.1] at q
  · have fl : 65792 ≤ n.toNat ∧ n.toNat < 4294967295 := by rcases fl with h | h | h | h <;> simp_all
    refine ⟨2, le 4 n.toNat, rfl, by rw [h4.nats b3, h3.nats b2, h2.nats b1, h1.nats b0]; simp [le, Nat.div_div_eq_div_mul], by simp [le], ?_⟩
    rw [ite_eq_right (by omega)]; exact .four (by omega)
  · have fl : 4294967295 ≤ n.toNat := by rcases fl with h | h | h | h <;> simp_all
    refine ⟨3, le 8 n.toNat, rfl, by rw [h8.nats b7, h7.nats b6, h6.nats b5, h5.nats b4, h4.nats b3, h3.nats b2, h2.nats b1, h1.nats b0]; simp [le, Nat.div_div_eq_div_mul], by simp [le], ?_⟩
    rw [ite_eq_right (by omega)]; exact .eight l
/-- All of it. `t` is the flag for the size. -/
theorem framed_of {f : frameHeader} {a1 a2 a3 a4 a5 a6 a7 : Slice UInt8} {k : Fin 4} {w : List Nat} {d : Fin 4} {l : List Nat} (e1 : ∀ k : Nat, a1.data[k]! = if k = b.data.size then 40 else b.data[k]!) (h1 : a1.data.size = b.data.size + 1)
    (e2 : ∀ k : Nat, a2.data[k]! = if k = a1.data.size then 181 else a1.data[k]!) (h2 : a2.data.size = a1.data.size + 1) (e3 : ∀ k : Nat, a3.data[k]! = if k = a2.data.size then 47 else a2.data[k]!) (h3 : a3.data.size = a2.data.size + 1)
    (e4 : ∀ k : Nat, a4.data[k]! = if k = a3.data.size then 253 else a3.data[k]!) (h4 : a4.data.size = a3.data.size + 1) (e5 : ∀ k : Nat, a5.data[k]! = if k = a4.data.size then z ||| t <<< 6 else a4.data[k]!) (h5 : a5.data.size = a4.data.size + 1)
    (F : ∀ d n : Fin 4, ((y ||| UInt8.ofNat d) ||| UInt8.ofNat n <<< 6).toNat = 64 * n.val + 32 * f.SingleSegment.toNat + 4 * f.Checksum.toNat + d.val)
    (D : DictId d f.DictID.toNat (nats i)) (hz : z = y ||| UInt8.ofNat d) (hi : i.data.size ≤ 4) (hi' : ¬ 0 < f.DictID → i = default) (hw : nats a6 = nats a5 ++ w) (wl : w.length ≤ 1)
    (W : ∀ size, (f.SingleSegment = true → size = some f.ContentSize.toNat) → WindowSize f.SingleSegment size (if f.SingleSegment then f.ContentSize.toNat else f.WindowSize.toNat) w)
    (X : 0 < f.DictID ∧ a7.data.size = a6.data.size + i.data.size ∧ (∀ k : Nat, a7.data[k]! = if k < a6.data.size then a6.data[k]! else i.data[k - a6.data.size]!) ∨ ¬ 0 < f.DictID ∧ a7 = a6)
    (ht : t = UInt8.ofNat k) (hr : nats r = nats a7 ++ l) (ll : l.length ≤ 8) (C : ContentSize f.SingleSegment k (if f.SingleSegment = false ∧ f.ContentSize.toNat < 256 then none else some f.ContentSize.toNat) l) :
    framed f b r ∧ (r.data.size : Int) ≤ b.data.size + 18 := by
  have x : nats a7 = nats a6 ++ nats i := by
    rcases X with ⟨-, p, q⟩ | ⟨p, rfl⟩
    · exact append_nats p q
    · rw [hi' p]; exact (List.append_nil _).symm
  have e : nats r = nats b ++ (le 4 0xFD2FB528 ++ [64 * k.val + 32 * f.SingleSegment.toNat + 4 * f.Checksum.toNat + d.val] ++ w ++ nats i ++ l) := by
    rw [hr, x, hw, push_nats h5 e5, push_nats h4 e4, push_nats h3 e3, push_nats h2 e2, push_nats h1 e1, hz, ht, F]
    simp [le]
  refine ⟨⟨_, e, f.SingleSegment, k, d, w, nats i, l, W _ fun q => by simp [q], D, C, rfl⟩, ?_⟩
  have := congrArg List.length e
  simp only [List.length_append, List.length_singleton, nats, List.length_map, Array.length_toList, le_length] at this
  omega
theorem size6 {w : List Nat} (hw : nats b = nats a ++ w) (wl : w.length ≤ 1) : b.data.size ≤ a.data.size + 1 := by
  have := congrArg List.length hw; simp only [List.length_append, nats, List.length_map, Array.length_toList] at this; omega
theorem size7 {C : Prop} {q : Prop} (X : C ∧ r.data.size = a.data.size + i.data.size ∧ q ∨ ¬ C ∧ r = a) (hi : i.data.size ≤ 4) : r.data.size ≤ a.data.size + 4 := by
  rcases X with ⟨-, p, -⟩ | ⟨-, rfl⟩ <;> omega
end
set_option maxHeartbeats 0 in
theorem frameHeader.appendTo.correct : frameHeader.appendTo.spec := by
  intro f b
  vcgen +jp [frameHeader.appendTo, encgo.len32]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
  all_goals try omega
  all_goals (try (have nm := id_of a!; obtain ⟨d, D, dz, di, dn⟩ := nm))
  all_goals (try (have wd := window_of (N := f.ContentSize.toNat) a! a!; obtain ⟨w, hw, wl, W⟩ := wd))
  all_goals (try have s6 := size6 hw wl)
  all_goals (try have s7 := size7 a! di)
  all_goals (try have fl := flag_of a! a! a!)
  all_goals (try first | omega | (exfalso; rcases fl with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> first | exact absurd rfl a! | (simp_all; done)))
  all_goals have F := descr a! a!
  all_goals have cn := content_of fl a!
  all_goals obtain ⟨k, l, ht, hr, ll, C⟩ := cn
  all_goals have H := framed_of a! a! a! a! a! a! a! a! a! a! F D dz di dn hw wl W a! ht hr ll C
  all_goals first | exact H.1 | exact H.2
go_spec frameHeader.appendTo.correct
end encgo
