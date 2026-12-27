import encgo.dictread
/-! `loadDict`: what it accepts is a dictionary, and the encoder has what a decoder gets from it. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written
theorem inside_iff {r : byteReader} : inside r ↔ 0 ≤ r.off.toInt ∧ r.off.toInt ≤ r.b.data.size := Iff.rfl
theorem ahead_iff {a b : Int64} : ahead a b 4 ↔ b.toInt = a.toInt + 4 := Iff.rfl
theorem eq_iff {a b : Slice UInt8} : eq a b ↔ b = a ∧ b.data.size = a.data.size := ⟨fun h => by cases (show a = b from h); exact ⟨rfl, rfl⟩, fun h => h.1.symm⟩
theorem no_err {e : Option Err} : (¬ e.isSome = true) ↔ e = none := ⟨not_some, fun h => by rw [h]; decide⟩
theorem tabled_iff {a T : Slice UInt8} {v : huff0Scratch} : tabled a v T ↔ tabled a v T ∧ T.data.size ≤ a.data.size := by
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  obtain ⟨ws, L, t, -⟩ := h
  obtain ⟨x, e⟩ := taken_front t
  have := congrArg List.length e
  simp only [List.length_append, List.length_map, Array.length_toList] at this
  omega
theorem string_list {m : Slice UInt8} {l : List UInt8} {h} (e : GoString.ofSlice m = GoString.ofList l h) : m.data.toList = l := by
  have := congrArg GoString.data e; rw [GoString.data_ofSlice] at this; rw [this]; simp [GoString.ofList]
theorem dict_all {b m i hs T u u0 content : Slice UInt8} {id x1 x2 x3 : UInt32} {v : huff0Scratch} {o o1 o2 : Slice Int64} {n : Int64} {r1 r2 r3 r4 r5 r6 : byteReader} {D1 D2 D3 : Option decoded} {f0 f1 f2 : Option fseEncoder} {pf}
    (N : ¬ id = 0) (I : id.toNat = Go2Lean.Binary.valueOf false (List.take 4 i.data.toList)) (i1 : (i.data.size : Int) = Int64.toInt 8 - Int64.toInt 4) (i2 : ∀ k : Nat, k < i.data.size → i.data[k]! = b.data[(Int64.toInt 4).toNat + k]!)
    (H : huffReady v) (H' : tabled hs v T) (h1 : (hs.data.size : Int) = b.data.size - Int64.toInt 8) (h2 : ∀ k : Nat, k < hs.data.size → hs.data[k]! = b.data[(Int64.toInt 8).toNat + k]!) (M : GoString.ofSlice m = GoString.ofList [55, 164, 48, 236] pf)
    (m1 : (m.data.size : Int) = Int64.toInt 4 - Int64.toInt 0) (m2 : ∀ k : Nat, k < m.data.size → m.data[k]! = b.data[(Int64.toInt 0).toNat + k]!) (B : ¬ (b.data.size : Int) ≤ Int64.toInt 20)
    (g3 : ∀ k : Nat, o.data[k]! = if k = (Int64.toInt 2).toNat then conv x3 else o2.data[k]!) (l3 : o.data.size = o2.data.size) (g2 : ∀ k : Nat, o2.data[k]! = if k = (Int64.toInt 1).toNat then conv x2 else o1.data[k]!) (l2 : o2.data.size = o1.data.size)
    (g1 : ∀ k : Nat, o1.data[k]! = if k = (Int64.toInt 0).toNat then conv x1 else (Slice.ofList (List.replicate 3 (0 : Int64))).data[k]!) (l1 : o1.data.size = (Slice.ofList (List.replicate 3 (0 : Int64))).data.size)
    (c2 : ∀ k : Nat, k < u0.data.size → content.data[k]! = if k < u.data.size then u.data[k]! else u0.data[k]!) (c1 : content.data.size = u0.data.size) (c0 : (u0.data.size : Int) = n.toInt) (U : unseen r6 u) (c3 : n.toInt = r6.b.data.size - r6.off.toInt)
    (e6 : r6.b = r5.b) (a6 : r6.off.toInt = r5.off.toInt + 4) (e5 : r5.b = r4.b) (a5 : r5.off.toInt = r4.off.toInt + 4) (e4 : r4.b = r3.b) (a4 : r4.off.toInt = r3.off.toInt + 4)
    (w3 : 4 ≤ (r5.b.data.size : Int) - r5.off.toInt → word r5.b r5.off x3) (w2 : 4 ≤ (r4.b.data.size : Int) - r4.off.toInt → word r4.b r4.off x2) (w1 : 4 ≤ (r3.b.data.size : Int) - r3.off.toInt → word r3.b r3.off x1)
    (G3 : got r2.b r2.off (D3.getD default) r3.off) (e3 : r3.b = r2.b) (G2 : got r1.b r1.off (D2.getD default) r2.off) (e2 : r2.b = r1.b) (G1 : got T 0 (D1.getD default) r1.off) (e1 : r1.b = T)
    (P0 : probable 0 (D3.getD default)) (P2 : probable 2 (D2.getD default)) (P1 : probable 1 (D1.getD default)) (n3 : ¬ D3 = none) (n2 : ¬ D2 = none) (n1 : ¬ D1 = none)
    (F0 : ¬ D3 = none ∧ ¬ ((D3.getD default).symbolLen.toNat : Int) = 0 → (¬ f0 = none ∧ suited 0 (f0.getD default)) ∧ carried (D3.getD default) (f0.getD default)) (F1 : ¬ D1 = none ∧ ¬ ((D1.getD default).symbolLen.toNat : Int) = 0 → (¬ f1 = none ∧ suited 1 (f1.getD default)) ∧ carried (D1.getD default) (f1.getD default))
    (F2 : ¬ D2 = none ∧ ¬ ((D2.getD default).symbolLen.toNat : Int) = 0 → (¬ f2 = none ∧ suited 2 (f2.getD default)) ∧ carried (D2.getD default) (f2.getD default))
    (b0 : 0 ≤ r1.off.toInt) (b1 : r1.off.toInt ≤ r2.off.toInt) (b2 : r2.off.toInt ≤ r3.off.toInt) (b3 : r3.off.toInt + 12 ≤ r3.b.data.size)
    (z1 : ¬ (o.data[(Int64.toInt 0).toNat]!).toInt ≤ Int64.toInt 0) (z2 : ¬ decide ((o.data[(Int64.toInt 1).toNat]!).toInt ≤ Int64.toInt 0) = true) (z3 : ¬ decide ((o.data[(Int64.toInt 2).toNat]!).toInt ≤ Int64.toInt 0) = true)
    (y1 : ¬ (content.data.size : Int) < (o.data[(Int64.toInt 0).toNat]!).toInt) (y2 : ¬ decide ((content.data.size : Int) < (o.data[(Int64.toInt 1).toNat]!).toInt) = true) (y3 : ¬ decide ((content.data.size : Int) < (o.data[(Int64.toInt 2).toNat]!).toInt) = true) :
    loaded { id := id, litEnc := some { v with Reuse := 3 }, llEnc := f0, ofEnc := f1, mlEnc := f2, offsets := o, content := content } ∧
      dictionary b { id := id, litEnc := some { v with Reuse := 3 }, llEnc := f0, ofEnc := f1, mlEnc := f2, offsets := o, content := content } := by
  have k0 : Int64.toInt 0 = 0 := rfl
  have k4 : Int64.toInt 4 = 4 := rfl
  have k8 : Int64.toInt 8 = 8 := rfl
  have k20 : Int64.toInt 20 = 20 := rfl
  have q1 := e1; have q2 := e2.trans q1; have q3 := e3.trans q2; have q4 := e4.trans q3; have q5 := e5.trans q4; have q6 := e6.trans q5
  rw [q1] at G2; rw [q2] at G3; rw [q3] at w1 b3; rw [q4] at w2; rw [q5] at w3; rw [q6] at c3
  have U : u.data.toList = r6.b.data.toList.drop r6.off.toInt.toNat := U
  rw [q6] at U
  have lu : u.data.size = T.data.size - r6.off.toInt.toNat := by have := congrArg List.length U; simpa using this
  have C : content = u := slice_eq (by omega) fun k hk => (c2 k (by omega)).trans (ite_eq_left (by omega))
  have f := dict_front (b := b) (m := m) (i := i) (hs := hs) (id := id) (by omega) (sub_list (lo := 0) (by omega) (by omega) m2) (sub_list (lo := 4) (by omega) (by omega) i2)
    (by rw [sub_list (lo := 8) (n := b.data.size - 8) (by omega) (by omega) h2, List.take_of_length_le (by rw [List.length_drop, Array.length_toList]; omega)]) (string_list M) I
  have w1 : le 4 x1.toNat = ((nb T).drop r3.off.toInt.toNat).take 4 := w1 (by omega)
  have w2 : le 4 x2.toNat = ((nb T).drop r4.off.toInt.toNat).take 4 := w2 (by omega)
  have w3 : le 4 x3.toNat = ((nb T).drop r5.off.toInt.toNat).take 4 := w3 (by omega)
  refine dict_read f N ⟨H, H'⟩ P1 P2 P0 G1 G2 G3 b0 b1 b2 b3 w1 ?_ ?_ (three_set rfl l1 g1 l2 g2 l3 g3) ?_ (by rw [Int64.le_iff_toInt_le]; exact z1) (by rw [Int64.le_iff_toInt_le]; exact fun h => z2 (decide_eq_true h)) (by rw [Int64.le_iff_toInt_le]; exact fun h => z3 (decide_eq_true h))
    (by rw [Int64.lt_iff_toInt_lt, len_int]; exact y1) (by rw [Int64.lt_iff_toInt_lt, len_int]; exact fun h => y2 (decide_eq_true h)) (by rw [Int64.lt_iff_toInt_lt, len_int]; exact fun h => y3 (decide_eq_true h)) (F1 ⟨n1, (kc_len P1).2⟩) (F2 ⟨n2, (kc_len P2).2⟩) (F0 ⟨n3, (kc_len P0).2⟩)
  · rw [show r3.off.toInt.toNat + 4 = r4.off.toInt.toNat by omega]; exact w2
  · rw [show r3.off.toInt.toNat + 8 = r5.off.toInt.toNat by omega]; exact w3
  · rw [C, show r3.off.toInt.toNat + 12 = r6.off.toInt.toNat by omega]
    show u.data.toList.map _ = _
    rw [U, List.map_drop]
theorem new_norm {pf} : (((Slice.ofList (List.replicate 256 (0 : Int16)) pf).data.size : Nat) : Int) = 256 := by
  show (((List.replicate 256 (0 : Int16)).toArray.size : Nat) : Int) = 256
  rw [List.size_toArray, List.length_replicate]; rfl
attribute [local irreducible] probable got inside tabled huffReady suited carried loaded dictionary word unseen ahead eq in
set_option maxHeartbeats 0 in
theorem loadDict.correct : loadDict.spec := by
  intro b
  vcgen [loadDict]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le] at *)
  all_goals (try (exact absurd ‹Io.errUnexpectedEOF = none› (by decide)))
  all_goals (try (exact absurd ‹errorfW _ _ _ = none› (by simp [errorfW])))
  all_goals (try simp only [no_err] at *)
  all_goals (try subst_vars)
  all_goals (try simp only [true_implies, eq_self, inside_iff, ahead_iff, eq_iff] at *)
  all_goals z_ands
  all_goals (try (have TT := tabled_iff.1 a!; obtain ⟨-, tl⟩ := TT))
  all_goals have n0 : Int64.toInt 0 = 0 := rfl
  all_goals have n1 : Int64.toInt 1 = 1 := rfl
  all_goals have n2 : Int64.toInt 2 = 2 := rfl
  all_goals have n4 : Int64.toInt 4 = 4 := rfl
  all_goals have n8 : Int64.toInt 8 = 8 := rfl
  all_goals have n12 : Int64.toInt 12 = 12 := rfl
  all_goals have n20 : Int64.toInt 20 = 20 := rfl
  all_goals have n3 : (Slice.ofList (List.replicate 3 (0 : Int64))).data.size = 3 := rfl
  all_goals first
    | with_reducible assumption
    | with_reducible exact new_norm
    | exact rfl
    | decide
    | omega
    | (constructor <;> omega)
    | exact absurd ‹none.isSome = true› Bool.false_ne_true
    | exact absurd a! (by decide)
    | skip
  · exact And.left (dict_all a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! (by omega) a! a! a! a! a! a!)
  · exact And.right (dict_all a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! (by omega) a! a! a! a! a! a!)
end encgo
