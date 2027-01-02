import encgo.reads
import Bridge.NumInt
import Bridge.DictFacts
/-! What `loadDict` has read is a dictionary, and its encoder has the tables that a decoder has. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Written Zstd.Seq Zstd.Dec
/-- A part of a slice, as a list. -/
theorem sub_list {α} [Inhabited α] {c b : Slice α} {lo n : Nat} (l : c.data.size = n) (h : lo + n ≤ b.data.size) (g : ∀ k : Nat, k < c.data.size → c.data[k]! = b.data[lo + k]!) : c.data.toList = (b.data.toList.drop lo).take n := by
  refine List.ext_getElem (by rw [List.length_take, List.length_drop, Array.length_toList, Array.length_toList]; omega) fun k a1 a2 => ?_
  have a1 : k < c.data.size := by simpa using a1
  have q := g k a1
  rw [getElem!_pos c.data k a1, getElem!_pos b.data _ (by omega)] at q
  simpa using q
/-- The probabilities of a table. -/
def kc (d : decoded) : List Int := (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat
theorem kc_len {t : tableIndex} {d : decoded} (P : probable t d) : (kc d).length ≤ codes (part t.toNat) ∧ ¬ (d.symbolLen.toNat : Int) = 0 := by
  obtain ⟨-, p2, -, p4⟩ := P
  refine ⟨by unfold kc; rw [List.length_take]; omega, fun z => ?_⟩
  have z : d.symbolLen.toNat = 0 := by omega
  rw [z, List.take_zero] at p4
  have q := p4.sum; have := Nat.two_pow_pos d.actualTableLog.toNat
  simp at q
  try omega
/-- The table that the encoder says it has. -/
theorem seen_table {t : tableIndex} {d : decoded} {e : Option fseEncoder} (P : probable t d) (h : (¬ e = none ∧ suited t (e.getD default)) ∧ carried d (e.getD default)) :
    (e.bind fun e => (if e.useRLE = true ∨ e.symbolLen = 0 then none else some (Kept.fse e.actualTableLog.toNat ((e.norm.data.toList.map (·.toInt)).take e.symbolLen.toNat)))) = some (.fse d.actualTableLog.toNat (kc d)) ∧
      ∀ x, e = some x → x.norm.data.size = 256 ∧ good (Int64.ofNat t.toNat) x := by
  obtain ⟨⟨n, S⟩, c1, c2, c3⟩ := h
  rcases e with _ | e
  · exact absurd rfl n
  have S : e.norm.data.size = 256 ∧ good (Int64.ofNat t.toNat) e := S
  simp only [Option.getD_some] at c1 c2 c3
  refine ⟨?_, fun x h => by cases h; exact S⟩
  have z := (kc_len P).2
  show (if _ then _ else _) = _
  rw [ite_eq_right (by rw [S.2.1, c2]; rintro (h | h) <;> first | exact absurd h Bool.false_ne_true | exact z (by rw [h]; rfl)), c1, c2, c3]; rfl
/-- The offsets, one after the other. -/
theorem three_set {o o1 o2 z : Slice Int64} {x1 x2 x3 : Int64} (hz : z.data.size = 3) (l1 : o1.data.size = z.data.size) (h1 : ∀ k : Nat, o1.data[k]! = if k = (Int64.toInt 0).toNat then x1 else z.data[k]!) (l2 : o2.data.size = o1.data.size)
    (h2 : ∀ k : Nat, o2.data[k]! = if k = (Int64.toInt 1).toNat then x2 else o1.data[k]!) (l3 : o.data.size = o2.data.size) (h3 : ∀ k : Nat, o.data[k]! = if k = (Int64.toInt 2).toNat then x3 else o2.data[k]!) :
    o.data.size = 3 ∧ o.data[0]! = x1 ∧ o.data[1]! = x2 ∧ o.data[2]! = x3 := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [h3, ite_eq_right (by decide), h2, ite_eq_right (by decide), h1, ite_eq_left (by decide)]
  · rw [h3, ite_eq_right (by decide), h2, ite_eq_left (by decide)]
  · rw [h3, ite_eq_left (by decide)]
theorem got_prob {T : Slice UInt8} {o0 o1 : Int64} {d : decoded} (G : got T o0 d o1) (h0 : 0 ≤ o0.toInt) (h1 : o0.toInt ≤ o1.toInt) (h : o1.toInt < T.data.size) : Zstd.Input.Probabilities ((nb T).drop o0.toInt.toNat) d.actualTableLog.toNat (kc d) (o1.toInt.toNat - o0.toInt.toNat) :=
  G.2 (by rw [List.length_drop, List.length_map, Array.length_toList]; omega)
section
variable {b m i hs T u content : Slice UInt8} {id x1 x2 x3 : UInt32} {v : huff0Scratch} {o : Slice Int64} {e1 e2 e3 : Int64} {d1 d2 d3 : decoded} {f0 f1 f2 : Option fseEncoder}
/-- The front of a dictionary: the magic number and its own number. -/
theorem dict_front (hb : 20 < b.data.size) (hm : m.data.toList = (b.data.toList.drop 0).take 4) (hi : i.data.toList = (b.data.toList.drop 4).take 4) (hh : hs.data.toList = b.data.toList.drop 8) (M : m.data.toList = [55, 164, 48, 236])
    (I : id.toNat = Go2Lean.Binary.valueOf false (i.data.toList.take 4)) : nb b = le 4 0xEC30A437 ++ le 4 id.toNat ++ nb hs := by
  have li : i.data.toList.length = 4 := by rw [hi, List.length_take, List.length_drop, Array.length_toList]; omega
  have e : b.data.toList = m.data.toList ++ i.data.toList ++ hs.data.toList := by
    rw [hm, hi, hh, List.drop_zero, List.append_assoc, ← List.drop_drop (i := 4) (j := 4), List.take_append_drop, List.take_append_drop]
  rw [I, List.take_of_length_le (by omega), le_value li]
  show b.data.toList.map _ = _
  rw [e, List.map_append, List.map_append, M]; rfl
theorem dict_read (hf : nb b = le 4 0xEC30A437 ++ le 4 id.toNat ++ nb hs) (n : ¬ id = 0) (H : huffReady v ∧ tabled hs v T) (P1 : probable 1 d1) (P2 : probable 2 d2) (P0 : probable 0 d3) (G1 : got T 0 d1 e1) (G2 : got T e1 d2 e2) (G3 : got T e2 d3 e3)
    (l0 : 0 ≤ e1.toInt) (l1 : e1.toInt ≤ e2.toInt) (l2 : e2.toInt ≤ e3.toInt) (l3 : e3.toInt + 12 ≤ T.data.size)
    (w1 : le 4 x1.toNat = ((nb T).drop e3.toInt.toNat).take 4) (w2 : le 4 x2.toNat = ((nb T).drop (e3.toInt.toNat + 4)).take 4) (w3 : le 4 x3.toNat = ((nb T).drop (e3.toInt.toNat + 8)).take 4)
    (O : o.data.size = 3 ∧ o.data[0]! = conv x1 ∧ o.data[1]! = conv x2 ∧ o.data[2]! = conv x3) (C : nb content = (nb T).drop (e3.toInt.toNat + 12))
    (z1 : ¬ o.data[0]! ≤ 0) (z2 : ¬ o.data[1]! ≤ 0) (z3 : ¬ o.data[2]! ≤ 0) (y1 : ¬ content.len < o.data[0]!) (y2 : ¬ content.len < o.data[1]!) (y3 : ¬ content.len < o.data[2]!)
    (F1 : (¬ f1 = none ∧ suited 1 (f1.getD default)) ∧ carried d1 (f1.getD default)) (F2 : (¬ f2 = none ∧ suited 2 (f2.getD default)) ∧ carried d2 (f2.getD default)) (F0 : (¬ f0 = none ∧ suited 0 (f0.getD default)) ∧ carried d3 (f0.getD default)) :
    loaded { id := id, litEnc := some { v with Reuse := 3 }, llEnc := f0, ofEnc := f1, mlEnc := f2, offsets := o, content := content } ∧
      dictionary b { id := id, litEnc := some { v with Reuse := 3 }, llEnc := f0, ofEnc := f1, mlEnc := f2, offsets := o, content := content } := by
  obtain ⟨o0, o1, o2, o3⟩ := O
  obtain ⟨H, ws, L, t1, t2, t3, t4⟩ := H
  have s1 := seen_table P1 F1; have s2 := seen_table P2 F2; have s0 := seen_table P0 F0
  have lt : (nb T).length = T.data.size := nb_len
  rw [o1, Int64.le_iff_toInt_le, conv32_i] at z1; rw [o2, Int64.le_iff_toInt_le, conv32_i] at z2; rw [o3, Int64.le_iff_toInt_le, conv32_i] at z3
  rw [o1, Int64.lt_iff_toInt_lt, conv32_i, len_int] at y1; rw [o2, Int64.lt_iff_toInt_lt, conv32_i, len_int] at y2; rw [o3, Int64.lt_iff_toInt_lt, conv32_i, len_int] at y3
  have k0 : Int64.toInt 0 = 0 := rfl
  have lc : content.data.size = T.data.size - (e3.toInt.toNat + 12) := by rw [← nb_len, C, List.length_drop, lt]
  refine ⟨⟨fun s h => ?_, s0.2, s1.2, s2.2, o0, fun k hk => ?_⟩, ?_⟩
  · cases h; obtain ⟨⟨r, a⟩, g⟩ := H; exact ⟨⟨⟨r.prev, r.old, r.most, r.clean⟩, a⟩, g⟩
  · match k, hk with
    | 0, _ => show 0 ≤ (o.data[0]!).toInt; rw [o1, conv32_i]; omega
    | 1, _ => show 0 ≤ (o.data[1]!).toInt; rw [o2, conv32_i]; omega
    | 2, _ => show 0 ≤ (o.data[2]!).toInt; rw [o3, conv32_i]; omega
  have p1 := got_prob G1 (by decide) (by omega) (by omega)
  have p2 := got_prob G2 (by omega) (by omega) (by omega)
  have p3 := got_prob G3 (by omega) (by omega) (by omega)
  rw [k0, show Int.toNat 0 = 0 from rfl, List.drop_zero, Nat.sub_zero] at p1
  have a2 : e1.toInt.toNat + (e2.toInt.toNat - e1.toInt.toNat) = e2.toInt.toNat := by omega
  have a3 : e2.toInt.toNat + (e3.toInt.toNat - e2.toInt.toNat) = e3.toInt.toNat := by omega
  have D := Dictionary.of (id := id.toNat) (r1 := x1.toNat) (r2 := x2.toNat) (r3 := x3.toNat) (log := fun | .ll => d3.actualTableLog.toNat | .off => d1.actualTableLog.toNat | .ml => d2.actualTableLog.toNat) (c := fun | .ll => kc d3 | .off => kc d1 | .ml => kc d2)
    (Nat.pos_of_ne_zero fun z => n (UInt32.toNat_inj.1 z)) id.toNat_lt hf t1 t2 (fun p => by
      cases p
      · exact ⟨P0.2.2.1, (kc_len P0).1⟩
      · exact ⟨P2.2.2.1, (kc_len P2).1⟩
      · exact ⟨P1.2.2.1, (kc_len P1).1⟩) p1 p2 (by rw [a2]; exact p3) (by rw [a2, a3, lt]; omega) (by rw [a2, a3]; exact w1) (by rw [a2, a3]; exact w2) (by rw [a2, a3]; exact w3) (by
      rw [a2, a3, ← C, nb_len]
      have q1 := x1.toNat_lt; have q2 := x2.toNat_lt; have q3 := x3.toNat_lt
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> omega)
  refine ⟨⟨_, D⟩, fun a h => ?_⟩
  rw [← (Dictionary.one nb_lt D h).2]
  refine ⟨fun s h => ?_, fun p k h => ?_, ?_, ?_⟩
  · cases h; right; show some _ = some _; rw [← t3, ← t4]; rfl
  · cases p
    · exact s0.1.symm.trans h
    · exact s2.1.symm.trans h
    · exact s1.1.symm.trans h
  · show (⟨_, _, _⟩ : Prev) = ⟨(o.data[0]!).toInt.toNat, (o.data[1]!).toInt.toNat, (o.data[2]!).toInt.toNat⟩
    rw [o1, o2, o3, conv32_i, conv32_i, conv32_i]; rfl
  · show (nb T).drop _ = nb content
    rw [C, a2, a3]
end
end encgo
