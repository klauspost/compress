import encgo.lemmass
import encgo.codes
import encgo.choose
import fencgo.lemmasb
/-! The three tables of a block in `encodeTables`: each that `chooseComp` gives has the codes of the block, and its mode and `writeCount` tell a decoder which one it is. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Bridge.Writing
namespace encgo
open Zstd.Written
variable {t : Int64} {c0 cur prev std r d : fseEncoder} {sq : Slice seq} {m v lim : UInt8} {o1 o2 : Slice UInt8} {n : Nat}
theorem two_of {c : List Int} {i j : Nat} (h : i < j) (a : c.getD i 0 ≠ 0) (b : c.getD j 0 ≠ 0) : 2 ≤ (c.filter (· ≠ 0)).length := by
  have one : ∀ {l : List Int} {k : Nat}, l.getD k 0 ≠ 0 → 1 ≤ (l.filter (· ≠ 0)).length := fun {l k} h => by
    have hk : k < l.length := Nat.lt_of_not_le fun q => h (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none q])
    have e : l.getD k 0 = l[k] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [e] at h
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨List.getElem_mem hk, by simpa using h⟩)
  rw [← List.take_append_drop j c, List.filter_append, List.length_append]
  have x := one (l := c.take j) (k := i) (by simpa [List.getD_eq_getElem?_getD, List.getElem?_take, h] using a)
  have y := one (l := c.drop j) (k := 0) (by simpa [List.getD_eq_getElem?_getD] using b)
  omega
theorem pl_at (z : d.norm.data.size = 256) (h : d.symbolLen.toNat ≤ 256) {j : Nat} (hj : j < d.symbolLen.toNat) : (pl d.norm d.symbolLen).getD j 0 = pb d.norm j := by
  simp [pl, pb, List.getD_eq_getElem?_getD, hj, show j < d.norm.data.size by omega]
theorem pl_len (z : d.norm.data.size = 256) (h : d.symbolLen.toNat ≤ 256) : (pl d.norm d.symbolLen).length = d.symbolLen.toNat := by simp [pl]; omega
theorem pb_ne {j : Nat} : pb d.norm j ≠ 0 ↔ d.norm.data[j]! ≠ 0 := by
  refine not_congr ⟨fun h => Int16.toInt_inj.1 h, fun h => by rw [pb, h]; rfl⟩
/-- What a decoder has of the table of the block before, as far as the encoder can ask for it. -/
abbrev kpo (d : fseEncoder) : Option Kept := if d.useRLE = true ∨ d.symbolLen = 0 then none else some (.fse d.actualTableLog.toNat ((d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat))
/-- The histogram `cur` has each code of the block, and no other. -/
structure Codes (p : Zstd.Seq.Part) (sq : Slice seq) (d : fseEncoder) : Prop where
  len : 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ Zstd.Dec.codes p
  has : ∀ k, k < sq.data.size → cd p sq k < d.symbolLen.toNat ∧ d.count.data[cd p sq k]! ≠ 0
  sum : upto (ct d.count) d.symbolLen.toNat = sq.data.size
  most : 0 ≤ d.maxCount.toInt ∧ ∀ k, k < d.symbolLen.toNat → ct d.count k ≤ d.maxCount.toInt.toNat
  top : ∃ k, k < d.symbolLen.toNat ∧ ct d.count k = d.maxCount.toInt.toNat
  last : topped d
theorem codes_of {p : Zstd.Seq.Part} (H : Histogram p (cd p sq) sq.data.size d.count d.symbolLen d.maxCount) (lt : ∀ k, k < sq.data.size → cd p sq k < Zstd.Dec.codes p) : Codes p sq d := by
  obtain ⟨⟨z, T⟩, l1, l2, top, E, m0, k, hk, m⟩ := H
  refine ⟨⟨l1, l2⟩, fun k hk => ?_, ?_, ⟨m0, fun k hk => (E k (by omega)).2⟩, ⟨k, hk, m⟩, top⟩
  · have pos : 1 ≤ (d.count.data[cd p sq k]!).toNat := by rw [T _ (lt k hk)]; exact often_pos hk
    have ne : d.count.data[cd p sq k]! ≠ 0 := fun q => by rw [q] at pos; exact absurd pos (by decide)
    exact ⟨Nat.lt_of_not_le fun g => ne ((E _ (lt k hk)).1 g), ne⟩
  · rw [← tally_all lt]
    exact (upto_beyond (fun j a b => by show (d.count.data[j]!).toNat = 0; rw [(E j b).1 a]; rfl) l2).symm.trans (upto_congr fun j hj => T j hj)
theorem Codes.same {p : Zstd.Seq.Part} (C : Codes p sq c0) (R : remade c0 cur) : Codes p sq cur := by
  obtain ⟨q, -⟩ := R
  rw [q]; exact ⟨C.1, C.2, C.3, C.4, C.5, C.6⟩
/-- If no code has all sequences, there are two codes. -/
theorem two_codes {p : Zstd.Seq.Part} (C : Codes p sq d) (h : d.maxCount.toInt ≠ sq.data.size) : ∃ i j, i < j ∧ j < d.symbolLen.toNat ∧ d.count.data[i]! ≠ 0 ∧ d.count.data[j]! ≠ 0 := by
  obtain ⟨k, hk, m⟩ := C.top
  have m0 := C.most.1
  have nz : ∀ {j}, ct d.count j ≠ 0 → d.count.data[j]! ≠ 0 := fun h q => h (by rw [ct, q]; rfl)
  have ex : ∃ j, j < d.symbolLen.toNat ∧ j ≠ k ∧ ct d.count j ≠ 0 := by
    refine Classical.byContradiction fun g => ?_
    have z : ∀ j, j < d.symbolLen.toNat → j ≠ k → ct d.count j = 0 := fun j a b => Classical.byContradiction fun e => g ⟨j, a, b, e⟩
    have x : upto (ct d.count) d.symbolLen.toNat = upto (fun j => if j = k then ct d.count k else 0) d.symbolLen.toNat := upto_congr fun j hj => by
      by_cases e : j = k
      · simp [e]
      · simp [e, z j hj e]
    have y := upto_update (f := fun j => if j = k then ct d.count k else 0) (g := fun _ => 0) hk fun j e => ite_eq_right e
    have w := upto_zero (f := fun _ => 0) (n := d.symbolLen.toNat) fun _ _ => rfl
    have := C.sum
    simp only [if_true] at y; omega
  obtain ⟨j, a, b, e⟩ := ex
  have ck : ct d.count k ≠ 0 := by have := C.most.2 j a; omega
  rcases Nat.lt_or_gt_of_ne b with g | g
  · exact ⟨j, k, g, hk, nz e, nz ck⟩
  · exact ⟨k, j, g, a, nz ck, nz e⟩
/-- A table with the probabilities of `d`. -/
theorem suits_table {p : Zstd.Seq.Part} (C : Codes p sq cur) (g : d.useRLE = false) (z : d.norm.data.size = 256) (l : d.symbolLen.toNat ≤ Zstd.Dec.codes p) (L : d.actualTableLog.toNat ≤ if p = .off then 8 else 9)
    (V : Zstd.Fse.Valid d.actualTableLog.toNat (pl d.norm d.symbolLen)) (E : encodes d) (K : cur.symbolLen.toNat ≤ d.symbolLen.toNat ∧ ∀ k : Nat, k < cur.symbolLen.toNat → cur.count.data[k]! ≠ 0 → d.norm.data[k]! ≠ 0) :
    Suits p (tb d) (cd p sq) sq.data.size (kp d) := by
  have c : Zstd.Dec.codes p ≤ 53 := by cases p <;> decide
  rw [kp_fse g]
  refine .fse V L E (by rw [show List.take _ _ = pl d.norm d.symbolLen from rfl, pl_len z (by omega)]; exact l) fun j hj => ?_
  obtain ⟨a, b⟩ := C.has j hj
  have a' := Nat.lt_of_lt_of_le a K.1
  exact ⟨by rw [show List.take _ _ = pl d.norm d.symbolLen from rfl, pl_len z (by omega)]; exact a', by
    rw [show List.take _ _ = pl d.norm d.symbolLen from rfl, pl_at z (by omega) a']; exact pb_ne.2 (K.2 _ a b)⟩
/-- A table of `standing` or `standard` that has the codes. -/
theorem suits_good (C : Codes (Zstd.Dec.part t.toInt.toNat) sq cur) (z : d.norm.data.size = 256) (G : good t d) (K : knows d cur) : suits t d sq := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := G
  exact ⟨suits_table C g1 z g3 g4 g7 g8 K.2, z, g2, g3, fun h => absurd (g1.symm.trans h) (by decide), g5, g6, fun _ => ⟨g1, g9⟩⟩
/-- What `encodeTables` needs of the table `r` with the mode `m`: it suits, `writeCount` can write it, and what it writes says which table it is. -/
structure Chosen (t : Int64) (cur prev std r : fseEncoder) (m : UInt8) (sq : Slice seq) : Prop where
  suits : suits t r sq
  can : (¬ r.useRLE = true ∧ ¬ r.preDefined = true) ∧ ¬ r.reUsed = true → describable r
  says : ∀ a b, headed r a b → ∃ bytes, nb b = nb a ++ bytes ∧ bytes.length ≤ 64 ∧ Described (Zstd.Dec.part t.toInt.toNat) (kpo prev) m.toNat bytes (kp r)
  is0 : (m.toNat : Int) = 0 → equal r std
  is1 : (m.toNat : Int) = 1 ∨ (m.toNat : Int) = 2 → equal r cur
  is3 : (m.toNat : Int) = 3 → equal r prev
  three : (m.toNat : Int) ≤ 3
theorem headed_none' {a b : Slice UInt8} (h : headed d a b) (r : d.useRLE = false) (p : d.preDefined = true ∨ d.reUsed = true) : nb b = nb a := by
  unfold headed at h; rw [ite_eq_right (by simp [r]), ite_eq_left p] at h; rw [h]
theorem chosen (C : Codes (Zstd.Dec.part t.toInt.toNat) sq c0) (B : blank c0) (S : standing t prev) (D : standard t std) (hl : (lim.toNat : Int) = if Zstd.Dec.part t.toInt.toNat = .off then 8 else 9)
    (R : remade c0 cur)
    (p0 : (m.toNat : Int) = 0 → equal r std ∧ knows std cur) (p1 : (m.toNat : Int) = 1 → ((equal r cur ∧ single cur v) ∧ only cur v) ∧ cur.maxCount.toInt = Int64.toInt sq.len)
    (p2 : (m.toNat : Int) = 2 → (((((((equal r cur ∧ ¬ cur.useRLE = true) ∧ cur.maxCount.toInt ≠ Int64.toInt sq.len) ∧ 5 ≤ (cur.actualTableLog.toNat : Int)) ∧ (cur.actualTableLog.toNat : Int) ≤ lim.toNat) ∧ shared cur) ∧ sized cur) ∧ encodes cur))
    (p3 : (m.toNat : Int) = 3 → equal r prev ∧ knows prev cur) (m3 : (m.toNat : Int) ≤ 3) : Chosen t cur prev std r m sq := by
  have C := C.same R
  have hn := len_int sq
  have B : cur.reUsed = false ∧ cur.preDefined = false := by rw [R.1]; exact ⟨B.2.2.1, B.2.2.2.1⟩
  have z := R.2
  have c53 : Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) ≤ 53 := by cases Zstd.Dec.part t.toInt.toNat <;> decide
  have four : m.toNat = 0 ∨ m.toNat = 1 ∨ m.toNat = 2 ∨ m.toNat = 3 := by omega
  have i0 := fun h => (p0 h).1
  have i1 : (m.toNat : Int) = 1 ∨ (m.toNat : Int) = 2 → equal r cur := fun h => h.elim (fun h => (p1 h).1.1.1) fun h => (p2 h).1.1.1.1.1.1.1
  have i3 := fun h => (p3 h).1
  suffices q : suits t r sq ∧ ((¬ r.useRLE = true ∧ ¬ r.preDefined = true) ∧ ¬ r.reUsed = true → describable r) ∧ ∀ a b, headed r a b → ∃ bytes, nb b = nb a ++ bytes ∧ bytes.length ≤ 64 ∧ Described (Zstd.Dec.part t.toInt.toNat) (kpo prev) m.toNat bytes (kp r) from
    ⟨q.1, q.2.1, q.2.2, i0, i1, i3, m3⟩
  rcases four with e | e | e | e
  · obtain ⟨q, K⟩ := p0 (by omega)
    obtain rfl : r = std := q
    obtain ⟨d1, d2, d3, d4⟩ := D
    refine ⟨suits_good C d1 d3 K, fun h => absurd d2 h.1.2, fun a b h => ⟨[], ?_, by decide, ?_⟩⟩
    · rw [headed_none' h d3.1 (.inl d2), List.append_nil]
    · rw [e, kp_fse d3.1]
      have x := congrArg Prod.fst d4; have y := congrArg Prod.snd d4
      dsimp only at x y
      rw [x, y]; exact .predefined
  · obtain ⟨⟨⟨q, s1, s2, s3, s4, s5, s6, s7⟩, ⟨o1, o2⟩, o3⟩, -⟩ := p1 (by omega)
    obtain rfl : r = cur := q
    have lt : v.toNat < Zstd.Dec.codes (Zstd.Dec.part t.toInt.toNat) := Nat.lt_of_lt_of_le o1 C.len.2
    refine ⟨⟨?_, z, C.len.1, C.len.2, fun _ => s3, by rw [s3]; exact s4, s5, fun h => ?_⟩, fun h => absurd s1 h.1.1, fun a b h => ⟨[r.rleVal.toNat], ?_, by simp, ?_⟩⟩
    · show Suits _ (tb r) _ _ (kp r)
      rw [kp_rle s1, s2]
      refine .rle lt (fun j hj => ?_) (by rw [tb_bits, s6]; rfl) (by rw [tb_find, s7]; rfl)
      obtain ⟨a, b⟩ := C.has j hj
      exact o3 _ a b
    · rw [B.1, B.2] at h; exact absurd h (by decide)
    · unfold headed at h; rw [ite_eq_left s1] at h; simp [nb, h]
    · rw [e, kp_rle s1, s2]; exact .rle lt
  · obtain ⟨⟨⟨⟨⟨⟨⟨q, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := p2 (by omega)
    obtain rfl : r = cur := q
    have g1 : r.useRLE = false := by simpa using g1
    have l53 : r.symbolLen.toNat ≤ 53 := Nat.le_trans C.len.2 c53
    have L : r.actualTableLog.toNat ≤ if Zstd.Dec.part t.toInt.toNat = .off then 8 else 9 := by split at hl <;> rename_i x <;> simp only [x, if_true, if_false] <;> omega
    have L9 : r.actualTableLog.toNat ≤ 9 := by split at L <;> omega
    have V := valid_done (by omega) L9 z l53 g5
    have ne : ∀ {j}, j < r.symbolLen.toNat → r.count.data[j]! ≠ 0 → pb r.norm j ≠ 0 := fun {j} hj h q => h (UInt32.toNat_inj.1 ((g5.1 j hj).1.1 q))
    obtain ⟨i, j, a1, a2, a3, a4⟩ := two_codes C (by omega)
    refine ⟨⟨suits_table C g1 z C.len.2 L V g7 ⟨Nat.le_refl _, fun k hk h => pb_ne.1 (ne hk h)⟩, z, C.len.1, C.len.2, fun h => absurd (g1.symm.trans h) (by decide), g6.2.1, g6.2.2, fun h => ?_⟩, fun _ => ?_, fun a b h => ?_⟩
    · rw [B.1, B.2] at h; exact absurd h (by decide)
    · exact describable_of g3 (by omega) z C.len.1 l53 g5 C.last
    · unfold headed at h; rw [ite_eq_right (by simp [g1]), ite_eq_right (by simp [B.1, B.2])] at h
      obtain ⟨bytes, h1, h2, h3⟩ := h
      refine ⟨bytes, h1, ?_, ?_⟩
      · have : r.symbolLen.toNat * r.actualTableLog.toNat ≤ 53 * 9 := Nat.mul_le_mul l53 L9
        omega
      · rw [e, kp_fse g1]
        refine .fse L (by rw [show List.take _ _ = pl r.norm r.symbolLen from rfl, pl_len z (by omega)]; exact C.len.2) ?_ V h2
        exact two_of a1 (by rw [show List.take _ _ = pl r.norm r.symbolLen from rfl, pl_at z (by omega) (by omega)]; exact ne (by omega) a3) (by rw [show List.take _ _ = pl r.norm r.symbolLen from rfl, pl_at z (by omega) a2]; exact ne a2 a4)
  · obtain ⟨q, K⟩ := p3 (by omega)
    obtain rfl : r = prev := q
    obtain ⟨d1, d2⟩ := S
    have ln : r.symbolLen ≠ 0 := fun q => by have := K.2.1; have := C.len.1; rw [q] at *; simp at *; omega
    rcases d2 with x | x | ⟨x, G⟩
    · exact absurd (K.1.symm.trans x) (by decide)
    · exact absurd x ln
    · refine ⟨suits_good C d1 G K, fun h => absurd x h.2, fun a b h => ⟨[], ?_, by decide, ?_⟩⟩
      · rw [headed_none' h K.1 (.inr x), List.append_nil]
      · rw [e, kp_fse K.1]
        exact .again (ite_eq_right (by simp [K.1, ln]))
/-! ### What `encodeTables` has -/
theorem Chosen.size {a b : Slice UInt8} (c : Chosen t cur prev std r m sq) (h : headed r a b) : (b.data.size : Int) ≤ a.data.size + 64 := by
  obtain ⟨bytes, x, y, -⟩ := c.says a b h
  have := congrArg List.length x
  rw [List.length_append, nb_len, nb_len] at this; omega
variable {s0 : Slice seq} {e : fseEncoder}
theorem blank_new (B : blank d) (R : recounted d e) (z : e.count.data.size = 256) : blank e := by
  unfold recounted at R; obtain ⟨-, b, c, f, g⟩ := B
  exact ⟨z, by rw [R]; exact b, by rw [R]; exact c, by rw [R]; exact f, by rw [R]; exact g⟩
theorem blank_made (B : blank d) (R : remade d e) (l : (e.actualTableLog.toNat : Int) ≤ 9) : blank e := by
  obtain ⟨q, z⟩ := R; obtain ⟨a, -, c, f, -⟩ := B
  exact ⟨by rw [q]; exact a, z, by rw [q]; exact c, by rw [q]; exact f, by omega⟩
theorem blank_fresh (B : blank d) : fresh d := ⟨B.1, B.2.1⟩
theorem begin_ll (H : histogramLL e sq) (R : recounted d e) (B : blank d) (A : allCoded s0 sq) (h1 : (1 : Int) ≤ s0.data.size) (h2 : (s0.data.size : Int) ≤ 65535) : (Codes (Zstd.Dec.part (Int64.toInt 0).toNat) sq e ∧ blank e) ∧
    histogram e sq.len ∧ topped e ∧ peaked e ∧ counts e (sq.data[(Int64.toInt 0).toNat]!).llCode :=
  have b := blank_new B R H.1.1
  ⟨⟨codes_of (p := .ll) H fun k hk => names_lt (A.2.2 k (A.1 ▸ hk)).1, b⟩, (ready_all A (by omega) (by omega) (by rw [len_int, A.1])).1 H b.2.1⟩
theorem begin_of (H : histogramOF e sq) (R : recounted d e) (B : blank d) (A : allCoded s0 sq) (h1 : (1 : Int) ≤ s0.data.size) (h2 : (s0.data.size : Int) ≤ 65535) : (Codes (Zstd.Dec.part (Int64.toInt 1).toNat) sq e ∧ blank e) ∧
    histogram e sq.len ∧ topped e ∧ peaked e ∧ counts e (sq.data[(Int64.toInt 0).toNat]!).ofCode :=
  have b := blank_new B R H.1.1
  ⟨⟨codes_of (p := .off) H fun k hk => names_lt (A.2.2 k (A.1 ▸ hk)).2.2, b⟩, (ready_all A (by omega) (by omega) (by rw [len_int, A.1])).2.1 H b.2.1⟩
theorem begin_ml (H : histogramML e sq) (R : recounted d e) (B : blank d) (A : allCoded s0 sq) (h1 : (1 : Int) ≤ s0.data.size) (h2 : (s0.data.size : Int) ≤ 65535) : (Codes (Zstd.Dec.part (Int64.toInt 2).toNat) sq e ∧ blank e) ∧
    histogram e sq.len ∧ topped e ∧ peaked e ∧ counts e (sq.data[(Int64.toInt 0).toNat]!).mlCode :=
  have b := blank_new B R H.1.1
  ⟨⟨codes_of (p := .ml) H fun k hk => names_lt (A.2.2 k (A.1 ▸ hk)).2.1, b⟩, (ready_all A (by omega) (by omega) (by rw [len_int, A.1])).2.2 H b.2.1⟩
theorem blank_ok (B : blank d) : ¬ d.reUsed = true ∧ ¬ d.preDefined = true ∧ (d.actualTableLog.toNat : Int) ≤ 9 := by
  obtain ⟨-, -, a, b, c⟩ := B; rw [a, b]; exact ⟨by decide, by decide, by omega⟩
theorem usable_good (z : d.norm.data.size = 256) (G : good t d) : usable d := ⟨z, .inr (.inr G.2.2.2.2.2.1)⟩
theorem usable_standing (S : standing t d) : usable d := ⟨S.1, S.2.elim .inl fun h => .inr (h.elim .inl fun h => .inr h.2.2.2.2.2.2.1)⟩
theorem usable_standard (S : standard t d) : usable d := usable_good S.1 S.2.2.1
theorem named_of (A : allCoded s0 sq) : named sq := by
  obtain ⟨z, a, b⟩ := A
  intro k hk
  have x := b k (z ▸ hk)
  have y := a k (z ▸ hk)
  have y1 := congrArg seq.litLen y; have y2 := congrArg seq.matchLen y; have y3 := congrArg seq.offset y
  dsimp only at x y1 y2 y3 ⊢
  rw [y1, y2, y3]; exact x
theorem mode_byte {a b c : UInt8} (ha : (a.toNat : Int) ≤ 3) (hb : (b.toNat : Int) ≤ 3) (hc : (c.toNat : Int) ≤ 3) : (a <<< 6 ||| b <<< 4 ||| c <<< 2).toNat = 64 * a.toNat + 16 * b.toNat + 4 * c.toNat := by
  have key : ∀ a b c : Fin 4, (UInt8.ofNat a.val <<< 6 ||| UInt8.ofNat b.val <<< 4 ||| UInt8.ofNat c.val <<< 2).toNat = 64 * a.val + 16 * b.val + 4 * c.val := by decide
  have := key ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ ⟨c.toNat, by omega⟩
  simpa using this
/-- The number of sequences, as `vcgen` has what the three ways to write it leave. -/
theorem many_of {o x : Slice UInt8} (h : (s0.len < 128 ∧ x.data.size = o.data.size + 1 ∧ ∀ k : Nat, x.data[k]! = if k = o.data.size then conv s0.len else o.data[k]!) ∨ ¬ s0.len < 128 ∧
    ((s0.len < 32512 ∧ ∃ a : Slice UInt8, (a.data.size = o.data.size + 1 ∧ ∀ k : Nat, a.data[k]! = if k = o.data.size then (128 : UInt8) + conv (s0.len >>> 8) else o.data[k]!) ∧
        ∃ b : Slice UInt8, (b.data.size = a.data.size + 1 ∧ ∀ k : Nat, b.data[k]! = if k = a.data.size then conv s0.len else a.data[k]!) ∧ x = b) ∨
     ¬ s0.len < 32512 ∧ ∃ a : Slice UInt8, (a.data.size = o.data.size + 1 ∧ ∀ k : Nat, a.data[k]! = if k = o.data.size then 255 else o.data[k]!) ∧
        ∃ b : Slice UInt8, (b.data.size = a.data.size + 1 ∧ ∀ k : Nat, b.data[k]! = if k = a.data.size then conv (s0.len - 32512) else a.data[k]!) ∧
          ∃ c : Slice UInt8, (c.data.size = b.data.size + 1 ∧ ∀ k : Nat, c.data[k]! = if k = b.data.size then conv ((s0.len - 32512) >>> 8) else b.data[k]!) ∧ x = c))
    (hn : (s0.data.size : Int) ≤ 65535) : nb x = nb o ++ howMany s0.data.size ∧ (x.data.size : Int) ≤ o.data.size + 3 := by
  have l := len_int s0
  have l1 : (s0.len < 128) = (s0.data.size < 128) := by rw [Int64.lt_iff_toInt_lt, l]; exact propext Int.ofNat_lt
  have l2 : (s0.len < 32512) = (s0.data.size < 32512) := by rw [Int64.lt_iff_toInt_lt, l]; exact propext Int.ofNat_lt
  rw [l1, l2] at h
  unfold howMany
  rcases h with ⟨g, h, e⟩ | ⟨g, ⟨g', a, ⟨h1, e1⟩, b, ⟨h2, e2⟩, rfl⟩ | ⟨g', a, ⟨h1, e1⟩, b, ⟨h2, e2⟩, c, ⟨h3, e3⟩, rfl⟩⟩
  · refine ⟨(fencgo.push_nats h e).trans ?_, by omega⟩
    rw [ite_eq_left g, fencgo.low_byte (by omega), l, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨((fencgo.push_nats h2 e2).trans (congrArg (· ++ _) (fencgo.push_nats h1 e1))).trans ?_, by omega⟩
    rw [ite_eq_right g, ite_eq_left g', UInt8.toNat_add, fencgo.low_byte (x := s0.len >>> 8) (by rw [fencgo.high_int]; omega), fencgo.high_int, fencgo.low_byte (by omega), l, Int.toNat_natCast, List.append_assoc]
    show _ ++ [(128 + _ % 256) % 256, _] = _
    rw [show (128 + ((s0.data.size : Int) / 256).toNat % 256) % 256 = 128 + s0.data.size / 256 by omega]
  · refine ⟨((fencgo.push_nats h3 e3).trans (congrArg (· ++ _) ((fencgo.push_nats h2 e2).trans (congrArg (· ++ _) (fencgo.push_nats h1 e1))))).trans ?_, by omega⟩
    have q : (s0.len - 32512).toInt = (s0.data.size : Int) - 32512 := by rw [sub_ok (by rw [l]; exact ⟨by omega, by omega, by decide, by decide⟩), l]; rfl
    have q' : (s0.len - 32512).toInt.toNat = s0.data.size - 32512 := by omega
    rw [ite_eq_right g, ite_eq_right g', fencgo.low_byte (x := (s0.len - 32512) >>> 8) (by rw [fencgo.high_int]; omega), fencgo.high_int, fencgo.low_byte (by omega), q', List.append_assoc, List.append_assoc]
    rw [show ((s0.len - 32512).toInt / 256).toNat % 256 = (s0.data.size - 32512) / 256 by omega]; rfl
/-- What stands in front of the bitstream. -/
theorem fronted_of {l f m lp fp mp ls fs ms r0 r1 r2 : fseEncoder} {o x y a b c : Slice UInt8} {m0 m1 m2 : UInt8} (k0 : Chosen 0 l lp ls r0 m0 sq) (k1 : Chosen 1 f fp fs r1 m1 sq) (k2 : Chosen 2 m mp ms r2 m2 sq)
    (z : (sq.data.size : Int) = s0.data.size) (h : nb x = nb o ++ howMany s0.data.size ∧ (x.data.size : Int) ≤ o.data.size + 3) (h1 : y.data.size = x.data.size + 1)
    (h2 : ∀ k : Nat, y.data[k]! = if k = x.data.size then m0 <<< 6 ||| m1 <<< 4 ||| m2 <<< 2 else x.data[k]!) (w0 : headed r0 y a) (w1 : headed r1 a b) (w2 : headed r2 b c) : fronted o c sq lp fp mp r0 r1 r2 := by
  obtain ⟨b0, p0, -, q0⟩ := k0.says _ _ w0
  obtain ⟨b1, p1, -, q1⟩ := k1.says _ _ w1
  obtain ⟨b2, p2, -, q2⟩ := k2.says _ _ w2
  have py := fencgo.push_nats h1 h2
  rw [mode_byte k0.three k1.three k2.three] at py
  refine ⟨_, ?_, fun | .ll => m0.toNat | .off => m1.toNat | .ml => m2.toNat, fun | .ll => b0 | .off => b1 | .ml => b2, fun p => ?_, rfl⟩
  · show nb c = nb o ++ _
    rw [p2, p1, p0, show nb y = _ from py, show fencgo.nats x = _ from h.1, show sq.data.size = s0.data.size by omega]
    simp
  · cases p
    · exact q0
    · exact q2
    · exact q1
end encgo
