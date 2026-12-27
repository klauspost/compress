import encgo.parts
/-! How zstd cuts a block. The estimates can be any numbers. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Seq Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
section
variable {sp sp1 sp2 : blockSplit} {seqs : Slice seq} {lits : Slice UInt8} {a e m : Int64} {v : Slice Int64}
theorem sum_take {l : List Nat} {i j : Nat} (h : i ≤ j) : (l.take i).sum ≤ (l.take j).sum := by
  rw [← List.take_append_drop i (l.take j), List.sum_append, List.take_take, Nat.min_eq_left h]; omega
theorem sum_whole {l : List Nat} {i : Nat} : (l.take i).sum ≤ l.sum := by
  have := List.take_append_drop i l; have := congrArg List.sum this; rw [List.sum_append] at this; omega
/-- The literals of the sequences from `a` to `e`. -/
theorem located_span (L : located sp lits seqs) (h0 : 0 ≤ a.toInt) (h1 : a.toInt ≤ e.toInt) (h2 : e.toInt ≤ (seqs.data.size : Int)) :
    a.toInt < (sp.litAt.data.size : Int) ∧ e.toInt < (sp.litAt.data.size : Int) ∧ 0 ≤ (sp.litAt.data[a.toInt.toNat]!).toInt ∧ (sp.litAt.data[a.toInt.toNat]!).toInt ≤ (sp.litAt.data[e.toInt.toNat]!).toInt ∧
      (sp.litAt.data[e.toInt.toNat]!).toInt ≤ (lits.data.size : Int) := by
  obtain ⟨z, at', last, all⟩ := L
  have top : ∀ k : Nat, k ≤ seqs.data.size → (((seqs.data.toList.take k).map (·.litLen.toNat)).sum : Nat) ≤ (sp.litAt.data[k]!).toInt ∧ (sp.litAt.data[k]!).toInt ≤ (lits.data.size : Int) := fun k hk => by
    have w : ((seqs.data.toList.take k).map (·.litLen.toNat)).sum ≤ (seqs.data.toList.map (·.litLen.toNat)).sum := by rw [List.map_take]; exact sum_whole
    rcases Nat.lt_or_ge k seqs.data.size with h | h
    · rw [at' k h]; omega
    · obtain rfl : k = seqs.data.size := by omega
      rw [last]; omega
  have ta := top a.toInt.toNat (by omega); have te := top e.toInt.toNat (by omega)
  refine ⟨by omega, by omega, by omega, ?_, te.2⟩
  rcases Nat.lt_or_ge a.toInt.toNat seqs.data.size with h | h
  · rw [at' _ h]
    have w : ((seqs.data.toList.take a.toInt.toNat).map (·.litLen.toNat)).sum ≤ ((seqs.data.toList.take e.toInt.toNat).map (·.litLen.toNat)).sum := by rw [List.map_take, List.map_take]; exact sum_take (by omega)
    omega
  · rw [show e.toInt.toNat = a.toInt.toNat by omega]; exact Int.le_refl _
theorem rising_none : rising sp sp a e := ⟨[], by simp, rfl, .nil, fun _ h => (nomatch h)⟩
theorem rising_wider (R : rising sp sp1 a m) (h : m < e) : rising sp sp1 a e := by
  obtain ⟨t, r1, r2, r3, r4⟩ := R
  exact ⟨t, r1, r2, r3, fun x hx => ⟨(r4 x hx).1, Int64.lt_trans (r4 x hx).2 h⟩⟩
theorem rising_located (R : rising sp sp1 a e) (L : located sp lits seqs) : located sp1 lits seqs := by
  obtain ⟨t, -, r2, -⟩ := R; rw [r2]; exact L
theorem located_cuts (L : located sp lits seqs) : located { sp with cuts := v } lits seqs := L
theorem room (h : ¬ 196 ≤ sp.cuts.len) : sp.cuts.data.size + 1 < 9223372036854775808 := by
  rw [Int64.le_iff_toInt_le, len_int] at h; have : Int64.toInt 196 = 196 := rfl; omega
theorem rising_cut (R : rising sp sp1 a m) (h1 : a < m) (h2 : m < e) (z : v.data.size = sp1.cuts.data.size + 1) (g : ∀ k : Nat, v.data[k]! = if k = sp1.cuts.data.size then m else sp1.cuts.data[k]!)
    (Q : rising { sp1 with cuts := v } sp2 m e) : rising sp sp2 a e := by
  obtain ⟨t, r1, r2, r3, r4⟩ := R; obtain ⟨u, q1, q2, q3, q4⟩ := Q
  have p : v.data.toList = _ := more_list z g
  refine ⟨t ++ m :: u, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [q1]; show v.data.toList ++ u = _; rw [p, r1]; simp
  · rw [q2, r2]
  · refine List.pairwise_append.2 ⟨r3, List.pairwise_cons.2 ⟨fun x hx => (q4 x hx).1, q3⟩, fun x hx y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (r4 x hx).2
    · exact Int64.lt_trans (r4 x hx).2 (q4 y hy).1
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(r4 x hx).1, Int64.lt_trans (r4 x hx).2 h2⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h1, h2⟩
      · exact ⟨Int64.lt_trans h1 (q4 x hx).1, (q4 x hx).2⟩
/-- The middle. -/
theorem middle (h0 : 0 ≤ a.toInt) (h1 : a.toInt ≤ e.toInt) (h2 : e.toInt < 1048576) (h : ¬ e - a < 300) : ((a + e) / 2 : Int64).toInt = (a.toInt + e.toInt) / 2 ∧ 300 ≤ e.toInt - a.toInt := by
  have s : (e - a).toInt = e.toInt - a.toInt := sub_ok ⟨by omega, by omega, by omega, by omega⟩
  have p : (a + e).toInt = a.toInt + e.toInt := add_ok ⟨by omega, by omega, by omega, by omega⟩
  have t : Int64.toInt 2 = 2 := rfl
  have u : Int64.toInt 300 = 300 := rfl
  rw [Int64.lt_iff_toInt_lt, s, u] at h
  refine ⟨?_, by omega⟩
  rw [Int64.toInt_div, p, t, Int.tdiv_eq_ediv_of_nonneg (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
end
/-! ### How the parts add up -/
section
variable {sp sp1 sp2 : blockSplit} {s s1 s2 s3 s4 : Slice seq} {l : Slice UInt8} {w i a c k n li sz : Int64} {q : blockPart} {v cuts : Slice Int64} {ps : Slice blockPart}
theorem lls {x : List seq} : (x.map (·.litLen.toNat)).sum = ((x.map asNum).map (·.ll)).sum := by rw [List.map_map]; rfl
theorem mls {x : List seq} : (x.map (·.matchLen.toNat + 3)).sum = ((x.map asNum).map (·.ml)).sum := by rw [List.map_map]; rfl
theorem mls_plain : ∀ {x : List seq}, (x.map (·.matchLen.toNat + 3)).sum = 3 * x.length + (x.map (·.matchLen.toNat)).sum
  | [] => rfl
  | a :: x => by simp only [List.map_cons, List.sum_cons, List.length_cons, mls_plain (x := x)]; omega
theorem nums_take (A : numbered s s1) (n : Nat) : (s1.data.toList.take n).map asNum = (s.data.toList.take n).map asNum := by rw [List.map_take, List.map_take]; exact congrArg _ (nums_same A)
theorem measured_same (A : numbered s s1) (M : measured s l w) : measured s1 l w := by
  unfold measured at *; rw [lls, mls] at *; have e : s1.data.toList.map asNum = s.data.toList.map asNum := nums_same A; rw [e]; exact M
theorem parted_same (A : numbered s s1) (M : parted s l w sp) : parted s1 l w sp := by
  unfold parted at *; have e : s1.data.toList.map asNum = s.data.toList.map asNum := nums_same A; exact ⟨by have := M.1; rw [show (s1.data.toList.map fun s => (⟨s.litLen.toNat, s.matchLen.toNat + 3, s.offset.toNat⟩ : Num)) = _ from e]; exact this, M.2⟩
theorem numbered_trans (A : numbered s s1) (B : numbered s1 s2) : numbered s s2 := ⟨B.1.trans A.1, fun k h => by rw [B.2 k (by rw [A.1]; exact h), A.2 k h]⟩
/-- The codes of one sequence. -/
theorem numbered_set {x : seq} {n : Nat} (A : numbered s s1) (z : s2.data.size = s1.data.size) (g : ∀ k : Nat, s2.data[k]! = if k = n then x else s1.data[k]!)
    (h : x = { s1.data[n]! with llCode := x.llCode, mlCode := x.mlCode, ofCode := x.ofCode }) : numbered s s2 :=
  numbered_trans A ⟨z, fun k _ => by rw [g]; split; · next e => subst e; exact h
                                     · rfl⟩
theorem small_same (A : numbered s s1) (S : small s) : small s1 := fun k h => by have := S k (by rw [← A.1]; exact h); rw [A.2 k (by rw [← A.1]; exact h)]; exact this
theorem parted_whole (M : measured s l w) (h : (s.data.size : Int) < 1048576) (e : sp.parts.data.toList = [⟨l.len, s.len, w⟩]) : parted s l w sp := by
  obtain ⟨m1, m2, m3⟩ := M
  have ll := len_int l; have sl := len_int s
  unfold parted; rw [e]
  refine ⟨⟨?_, by rw [← lls]; exact m2, ?_⟩, fun p hp => ?_⟩
  · dsimp only; rw [ll, sl]; simp
  · rw [← mls]; omega
  · rw [List.mem_singleton.1 hp]; dsimp only; omega
theorem locating_none (e : (sp.litAt.data.size : Int) = 0) : locating sp s 0 0 := ⟨by show _ = 0; omega, fun k h => absurd h (Nat.not_lt_zero k), rfl⟩
theorem take_more {x : List seq} {n : Nat} (h : n < x.length) (f : seq → Nat) : ((x.take (n + 1)).map f).sum = ((x.take n).map f).sum + f x[n] := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]; simp
theorem locating_step (P : locating sp s1 i li) (A : numbered s1 s2) (M : measured s1 l w) (h0 : 0 ≤ i.toInt) (hi : i.toInt < (s1.data.size : Int)) (hn : (i + 1).toInt = i.toInt + 1) (z : v.data.size = sp.litAt.data.size + 1)
    (g : ∀ k : Nat, v.data[k]! = if k = sp.litAt.data.size then li else sp.litAt.data[k]!) : locating { sp with litAt := v } s2 (i + 1) (li + (conv (s1.data[i.toInt.toNat]!).litLen : Int64)) := by
  obtain ⟨p1, p2, p3⟩ := P
  obtain ⟨m1, m2, m3⟩ := M
  have t : ∀ n, ((s2.data.toList.take n).map (·.litLen.toNat)).sum = ((s1.data.toList.take n).map (·.litLen.toNat)).sum := fun n => by rw [lls, lls, nums_take A]
  have hk : i.toInt.toNat < s1.data.toList.length := by simp only [Array.length_toList]; omega
  have more := take_more hk (·.litLen.toNat)
  have top := sum_whole (l := s1.data.toList.map (·.litLen.toNat)) (i := i.toInt.toNat + 1)
  rw [← List.map_take] at top
  have x : (conv (s1.data[i.toInt.toNat]!).litLen : Int64).toInt = (s1.data[i.toInt.toNat]!).litLen.toNat := conv32_i _
  have y : (s1.data[i.toInt.toNat]!).litLen = (s1.data.toList[i.toInt.toNat]).litLen := by rw [getElem!_pos s1.data _ (by simpa using hk)]; simp
  have nn : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
  unfold locating; rw [nn, t]; dsimp only
  refine ⟨by omega, fun k h => ?_, ?_⟩
  · rw [t, g]; split
    · next e => rw [p3, e, p1]
    · exact p2 k (by omega)
  · rw [add_ok ⟨by omega, by omega, by omega, by rw [x, y]; omega⟩, x, y, p3, more]; omega
theorem located_of (P : locating sp s i li) (M : measured s l w) (e : i.toInt = (s.data.size : Int)) (z : v.data.size = sp.litAt.data.size + 1) (g : ∀ k : Nat, v.data[k]! = if k = sp.litAt.data.size then l.len else sp.litAt.data[k]!)
    (y : sp1.litAt = v) : located sp1 l s := by
  subst y
  obtain ⟨p1, p2, p3⟩ := P
  unfold located
  refine ⟨by omega, fun k h => ?_, ?_, M.2.1⟩
  · rw [g, ite_eq_right (by omega)]; exact p2 k (by omega)
  · rw [g, ite_eq_left (by omega)]; exact len_int l
theorem locating_room (P : locating sp s i li) (h : i.toInt < 1048577) : sp.litAt.data.size + 1 < 9223372036854775808 := by obtain ⟨p1, -⟩ := P; omega
theorem parting_none (e : (sp.parts.data.size : Int) = 0) : parting s 0 0 0 sp := by
  have z : Int64.toInt 0 = 0 := rfl
  have n : sp.parts.data.toList = [] := List.eq_nil_of_length_eq_zero (by simp only [Array.length_toList]; omega)
  unfold parting; rw [n]
  exact ⟨fun rest L S h => by simpa [z] using h, rfl, rfl, by omega, fun _ h => (nomatch h)⟩
theorem behind_first (R : rising sp1 sp2 0 s.len) (e : sp1.cuts.data.size = 0) : behindCut sp2.cuts 0 0 s := by
  obtain ⟨t, r1, -, r3, r4⟩ := R
  have n : sp1.cuts.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using e)
  rw [n, List.nil_append] at r1
  have m : ∀ k : Nat, (h : k < sp2.cuts.data.size) → sp2.cuts.data[k]! = t[k]'(by rw [← r1]; simpa using h) := fun k h => by rw [getElem!_pos sp2.cuts.data k h]; simp [← r1]
  intro k _ h
  have lt : k < t.length := by rw [← r1]; simpa using h
  rw [m k h]
  have g := r4 _ (List.getElem_mem lt)
  refine ⟨g.1, by have := Int64.lt_iff_toInt_lt.1 g.2; rwa [len_int] at this, fun j hj h' => ?_⟩
  rw [m j h']; exact List.pairwise_iff_getElem.1 r3 k j lt (by rw [← r1]; simpa using h') hj
theorem behind_next (B : behindCut cuts i a s) (h0 : 0 ≤ i.toInt) (hi : i.toInt < (cuts.data.size : Int)) (hn : (i + 1).toInt = i.toInt + 1) :
    a < cuts.data[i.toInt.toNat]! ∧ (cuts.data[i.toInt.toNat]!).toInt < (s.data.size : Int) ∧ behindCut cuts (i + 1) cuts.data[i.toInt.toNat]! s := by
  have g := B i.toInt.toNat (Nat.le_refl _) (by omega)
  refine ⟨g.1, g.2.1, fun k h1 h2 => ⟨g.2.2 k (by omega) h2, (B k (by omega) h2).2⟩⟩
/-- The sequences from `a` to `c`. -/
theorem span_nums (L : located sp l s) (M : measured s l w) (h0 : 0 ≤ a.toInt) (h1 : a.toInt < c.toInt) (h2 : c.toInt < (s.data.size : Int)) :
    (sp.litAt.data[c.toInt.toNat]! - sp.litAt.data[a.toInt.toNat]!).toInt = ((((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.litLen.toNat)).sum : Nat) ∧
      ((s.data.toList.take c.toInt.toNat).map (·.litLen.toNat)).sum = ((s.data.toList.take a.toInt.toNat).map (·.litLen.toNat)).sum + (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.litLen.toNat)).sum ∧
      ((s.data.toList.take c.toInt.toNat).map (·.matchLen.toNat + 3)).sum = ((s.data.toList.take a.toInt.toNat).map (·.matchLen.toNat + 3)).sum + (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.matchLen.toNat + 3)).sum ∧
      ((((s.data.toList.take c.toInt.toNat).map (·.litLen.toNat)).sum : Nat) : Int) ≤ 131072 ∧ ((((s.data.toList.take c.toInt.toNat).map (·.litLen.toNat)).sum : Nat) : Int) + (((s.data.toList.take c.toInt.toNat).map (·.matchLen.toNat + 3)).sum : Nat) ≤ 131072 := by
  obtain ⟨-, at', -, -⟩ := L
  obtain ⟨m1, m2, m3⟩ := M
  have e : s.data.toList.take c.toInt.toNat = s.data.toList.take a.toInt.toNat ++ (s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat := by
    rw [show c.toInt.toNat = a.toInt.toNat + (c.toInt - a.toInt).toNat by omega, List.take_add]
  have x : ∀ f : seq → Nat, ((s.data.toList.take c.toInt.toNat).map f).sum = ((s.data.toList.take a.toInt.toNat).map f).sum + (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map f).sum := fun f => by
    rw [e, List.map_append, List.sum_append]
  have y : ∀ f : seq → Nat, ((s.data.toList.take c.toInt.toNat).map f).sum ≤ (s.data.toList.map f).sum := fun f => by rw [List.map_take]; exact sum_whole
  have y1 := y (·.litLen.toNat); have y2 := y (·.matchLen.toNat + 3); have x1 := x (·.litLen.toNat)
  have g1 := at' c.toInt.toNat (by omega); have g2 := at' a.toInt.toNat (by omega)
  refine ⟨?_, x1, x _, by omega, by omega⟩
  rw [sub_ok ⟨by omega, by omega, by omega, by omega⟩, g1, g2]; omega
theorem adding_none (L : located sp l s) (M : measured s l w) (h0 : 0 ≤ a.toInt) (h1 : a.toInt < c.toInt) (h2 : c.toInt < (s.data.size : Int)) (z : (s.data.size : Int) < 1048576) :
    adding s a c 0 sp { lits := sp.litAt.data[c.toInt.toNat]! - sp.litAt.data[a.toInt.toNat]!, seqs := c - a, size := sp.litAt.data[c.toInt.toNat]! - sp.litAt.data[a.toInt.toNat]! + (c - a) * 3 } := by
  obtain ⟨g1, g2, -, g3, -⟩ := span_nums L M h0 h1 h2
  have d : (c - a).toInt = c.toInt - a.toInt := sub_ok ⟨by omega, by omega, by omega, by omega⟩
  have t : Int64.toInt 3 = 3 := rfl
  have m : ((c - a) * 3).toInt = (c.toInt - a.toInt) * 3 := by rw [Int64.toInt_mul, d, t, Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [add_ok ⟨by omega, by omega, by omega, by omega⟩, m]
  have z : (Int64.toInt 0).toNat = 0 := rfl
  rw [z, List.take_zero, List.map_nil, List.sum_nil]; omega
theorem adding_step (A : adding s a c k sp q) (L : located sp l s) (M : measured s l w) (h0 : 0 ≤ a.toInt) (h1 : a.toInt < c.toInt) (h2 : c.toInt < (s.data.size : Int)) (z : (s.data.size : Int) < 1048576) (k0 : 0 ≤ k.toInt)
    (k1 : k.toInt < c.toInt - a.toInt) (hn : (k + 1).toInt = k.toInt + 1) (e : (a + k).toInt = a.toInt + k.toInt) : adding s a c (k + 1) sp { q with size := q.size + (conv (s.data[(a + k).toInt.toNat]!).matchLen : Int64) } := by
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨g1, g2, g4, g3, g5⟩ := span_nums L M h0 h1 h2
  rw [← a1] at g1
  have hk : k.toInt.toNat < (s.data.toList.drop a.toInt.toNat).length := by simp only [List.length_drop, Array.length_toList]; omega
  have more := take_more hk (·.matchLen.toNat)
  have y : s.data[(a + k).toInt.toNat]! = (s.data.toList.drop a.toInt.toNat)[k.toInt.toNat] := by
    rw [getElem!_pos s.data _ (by omega), List.getElem_drop, Array.getElem_toList]; congr 1; omega
  have x : (conv (s.data[(a + k).toInt.toNat]!).matchLen : Int64).toInt = (s.data[(a + k).toInt.toNat]!).matchLen.toNat := conv32_i _
  have nn : (k + 1).toInt.toNat = k.toInt.toNat + 1 := by omega
  have top : (((s.data.toList.drop a.toInt.toNat).take (k.toInt.toNat + 1)).map (·.matchLen.toNat)).sum ≤ (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.matchLen.toNat)).sum := by
    rw [List.map_take, List.map_take]; exact sum_take (by omega)
  have pl := mls_plain (x := (s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat)
  rw [List.length_take, List.length_drop, Array.length_toList] at pl
  refine ⟨a1, a2, ?_⟩
  dsimp only; rw [nn, more, add_ok ⟨by omega, by omega, by rw [x]; omega, by rw [x, y]; omega⟩, x, y, a3]; omega
theorem parting_step (P : parting s a li sz sp) (A : adding s a c k sp q) (L : located sp l s) (M : measured s l w) (h0 : 0 ≤ a.toInt) (h1 : a.toInt < c.toInt) (h2 : c.toInt < (s.data.size : Int)) (z : (s.data.size : Int) < 1048576)
    (hk : k.toInt = c.toInt - a.toInt) (e : ps.data.toList = sp.parts.data.toList ++ [q]) : parting s c (li + q.lits) (sz + q.size) { sp with parts := ps } := by
  obtain ⟨a1, a2, a3⟩ := A
  obtain ⟨g1, g2, g4, g3, g5⟩ := span_nums L M h0 h1 h2
  obtain ⟨p1, p2, p3, p4, p5⟩ := P
  have pl := mls_plain (x := (s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat)
  rw [List.length_take, List.length_drop, Array.length_toList] at pl
  have d : (c - a).toInt = c.toInt - a.toInt := sub_ok ⟨by omega, by omega, by omega, by omega⟩
  rw [← a2] at d
  rw [← a1] at g1
  rw [hk] at a3
  have a3 : q.size.toInt = q.lits.toInt + ((((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.matchLen.toNat + 3)).sum : Nat) := by omega
  have s1 : (li + q.lits).toInt = li.toInt + q.lits.toInt := add_ok ⟨by omega, by omega, by omega, by omega⟩
  have s2 : (sz + q.size).toInt = sz.toInt + q.size.toInt := add_ok ⟨by omega, by omega, by omega, by omega⟩
  have pz := congrArg List.length e; simp only [List.length_append, Array.length_toList, List.length_singleton] at pz
  unfold parting; dsimp only; rw [e, s1, s2]
  refine ⟨fun rest L S h => ?_, by omega, by omega, by omega, fun p hp => ?_⟩
  · have dr : s.data.toList.drop c.toInt.toNat = (s.data.toList.drop a.toInt.toNat).drop (c.toInt - a.toInt).toNat := by rw [List.drop_drop]; congr 1; omega
    rw [dr, List.map_drop] at h
    have r := h.cons (n := (c.toInt - a.toInt).toNat) (by omega) (by simp only [List.length_map, List.length_drop, Array.length_toList]; omega)
    have r := p1 _ _ _ r
    rw [← List.map_take] at r
    rw [← show _ = _ from lls (x := (s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat), ← show _ = _ from mls (x := (s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat)] at r
    rw [List.map_append, List.append_assoc]
    have e1 : (li.toInt + q.lits.toInt).toNat = li.toInt.toNat + (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.litLen.toNat)).sum := by omega
    have e2 : (sz.toInt + q.size.toInt).toNat = sz.toInt.toNat + ((((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.litLen.toNat)).sum + (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.matchLen.toNat + 3)).sum) := by omega
    have e3 : (q.lits.toInt.toNat, q.seqs.toInt.toNat, q.size.toInt.toNat) = ((((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.litLen.toNat)).sum, (c.toInt - a.toInt).toNat,
        (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.litLen.toNat)).sum + (((s.data.toList.drop a.toInt.toNat).take (c.toInt - a.toInt).toNat).map (·.matchLen.toNat + 3)).sum) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> omega
    rw [e1, e2, Nat.add_assoc, Nat.add_assoc]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]; rw [e3]; exact r
  · rcases List.mem_append.1 hp with hp | hp
    · exact p5 p hp
    · rw [List.mem_singleton.1 hp]; omega
theorem parting_last (P : parting s a li sz sp) (M : measured s l w) (h0 : 0 ≤ a.toInt) (h2 : a.toInt ≤ (s.data.size : Int)) (z : (s.data.size : Int) < 1048576) (hn : n.toInt = s.data.size)
    (e : ps.data.toList = sp.parts.data.toList ++ [⟨l.len - li, n - a, w - sz⟩]) : parted s l w { sp with parts := ps } := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := P
  obtain ⟨m1, m2, m3⟩ := M
  have ll := len_int l
  have x : ∀ f : seq → Nat, (s.data.toList.map f).sum = ((s.data.toList.take a.toInt.toNat).map f).sum + ((s.data.toList.drop a.toInt.toNat).map f).sum := fun f => by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have x1 := x (·.litLen.toNat); have x2 := x (·.matchLen.toNat + 3)
  have s1 : (l.len - li).toInt = l.data.size - li.toInt := by rw [sub_ok ⟨by omega, by omega, by omega, by omega⟩, ll]
  have s2 : (n - a).toInt = s.data.size - a.toInt := by rw [sub_ok ⟨by omega, by omega, by omega, by omega⟩, hn]
  have s3 : (w - sz).toInt = w.toInt - sz.toInt := sub_ok ⟨by omega, by omega, by omega, by omega⟩
  have r := p1 [((l.data.size - li.toInt).toNat, (s.data.size - a.toInt).toNat, (w.toInt - sz.toInt).toNat)] (l.data.size - li.toInt).toNat (w.toInt - sz.toInt).toNat
    ⟨by rw [List.length_map, List.length_drop, Array.length_toList]; congr 2; omega, by rw [← show _ = _ from lls]; omega, by rw [← show _ = _ from mls]; omega⟩
  unfold parted; dsimp only; rw [e]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [List.map_append]; simp only [List.map_cons, List.map_nil]; rw [s1, s2, s3]
    rw [show l.data.size = li.toInt.toNat + (l.data.size - li.toInt).toNat by omega, show w.toInt.toNat = sz.toInt.toNat + (w.toInt - sz.toInt).toNat by omega]
    rw [show ((li.toInt.toNat + (l.data.size - li.toInt).toNat : Nat) : Int) - li.toInt = l.data.size - li.toInt by omega]
    exact r
  · rcases List.mem_append.1 hp with hp | hp
    · exact p5 p hp
    · rw [List.mem_singleton.1 hp]; dsimp only; omega
end
section
variable {sp sp1 sp2 : blockSplit} {s s1 s2 s3 s4 : Slice seq} {l : Slice UInt8} {w i a c k n li sz : Int64} {q : blockPart} {v cuts : Slice Int64} {ps : Slice blockPart}
attribute [local irreducible] located rising measured parted parting locating adding behindCut small numbered
theorem parting_room (P : parting s a li sz sp) (h : a.toInt < 1048577) : sp.parts.data.size + 1 < 9223372036854775808 := by unfold parting at P; have := P.2.2.2.1; omega
theorem numbered_size (A : numbered s s1) : s1.data.size = s.data.size := by unfold numbered at A; exact A.1
theorem small_val (S : small s) {n : Nat} (h : n < s.data.size) : (s.data[n]!).litLen.toNat < 131072 ∧ (s.data[n]!).matchLen.toNat < 131072 ∧ (s.data[n]!).offset.toNat ≠ 0 ∧ (s.data[n]!).offset.toNat < 2147483648 := by
  unfold small at S; have := S n h; omega
theorem rising_parts (R : rising sp sp1 a c) : sp1.parts = sp.parts := by unfold rising at R; obtain ⟨t, -, r, -⟩ := R; rw [r]
theorem parted_parts (P : parted s l w sp) (e : sp1.parts = sp.parts) : parted s l w sp1 := by unfold parted at *; rw [e]; exact P
theorem located_lit (L : located sp l s) (e : sp1.litAt = sp.litAt) : located sp1 l s := by unfold located at *; rw [e]; exact L
theorem located_size (L : located sp l s) : sp.litAt.data.size = s.data.size + 1 := by unfold located at L; exact L.1
theorem inc_len {α} [Inhabited α] {i : Int64} {c : Slice α} (h : i.toInt < (c.data.size : Int)) : (i + 1).toInt = i.toInt + 1 := by
  have a := Int64.toInt_le c.len; rw [len_int] at a
  have b := Int64.le_toInt i
  have o : Int64.toInt 1 = 1 := rfl
  have m : Int64.maxValue.toInt = 9223372036854775807 := rfl
  rw [Int64.toInt_add, o, Int.bmod_eq_of_le] <;> omega
theorem sub_cut (h0 : 0 ≤ a.toInt) (h1 : a.toInt < c.toInt) (h2 : c.toInt < (s.data.size : Int)) (z : (s.data.size : Int) < 1048576) : (c - a).toInt = c.toInt - a.toInt := sub_ok ⟨by omega, by omega, by omega, by omega⟩
theorem inc_ok (h0 : 0 ≤ k.toInt) (h : k.toInt < 1048577) : (k + 1).toInt = k.toInt + 1 := add_ok ⟨by omega, by omega, by decide, by decide⟩
/-- The three writes of the loop. -/
theorem numbered_three {x y z : seq} {n : Nat} (A : numbered s s1) (z1 : s2.data.size = s1.data.size) (g1 : ∀ k : Nat, s2.data[k]! = if k = n then x else s1.data[k]!) (h1 : x = { s1.data[n]! with llCode := x.llCode, mlCode := x.mlCode, ofCode := x.ofCode })
    (z2 : s3.data.size = s2.data.size) (g2 : ∀ k : Nat, s3.data[k]! = if k = n then y else s2.data[k]!) (h2 : y = { s2.data[n]! with llCode := y.llCode, mlCode := y.mlCode, ofCode := y.ofCode })
    (z3 : s4.data.size = s3.data.size) (g3 : ∀ k : Nat, s4.data[k]! = if k = n then z else s3.data[k]!) (h3 : z = { s3.data[n]! with llCode := z.llCode, mlCode := z.mlCode, ofCode := z.ofCode }) : numbered s1 s4 ∧ numbered s s4 := by
  have q : numbered s1 s4 := numbered_set (numbered_set (numbered_set numbered_rfl z1 g1 h1) z2 g2 h2) z3 g3 h3
  exact ⟨q, numbered_trans A q⟩
end
/-! ### The proofs -/
attribute [local irreducible] located rising
theorem blockSplit.estPart.correct : blockSplit.estPart.spec := by
  intro sp l s a e raw
  rcases sp with _ | sp
  · exact of_false (by simp)
  vcgen [blockSplit.estPart]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals try (have w := located_span (a := a) (e := e) a! a! (by omega) a!)
  all_goals first | with_reducible assumption | omega | trace_state
go_spec blockSplit.estPart.correct
theorem blockSplit.splitRange.correct_below (bound : Nat) : blockSplit.splitRange.specBelow bound := by
  induction bound with
  | zero => all_goals (intros; omega)
  | succ bound ih =>
    intro sp l s a e est raw below
    rcases sp with _ | sp
    · exact of_false (by simp)
    rw [blockSplit.splitRange]
    try dsimp only
    vcgen [ih]
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals try simp only [Go2Lean.natCast_eq_cast] at *
    all_goals try (
      have far : ¬ e - a < 300 := by assumption
      obtain ⟨mi, ms⟩ := middle (a := a) (e := e) a! a! (by omega) far
      have m1 : a < (a + e) / 2 := Int64.lt_iff_toInt_lt.2 (by omega)
      have m2 : (a + e) / 2 < e := Int64.lt_iff_toInt_lt.2 (by omega))
    all_goals first
      | with_reducible assumption
      | omega
      | with_reducible exact rising_none
      | exact Option.some_ne_none _
      | exact rising_wider a! m2
      | exact room a!
      | exact located_cuts (rising_located a! a!)
      | exact rising_cut a! m1 m2 a! a! a!
      | trace_state
theorem blockSplit.splitRange.correct : blockSplit.splitRange.spec := fun sp l s a e est raw =>
  (blockSplit.splitRange.correct_below (blockSplit.splitRange.measure sp l s a e est raw + 1)) sp l s a e est raw (Nat.lt_succ_self _)
go_spec blockSplit.splitRange.correct
set_option maxHeartbeats 1000000 in
theorem blockSplit.splitParts.correct : blockSplit.splitParts.spec := by
  intro sp l s w raw
  rcases sp with _ | sp
  · exact of_false (by simp)
  vcgen [blockSplit.splitParts]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast, Int64.lt_iff_toInt_lt, len_int] at *
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals have z3 : Int64.toInt 300 = 300 := rfl
  all_goals try (z_fact nz := numbered_size)
  all_goals try (z_fact ms := measured_same (s := s) (w := w))
  all_goals try (have sm := small_same (s := s) a! a!)
  all_goals try (z_fact rp := rising_parts; dsimp only at rp)
  all_goals try (have ls := located_size a!)
  all_goals try (have L := rising_located a! (located_of a! ms (by omega) a! a! rfl))
  all_goals try (
    obtain ⟨b1, b2, b3⟩ := behind_next (i := i_2) a! a! (by omega) (inc_len (by omega))
    have ni := inc_len (i := i_2) (by omega)
    have b1 := Int64.lt_iff_toInt_lt.1 b1
    have sb := sub_cut a! b1 b2 (by omega))
  all_goals try (
    have nk := inc_ok (k := k) (by omega) (by omega)
    have ak := add_ok (a := a) (b := k) ⟨by omega, by omega, by omega, by omega⟩)
  all_goals try (have hi := inc_ok (k := i) (by omega) (by omega))
  all_goals try (have sv := small_val sm (n := i.toInt.toNat) (by omega))
  all_goals first
    | with_reducible assumption
    | omega
    | exact Option.some_ne_none _
    | exact numbered_rfl
    | exact parted_whole a! a! rfl
    | exact parted_parts (parted_same a! a!) rfl
    | exact locating_none (by dsimp only; omega)
    | exact locating_room a! (by omega)
    | exact located_of a! ms (by omega) a! a! rfl
    | exact L
    | exact located_lit L rfl
    | (clear L; exact located_lit a! (by rfl))
    | exact parted_parts a! rp
    | exact parting_none (by dsimp only; omega)
    | exact behind_first a! (by dsimp only; omega)
    | exact parting_room a! (by omega)
    | exact b3
    | exact adding_none a! ms (by omega) (by omega) (by omega) (by omega)
    | exact adding_step a! a! ms (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nk ak
    | exact parting_step a! a! a! ms (by omega) (by omega) (by omega) (by omega) (by omega) (more_list a! a!)
    | exact parting_last (n := s.len) a! ms (by omega) (by omega) (by omega) (by rw [len_int]; omega) (more_list a! a!)
    | exact (numbered_three a! a! a! rfl a! a! rfl a! a! rfl).2
    | (have nn := (numbered_three (s := seqs_1) (s1 := seqs_1) numbered_rfl a! a! rfl a! a! rfl a! a! rfl).1
       first
         | exact locating_step a! nn ms (by omega) (by omega) hi a! a!
         | exact parted_parts (parted_same nn a!) (by rfl))
    | skip
go_spec blockSplit.splitParts.correct
end encgo
