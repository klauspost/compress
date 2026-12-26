import Bridge.CodeFacts
/-! How Go spreads the symbols over a table, step by step: zstd's `buildCTable` and fse's `buildDtable` do the same. The table is the list `tab`. -/
namespace Zstd.Fse
variable {L n p h i : Nat} {c : List Int} {tab tab' : List Nat}

/-! ### The symbols below 1 -/
theorem Lows.start (hs : tab.length = 2 ^ L) (hL : L ≤ 9) : Lows L c 0 tab (2 ^ L - 1) := by
  have := Nat.two_pow_pos L; have := Nat.pow_le_pow_right (n := 2) (by omega) hL
  exact ⟨hs, by show _ = 2 ^ L - 0; omega, fun t h => absurd h (Nat.not_lt_zero t)⟩
theorem lowsTo_le (h : i ≤ c.length) : (lowsTo c i).length ≤ (lows c).length := (lowsTo_pre h).length_le
/-- The cell for the next one is there. -/
theorem Lows.at (v : Valid L c) (g : Lows L c i tab h) (hh : h < 2 ^ 32) (hi : i < c.length) (x : c.getD i 0 = -1) :
    h = 2 ^ L - 1 - (lowsTo c i).length ∧ (lowsTo c i).length < 2 ^ L := by
  have a := lowsTo_le (c := c) (i := i + 1) (by omega)
  rw [lowsTo_succ, ite_eq_left x, List.length_append] at a; simp only [List.length_cons, List.length_nil] at a
  have t := v.total; have g2 := g.high; have := v.size
  omega
theorem Lows.put (v : Valid L c) (g : Lows L c i tab h) (hh : h < 2 ^ 32) (hi : i < c.length) (x : c.getD i 0 = -1) (hs : tab'.length = tab.length)
    (e : ∀ k, k < 2 ^ L → tab'.getD k 0 = if k = h then i else tab.getD k 0) : Lows L c (i + 1) tab' ((h + (2 ^ 32 - 1)) % 2 ^ 32) := by
  obtain ⟨a1, a2⟩ := g.at v hh hi x
  have p := v.size
  have l : lowsTo c (i + 1) = lowsTo c i ++ [i] := by rw [lowsTo_succ, ite_eq_left x]
  refine ⟨hs.trans g.size, ?_, fun k hk => ?_⟩
  · rw [l, List.length_append]; simp only [List.length_cons, List.length_nil]; omega
  · rw [l] at hk ⊢
    rw [List.length_append] at hk; simp only [List.length_cons, List.length_nil] at hk
    rw [e _ (by omega)]
    by_cases q : k = (lowsTo c i).length
    · rw [ite_eq_left (by omega), q]; simp [List.getD_eq_getElem?_getD]
    · rw [ite_eq_right (by omega), g.low k (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
theorem Lows.skip (g : Lows L c i tab h) (x : c.getD i 0 ≠ -1) : Lows L c (i + 1) tab h := by
  have l : lowsTo c (i + 1) = lowsTo c i := by rw [lowsTo_succ, ite_eq_right x, List.append_nil]
  exact ⟨g.size, by rw [l]; exact g.high, by rw [l]; exact g.low⟩

/-! ### The other symbols -/
/-- `n` of them are in the table, and `p` is the next place. -/
def Goes (L : Nat) (c : List Int) (n : Nat) (tab : List Nat) (high p : Nat) : Prop := ∃ q, Going L c n q tab high p
/-- How many of them come before number `r` of symbol `i`. -/
def upto (c : List Int) (i r : Nat) : Nat := (othersTo c i).length + r
theorem upto_next (c : List Int) (i : Nat) : upto c i (c.getD i 0).toNat = upto c (i + 1) 0 := by
  unfold upto; rw [othersTo_succ, List.length_append, List.length_replicate]; rfl
theorem Goes.start (g : Lows L c c.length tab h) : Goes L c (upto c 0 0) tab h 0 :=
  ⟨0, g, (place_zero _).symm, Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
theorem Free.start : Free c (upto c 0 0) 0 := by
  unfold Free; split
  · assumption
  · rfl
/-- The next place, in Go's numbers. -/
theorem next_place (hL : 5 ≤ L ∧ L ≤ 9) {p s t : UInt32} {q : Nat} (hp : p.toNat = place (2 ^ L) q) (hs : s.toNat = step (2 ^ L)) (ht : t.toNat = 2 ^ L - 1) :
    ((p + s) &&& t).toNat = place (2 ^ L) (q + 1) := by
  have b := Nat.pow_le_pow_right (n := 2) (by omega) hL.2
  have l : place (2 ^ L) q < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have k : step (2 ^ L) ≤ 512 := by unfold step; omega
  rw [UInt32.toNat_and, ht, Nat.and_two_pow_sub_one_eq_mod, place_succ, UInt32.toNat_add, hp, hs, Nat.mod_eq_of_lt (a := _ + _) (by omega)]
theorem high_free {q : Nat} (v : Valid L c) (g : Going L c n q tab h p) (w : 0 < (others c).length) (hh : h < 2 ^ 32) : h + 1 = (others c).length := by
  have a := g.high; have t := v.total; have s := v.size
  change _ = 2 ^ L - (lows c).length at a
  omega
/-- Its place is in the table. -/
theorem Goes.lt (g : Goes L c n tab h p) : p < 2 ^ L := by obtain ⟨q, g⟩ := g; rw [g.pos]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
/-- One more cell. -/
theorem Goes.put (v : Valid L c) {p p' s t : UInt32} {r : Nat} (g : Goes L c (upto c i r) tab h p.toNat) (f : Free c (upto c i r) p.toNat) (hi : i < c.length) (hr : r < (c.getD i 0).toNat)
    (hs : s.toNat = step (2 ^ L)) (ht : t.toNat = 2 ^ L - 1) (hp : p' = (p + s) &&& t) (hl : tab'.length = tab.length)
    (e : ∀ k, k < 2 ^ L → tab'.getD k 0 = if k = p.toNat then i else tab.getD k 0) : Goes L c (upto c i r + 1) tab' h p'.toNat := by
  obtain ⟨q, g⟩ := g
  obtain ⟨o1, o2⟩ := others_at hi hr
  have tot := v.total
  unfold Free upto at f; rw [ite_eq_left o2] at f
  have hf := f; rw [g.pos] at hf
  have ql : q < 2 ^ L := by
    rcases Nat.lt_or_eq_of_le g.q_le with c | c
    · exact c
    · have := g.n; unfold upto at this; rw [c, cnt_all v.log (by omega)] at this; omega
  refine ⟨q + 1, ⟨⟨hl.trans g.size, g.high, fun k hk => ?_⟩, by rw [hp]; exact next_place v.log g.pos hs ht, ql, ?_, fun j hj w => ?_⟩⟩
  · change k < (lows c).length at hk
    rw [e _ (by omega), ite_eq_right (by omega)]; exact g.low k hk
  · rw [cnt_succ, ite_eq_left hf, g.n]
  · rw [e (place (2 ^ L) j) (Nat.mod_lt _ (Nat.two_pow_pos _)), g.pos]
    by_cases c : j = q
    · subst c; rw [ite_eq_left rfl, g.n]; exact o1.symm
    · rw [ite_eq_right fun h => c (place_inj v.log (by omega) ql h)]
      exact g.put j (by omega) w
theorem rest_at (v : Valid L c) {q : Nat} (hq : q < 2 ^ L) (hp : p = place (2 ^ L) q) : rest (2 ^ L) p = (2 ^ L - q) % 2 ^ L := by
  unfold rest; rw [hp, place_idx v.log hq]
/-- The place is taken: go on. -/
theorem Goes.on (v : Valid L c) {p p' s t : UInt32} (g : Goes L c n tab h p.toNat) (c1 : h < p.toNat) (hh : h < 2 ^ 32) (w : 0 < (others c).length)
    (hs : s.toNat = step (2 ^ L)) (ht : t.toNat = 2 ^ L - 1) (hp : p' = (p + s) &&& t) :
    Goes L c n tab h p'.toNat ∧ rest (2 ^ L) p'.toNat < rest (2 ^ L) p.toNat := by
  obtain ⟨q, g⟩ := g
  have hf := high_free v g w hh
  have gp := g.pos
  have z0 := place_zero (2 ^ L); have zT := place_all (2 ^ L)
  have ql : q < 2 ^ L := by
    rcases Nat.lt_or_eq_of_le g.q_le with c | c
    · exact c
    · rw [c, zT] at gp; omega
  have q0 : q ≠ 0 := by intro e; rw [e, z0] at gp; omega
  have np := next_place v.log g.pos hs ht
  rw [← hp] at np
  refine ⟨⟨q + 1, ⟨g.toLows, np, ql, ?_, fun j hj w => ?_⟩⟩, ?_⟩
  · rw [cnt_succ, ite_eq_right (by omega), g.n, Nat.add_zero]
  · by_cases e : j = q
    · subst e; omega
    · exact g.put j (by omega) w
  · rw [rest_at v ql g.pos]
    by_cases e : q + 1 = 2 ^ L
    · rw [e, zT, ← z0] at np
      rw [rest_at v (Nat.two_pow_pos _) np, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [rest_at v (by omega) np, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
/-- The place is free, or the last one. -/
theorem Goes.free (v : Valid L c) (g : Goes L c n tab h p) (c1 : ¬ h < p) (hh : h < 2 ^ 32) (z : 0 < (others c).length) : Free c n p := by
  obtain ⟨q, g⟩ := g
  unfold Free
  split
  · rename_i w
    have := high_free v g (by omega) hh; omega
  · rename_i w
    rcases Nat.lt_or_eq_of_le g.q_le with e | e
    · have hf := high_free v g z hh
      have gp := g.pos
      have := cnt_lt v.log (free := (others c).length) (by have := v.total; omega) e (by omega)
      rw [g.n] at this; omega
    · rw [g.pos, e, place_all]
/-- All symbols are in the table. -/
theorem Goes.all (v : Valid L c) (g : Goes L c (upto c c.length 0) tab h p) (f : Free c (upto c c.length 0) p) : p = 0 ∧ ∀ u, u < 2 ^ L → tab.getD u 0 = symbol (2 ^ L) c u := by
  obtain ⟨q, g⟩ := g
  have tot := v.total
  have l : upto c c.length 0 = (others c).length := rfl
  rw [l] at g f
  unfold Free at f; rw [ite_eq_right (Nat.lt_irrefl _)] at f
  refine ⟨f, fun u hu => ?_⟩
  by_cases c1 : u < (others c).length
  · obtain ⟨j, hj, rfl⟩ := v.reach c1
    rw [v.symbol_other hj c1]
    refine g.put j ?_ c1
    rcases Nat.lt_or_ge j q with k | k
    · exact k
    · have m := cnt_mono (T := 2 ^ L) (free := (others c).length) k
      have := cnt_lt v.log (by omega) hj c1
      rw [g.n] at m; omega
  · have e : u = 2 ^ L - 1 - (2 ^ L - 1 - u) := by omega
    rw [e, v.symbol_low (by omega)]
    exact g.low _ (show _ < (lows c).length by omega)
end Zstd.Fse
