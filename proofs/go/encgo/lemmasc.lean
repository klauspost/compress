import encgo.encgo_gen
import Bridge.Num
/-! What the loops of `buildCTable` keep. -/
open Go2Lean Std.WP Bridge
namespace encgo
open Zstd.Fse
/-- The probabilities, as the assembly proofs have them. -/
abbrev pr (d : fseEncoder) : List Int := (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat
abbrev sy (d : fseEncoder) : List Nat := d.ct.tableSymbol.data.toList.map (·.toNat)

/-! ### Numbers -/
theorem get_nat {t : Slice UInt8} {k : Nat} (h : k < t.data.size) : (t.data.toList.map (·.toNat)).getD k 0 = (t.data[k]!).toNat := by simp [List.getD_eq_getElem?_getD, h]
theorem get_nat16 {t : Slice UInt16} {k : Nat} (h : k < t.data.size) : (t.data.toList.map (·.toNat)).getD k 0 = (t.data[k]!).toNat := by simp [List.getD_eq_getElem?_getD, h]
theorem get_int {t : Slice Int16} {k : Nat} (h : k < t.data.size) : (t.data.toList.map (·.toInt)).getD k 0 = (t.data[k]!).toInt := by simp [List.getD_eq_getElem?_getD, h]
theorem valid.nums {d : fseEncoder} (h : valid d) : d.norm.data.size = 256 ∧ 1 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ 255 ∧ 5 ≤ d.actualTableLog.toNat ∧ d.actualTableLog.toNat ≤ 9 ∧ (pr d).length = d.symbolLen.toNat := by
  obtain ⟨h1, h2, h3⟩ := h
  have l : (pr d).length = d.symbolLen.toNat := by simp only [pr, List.length_take, List.length_map, Array.length_toList]; omega
  refine ⟨h1, ?_, h2, h3.log.1, h3.log.2, l⟩
  have s := h3.sum
  have p := Nat.two_pow_pos d.actualTableLog.toNat
  rcases Nat.eq_zero_or_pos d.symbolLen.toNat with e | e
  · rw [e, List.take_zero] at s; simp only [List.map_nil, List.sum_nil] at s; omega
  · exact e
theorem same.nums {d e : fseEncoder} (h : same d e) : e.symbolLen.toNat = d.symbolLen.toNat ∧ e.actualTableLog.toNat = d.actualTableLog.toNat ∧ e.norm.data.size = d.norm.data.size := by
  obtain ⟨a, b, c⟩ := h; rw [a, b, c]; exact ⟨rfl, rfl, rfl⟩
theorem same.valid {d e : fseEncoder} (h : same d e) (v : valid d) : valid e := by
  obtain ⟨a, b, c⟩ := h; unfold encgo.valid at *; rw [a, b, c]; exact v
theorem pr_get {d : fseEncoder} (v : valid d) {i : Nat} (h : i < d.symbolLen.toNat) : (pr d).getD i 0 = (d.norm.data[i]!).toInt := by
  obtain ⟨h1, -, h2, -⟩ := v.nums
  simp [pr, List.getD_eq_getElem?_getD, h, show i < d.norm.data.size by omega]
theorem pow_le {d : fseEncoder} (v : valid d) : 32 ≤ 2 ^ d.actualTableLog.toNat ∧ 2 ^ d.actualTableLog.toNat ≤ 512 := by
  obtain ⟨-, -, -, a, b, -⟩ := v.nums
  exact ⟨show 2 ^ 5 ≤ _ from Nat.pow_le_pow_right (by decide) a, Nat.pow_le_pow_right (n := 2) (by decide) b⟩
/-- Go's `tableSize`. -/
theorem size_nat {d : fseEncoder} (v : valid d) : (if d.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat d.actualTableLog.toNat else 0).toNat = 2 ^ d.actualTableLog.toNat := by
  obtain ⟨-, -, -, a, b, -⟩ := v.nums
  rw [ite_eq_left (by omega), UInt32.toNat_shiftLeft, UInt32.toNat_ofNat', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := d.actualTableLog.toNat) (by omega), Nat.mod_eq_of_lt (a := d.actualTableLog.toNat) (by omega)]
  have := pow_le v; rw [show (1 : UInt32).toNat = 1 from rfl]; omega
theorem conv32_i (x : UInt32) : (conv x : Int64).toInt = x.toNat := by
  have := x.toNat_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> simp <;> omega
theorem convi_8 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 256) : (conv x : UInt8).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt8.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem conv16i_i (x : Int16) : (conv x : Int64).toInt = x.toInt := by
  have := x.toInt_lt; have := x.le_toInt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int64.toInt_ofInt_of_le] <;> omega
theorem conv16i_32 {x : Int16} (h : 0 ≤ x.toInt) : (conv x : UInt32).toNat = x.toInt.toNat := by
  have := x.toInt_lt
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem conv32_16i {x : UInt32} (h : x.toNat < 32768) : (conv x : Int16).toInt = x.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt]
  rw [Int16.toInt_ofInt_of_le] <;> simp <;> omega
theorem convi_16 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 65536) : (conv x : UInt16).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt16.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem add16 {a b : Int16} (h : -32768 ≤ a.toInt + b.toInt) (h' : a.toInt + b.toInt < 32768) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int16.toInt_add, Int.bmod_eq_of_le] <;> omega
theorem sub16 {a b : Int16} (h : -32768 ≤ a.toInt - b.toInt) (h' : a.toInt - b.toInt < 32768) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int16.toInt_sub, Int.bmod_eq_of_le] <;> omega
theorem next_int {i : Int64} (h0 : 0 ≤ i.toInt) (h : i.toInt < 1000000) : (i + 1).toInt = i.toInt + 1 := by
  rw [Int64.toInt_add, show (1 : Int64).toInt = 1 from rfl, Int.bmod_eq_of_le] <;> omega
theorem pred16 {x : UInt16} (h : 1 ≤ x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  rw [UInt16.toNat_sub_of_le _ _ (by rw [UInt16.le_iff_toNat_le]; exact h)]; rfl
theorem int16_eq {x y : Int16} : x = y ↔ x.toInt = y.toInt := Int16.toInt_inj.symm
theorem cells_low {p : Int} (h : p = -1) : cells p = 1 := by subst h; rfl
theorem cells_other {p : Int} (h : ¬ p = -1) : cells p = p.toNat := by unfold cells; exact ite_eq_right h

/-! ### Where the cells of each symbol begin, and the symbols below 1 -/
theorem sums_start {d : fseEncoder} {a : Slice Int16} {z : Nat → Int16} (hs : a.data.size = 256) (h : ∀ k : Nat, a.data[k]! = if k = (Int64.toInt 0).toNat then 0 else z k) : sums d a 0 := by
  refine ⟨hs, fun j hj => ?_⟩
  have : j = 0 := by have : (Int64.toInt 0).toNat = 0 := rfl; omega
  subst this; rw [h, first_zero, ite_eq_left (show 0 = (Int64.toInt 0).toNat from rfl)]; rfl
theorem sums_step {d e : fseEncoder} {a b : Slice Int16} {i j : Int64} {k0 k1 : Nat} {x : Int16} (v : valid d) (q : same d e) (g : sums d a i) (hi : i.toInt.toNat < d.symbolLen.toNat)
    (hj : j.toInt.toNat = i.toInt.toNat + 1) (h0 : k0 = i.toInt.toNat) (h1 : k1 = i.toInt.toNat + 1) (hs : b.data.size = a.data.size)
    (h : ∀ k : Nat, b.data[k]! = if k = k1 then a.data[k0]! + x else a.data[k]!) (hx : x.toInt = cells ((pr d).getD i.toInt.toNat 0)) : sums e b j := by
  subst h0; subst h1
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨-, n1, n2, n3, n4, n5⟩ := v.nums
  obtain ⟨g1, g2⟩ := g
  have g2 : ∀ j, j ≤ i.toInt.toNat → (a.data[j]!).toInt = (first (pr d) j : Int) := g2
  refine ⟨by omega, fun k hk => ?_⟩
  rw [q1, q3, h]; change _ = (first (pr d) k : Int)
  by_cases c : k = i.toInt.toNat + 1
  · rw [ite_eq_left c]
    have f := first_succ (c := pr d) (i := i.toInt.toNat) (by omega)
    have f' : first (pr d) i.toInt.toNat + cells ((pr d).getD i.toInt.toNat 0) ≤ _ := v.2.2.first_fit (i := i.toInt.toNat) (show _ < (pr d).length by omega)
    have p := pow_le v
    have y := g2 i.toInt.toNat (by omega)
    have y' : (a.data[i.toInt.toNat]! + x).toInt = _ := add16 (by omega) (by omega)
    rw [y', y, hx, c, f]; omega
  · rw [ite_eq_right c]; exact g2 k (by omega)
theorem lows_start {d e : fseEncoder} (v : valid d) (q : same d e) (z : sized e) : lows e 0 ((if d.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat d.actualTableLog.toNat else 0) - 1) := by
  have n := size_nat v; have p := pow_le v
  obtain ⟨-, q2, -⟩ := q
  rw [← q2] at n p ⊢
  generalize (if e.actualTableLog.toNat < 32 then (1 : UInt32) <<< UInt32.ofNat e.actualTableLog.toNat else 0) = t at *
  refine ⟨by simpa using z.1, ?_, fun t h => absurd h (Nat.not_lt_zero t)⟩
  rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; show 1 ≤ _; omega), n, show (1 : UInt32).toNat = 1 from rfl]
  show _ = _ - 0
  omega
theorem lowsTo_le {c : List Int} {i : Nat} (h : i ≤ c.length) : (lowsTo c i).length ≤ (Zstd.Fse.lows c).length := (lowsTo_pre h).length_le
/-- The cell for the next one is there. -/
theorem high_of {d : fseEncoder} {i : Int64} {h : UInt32} (v : valid d) (g : lows d i h) (hi : i.toInt.toNat < d.symbolLen.toNat) (x : (pr d).getD i.toInt.toNat 0 = -1) :
    h.toNat = 2 ^ d.actualTableLog.toNat - 1 - (lowsTo (pr d) i.toInt.toNat).length ∧ (lowsTo (pr d) i.toInt.toNat).length < 2 ^ d.actualTableLog.toNat := by
  have n := v.nums.2.2.2.2.2
  have a := lowsTo_le (c := pr d) (i := i.toInt.toNat + 1) (by omega)
  rw [lowsTo_succ, ite_eq_left x, List.length_append] at a; simp only [List.length_cons, List.length_nil] at a
  have t : (Zstd.Fse.lows (pr d)).length + (others (pr d)).length = 2 ^ d.actualTableLog.toNat := v.2.2.total
  have g2 : (h.toNat + 1) % 2 ^ 32 = 2 ^ d.actualTableLog.toNat - (lowsTo (pr d) i.toInt.toNat).length := g.high; have := h.toNat_lt; have := pow_le v
  omega
theorem lows_low {d : fseEncoder} {t : Slice UInt8} {i j : Int64} {h : UInt32} {b : UInt8} (v : valid d) (g : lows d i h) (hi : i.toInt.toNat < d.symbolLen.toNat) (hj : j.toInt.toNat = i.toInt.toNat + 1)
    (x : (pr d).getD i.toInt.toNat 0 = -1) (hb : b.toNat = i.toInt.toNat) (hs : t.data.size = d.ct.tableSymbol.data.size)
    (e : ∀ k : Nat, t.data[k]! = if k = (conv h : Int64).toInt.toNat then b else d.ct.tableSymbol.data[k]!) : lows { d with ct := { d.ct with tableSymbol := t } } j (h - 1) := by
  obtain ⟨a1, a2⟩ := high_of v g hi x
  have p := pow_le v
  have z : d.ct.tableSymbol.data.size = 2 ^ d.actualTableLog.toNat := by simpa using g.size
  have l : (lowsTo (pr d) j.toInt.toNat) = lowsTo (pr d) i.toInt.toNat ++ [i.toInt.toNat] := by rw [hj, lowsTo_succ, ite_eq_left x]
  refine ⟨by simp only [List.length_map, Array.length_toList]; omega, ?_, fun k hk => ?_⟩
  · dsimp only
    rw [show (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat = pr d from rfl, l, List.length_append, UInt32.toNat_sub, show (1 : UInt32).toNat = 1 from rfl]
    simp only [List.length_cons, List.length_nil]; omega
  · dsimp only at hk ⊢
    rw [show (d.norm.data.toList.map (·.toInt)).take d.symbolLen.toNat = pr d from rfl, l] at hk ⊢
    rw [List.length_append] at hk; simp only [List.length_cons, List.length_nil] at hk
    rw [get_nat (by omega), e, conv32_i, Int.toNat_natCast]
    by_cases c : k = (lowsTo (pr d) i.toInt.toNat).length
    · rw [ite_eq_left (by omega), hb, c]; simp [List.getD_eq_getElem?_getD]
    · rw [ite_eq_right (by omega), ← get_nat (by omega)]
      have low : ∀ t, t < (lowsTo (pr d) i.toInt.toNat).length → (sy d).getD (2 ^ d.actualTableLog.toNat - 1 - t) 0 = (lowsTo (pr d) i.toInt.toNat).getD t 0 := g.low
      refine (low k (by omega)).trans ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
theorem lows_other {d : fseEncoder} {i j : Int64} {h : UInt32} (g : lows d i h) (hj : j.toInt.toNat = i.toInt.toNat + 1) (x : ¬ (pr d).getD i.toInt.toNat 0 = -1) : lows d j h := by
  obtain ⟨g1, g2, g3⟩ := g
  have l : (lowsTo (pr d) j.toInt.toNat) = lowsTo (pr d) i.toInt.toNat := by rw [hj, lowsTo_succ, ite_eq_right x, List.append_nil]
  exact ⟨g1, by rw [l]; exact g2, by rw [l]; exact g3⟩

/-! ### The other symbols -/
theorem going.pr {d : fseEncoder} {i : Int64} {r : Int16} {h p : UInt32} (g : going d i r h p) : ∃ q, Going d.actualTableLog.toNat (pr d) ((othersTo (pr d) i.toInt.toNat).length + r.toInt.toNat) q (sy d) h.toNat p.toNat := g
theorem gone.pr {d : fseEncoder} {i : Int64} {r : Int16} {h p : UInt32} (g : gone d i r h p) : ∃ q, Going d.actualTableLog.toNat (pr d) ((othersTo (pr d) i.toInt.toNat).length + r.toInt.toNat + 1) q (sy d) h.toNat p.toNat := g
theorem free.pr {d : fseEncoder} {i : Int64} {r : Int16} {p : UInt32} (g : free d i r p) : Free (pr d) ((othersTo (pr d) i.toInt.toNat).length + r.toInt.toNat) p.toNat := g
theorem len_i {d : fseEncoder} (v : valid d) : (conv d.symbolLen : Int64).toInt.toNat = (pr d).length := by rw [conv16_i, Int.toNat_natCast, v.nums.2.2.2.2.2]
theorem going_start {d : fseEncoder} {h : UInt32} (v : valid d) (g : lows d (conv d.symbolLen) h) : going { d with zeroBits := false } 0 0 h 0 := by
  have g : Lows d.actualTableLog.toNat (pr d) _ (sy d) h.toNat := g
  rw [len_i v] at g
  refine ⟨0, ⟨g, (place_zero _).symm, Nat.zero_le _, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
theorem free_start {d : fseEncoder} : free { d with zeroBits := false } 0 0 0 := by
  show Free (pr d) 0 0
  unfold Free; split
  · assumption
  · rfl
/-- What the places are in Go's numbers. -/
theorem next_place {d : fseEncoder} (v : valid d) {p s t : UInt32} {q : Nat} (hp : p.toNat = place (2 ^ d.actualTableLog.toNat) q) (hs : s.toNat = step (2 ^ d.actualTableLog.toNat)) (ht : t.toNat = 2 ^ d.actualTableLog.toNat) :
    ((p + s) &&& (t - 1)).toNat = place (2 ^ d.actualTableLog.toNat) (q + 1) := by
  have b := pow_le v
  have m : (t - 1).toNat = 2 ^ d.actualTableLog.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; show 1 ≤ _; omega), ht]; rfl
  have l : place (2 ^ d.actualTableLog.toNat) q < 2 ^ d.actualTableLog.toNat := Nat.mod_lt _ (Nat.two_pow_pos _)
  have k : step (2 ^ d.actualTableLog.toNat) ≤ 512 := by unfold step; omega
  rw [UInt32.toNat_and, m, Nat.and_two_pow_sub_one_eq_mod, place_succ, UInt32.toNat_add, hp, hs, Nat.mod_eq_of_lt (a := _ + _) (by omega)]
theorem high_free {L : Nat} {c : List Int} {n q pos high : Nat} {tab : List Nat} (v : Zstd.Fse.Valid L c) (g : Going L c n q tab high pos) (h : 0 < (others c).length) (hh : high < 2 ^ 32) : high + 1 = (others c).length := by
  have a := g.high; have t := v.total; have s := v.size
  change _ = 2 ^ L - (Zstd.Fse.lows c).length at a
  omega
theorem others_le {c : List Int} {i r : Nat} (hi : i < c.length) (hr : r < (c.getD i 0).toNat) : (othersTo c i).length + r < (others c).length := (others_at hi hr).2
/-- One more cell. -/
theorem gone_of {d : fseEncoder} {t : Slice UInt8} {i : Int64} {r : Int16} {h p s z : UInt32} {b : UInt8} {x : Int16} (v : valid d) (g : going d i r h p) (f : free d i r p) (hi : i.toInt.toNat < d.symbolLen.toNat)
    (hx : x.toInt = (pr d).getD i.toInt.toNat 0) (hr : r < x) (h0 : 0 ≤ r.toInt) (hb : b.toNat = i.toInt.toNat) (hs : s.toNat = step (2 ^ d.actualTableLog.toNat)) (hz : z.toNat = 2 ^ d.actualTableLog.toNat)
    (ht : t.data.size = d.ct.tableSymbol.data.size) (e : ∀ k : Nat, t.data[k]! = if k = (conv p : Int64).toInt.toNat then b else d.ct.tableSymbol.data[k]!) :
    gone { d with ct := { d.ct with tableSymbol := t } } i r h ((p + s) &&& (z - 1)) := by
  obtain ⟨q, g⟩ := g.pr
  have f := f.pr
  have hr : r.toInt.toNat < ((pr d).getD i.toInt.toNat 0).toNat := by rw [Int16.lt_iff_toInt_lt] at hr; omega
  have hi : i.toInt.toNat < (pr d).length := by rw [v.nums.2.2.2.2.2]; exact hi
  obtain ⟨o1, o2⟩ := others_at hi hr
  have v' : Zstd.Fse.Valid d.actualTableLog.toNat (pr d) := v.2.2
  have tot := v'.total
  unfold Free at f; rw [ite_eq_left o2] at f
  have hf := f; rw [g.pos] at hf
  have ql : q < 2 ^ d.actualTableLog.toNat := by
    rcases Nat.lt_or_eq_of_le g.q_le with c | c
    · exact c
    · have := g.n; rw [c, cnt_all v'.log (by omega)] at this; omega
  have sz : d.ct.tableSymbol.data.size = 2 ^ d.actualTableLog.toNat := by simpa using g.size
  have get : ∀ k, k < 2 ^ d.actualTableLog.toNat → (t.data.toList.map (·.toNat)).getD k 0 = if k = place (2 ^ d.actualTableLog.toNat) q then i.toInt.toNat else (sy d).getD k 0 := fun k hk => by
    rw [get_nat (by omega), e, conv32_i, Int.toNat_natCast, g.pos]
    split
    · exact hb
    · rw [get_nat (by omega)]
  refine ⟨q + 1, ⟨⟨by simp only [List.length_map, Array.length_toList]; omega, g.high, fun k hk => ?_⟩, next_place v g.pos hs hz, ql, ?_, fun j hj w => ?_⟩⟩
  · change k < (Zstd.Fse.lows (pr d)).length at hk
    change (t.data.toList.map (·.toNat)).getD (2 ^ d.actualTableLog.toNat - 1 - k) 0 = _
    refine (get _ (by omega)).trans ?_
    rw [ite_eq_right (by omega)]; exact g.low k hk
  · change cnt (2 ^ d.actualTableLog.toNat) (others (pr d)).length (q + 1) = _
    rw [cnt_succ, ite_eq_left hf, g.n]
  · change (t.data.toList.map (·.toNat)).getD (place (2 ^ d.actualTableLog.toNat) j) 0 = _
    refine (get (place (2 ^ d.actualTableLog.toNat) j) (Nat.mod_lt _ (Nat.two_pow_pos _))).trans ?_
    by_cases c : j = q
    · subst c; rw [ite_eq_left rfl]
      change _ = (others (pr d)).getD (cnt (2 ^ d.actualTableLog.toNat) (others (pr d)).length j) 0
      rw [g.n, o1]
    · rw [ite_eq_right fun h => c (place_inj v'.log (by omega) ql h)]
      exact g.put j (by omega) w
theorem rest_nat {d : fseEncoder} (v : valid d) {q : Nat} (hq : q < 2 ^ d.actualTableLog.toNat) {p : UInt32} (hp : p.toNat = place (2 ^ d.actualTableLog.toNat) q) :
    encgo.rest d p = ((2 ^ d.actualTableLog.toNat - q) % 2 ^ d.actualTableLog.toNat : Nat) := by
  show ((Zstd.Fse.rest (2 ^ d.actualTableLog.toNat) p.toNat : Nat) : Int) = _
  unfold Zstd.Fse.rest; rw [hp, place_idx v.2.2.log hq]
/-- The place is taken: go on. -/
theorem gone_on {d : fseEncoder} {i : Int64} {r : Int16} {h p s z : UInt32} (v : valid d) (g : gone d i r h p) (c : h < p) (hi : i.toInt.toNat < d.symbolLen.toNat)
    (hx : r.toInt.toNat < ((pr d).getD i.toInt.toNat 0).toNat) (hs : s.toNat = step (2 ^ d.actualTableLog.toNat)) (hz : z.toNat = 2 ^ d.actualTableLog.toNat) :
    gone d i r h ((p + s) &&& (z - 1)) ∧ encgo.rest d ((p + s) &&& (z - 1)) < encgo.rest d p ∧ 0 ≤ encgo.rest d ((p + s) &&& (z - 1)) := by
  obtain ⟨q, g⟩ := g.pr
  have hi : i.toInt.toNat < (pr d).length := by rw [v.nums.2.2.2.2.2]; exact hi
  obtain ⟨o1, o2⟩ := others_at hi hx
  have v' : Zstd.Fse.Valid d.actualTableLog.toNat (pr d) := v.2.2
  have hf := high_free v' g (by omega) h.toNat_lt
  have c := UInt32.lt_iff_toNat_lt.1 c
  have gp := g.pos
  have z0 := place_zero (2 ^ d.actualTableLog.toNat)
  have zT := place_all (2 ^ d.actualTableLog.toNat)
  have ql : q < 2 ^ d.actualTableLog.toNat := by
    rcases Nat.lt_or_eq_of_le g.q_le with c | c
    · exact c
    · rw [c, zT] at gp; omega
  have q0 : q ≠ 0 := by intro e; rw [e, z0] at gp; omega
  have np := next_place v g.pos hs hz
  refine ⟨⟨q + 1, ⟨g.toLows, np, ql, ?_, fun j hj w => ?_⟩⟩, ?_⟩
  · change cnt (2 ^ d.actualTableLog.toNat) (others (pr d)).length (q + 1) = _
    rw [cnt_succ, ite_eq_right (by omega), g.n]
  · by_cases e : j = q
    · subst e; change _ < (others (pr d)).length at w; omega
    · exact g.put j (by omega) w
  · rw [rest_nat v ql g.pos]
    by_cases e : q + 1 = 2 ^ d.actualTableLog.toNat
    · rw [e, zT, ← z0] at np
      rw [rest_nat v (Nat.two_pow_pos _) np, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [rest_nat v (by omega) np, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
/-- The place is free, or the last one. -/
theorem gone_end {d : fseEncoder} {i : Int64} {r r' : Int16} {h p : UInt32} (v : valid d) (g : gone d i r h p) (c : ¬ h < p) (hi : i.toInt.toNat < d.symbolLen.toNat)
    (hx : r.toInt.toNat < ((pr d).getD i.toInt.toNat 0).toNat) (hr : r'.toInt.toNat = r.toInt.toNat + 1) : going d i r' h p ∧ free d i r' p := by
  obtain ⟨q, g⟩ := g.pr
  have hi : i.toInt.toNat < (pr d).length := by rw [v.nums.2.2.2.2.2]; exact hi
  obtain ⟨o1, o2⟩ := others_at hi hx
  have v' : Zstd.Fse.Valid d.actualTableLog.toNat (pr d) := v.2.2
  have hf := high_free v' g (by omega) h.toNat_lt
  have c : ¬ h.toNat < p.toNat := fun x => c (UInt32.lt_iff_toNat_lt.2 x)
  rw [Nat.add_assoc, ← hr] at g
  refine ⟨⟨q, g⟩, ?_⟩
  show Free (pr d) ((othersTo (pr d) i.toInt.toNat).length + r'.toInt.toNat) p.toNat
  unfold Free
  split
  · omega
  · rename_i w
    rcases Nat.lt_or_eq_of_le g.q_le with e | e
    · have gp := g.pos
      have := cnt_lt v'.log (free := (others (pr d)).length) (by have := v'.total; omega) e (by omega)
      rw [g.n] at this; omega
    · rw [g.pos, e, place_all]
/-- The next symbol. -/
theorem going_next {d : fseEncoder} {i j : Int64} {r : Int16} {h p : UInt32} (g : going d i r h p) (f : free d i r p) (hj : j.toInt.toNat = i.toInt.toNat + 1)
    (hr : r.toInt.toNat = ((pr d).getD i.toInt.toNat 0).toNat) : going d j 0 h p ∧ free d j 0 p := by
  have e : (othersTo (pr d) j.toInt.toNat).length + (Int16.toInt 0).toNat = (othersTo (pr d) i.toInt.toNat).length + r.toInt.toNat := by
    rw [hj, othersTo_succ, List.length_append, List.length_replicate, hr]; rfl
  obtain ⟨q, g⟩ := g.pr
  have f := f.pr
  rw [← e] at g f
  exact ⟨⟨q, g⟩, f⟩
/-- All symbols are in the table. -/
theorem spread_of {d : fseEncoder} {i : Int64} {h p : UInt32} (v : valid d) (g : going d i 0 h p) (f : free d i 0 p) (hi : i.toInt.toNat = d.symbolLen.toNat) : p = 0 ∧ encgo.spread d := by
  obtain ⟨q, g⟩ := g.pr
  have f := f.pr
  have v' : Zstd.Fse.Valid d.actualTableLog.toNat (pr d) := v.2.2
  have tot := v'.total
  rw [hi, ← v.nums.2.2.2.2.2] at g f
  have l : (othersTo (pr d) (pr d).length).length + (Int16.toInt 0).toNat = (others (pr d)).length := rfl
  rw [l] at g f
  unfold Free at f; rw [ite_eq_right (Nat.lt_irrefl _)] at f
  refine ⟨UInt32.toNat_inj.1 f, fun u hu => ?_⟩
  change (sy d).getD u 0 = symbol (2 ^ d.actualTableLog.toNat) (pr d) u
  by_cases c : u < (others (pr d)).length
  · obtain ⟨j, hj, rfl⟩ := v'.reach c
    rw [v'.symbol_other hj c]
    refine g.put j ?_ c
    rcases Nat.lt_or_ge j q with k | k
    · exact k
    · have m := cnt_mono (T := 2 ^ d.actualTableLog.toNat) (free := (others (pr d)).length) k
      have := cnt_lt v'.log (by omega) hj c
      rw [g.n] at m; omega
  · have e : u = 2 ^ d.actualTableLog.toNat - 1 - (2 ^ d.actualTableLog.toNat - 1 - u) := by omega
    rw [e, v'.symbol_low (by omega)]
    exact g.low _ (show _ < (Zstd.Fse.lows (pr d)).length by omega)

/-! ### The state table -/
theorem placed_start {d e : fseEncoder} {a b : Slice Int16} {k1 : Nat} {x : Int16} (v : valid d) (q : same d e) (g : sums d a (conv d.symbolLen)) (hs : b.data.size = a.data.size) (h1 : k1 = d.symbolLen.toNat)
    (h : ∀ k : Nat, b.data[k]! = if k = k1 then x else a.data[k]!) : placed e b 0 := by
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨-, n1, n2, n3, n4, n5⟩ := v.nums
  obtain ⟨g1, g2⟩ := g
  have g2 : ∀ j, j ≤ (conv d.symbolLen : Int64).toInt.toNat → (a.data[j]!).toInt = (first (pr d) j : Int) := g2
  rw [len_i v] at g2
  refine ⟨by omega, ⟨fun j hj => ?_, fun w hw => absurd hw (Nat.not_lt_zero w)⟩⟩
  rw [q1, q3] at hj ⊢; rw [q2]
  change j < (pr d).length at hj
  change _ = ((first (pr d) j + before d.actualTableLog.toNat (pr d) 0 j : Nat) : Int)
  rw [get_int (by omega), h, ite_eq_right (by omega), g2 j (by omega), before_zero, Nat.add_zero]
/-- Where the next cell goes. -/
theorem placed_at {d : fseEncoder} {a : Slice Int16} {u : Int64} {b : UInt8} (v : valid d) (g : placed d a u) (hu : u.toInt.toNat < 2 ^ d.actualTableLog.toNat)
    (hb : b.toNat = symbol (2 ^ d.actualTableLog.toNat) (pr d) u.toInt.toNat) : a.data.size = 256 ∧ b.toNat < (pr d).length ∧
    (a.data[(conv b : Int64).toInt.toNat]!).toInt = (first (pr d) b.toNat + before d.actualTableLog.toNat (pr d) u.toInt.toNat b.toNat : Nat) ∧
    before d.actualTableLog.toNat (pr d) u.toInt.toNat b.toNat < cells ((pr d).getD b.toNat 0) ∧ first (pr d) b.toNat + cells ((pr d).getD b.toNat 0) ≤ 2 ^ d.actualTableLog.toNat := by
  have v' : Zstd.Fse.Valid d.actualTableLog.toNat (pr d) := v.2.2
  have l := (v'.symbol_ok hu).1
  rw [← hb] at l
  have n5 := v.nums.2.2.2.2.2; have n2 := v.nums.2.2.1
  have k := before_mono (L := d.actualTableLog.toNat) (c := pr d) (i := b.toNat) (show u.toInt.toNat + 1 ≤ 2 ^ d.actualTableLog.toNat from hu)
  rw [before_succ, ite_eq_left hb.symm, v'.all l] at k
  have c := g.2.cum b.toNat l
  rw [get_int (by have := g.1; omega)] at c
  refine ⟨g.1, l, by rw [conv8_i, Int.toNat_natCast]; exact c, by omega, v'.first_fit l⟩
theorem placed_step {d : fseEncoder} {a a' : Slice Int16} {t : Slice UInt16} {u j : Int64} {b : UInt8} {z : UInt32} (v : valid d) (sz : sized d) (g : placed d a u) (hu : u.toInt.toNat < 2 ^ d.actualTableLog.toNat)
    (h0 : 0 ≤ u.toInt) (hj : j.toInt.toNat = u.toInt.toNat + 1) (hb : b.toNat = symbol (2 ^ d.actualTableLog.toNat) (pr d) u.toInt.toNat) (hz : z.toNat = 2 ^ d.actualTableLog.toNat) (ht : t.data.size = d.ct.stateTable.data.size)
    (e : ∀ k : Nat, t.data[k]! = if k = (conv (a.data[(conv b : Int64).toInt.toNat]!) : Int64).toInt.toNat then (conv ((conv z : Int64) + u) : UInt16) else d.ct.stateTable.data[k]!)
    (ha : a'.data.size = a.data.size) (e' : ∀ k : Nat, a'.data[k]! = if k = (conv b : Int64).toInt.toNat then a.data[(conv b : Int64).toInt.toNat]! + 1 else a.data[k]!) :
    placed { d with ct := { d.ct with stateTable := t } } a' j := by
  obtain ⟨s, l, c, bf, ft⟩ := placed_at v g hu hb
  have p := pow_le v
  have v' : Zstd.Fse.Valid d.actualTableLog.toNat (pr d) := v.2.2
  have n5 := v.nums.2.2.2.2.2; have n2 := v.nums.2.2.1
  have st := sz.2.1
  have old := g.2.next
  have cum := g.2.cum
  change ∀ w, w < u.toInt.toNat → (d.ct.stateTable.data.toList.map (·.toNat)).getD (first (pr d) (symbol (2 ^ d.actualTableLog.toNat) (pr d) w) + before d.actualTableLog.toNat (pr d) w (symbol (2 ^ d.actualTableLog.toNat) (pr d) w)) 0 = 2 ^ d.actualTableLog.toNat + w at old
  change ∀ j, j < (pr d).length → (a.data.toList.map (·.toInt)).getD j 0 = ((first (pr d) j + before d.actualTableLog.toNat (pr d) u.toInt.toNat j : Nat) : Int) at cum
  have w16 : (conv ((conv z : Int64) + u) : UInt16).toNat = 2 ^ d.actualTableLog.toNat + u.toInt.toNat := by
    have x : ((conv z : Int64) + u).toInt = ((2 ^ d.actualTableLog.toNat + u.toInt.toNat : Nat) : Int) := by rw [add_ok, conv32_i, hz] <;> (try rw [conv32_i, hz]) <;> omega
    rw [convi_16 (by omega) (by omega), x]; omega
  simp only [conv16i_i, c, Int.toNat_natCast] at e
  rw [conv8_i, Int.toNat_natCast] at e'
  rw [conv8_i, Int.toNat_natCast] at c
  refine ⟨by omega, ⟨fun k hk => ?_, fun w hw => ?_⟩⟩
  · change k < (pr d).length at hk
    change _ = ((first (pr d) k + before d.actualTableLog.toNat (pr d) j.toInt.toNat k : Nat) : Int)
    rw [get_int (by omega), e', hj, before_succ, ← hb]
    by_cases x : k = b.toNat
    · subst x
      rw [ite_eq_left rfl, ite_eq_left rfl, add16, c] <;> (try rw [c]) <;> (rw [show (1 : Int16).toInt = 1 from rfl]; omega)
    · rw [ite_eq_right x, ite_eq_right (fun h => x h.symm), ← get_int (by omega)]; exact cum k hk
  · change (t.data.toList.map (·.toNat)).getD (first (pr d) (symbol (2 ^ d.actualTableLog.toNat) (pr d) w) + before d.actualTableLog.toNat (pr d) w (symbol (2 ^ d.actualTableLog.toNat) (pr d) w)) 0 = 2 ^ d.actualTableLog.toNat + w
    rw [hj] at hw
    have l' := (v'.symbol_ok (show w < 2 ^ d.actualTableLog.toNat by omega)).1
    have f' := v'.first_fit l'
    have k' := before_mono (L := d.actualTableLog.toNat) (c := pr d) (i := symbol (2 ^ d.actualTableLog.toNat) (pr d) w) (show w + 1 ≤ 2 ^ d.actualTableLog.toNat by omega)
    rw [before_succ, ite_eq_left rfl, v'.all l'] at k'
    rw [get_nat16 (by omega), e]
    by_cases x : w = u.toInt.toNat
    · subst x; rw [← hb, ite_eq_left rfl, w16]
    · rw [ite_eq_right, ← get_nat16 (by omega)]
      · exact old w (by omega)
      · intro y
        obtain ⟨y1, y2⟩ := first_inj l' l (by omega) bf y
        have m := before_mono (L := d.actualTableLog.toNat) (c := pr d) (i := b.toNat) (show w + 1 ≤ u.toInt.toNat by omega)
        rw [before_succ, ite_eq_left y1] at m
        rw [y1] at y2; omega
theorem filed_of {d : fseEncoder} {a : Slice Int16} {u : Int64} (g : placed d a u) (hu : u.toInt.toNat = 2 ^ d.actualTableLog.toNat) : filed d := by
  have n := g.2.next; rw [hu] at n; exact n

/-! ### The transformation of each symbol -/
theorem entries_start {d : fseEncoder} : entries d 0 0 := ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
theorem entries.pr {d : fseEncoder} {i : Int64} {n : Int16} (g : entries d i n) : n.toInt = (first (pr d) i.toInt.toNat : Nat) ∧
    ∀ j, j < i.toInt.toNat → (pr d).getD j 0 ≠ 0 → Zstd.Enc.Entry d.actualTableLog.toNat (cells ((pr d).getD j 0)) (first (pr d) j) ((d.ct.symbolTT.data.toList.map (·.deltaNbBits.toNat)).getD j 0) ((d.ct.symbolTT.data.toList.map (·.deltaFindState.toInt)).getD j 0) := g
theorem entries_skip {d : fseEncoder} {i j : Int64} {n x : Int16} (v : valid d) (g : entries d i n) (hi : i.toInt.toNat < d.symbolLen.toNat) (hj : j.toInt.toNat = i.toInt.toNat + 1)
    (hx : x.toInt = (pr d).getD i.toInt.toNat 0) (h : x = 0) : entries d j n := by
  obtain ⟨g1, g2⟩ := g.pr
  have z : (pr d).getD i.toInt.toNat 0 = 0 := by rw [← hx, h]; rfl
  refine ⟨?_, fun k hk hk' => ?_⟩
  · rw [hj]; change _ = ((first (pr d) (i.toInt.toNat + 1) : Nat) : Int)
    rw [first_succ (by rw [v.nums.2.2.2.2.2]; exact hi), z, g1]; rfl
  · rw [hj] at hk
    refine g2 k ?_ hk'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with c | c
    · exact c
    · subst c; exact absurd z hk'
theorem entries_step {d : fseEncoder} {t : Slice symbolTransform} {i j : Int64} {n n' x : Int16} {o : symbolTransform} (v : valid d) (sz : sized d) (g : entries d i n) (hi : i.toInt.toNat < d.symbolLen.toNat)
    (hj : j.toInt.toNat = i.toInt.toNat + 1) (hx : x.toInt = (pr d).getD i.toInt.toNat 0) (ht : t.data.size = d.ct.symbolTT.data.size)
    (e : ∀ k : Nat, t.data[k]! = if k = i.toInt.toNat then o else d.ct.symbolTT.data[k]!)
    (hn : n'.toInt = n.toInt + cells x.toInt) (h : Zstd.Enc.Entry d.actualTableLog.toNat (cells x.toInt) (first (pr d) i.toInt.toNat) o.deltaNbBits.toNat o.deltaFindState.toInt) :
    entries { d with ct := { d.ct with symbolTT := t } } j n' := by
  obtain ⟨g1, g2⟩ := g.pr
  have n5 := v.nums.2.2.2.2.2; have n2 := v.nums.2.2.1; have z := sz.2.2
  refine ⟨?_, fun k hk hk' => ?_⟩
  · rw [hj]; change _ = ((first (pr d) (i.toInt.toNat + 1) : Nat) : Int)
    rw [first_succ (by omega), hn, g1, hx]; omega
  · rw [hj] at hk
    change (pr d).getD k 0 ≠ 0 at hk'
    change Zstd.Enc.Entry d.actualTableLog.toNat (cells ((pr d).getD k 0)) (first (pr d) k) ((t.data.toList.map (·.deltaNbBits.toNat)).getD k 0) ((t.data.toList.map (·.deltaFindState.toInt)).getD k 0)
    have get1 : ∀ t : Slice symbolTransform, k < t.data.size → (t.data.toList.map (·.deltaNbBits.toNat)).getD k 0 = (t.data[k]!).deltaNbBits.toNat := fun t h => by simp [List.getD_eq_getElem?_getD, h]
    have get2 : ∀ t : Slice symbolTransform, k < t.data.size → (t.data.toList.map (·.deltaFindState.toInt)).getD k 0 = (t.data[k]!).deltaFindState.toInt := fun t h => by simp [List.getD_eq_getElem?_getD, h]
    rw [get1 t (by omega), get2 t (by omega), e]
    by_cases c : k = i.toInt.toNat
    · rw [ite_eq_left c, c, ← hx]; exact h
    · rw [ite_eq_right c, ← get1 _ (by omega), ← get2 _ (by omega)]; exact g2 k (by omega) hk'
/-- The total is the size of the table. -/
theorem entries_all {d : fseEncoder} {i : Int64} {n : Int16} (v : valid d) (g : entries d i n) (hi : i.toInt.toNat = d.symbolLen.toNat) : n.toInt = 2 ^ d.actualTableLog.toNat := by
  rw [g.pr.1, hi, ← v.nums.2.2.2.2.2, Zstd.Fse.Valid.first_all (show Zstd.Fse.Valid d.actualTableLog.toNat (pr d) from v.2.2)]; simp
/-- **The tables encode for the decoding table of RFC 8878.** -/
theorem encodes_of {d : fseEncoder} {i : Int64} {n : Int16} (v : valid d) (f : filed d) (g : entries d i n) (hi : i.toInt.toNat = d.symbolLen.toNat) : encodes d :=
  Zstd.Enc.for_of (show Zstd.Fse.Valid d.actualTableLog.toNat (pr d) from v.2.2) (fun u hu => f u hu) fun k hk h0 => by
    have := g.pr.2 k (by rw [hi, ← v.nums.2.2.2.2.2]; exact hk) h0
    exact this

theorem valid_same {d : fseEncoder} (v : valid d) : ∀ ⦃e : fseEncoder⦄, same d e → valid e := fun _ h => h.valid v
theorem same_size {α : Type} {n : Nat} {a : α} {h : (List.replicate n a).length < 2 ^ 63} : (Slice.ofList (List.replicate n a) h).data.size = n := by simp [Slice.ofList]
theorem UInt16.pred_nat (x : UInt16) : (x - 1).toNat = (65535 + x.toNat) % 65536 := by rw [UInt16.toNat_sub]; rfl
theorem sums.size {d : fseEncoder} {a : Slice Int16} {i : Int64} (g : sums d a i) : a.data.size = 256 := g.1
theorem placed.size {d : fseEncoder} {a : Slice Int16} {i : Int64} (g : placed d a i) : a.data.size = 256 := g.1
theorem sized.size {d : fseEncoder} (g : sized d) : d.ct.tableSymbol.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.stateTable.data.size = 2 ^ d.actualTableLog.toNat ∧ d.ct.symbolTT.data.size = 256 := g
theorem same_ct {d e : fseEncoder} {c : cTable} (h : same d e) : same d { e with ct := c } := h
theorem same_zero {d e : fseEncoder} {b : Bool} (h : same d e) : same d { e with zeroBits := b } := h
theorem sized_zero {e : fseEncoder} {b : Bool} (h : sized e) : sized { e with zeroBits := b } := h
theorem sized_symbol {e : fseEncoder} {t : Slice UInt8} (h : sized e) (l : t.data.size = e.ct.tableSymbol.data.size) : sized { e with ct := { e.ct with tableSymbol := t } } := ⟨l.trans h.1, h.2.1, h.2.2⟩
theorem sized_state {e : fseEncoder} {t : Slice UInt16} (h : sized e) (l : t.data.size = e.ct.stateTable.data.size) : sized { e with ct := { e.ct with stateTable := t } } := ⟨h.1, l.trans h.2.1, h.2.2⟩
theorem sized_tt {e : fseEncoder} {t : Slice symbolTransform} (h : sized e) (l : t.data.size = e.ct.symbolTT.data.size) : sized { e with ct := { e.ct with symbolTT := t } } := ⟨h.1, h.2.1, l.trans h.2.2⟩
theorem filed_tt {e : fseEncoder} {t : Slice symbolTransform} (h : filed e) : filed { e with ct := { e.ct with symbolTT := t } } := h
theorem spread_state {e : fseEncoder} {t : Slice UInt16} (h : spread e) : spread { e with ct := { e.ct with stateTable := t } } := h
theorem going_zero {e : fseEncoder} {b : Bool} {i : Int64} {r : Int16} {h p : UInt32} (g : going e i r h p) : going { e with zeroBits := b } i r h p := g
theorem free_zero {e : fseEncoder} {b : Bool} {i : Int64} {r : Int16} {p : UInt32} (g : free e i r p) : free { e with zeroBits := b } i r p := g
/-- What `head` gives. -/
theorem head_get {d e : fseEncoder} {a : Slice Int16} {n : UInt16} {i : Nat} (v : valid d) (q : same d e) (h : begins d.norm a) (l : (a.data.size : Int) = n.toNat) (hn : n.toNat ≤ d.symbolLen.toNat) (hi : i < n.toNat) :
    (a.data[i]!).toInt = (pr e).getD i 0 := by
  obtain ⟨q1, q2, q3⟩ := q
  rw [show pr e = pr d by unfold pr; rw [q1, q3], pr_get v (by omega), h i (by omega)]
/-- The symbol of cell `u`. -/
theorem spread_get {d e : fseEncoder} {u : Nat} (z : sized d) (q : same d e) (h : spread d) (hu : u < 2 ^ d.actualTableLog.toNat) : (d.ct.tableSymbol.data[u]!).toNat = symbol (2 ^ e.actualTableLog.toNat) (pr e) u := by
  obtain ⟨q1, q2, q3⟩ := q
  rw [show pr e = pr d by unfold pr; rw [q1, q3], q2, ← get_nat (by rw [z.1]; exact hu)]; exact h u hu
theorem same_of {d e f : fseEncoder} (h : same d e) (k : same d f) : same e f := ⟨k.1.trans h.1.symm, k.2.1.trans h.2.1.symm, k.2.2.trans h.2.2.symm⟩

/-! ### The small functions -/
theorem tab8 : ∀ i : Fin 256, i.val ≠ 0 → (Go2Lean.Bits.len8tab.data[i.val]!).toNat = Nat.log2 i.val + 1 := by decide +kernel
theorem shr32 (v : UInt32) : (v >>> 8).toNat = v.toNat / 256 := by rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
theorem convi_32 {x : Int64} (h0 : 0 ≤ x.toInt) (h : x.toInt < 65536) : (conv x : UInt32).toNat = x.toInt.toNat := by
  simp only [conv, GoInteger.toGoInt, GoInteger.ofGoInt, UInt32.ofInt]
  generalize x.toInt = z at *
  simp; omega
theorem log_low {v : UInt32} (h0 : ¬ (v.toNat : Int) = 0) (h : ¬ 256 ≤ v) : logOf v (conv ((0 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv v : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  have h : v.toNat < 256 := by rw [UInt32.le_iff_toNat_le] at h; exact Nat.lt_of_not_le h
  have t := tab8 ⟨v.toNat, h⟩ (by dsimp only; omega)
  dsimp only at t
  have g := Nat.log2_lt (n := v.toNat) (k := 8) (by omega) |>.2 h
  show UInt32.toNat _ = _
  rw [idx32 h, Int.toNat_natCast]
  generalize Go2Lean.Bits.len8tab.data[v.toNat]! = w at *
  have e : ((0 : Int64) + conv w - 1).toInt = w.toNat - 1 := by
    have z : Int64.toInt 0 = 0 := rfl; have o : Int64.toInt 1 = 1 := rfl
    have a : ((0 : Int64) + conv w).toInt = w.toNat := by rw [add_ok, conv8_i, z] <;> (try rw [conv8_i]) <;> omega
    rw [sub_ok, a, o]; rw [a, o]; omega
  rw [convi_32 (by omega) (by omega), e]; omega
theorem log_high {v : UInt32} (hv : v < 65536) (h : 256 ≤ v) : logOf v (conv ((0 : Int64) + (8 : Int64) + conv (Go2Lean.Bits.len8tab.data[(conv (conv (v >>> 8) : UInt8) : Int64).toInt.toNat]!) - 1)) := by
  have h : 256 ≤ v.toNat := UInt32.le_iff_toNat_le.1 h
  have hv : v.toNat < 65536 := UInt32.lt_iff_toNat_lt.1 hv
  have s := shr32 v
  have t := tab8 ⟨v.toNat / 256, by omega⟩ (by dsimp only; omega)
  dsimp only at t
  have g := Nat.log2_lt (n := v.toNat / 256) (k := 8) (by omega) |>.2 (by omega)
  have l : Nat.log2 v.toNat = Nat.log2 (v.toNat / 256) + 8 := by
    obtain ⟨a, b⟩ := (Nat.log2_eq_iff (n := v.toNat / 256) (k := (v.toNat / 256).log2) (by omega)).1 rfl
    refine (Nat.log2_eq_iff (by omega)).2 ⟨?_, ?_⟩
    · rw [Nat.pow_add]; omega
    · rw [show (v.toNat / 256).log2 + 8 + 1 = (v.toNat / 256).log2 + 1 + 8 by omega, Nat.pow_add]; omega
  show UInt32.toNat _ = _
  rw [idx32 (by omega), Int.toNat_natCast, s, l]
  generalize Go2Lean.Bits.len8tab.data[v.toNat / 256]! = w at *
  have e : ((0 : Int64) + 8 + conv w - 1).toInt = w.toNat + 7 := by
    have z : ((0 : Int64) + 8).toInt = 8 := rfl; have o : Int64.toInt 1 = 1 := rfl
    have a : ((0 : Int64) + 8 + conv w).toInt = w.toNat + 8 := by rw [add_ok, conv8_i, z] <;> (try rw [conv8_i, z]) <;> omega
    rw [sub_ok, a, o] <;> (try rw [a, o]) <;> omega
  rw [convi_32 (by omega) (by omega), e]; omega
theorem steps_of {t : UInt32} (h : (t.toNat : Int) ≤ 512) : steps t (t >>> 1 + t >>> 3 + 3) := by
  show UInt32.toNat _ = _
  have a : (t >>> 1).toNat = t.toNat / 2 := by rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  have b : (t >>> 3).toNat = t.toNat / 8 := by rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow ..
  rw [UInt32.toNat_add, UInt32.toNat_add, a, b, show (3 : UInt32).toNat = 3 from rfl]; unfold step; omega
theorem shift_int {x : UInt8} (h : (x.toNat : Int) ≤ 9) : (if x.toNat < 64 then (1 : Int64) <<< Int64.ofNat x.toNat else 0).toInt = ((2 ^ x.toNat : Nat) : Int) := by
  have k : ∀ n : Fin 10, (if n.val < 64 then (1 : Int64) <<< Int64.ofNat n.val else 0).toInt = ((2 ^ n.val : Nat) : Int) := by decide +kernel
  exact k ⟨x.toNat, by omega⟩
theorem sized_of {d : fseEncoder} {a : Slice UInt8} {b : Slice UInt16} {c : Slice symbolTransform} (h : (d.actualTableLog.toNat : Int) ≤ 9)
    (ha : (a.data.size : Int) = (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt)
    (hb : (b.data.size : Int) = (if d.actualTableLog.toNat < 64 then (1 : Int64) <<< Int64.ofNat d.actualTableLog.toNat else 0).toInt) (hc : (c.data.size : Int) = Int64.toInt 256) :
    sized { d with ct := { tableSymbol := a, stateTable := b, symbolTT := c } } := by
  rw [shift_int h] at ha hb
  exact ⟨Int.ofNat.inj ha, Int.ofNat.inj hb, Int.ofNat.inj hc⟩
end encgo
