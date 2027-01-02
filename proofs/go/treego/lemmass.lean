import treego.nodes
import Bridge.TreeState
/-! What `huffSort` needs: the steps of `Bridge/SortFacts.lean` in Go's numbers. -/
open Go2Lean Bridge Zstd.Written
namespace treego
variable {d e v : Scratch} {i n : Int64} {x : Slice UInt32} {k k' : Slice rankPos} {a b : Slice UInt64} {r pos : UInt32} {c prev w : UInt64} {base : UInt32}
theorem asked.nums (h : asked d) : d.count.data.size = 256 ∧ 2 ≤ d.symbolLen.toNat ∧ d.symbolLen.toNat ≤ 256 := ⟨h.1, h.2.1, h.2.2.1⟩
theorem asked.to (h : asked d) (g : kept d e) : asked e := by unfold asked; rw [g.1, g.2.1, g.2.2.1]; exact h
theorem asked.le (h : asked d) {j : Nat} (hj : j < d.symbolLen.toNat) : hist d.count j ≤ 2 ^ 19 - 2 := Nat.le_trans (upto_single hj) h.2.2.2.2.2.1
theorem kept.refl : kept d d := ⟨rfl, rfl, rfl, rfl⟩
theorem kept.nodes (g : kept d v) : kept d { v with nodes := a } := g
theorem count_256 (h : asked d) : (d.count.data.size : Int) = 256 := by have := h.nums; omega
theorem len_256 (h : asked d) : (d.symbolLen.toNat : Int) ≤ 256 := by have := h.nums; omega
theorem and31 (y : UInt32) : (y &&& 31).toNat = y.toNat % 32 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
theorem and511 (y : UInt32) : (y &&& 511).toNat = y.toNat % 512 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 9
theorem at31 (y : UInt32) : (conv (y &&& 31) : Int64).toInt = (y.toNat % 32 : Nat) := by rw [conv32_i, and31]
theorem at511 (y : UInt32) : (conv (y &&& 511) : Int64).toInt = (y.toNat % 512 : Nat) := by rw [conv32_i, and511]
theorem at_pos (y : UInt32) : 0 ≤ (conv y : Int64).toInt := by rw [conv32_i]; exact Int.natCast_nonneg _
theorem at31_lt {m : Nat} (y : UInt32) (h : m = 32) : (conv (y &&& 31) : Int64).toInt < m := by rw [at31]; omega
theorem at511_lt {m : Nat} (y : UInt32) (h : m = 512) : (conv (y &&& 511) : Int64).toInt < m := by rw [at511]; omega
theorem tallied.size (h : tallied d k i) : k.data.size = 32 := h.1
theorem summed.size (h : summed d k i) : k.data.size = 32 := h.1
theorem copied.size (h : copied d k i) : k.data.size = 32 := h.1
theorem sorting.size (h : sorting d k i) : k.data.size = 32 ∧ d.nodes.data.size = 512 := by have := Buckets.size h; simpa using this
theorem moving.size {y z : UInt32} (h : moving d k i y r z c) : k.data.size = 32 ∧ d.nodes.data.size = 512 := by obtain ⟨_, _, a, b, _⟩ := h; exact ⟨by simpa using a, b⟩
theorem kv (k : Slice rankPos) (q : Nat) : (k.data.toList.map fun p : rankPos => (p.base.toNat, p.current.toNat)).getD q (0, 0) = ((k.data[q]!).base.toNat, (k.data[q]!).current.toNat) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, getElem!_def]
  cases k.data[q]? <;> rfl
theorem next32 {y : UInt32} (h : y.toNat < 65536) : (y + 1).toNat = y.toNat + 1 := by rw [UInt32.toNat_add]; show (_ + 1) % 2 ^ 32 = _; omega
theorem prev32 {y : UInt32} (h : 0 < y.toNat) : (y - 1).toNat = y.toNat - 1 := by
  rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (show (1 : UInt32).toNat ≤ y.toNat from h))]; rfl
theorem pred_int (h : 0 < n) : (n - 1).toInt = n.toInt - 1 := by
  rw [Int64.lt_iff_toInt_lt] at h; have := n.toInt_lt; have o : (1 : Int64).toInt = 1 := rfl; have z : (0 : Int64).toInt = 0 := rfl
  rw [Int64.toInt_sub, o, Int.bmod_eq_of_le] <;> omega
/-- The symbol of a round, and its count. -/
theorem sym_at (h : asked d) (hn : (x.data.size : Int) = d.symbolLen.toNat) (ht : tells d.count x) (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt) :
    i.toInt.toNat < d.symbolLen.toNat ∧ (x.data[i.toInt.toNat]!).toNat = hist d.count i.toInt.toNat ∧ (i + 1).toInt.toNat = i.toInt.toNat + 1 ∧ hist d.count i.toInt.toNat ≤ 2 ^ 19 - 2 := by
  have u := encgo.up_int hi h0
  have l : i.toInt.toNat < x.data.size := by omega
  exact ⟨by omega, by rw [ht _ l], by omega, h.le (by omega)⟩
theorem sym_in (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt) : i.toInt < x.data.size := by have := encgo.up_int hi h0; omega
theorem sym_end (h : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = d.symbolLen.toNat) : i.toInt.toNat = d.symbolLen.toNat := by
  rw [Int64.lt_iff_toInt_lt] at h; omega
/-- The bucket of the symbol, as Go has it. -/
theorem log_sym (h : asked d) (hn : (x.data.size : Int) = d.symbolLen.toNat) (ht : tells d.count x) (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt)
    (g : isLog (x.data[i.toInt.toNat]! + 1) r) : r.toNat = bucket (hist d.count i.toInt.toNat) ∧ r.toNat < 19 := by
  obtain ⟨-, b, -, le⟩ := sym_at h hn ht hi h0 hl
  have g : r.toNat = Nat.log2 _ := g
  have o : (x.data[i.toInt.toNat]! + 1).toNat = hist d.count i.toInt.toNat + 1 := by rw [UInt32.toNat_add, b]; show (_ + 1) % 2 ^ 32 = _; omega
  rw [o] at g
  exact ⟨g, by rw [g]; exact bucket_lt le⟩
theorem no_zero (h : asked d) (hn : (x.data.size : Int) = d.symbolLen.toNat) (ht : tells d.count x) (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt) : ¬ ((x.data[i.toInt.toNat]! + 1).toNat : Int) = 0 := by
  obtain ⟨-, b, -, le⟩ := sym_at h hn ht hi h0 hl
  rw [UInt32.toNat_add, b]; show ¬ (((_ + 1) % 2 ^ 32 : Nat) : Int) = 0; omega
theorem tallied_start {hs} : tallied d (Slice.ofList (List.replicate 32 { }) hs) 0 := by
  refine ⟨rfl, fun q hq => ?_⟩
  have : (Slice.ofList (List.replicate 32 ({ } : rankPos)) hs).data[q]! = { } := by
    show (List.replicate 32 ({ } : rankPos)).toArray[q]! = _
    rw [getElem!_def, List.getElem?_toArray, List.getElem?_replicate, ite_eq_left hq]
  rw [this]; exact ⟨rfl, rfl⟩
theorem tallied_next (h : asked d) (hn : (x.data.size : Int) = d.symbolLen.toNat) (ht : tells d.count x) (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt)
    (g : isLog (x.data[i.toInt.toNat]! + 1) r) (t : tallied { d with nodes := a } k i) (hs : k'.data.size = k.data.size)
    (hk : ∀ q : Nat, k'.data[q]! = if q = (conv (r &&& 31) : Int64).toInt.toNat then { base := k.data[(conv (r &&& 31) : Int64).toInt.toNat]!.base + 1, current := k.data[(conv (r &&& 31) : Int64).toInt.toNat]!.current } else k.data[q]!) :
    tallied { d with nodes := a } k' (i + 1) := by
  obtain ⟨j, -, nx, -⟩ := sym_at h hn ht hi h0 hl
  obtain ⟨b, lt⟩ := log_sym h hn ht hi h0 hl g
  have N := h.nums
  refine ⟨hs.trans t.1, fun q hq => ?_⟩
  have T : _ ∧ _ := t.2 q hq
  have T1 : (k.data[q]!).base.toNat = inside (hist d.count) q i.toInt.toNat := T.1
  have le : inside (hist d.count) q i.toInt.toNat ≤ i.toInt.toNat * 1 := upto_le fun j _ => by show (if _ then _ else _) ≤ 1; split <;> omega
  rw [hk, at31, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega), nx]
  show UInt32.toNat _ = inside (hist d.count) q (i.toInt.toNat + 1) ∧ _
  rw [inside_succ]
  by_cases c : q = r.toNat
  · subst c; rw [ite_eq_left rfl, ite_eq_left b.symm]; exact ⟨by rw [next32 (by omega), T1], T.2⟩
  · rw [ite_eq_right c, ite_eq_right (by omega)]; exact ⟨T1, T.2⟩
theorem top_bucket (h : asked d) (m : Nat) (l : m ≤ d.symbolLen.toNat) (q : Nat) (hq : 19 ≤ q) : above (hist d.count) q m = 0 ∧ inside (hist d.count) q m = 0 :=
  ⟨above_top fun j hj => Nat.lt_of_lt_of_le (bucket_lt (h.le (by omega))) hq, upto_zero fun j hj => ite_eq_right (by have := bucket_lt (h.le (j := j) (by omega)); omega)⟩
theorem summed_start (h : asked d) (he : i.toInt.toNat = d.symbolLen.toNat) (t : tallied { d with nodes := a } k i) : summed { d with nodes := a } k 19 := by
  refine ⟨t.1, by decide, fun q hq => ?_⟩
  have T := t.2 q hq; rw [he] at T
  refine ⟨fun l => ?_, T.2⟩
  have z := top_bucket h _ (Nat.le_refl _) q
  show _ = if ((19 : Int64)).toInt ≤ (q : Int) then above (hist d.count) q d.symbolLen.toNat else inside (hist d.count) q d.symbolLen.toNat
  rw [show (19 : Int64).toInt = 19 from rfl]
  by_cases c : 19 ≤ q
  · rw [ite_eq_left (by omega), (z c).1]; exact T.1.trans (z c).2
  · rw [ite_eq_right (by omega)]; exact T.1
theorem summed_next (h : asked d) (hi : 0 < n) (t : summed { d with nodes := a } k n) (hs : k'.data.size = k.data.size)
    (hk : ∀ q : Nat, k'.data[q]! = if q = (n - 1).toInt.toNat then { base := k.data[(n - 1).toInt.toNat]!.base + k.data[n.toInt.toNat]!.base, current := k.data[(n - 1).toInt.toNat]!.current } else k.data[q]!) :
    summed { d with nodes := a } k' (n - 1) := by
  have p := pred_int hi
  rw [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl] at hi
  have N := h.nums; have t2 : n.toInt ≤ 19 := t.2.1
  refine ⟨hs.trans t.1, by omega, fun q hq => ?_⟩
  have T := t.2.2 q hq
  rw [hk]
  by_cases c : q = (n - 1).toInt.toNat
  · rw [ite_eq_left c, ← c]
    refine ⟨fun l => ?_, T.2⟩
    have T1 : (k.data[q]!).base.toNat = _ := T.1 l
    have T2 : (k.data[n.toInt.toNat]!).base.toNat = _ := (t.2.2 n.toInt.toNat (by omega)).1 (by omega)
    have nx := above_next (h := hist d.count) (r := q) (n := d.symbolLen.toNat)
    have le := above_anti (h := hist d.count) (n := d.symbolLen.toNat) (Nat.zero_le q); rw [above_zero] at le
    rw [ite_eq_right (by omega)] at T1; rw [ite_eq_left (by omega)] at T2
    show ((k.data[q]!).base + _).toNat = if _ then above (hist d.count) q d.symbolLen.toNat else _
    rw [ite_eq_left (by omega), nx, UInt32.toNat_add, T1, T2, show n.toInt.toNat = q + 1 by omega]
    show (inside (hist d.count) q d.symbolLen.toNat + above (hist d.count) (q + 1) d.symbolLen.toNat) % 2 ^ 32 = _
    omega
  · rw [ite_eq_right c]
    refine ⟨fun l => ?_, T.2⟩
    have T1 := T.1 l
    by_cases g : n.toInt ≤ (q : Int)
    · rw [ite_eq_left g] at T1; rw [ite_eq_left (by omega)]; exact T1
    · rw [ite_eq_right g] at T1; rw [ite_eq_right (by omega)]; exact T1
theorem copied_start (h0 : 0 ≤ n.toInt) (hi : ¬ 0 < n) (t : summed d k n) : copied d k 0 := by
  rw [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl] at hi
  refine ⟨t.1, fun q hq => ?_⟩
  have T := t.2.2 q (by omega); have T1 := T.1 hq
  rw [ite_eq_left (by omega)] at T1
  exact ⟨T1, by rw [ite_eq_right (by show ¬ (q : Int) < 0; omega)]; exact T.2⟩
theorem copied_next (h0 : 0 ≤ n.toInt) (hi : n < 19) (t : copied d k n) (hs : k'.data.size = k.data.size)
    (hk : ∀ q : Nat, k'.data[q]! = if q = n.toInt.toNat then { base := k.data[n.toInt.toNat]!.base, current := k.data[n.toInt.toNat]!.base } else k.data[q]!) : copied d k' (n + 1) := by
  have u := encgo.up_int hi h0
  refine ⟨hs.trans t.1, fun q hq => ?_⟩
  have T := t.2 q hq
  rw [hk]
  by_cases c : q = n.toInt.toNat
  · rw [ite_eq_left c, ← c, ite_eq_left (by omega)]; exact ⟨T.1, T.1⟩
  · rw [ite_eq_right c]
    refine ⟨T.1, T.2.trans ?_⟩
    by_cases g : (q : Int) < n.toInt
    · rw [ite_eq_left g, ite_eq_left (by omega)]
    · rw [ite_eq_right g, ite_eq_right (by omega)]
theorem sorting_start (h : asked d) (ha : (a.data.size : Int) = 512) (h1 : n.toInt ≤ (19 : Int64).toInt) (hi : ¬ n < 19) (t : copied { d with nodes := a } k n) : sorting { d with nodes := a } k 0 := by
  rw [Int64.lt_iff_toInt_lt, show (19 : Int64).toInt = 19 from rfl] at hi; rw [show (19 : Int64).toInt = 19 from rfl] at h1
  refine ⟨⟨by simpa using t.1, Int.ofNat.inj ha⟩, fun q hq => by rw [kv]; exact (t.2 q hq).1, Sorting.start fun q h1 hq => ?_⟩
  show Prod.snd _ = _
  rw [kv]; refine (t.2 q hq).2.trans ?_
  by_cases c : (q : Int) < n.toInt
  · rw [ite_eq_left c]
  · rw [ite_eq_right c]; exact (top_bucket h _ (Nat.le_refl _) q (by omega)).1.symm
theorem sorted_of (h : asked d) (g : kept d e) (he : n.toInt.toNat = d.symbolLen.toNat) (t : sorting e k n) : sorted e := by
  refine ⟨t.size.2, ?_⟩
  have s := t.sorting
  rw [he, ← g.2.1] at s
  exact s.done fun j hj => (h.to g).le hj
/-! ### Insertion in a bucket -/
theorem moving_start (h : asked d) (g0 : kept d e) (hn : (x.data.size : Int) = d.symbolLen.toNat) (ht : tells d.count x) (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt)
    (g : isLog (x.data[i.toInt.toNat]! + 1) r) (t : sorting e k i) (hs : k'.data.size = k.data.size)
    (hk : ∀ q : Nat, k'.data[q]! = if q = (conv (r + 1 &&& 31) : Int64).toInt.toNat then
      { base := k.data[(conv (r + 1 &&& 31) : Int64).toInt.toNat]!.base, current := k.data[(conv (r + 1 &&& 31) : Int64).toInt.toNat]!.current + 1 } else k.data[q]!) :
    moving e k' i (x.data[i.toInt.toNat]!) (r + 1 &&& 31) (k.data[(conv (r + 1 &&& 31) : Int64).toInt.toNat]!.current)
      (e.nodes.data[(conv (k.data[(conv (r + 1 &&& 31) : Int64).toInt.toNat]!.current - 1 &&& 511) : Int64).toInt.toNat]!) := by
  obtain ⟨j, hc, -, -⟩ := sym_at h hn ht hi h0 hl
  obtain ⟨b, lt⟩ := log_sym h hn ht hi h0 hl g
  have N := h.nums
  have r1 : (r + 1 &&& 31).toNat = r.toNat + 1 := by rw [and31, next32 (by omega)]; omega
  have ix : (conv (r + 1 &&& 31) : Int64).toInt.toNat = r.toNat + 1 := by rw [conv32_i, r1]; rfl
  rw [ix] at hk ⊢
  obtain ⟨⟨s1, s2⟩, ba, S⟩ := t
  rw [g0.1, g0.2.1] at ba S
  have cu : (k.data[r.toNat + 1]!).current.toNat = _ := (congrArg Prod.snd (kv k (r.toNat + 1))).symm
  have rm := S.room j (by omega)
  rw [← b] at rm
  have rm : (k.data[r.toNat + 1]!).current.toNat < above (hist d.count) r.toNat d.symbolLen.toNat := by rw [cu]; exact rm
  have le := above_anti (h := hist d.count) (n := d.symbolLen.toNat) (Nat.zero_le r.toNat); rw [above_zero] at le
  have lo : above (hist d.count) (r.toNat + 1) d.symbolLen.toNat ≤ (k.data[r.toNat + 1]!).current.toNat := by rw [cu, S.cur _ (by omega) (by omega)]; exact Nat.le_add_right _ _
  unfold moving Moving
  rw [g0.1, g0.2.1]
  refine ⟨fun y => e.nodes.data[y]!, fun q => ((k.data.toList.map fun p : rankPos => (p.base.toNat, p.current.toNat)).getD q (0, 0)).2, by simpa [hs] using s1, s2, fun q hq => ?_, S, j, hc, by rw [r1, b], by omega,
    ?_, fun q hq => ?_, by rw [r1]; exact lo, by rw [r1, cu]; exact Nat.le_refl _, fun y l l' => ?_, fun y _ => rfl, fun y l l' => ?_, fun l => ?_⟩
  · rw [← ba q hq, kv, kv, hk]; by_cases c : q = r.toNat + 1
    · rw [ite_eq_left c, c]
    · rw [ite_eq_right c]
  · show Prod.snd _ = Prod.snd _ + 1; rw [r1, kv, kv, hk, ite_eq_left rfl]; exact next32 (by omega)
  · rw [r1] at hq; show Prod.snd _ = Prod.snd _; rw [kv, kv, hk, ite_eq_right hq]
  · dsimp only at l'; rw [r1, ← cu] at l'; omega
  · dsimp only at l'; rw [r1, ← cu] at l'; omega
  · rw [at511, prev32 l, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
theorem moving.nums {y : UInt32} (h : asked d) (g0 : kept d v) (t : moving v k' i y r pos prev) : pos.toNat < 256 ∧ (conv r : Int64).toInt.toNat = r.toNat ∧ (k'.data[r.toNat]!).base.toNat ≤ pos.toNat ∧ r.toNat ≤ 19 := by
  obtain ⟨b, cu, -, -, ba, S, il, hc, hr, h19, -, -, lo, hi, -⟩ := t
  rw [g0.1, g0.2.1] at ba S lo; rw [g0.2.1] at il; rw [g0.1] at hr
  have N := h.nums
  have rm := S.room il (by omega)
  rw [← hr] at rm
  have le := above_anti (h := hist d.count) (n := d.symbolLen.toNat) (Nat.zero_le (bucket (hist d.count i.toInt.toNat))); rw [above_zero] at le
  have B := ba r.toNat h19; rw [kv] at B
  exact ⟨by omega, by rw [conv32_i]; rfl, by rw [show (k'.data[r.toNat]!).base.toNat = _ from B]; exact lo, h19⟩
theorem pos_at {y : UInt32} (h : asked d) (g0 : kept d v) (t : moving v k' i y r pos prev) : (conv (pos &&& 511) : Int64).toInt.toNat = pos.toNat := by
  have := (t.nums h g0).1; rw [at511, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
theorem moving_next {y : UInt32} (h : asked d) (g0 : kept d v) (t : moving v k' i y r pos prev) (hb : (k'.data[(conv r : Int64).toInt.toNat]!).base < pos) (c2 : (conv prev : UInt32) < y)
    (sz : a.data.size = v.nodes.data.size) (ha : ∀ q : Nat, a.data[q]! = if q = (conv (pos &&& 511) : Int64).toInt.toNat then prev else v.nodes.data[q]!) :
    moving { v with nodes := a } k' i y r (pos - 1) (a.data[(conv (pos - 1 - 1 &&& 511) : Int64).toInt.toNat]!) := by
  obtain ⟨n1, n2, n3, n4⟩ := t.nums h g0
  rw [n2, UInt32.lt_iff_toNat_lt] at hb
  rw [pos_at h g0 t] at ha
  obtain ⟨b, cu, s1, s2, ba, S, il, hc, hr, h19, k1, k2, lo, hi, up, rest, less, pv⟩ := t
  have p1 := prev32 (y := pos) (by omega)
  have pv := pv (by omega)
  have B := ba r.toNat h19; rw [kv] at B
  rw [UInt32.lt_iff_toNat_lt, get_count] at c2
  refine ⟨b, cu, s1, sz.trans s2, ba, S, il, hc, hr, h19, k1, k2, ?_, by omega, fun q l l' => ?_, fun q l => ?_, fun q l l' => ?_, fun l => ?_⟩
  · rw [p1]; have : (k'.data[r.toNat]!).base.toNat = _ := B; exact Nat.le_sub_one_of_lt (this ▸ hb)
  · rw [ha]; by_cases c : q = pos.toNat
    · rw [ite_eq_left c, c, pv]
    · rw [ite_eq_right c]; exact up q (by omega) l'
  · rw [ha, ite_eq_right (by omega)]; exact rest q (by omega)
  · by_cases c : q = pos.toNat - 1
    · rw [c, ← pv]; exact hc ▸ c2
    · exact less q (by omega) l'
  · have p2 := prev32 l
    rw [at511, p2, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega), ha, ite_eq_right (by omega)]; exact rest _ (by omega)
theorem sorting_next {y : UInt32} (h : asked d) (g0 : kept d v) (hn : (x.data.size : Int) = d.symbolLen.toNat) (hi : i < x.len) (h0 : 0 ≤ i.toInt) (hl : (x.data.size : Int) = x.len.toInt)
    (t : moving v k' i y r pos prev) (stop : ¬ ((k'.data[(conv r : Int64).toInt.toNat]!).base < pos ∧ (conv prev : UInt32) < y)) (nd : isNode w y (conv i))
    (sz : a.data.size = v.nodes.data.size) (ha : ∀ q : Nat, a.data[q]! = if q = (conv (pos &&& 511) : Int64).toInt.toNat then w else v.nodes.data[q]!) : sorting { v with nodes := a } k' (i + 1) := by
  obtain ⟨n1, n2, n3, n4⟩ := t.nums h g0
  have N := h.nums
  have u := encgo.up_int hi h0
  rw [n2, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, get_count] at stop
  rw [pos_at h g0 t] at ha
  obtain ⟨b, cu, s1, s2, ba, S, il, hc, hr, h19, k1, k2, lo, hi', up, rest, less, pv⟩ := t
  have B := ba r.toNat h19; rw [kv] at B
  have B : (k'.data[r.toNat]!).base.toNat = _ := B
  have il' : i.toInt.toNat < 256 := by have := g0.2.1; rw [this] at il; omega
  refine ⟨⟨s1, sz.trans s2⟩, ba, ?_⟩
  rw [show (i + 1).toInt.toNat = i.toInt.toNat + 1 by omega]
  refine S.step il hr h19 lo hi' less ?_ ?_ (fun q l l' => ?_) (fun q l => ?_) k1 k2
  · by_cases g : (k'.data[r.toNat]!).base.toNat < pos.toNat
    · refine .inr ?_
      show _ ≤ nCount (b (pos.toNat - 1)); rw [← pv (by omega), ← hc]; exact Nat.not_lt.1 fun l => stop ⟨g, l⟩
    · exact .inl (by omega)
  · show nCount (a.data[pos.toNat]!) = _ ∧ nSym (a.data[pos.toNat]!) = _
    rw [ha, ite_eq_left rfl]
    exact ⟨nd.1.trans hc, nd.2.trans (by rw [convi_8 h0 (by omega)])⟩
  · show nCount (a.data[q]!) = _ ∧ nSym (a.data[q]!) = _
    rw [ha, ite_eq_right (by omega), up q l l']; exact ⟨rfl, rfl⟩
  · by_cases c : q = pos.toNat
    · omega
    · show nCount (a.data[q]!) = _ ∧ nSym (a.data[q]!) = _
      rw [ha, ite_eq_right c, rest q l]; exact ⟨rfl, rfl⟩
/-! ### The conditions, in the form that they have -/
theorem n512 (h : (a.data.size : Int) = (512 : Int64).toInt) : (a.data.size : Int) = 512 := h
theorem summed_from (t : tallied { d with nodes := a } k i) (h : asked d) (e : ¬ i < x.len) (h1 : i.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = d.symbolLen.toNat) :
    summed { d with nodes := a } k 19 := summed_start h (sym_end e h1 h2 hn) t
theorem sorted_from (t : sorting e k n) (h : asked d) (g : kept d e) (l : ¬ n < x.len) (h1 : n.toInt ≤ x.len.toInt) (h2 : (x.data.size : Int) = x.len.toInt) (hn : (x.data.size : Int) = d.symbolLen.toNat) :
    sorted e := sorted_of h g (sym_end l h1 h2 hn) t
theorem pos_less (h : base < pos) : (((pos - 1).toNat : Int)).toNat < ((pos.toNat : Int)).toNat := by
  rw [UInt32.lt_iff_toNat_lt] at h; have := prev32 (y := pos) (by omega); omega
theorem down_low (h : 0 < n) : 0 ≤ (n - 1).toInt := by have := pred_int h; rw [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl] at h; omega
theorem down_less (h : 0 < n) : (n - 1).toInt.toNat < n.toInt.toNat := by have := pred_int h; rw [Int64.lt_iff_toInt_lt, show (0 : Int64).toInt = 0 from rfl] at h; omega
theorem down_high (t : summed d k n) (h : 0 < n) : (n - 1).toInt < k.data.size := by have := pred_int h; have := t.1; have : n.toInt ≤ 19 := t.2.1; omega
theorem at_high (t : summed d k n) : n.toInt < k.data.size := by have := t.1; have : n.toInt ≤ 19 := t.2.1; omega
theorem to_high (t : copied d k n) (h : n < 19) : n.toInt < k.data.size := by have := t.1; rw [Int64.lt_iff_toInt_lt, show (19 : Int64).toInt = 19 from rfl] at h; omega
end treego
