import Zstd.Spec.Fse
/-! Facts about the table of `Zstd.Spec.Fse`, in the order in which the code builds it. No code is here. -/
namespace Zstd.Fse
/-- `lows` and `others` of the first `i` symbols. -/
def lowsTo (c : List Int) (i : Nat) : List Nat := (List.range i).filter fun s => c.getD s 0 = -1
def othersTo (c : List Int) (i : Nat) : List Nat := (List.range i).flatMap fun s => List.replicate (c.getD s 0).toNat s
theorem lowsTo_succ (c : List Int) (i : Nat) : lowsTo c (i + 1) = lowsTo c i ++ if c.getD i 0 = -1 then [i] else [] := by
  simp only [lowsTo, List.range_succ, List.filter_append]; congr 1; split <;> rename_i h
  · exact List.filter_cons_of_pos (decide_eq_true h)
  · exact List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h)
theorem othersTo_succ (c : List Int) (i : Nat) : othersTo c (i + 1) = othersTo c i ++ List.replicate (c.getD i 0).toNat i := by
  simp [othersTo, List.range_succ, List.flatMap_append]
theorem lowsTo_pre {c : List Int} {i k : Nat} (h : i ≤ k) : lowsTo c i <+: lowsTo c k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [Nat.succ_eq_add_one, lowsTo_succ]; exact ih.trans (List.prefix_append ..)
theorem othersTo_pre {c : List Int} {i k : Nat} (h : i ≤ k) : othersTo c i <+: othersTo c k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [Nat.succ_eq_add_one, othersTo_succ]; exact ih.trans (List.prefix_append ..)
theorem getD_pre {a b : List Nat} (h : a <+: b) {i : Nat} (hi : i < a.length) : b.getD i 0 = a.getD i 0 := by
  obtain ⟨t, rfl⟩ := h; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The cells of the first `i` symbols. -/
theorem parts (c : List Int) (i : Nat) (h : i ≤ c.length) : (lowsTo c i).length + (othersTo c i).length = ((c.take i).map cells).sum := by
  induction i with
  | zero => simp [lowsTo, othersTo]
  | succ i ih =>
    have := ih (by omega)
    rw [lowsTo_succ, othersTo_succ, List.take_add_one, List.getElem?_eq_getElem (by omega : i < c.length)]
    simp only [List.length_append, List.length_replicate, Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    have e : c.getD i 0 = c[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < c.length by omega)]
    rw [e, cells]; split <;> rename_i q
    · simp only [q, List.length_singleton]; omega
    · simp only [List.length_nil]; omega

variable {L : Nat} {c : List Int}
theorem Valid.size (v : Valid L c) : 32 ≤ 2 ^ L ∧ 2 ^ L ≤ 512 ∧ 2 ^ L % 32 = 0 := by
  obtain ⟨⟨a, b⟩, -, -⟩ := v
  obtain rfl | rfl | rfl | rfl | rfl : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
  all_goals decide
theorem Valid.total (v : Valid L c) : (lows c).length + (others c).length = 2 ^ L := by
  rw [← v.sum, show lows c = lowsTo c c.length from rfl, show others c = othersTo c c.length from rfl, parts c _ (Nat.le_refl _), List.take_length]
theorem Valid.free (v : Valid L c) : 2 ^ L - (lows c).length = (others c).length := by have := v.total; omega
theorem Valid.ge (v : Valid L c) (i : Nat) : -1 ≤ c.getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : c[i]? with
  | none => decide
  | some x => exact v.least _ (List.mem_of_getElem? h)
/-- A symbol has at most all the cells. -/
theorem Valid.le (v : Valid L c) {i : Nat} (h : i < c.length) : cells (c.getD i 0) ≤ 2 ^ L := by
  have a := (lowsTo_pre (c := c) (show i + 1 ≤ c.length by omega)).length_le
  have b := (othersTo_pre (c := c) (show i + 1 ≤ c.length by omega)).length_le
  have t := v.total
  rw [lowsTo_succ] at a; rw [othersTo_succ] at b
  simp only [List.length_append, List.length_replicate] at a b
  simp only [lows, others, ← lowsTo.eq_1, ← othersTo.eq_1] at t
  unfold cells; split <;> rename_i q
  · simp only [q, ite_true, List.length_singleton] at a; omega
  · omega

/-! ### The order in which the cells are filled -/
/-- The place after `q` steps. -/
def place (T q : Nat) : Nat := q * step T % T
/-- How many of the first `q` places are free. -/
def cnt (T free q : Nat) : Nat := ((List.range q).filter fun j => place T j < free).length
theorem cnt_succ (T free q : Nat) : cnt T free (q + 1) = cnt T free q + if place T q < free then 1 else 0 := by
  simp only [cnt, List.range_succ, List.filter_append, List.length_append]; congr 1; by_cases h : place T q < free <;> simp [h]
theorem cnt_mono {T free a b : Nat} (h : a ≤ b) : cnt T free a ≤ cnt T free b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.succ_eq_add_one, cnt_succ]; omega
theorem place_succ (T q : Nat) : place T (q + 1) = (place T q + step T) % T := by simp only [place, Nat.succ_mul, Nat.mod_add_mod]
theorem place_zero (T : Nat) : place T 0 = 0 := by simp [place]
theorem place_all (T : Nat) : place T T = 0 := by simp [place]
/-- Every cell is reached once. -/
theorem place_inv (h : 5 ≤ L ∧ L ≤ 9) : ∃ g : Nat → Nat, (∀ q, q < 2 ^ L → g (place (2 ^ L) q) = q) ∧ ∀ u, u < 2 ^ L → g u < 2 ^ L ∧ place (2 ^ L) (g u) = u := by
  obtain ⟨a, b⟩ := h
  obtain rfl | rfl | rfl | rfl | rfl : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
  · exact ⟨fun u => u * 7 % 32, by simp only [place, step]; omega, by simp only [place, step]; omega⟩
  · exact ⟨fun u => u * 3 % 64, by simp only [place, step]; omega, by simp only [place, step]; omega⟩
  · exact ⟨fun u => u * 91 % 128, by simp only [place, step]; omega, by simp only [place, step]; omega⟩
  · exact ⟨fun u => u * 11 % 256, by simp only [place, step]; omega, by simp only [place, step]; omega⟩
  · exact ⟨fun u => u * 363 % 512, by simp only [place, step]; omega, by simp only [place, step]; omega⟩
theorem place_inj (h : 5 ≤ L ∧ L ≤ 9) {a b : Nat} (ha : a < 2 ^ L) (hb : b < 2 ^ L) (e : place (2 ^ L) a = place (2 ^ L) b) : a = b := by
  obtain ⟨g, h1, _⟩ := place_inv h; rw [← h1 a ha, e, h1 b hb]
theorem cnt_all (h : 5 ≤ L ∧ L ≤ 9) {free : Nat} (hf : free ≤ 2 ^ L) : cnt (2 ^ L) free (2 ^ L) = free := by
  obtain ⟨g, h1, h2⟩ := place_inv h
  have p : ((List.range (2 ^ L)).map (place (2 ^ L))).Perm (List.range (2 ^ L)) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun u => ?_
    · refine List.pairwise_map.mpr (List.nodup_range.imp_of_mem fun {a b} ha hb n e => n ?_)
      exact place_inj h (List.mem_range.mp ha) (List.mem_range.mp hb) e
    · simp only [List.mem_map, List.mem_range]
      exact ⟨fun ⟨q, _, e⟩ => e ▸ Nat.mod_lt _ (Nat.two_pow_pos L), fun hu => ⟨g u, h2 u hu⟩⟩
  have q := (p.filter fun u => decide (u < free)).length_eq
  rw [List.filter_map, List.length_map] at q
  refine q.trans ?_
  obtain ⟨d, e⟩ : ∃ d, 2 ^ L = free + d := ⟨2 ^ L - free, by omega⟩
  rw [e, List.range_add, List.filter_append, List.filter_eq_self.mpr (by simp), List.filter_eq_nil_iff.mpr (by simp)]; simp
/-- In the spec's list of the order, a place that is free is where the count says. -/
theorem order_idx (h : 5 ≤ L ∧ L ≤ 9) {free q : Nat} (hq : q < 2 ^ L) (f : place (2 ^ L) q < free) :
    (order (2 ^ L) free).idxOf (place (2 ^ L) q) = cnt (2 ^ L) free q := by
  obtain ⟨d, e⟩ : ∃ d, 2 ^ L = q + (1 + d) := ⟨2 ^ L - q - 1, by omega⟩
  have r : List.range (2 ^ L) = List.range q ++ (q :: (List.range d).map (q + 1 + ·)) := by
    rw [e, List.range_add, List.range_add]; simp [Nat.add_assoc, Function.comp_def]
  unfold order
  rw [r]
  simp only [List.map_append, List.filter_append, List.map_cons]
  rw [List.idxOf_append, ite_eq_right, List.filter_cons_of_pos (by simpa [place] using f)]
  · simp only [place, List.idxOf_cons_self, Nat.zero_add, List.filter_map, List.length_map]; rfl
  · intro m
    simp only [List.mem_filter, List.mem_map, List.mem_range] at m
    obtain ⟨⟨j, hj, e⟩, _⟩ := m
    have := place_inj h (show j < 2 ^ L by omega) hq e; omega

/-! ### What symbol a cell has -/
theorem Valid.symbol_low (v : Valid L c) {t : Nat} (h : t < (lows c).length) : symbol (2 ^ L) c (2 ^ L - 1 - t) = (lows c).getD t 0 := by
  have := v.total
  simp only [symbol]; rw [ite_eq_right (by omega)]; congr 1; omega
theorem Valid.symbol_other (v : Valid L c) {q : Nat} (hq : q < 2 ^ L) (f : place (2 ^ L) q < (others c).length) :
    symbol (2 ^ L) c (place (2 ^ L) q) = (others c).getD (cnt (2 ^ L) (others c).length q) 0 := by
  simp only [symbol]; rw [v.free, ite_eq_left f, order_idx v.log hq f]
/-- A cell that is not one of `lows` is reached. -/
theorem Valid.reach (v : Valid L c) {u : Nat} (h : u < (others c).length) : ∃ q, q < 2 ^ L ∧ place (2 ^ L) q = u := by
  obtain ⟨g, _, h2⟩ := place_inv v.log
  exact ⟨g u, h2 u (by have := v.total; omega)⟩
theorem cnt_lt (h : 5 ≤ L ∧ L ≤ 9) {free q : Nat} (hf : free ≤ 2 ^ L) (hq : q < 2 ^ L) (f : place (2 ^ L) q < free) : cnt (2 ^ L) free q < free := by
  have := cnt_mono (T := 2 ^ L) (free := free) (show q + 1 ≤ 2 ^ L from hq)
  rw [cnt_all h hf, cnt_succ, ite_eq_left f] at this; omega
theorem mem_getD {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
/-- It is a symbol that has cells. -/
theorem Valid.symbol_ok (v : Valid L c) {u : Nat} (h : u < 2 ^ L) : symbol (2 ^ L) c u < c.length ∧ 1 ≤ cells (c.getD (symbol (2 ^ L) c u) 0) := by
  have t := v.total
  by_cases f : u < (others c).length
  · obtain ⟨q, hq, rfl⟩ := v.reach f
    rw [v.symbol_other hq f]
    have m := mem_getD (cnt_lt v.log (by omega) hq f)
    generalize (others c).getD _ 0 = s at *
    simp only [others, List.mem_flatMap, List.mem_range, List.mem_replicate] at m
    obtain ⟨_, m1, m2, rfl⟩ := m
    exact ⟨m1, by unfold cells; split <;> omega⟩
  · have e : u = 2 ^ L - 1 - (2 ^ L - 1 - u) := by omega
    rw [e, v.symbol_low (by omega)]
    have m := mem_getD (l := lows c) (show 2 ^ L - 1 - u < _ by omega)
    generalize (lows c).getD _ 0 = s at *
    simp only [lows, List.mem_filter, List.mem_range, decide_eq_true_eq] at m
    exact ⟨m.1, by rw [m.2]; decide⟩
/-- The symbol that the code puts in the next place, the `r`th of symbol `i`. -/
theorem others_at {i r : Nat} (hi : i < c.length) (hr : r < (c.getD i 0).toNat) :
    (others c).getD ((othersTo c i).length + r) 0 = i ∧ (othersTo c i).length + r < (others c).length := by
  have p := othersTo_pre (c := c) (show i + 1 ≤ c.length by omega)
  have l := p.length_le
  have e : (othersTo c i).length + r < (othersTo c (i + 1)).length := by rw [othersTo_succ, List.length_append, List.length_replicate]; omega
  refine ⟨?_, Nat.lt_of_lt_of_le e l⟩
  rw [show others c = othersTo c c.length from rfl, getD_pre p e, othersTo_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]; rfl

/-! ### Where a cell leads -/
/-- The number of bits and the base fit: `x` is a cell's number, as in `cell`. -/
theorem lead {x : Nat} (h0 : x ≠ 0) (h : x < 2 * 2 ^ L) : x.log2 ≤ L ∧ 2 ^ L ≤ x * 2 ^ (L - x.log2) ∧ x * 2 ^ (L - x.log2) < 2 * 2 ^ L := by
  have a : x.log2 ≤ L := Nat.le_of_lt_succ ((Nat.log2_lt h0).mpr (by rw [Nat.pow_succ]; omega))
  have b := Nat.log2_self_le h0; have d := Nat.lt_log2_self (n := x)
  have e : 2 ^ L = 2 ^ x.log2 * 2 ^ (L - x.log2) := by rw [← Nat.pow_add]; congr 1; omega
  have p := Nat.two_pow_pos (L - x.log2)
  refine ⟨a, ?_, ?_⟩
  · rw [e]; exact Nat.mul_le_mul_right _ b
  · rw [e, ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by rw [Nat.pow_succ] at d; omega) p
/-- The number of cell `u`, from which `cell` has its bits and its base. -/
def num (L : Nat) (c : List Int) (u k : Nat) : Nat := cells (c.getD k 0) + ((List.range u).map (symbol (2 ^ L) c)).count k
theorem num_succ (u k : Nat) : num L c (u + 1) k = num L c u k + if symbol (2 ^ L) c u = k then 1 else 0 := by
  simp only [num, List.range_succ, List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_singleton]
  simp only [beq_iff_eq]; omega
theorem num_le (u k : Nat) : num L c u k ≤ cells (c.getD k 0) + u := by
  have := List.count_le_length (a := k) (l := (List.range u).map (symbol (2 ^ L) c))
  simp only [List.length_map, List.length_range] at this; simp only [num]; omega
end Zstd.Fse
