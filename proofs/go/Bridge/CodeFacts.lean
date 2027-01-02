import TCB.Code
import Zstd.Fse.Table
/-! Why the table that `buildCTable` makes is one for the decoding table of RFC 8878. -/
namespace Zstd.Fse
variable {L : Nat} {c : List Int}
/-- Where the cells of symbol `i` begin, sorted by symbol: Go's `cumul`. -/
def first (c : List Int) (i : Nat) : Nat := ((c.take i).map cells).sum
/-- How many of the first `u` cells are for symbol `i`. -/
def before (L : Nat) (c : List Int) (u i : Nat) : Nat := ((List.range u).map (symbol (2 ^ L) c)).count i
theorem first_zero : first c 0 = 0 := rfl
theorem first_succ {i : Nat} (h : i < c.length) : first c (i + 1) = first c i + cells (c.getD i 0) := by
  unfold first
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; simp
theorem first_le {i j : Nat} (h : i < j) (hj : j ≤ c.length) : first c i + cells (c.getD i 0) ≤ first c j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [first_succ (by omega)]
    by_cases e : i = j
    · subst e; omega
    · have := ih (by omega) (by omega); omega
theorem Valid.first_all (v : Valid L c) : first c c.length = 2 ^ L := by unfold first; rw [List.take_length]; exact v.sum
theorem Valid.first_fit (v : Valid L c) {i : Nat} (h : i < c.length) : first c i + cells (c.getD i 0) ≤ 2 ^ L := by
  have := first_le (c := c) h (Nat.le_refl _); rwa [v.first_all] at this
/-- Two symbols share no place. -/
theorem first_inj {i j k l : Nat} (hi : i < c.length) (hj : j < c.length) (hk : k < cells (c.getD i 0)) (hl : l < cells (c.getD j 0)) (e : first c i + k = first c j + l) : i = j ∧ k = l := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := first_le h (Nat.le_of_lt hj); omega
  · subst h; omega
  · have := first_le h (Nat.le_of_lt hi); omega

theorem before_zero {i : Nat} : before L c 0 i = 0 := rfl
theorem before_succ {u i : Nat} : before L c (u + 1) i = before L c u i + if symbol (2 ^ L) c u = i then 1 else 0 := by
  simp only [before, List.range_succ, List.map_append, List.count_append, List.map_cons, List.map_nil, List.count_singleton, beq_iff_eq]
theorem before_mono {u w i : Nat} (h : u ≤ w) : before L c u i ≤ before L c w i := by
  induction w with
  | zero => rw [Nat.le_zero.1 h]; exact Nat.le_refl _
  | succ w ih =>
    by_cases e : u = w + 1
    · subst e; exact Nat.le_refl _
    · rw [before_succ]; have := ih (by omega); omega
/-- The cell of a symbol with a given number. -/
theorem before_at {k i : Nat} : ∀ {T : Nat}, k < before L c T i → ∃ u, u < T ∧ symbol (2 ^ L) c u = i ∧ before L c u i = k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | T + 1, h => by
    by_cases g : k < before L c T i
    · obtain ⟨u, a, b⟩ := before_at g; exact ⟨u, by omega, b⟩
    · rw [before_succ] at h
      by_cases e : symbol (2 ^ L) c T = i
      · rw [ite_eq_left e] at h; exact ⟨T, by omega, e, by omega⟩
      · rw [ite_eq_right e] at h; omega

theorem places (h : 5 ≤ L ∧ L ≤ 9) : ((List.range (2 ^ L)).map (place (2 ^ L))).Perm (List.range (2 ^ L)) := by
  have k : ∀ L : Fin 10, 5 ≤ L.val → ((List.range (2 ^ L.val)).map (place (2 ^ L.val))).isPerm (List.range (2 ^ L.val)) = true := by decide +kernel
  exact List.isPerm_iff.1 (k ⟨L, by omega⟩ h.1)
/-- In the order of the places, the free cells have the symbols of `others`. -/
theorem Valid.spread (v : Valid L c) : ∀ q, q ≤ 2 ^ L →
    (((List.range q).map (place (2 ^ L))).filter (· < (others c).length)).map (symbol (2 ^ L) c) = (others c).take (cnt (2 ^ L) (others c).length q)
  | 0, _ => by simp [cnt]
  | q + 1, h => by
    have ih := v.spread q (by omega)
    have t := v.total
    rw [List.range_succ, List.map_append, List.filter_append, List.map_append, ih, cnt_succ]
    by_cases f : place (2 ^ L) q < (others c).length
    · have l := cnt_lt v.log (by omega) (show q < 2 ^ L by omega) f
      rw [ite_eq_left f, List.take_succ_eq_append_getElem l]
      simp only [List.map_cons, List.map_nil, List.filter_cons, f, decide_true, ite_true, List.filter_nil]
      rw [v.symbol_other (by omega) f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; rfl
    · rw [ite_eq_right f]; simp [f]
theorem count_others (i : Nat) : ∀ n, (othersTo c n).count i = if i < n then (c.getD i 0).toNat else 0
  | 0 => by simp [othersTo]
  | n + 1 => by
    rw [othersTo_succ, List.count_append, count_others i n, List.count_replicate]
    by_cases e : n = i
    · subst e; simp
    · by_cases g : i < n
      · simp [e, g, show i < n + 1 by omega]
      · simp [e, g, show ¬ i < n + 1 by omega]
theorem count_lows (i : Nat) : ∀ n, (lowsTo c n).count i = if i < n ∧ c.getD i 0 = -1 then 1 else 0
  | 0 => by simp [lowsTo]
  | n + 1 => by
    rw [lowsTo_succ, List.count_append, count_lows i n]
    by_cases e : n = i
    · subst e; generalize c.getD n 0 = x; by_cases z : x = -1 <;> simp [z]
    · generalize c.getD n 0 = x; generalize c.getD i 0 = y
      by_cases z : x = -1 <;> by_cases g : i < n <;> simp [z, e, g, show i < n + 1 ↔ i < n by omega]
theorem filter_range (T f : Nat) (h : f ≤ T) : (List.range T).filter (· < f) = List.range f := by
  obtain ⟨d, rfl⟩ : ∃ d, T = f + d := ⟨T - f, by omega⟩
  rw [List.range_add, List.filter_append, List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp), List.append_nil]
/-- **A symbol has as many cells as its probability says.** -/
theorem Valid.all (v : Valid L c) {i : Nat} (h : i < c.length) : before L c (2 ^ L) i = cells (c.getD i 0) := by
  have t := v.total
  have s := v.spread _ (Nat.le_refl _)
  rw [cnt_all v.log (by omega), List.take_length] at s
  have p := ((places v.log).filter (· < (others c).length)).map (symbol (2 ^ L) c)
  rw [s, filter_range _ _ (by omega)] at p
  have hi : (List.range (lows c).length).map (fun j => symbol (2 ^ L) c ((others c).length + j)) = (lows c).reverse := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      have h1 : j < (lows c).length := by simpa using h1
      rw [List.getElem_reverse]; simp only [List.getElem_map, List.getElem_range]
      rw [show (others c).length + j = 2 ^ L - 1 - ((lows c).length - 1 - j) by omega, v.symbol_low (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  unfold before
  rw [show List.range (2 ^ L) = List.range ((others c).length + (lows c).length) by rw [← t]; congr 1; omega, List.range_add, List.map_append, List.count_append, ← p.count_eq, List.map_map]
  rw [show (symbol (2 ^ L) c ∘ fun x => (others c).length + x) = fun j => symbol (2 ^ L) c ((others c).length + j) from rfl, hi, List.count_reverse]
  have a := count_others (c := c) i c.length; have b := count_lows (c := c) i c.length
  rw [show othersTo c c.length = others c from rfl] at a; rw [show lowsTo c c.length = lows c from rfl] at b
  rw [a, b, ite_eq_left h]; have g := v.ge i
  unfold cells; generalize c.getD i 0 = y at *
  by_cases z : y = -1
  · subst z; simp [h]
  · simp [z]

/-- A state `s` for a symbol with `n` cells leaves `b` bits, and `n ≤ s / 2^b < 2 * n`. `h` is Go's `highBit(n-1)`. -/
theorem out_bits {L n h s : Nat} (h1 : 2 ^ h < n) (h2 : n ≤ 2 * 2 ^ h) (hh : h < L) (hL : L ≤ 9) (s1 : 2 ^ L ≤ s) (s2 : s < 2 * 2 ^ L) :
    let b := (s + (65536 * (L - h) - n * 2 ^ (L - h))) % 2 ^ 32 / 2 ^ 16
    b ≤ L ∧ n ≤ s / 2 ^ b ∧ s / 2 ^ b < 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, L = h + (m + 1) := ⟨L - h - 1, by omega⟩
  rw [show h + (m + 1) - h = m + 1 by omega]
  have e : 2 ^ (h + (m + 1)) = 2 ^ h * 2 ^ (m + 1) := Nat.pow_add ..
  have p := Nat.two_pow_pos h; have q := Nat.two_pow_pos m
  have r : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
  have x : n * 2 ^ (m + 1) ≤ 2 * 2 ^ (h + (m + 1)) := by rw [e, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h2
  have y : 2 ^ (h + (m + 1)) ≤ 512 := Nat.pow_le_pow_right (n := 2) (by decide) hL
  by_cases g : n * 2 ^ (m + 1) ≤ s
  · have b : (s + (65536 * (m + 1) - n * 2 ^ (m + 1))) % 2 ^ 32 / 2 ^ 16 = m + 1 := by omega
    dsimp only; rw [b]
    refine ⟨by omega, (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 g, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_⟩
    refine Nat.lt_of_lt_of_le s2 ?_
    rw [e, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · have b : (s + (65536 * (m + 1) - n * 2 ^ (m + 1))) % 2 ^ 32 / 2 ^ 16 = m := by omega
    dsimp only; rw [b]
    refine ⟨by omega, (Nat.le_div_iff_mul_le q).2 ?_, (Nat.div_lt_iff_lt_mul q).2 ?_⟩
    · refine Nat.le_trans ?_ s1
      rw [e, r, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    · rw [r, ← Nat.mul_assoc, Nat.mul_comm n 2] at g; omega

/-! ### The loops of `buildCTable` -/
/-- The symbols below 1 among the first `i` have their cells, in the table `tab`. `high` is the last cell that is free. -/
structure Lows (L : Nat) (c : List Int) (i : Nat) (tab : List Nat) (high : Nat) : Prop where
  size : tab.length = 2 ^ L
  high : (high + 1) % 2 ^ 32 = 2 ^ L - (lowsTo c i).length
  low : ∀ t, t < (lowsTo c i).length → tab.getD (2 ^ L - 1 - t) 0 = (lowsTo c i).getD t 0
/-- After `q` places, with `n` of the other symbols put: the next place is `pos`. -/
structure Going (L : Nat) (c : List Int) (n q : Nat) (tab : List Nat) (high pos : Nat) : Prop extends Lows L c c.length tab high where
  pos : pos = place (2 ^ L) q
  q_le : q ≤ 2 ^ L
  n : cnt (2 ^ L) (others c).length q = n
  put : ∀ j, j < q → place (2 ^ L) j < (others c).length → tab.getD (place (2 ^ L) j) 0 = (others c).getD (cnt (2 ^ L) (others c).length j) 0
/-- The next place is free, or all symbols are put and it is 0. -/
def Free (c : List Int) (n pos : Nat) : Prop := if n < (others c).length then pos < (others c).length else pos = 0
theorem place_idx (h : 5 ≤ L ∧ L ≤ 9) {q : Nat} (hq : q < 2 ^ L) : ((List.range (2 ^ L)).map (place (2 ^ L))).idxOf (place (2 ^ L) q) = q := by
  have lt : ∀ j, place (2 ^ L) j < 2 ^ L := fun j => Nat.mod_lt _ (Nat.two_pow_pos L)
  have a := order_idx h hq (lt q)
  rw [show cnt (2 ^ L) (2 ^ L) q = q by unfold cnt; rw [List.filter_eq_self.2 (by simp [lt]), List.length_range]] at a
  rwa [show order (2 ^ L) (2 ^ L) = (List.range (2 ^ L)).map (place (2 ^ L)) from List.filter_eq_self.2 (by
    intro x hx; obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact decide_eq_true (lt j))] at a
/-- How many places are left until the first one comes again. -/
def rest (T pos : Nat) : Nat := (T - ((List.range T).map (place T)).idxOf pos) % T
end Zstd.Fse

namespace Zstd.Enc
open Fse
/-- What Go puts in `symbolTT` for a symbol with `n` cells, the first of them at `f`. -/
structure Entry (L n f : Nat) (bits : Nat) (find : Int) : Prop where
  bits : bits = if n = 1 then 65536 * L - 2 ^ L else 65536 * (L - (n - 1).log2) - n * 2 ^ (L - (n - 1).log2)
  find : find = f - n
theorem Entry.out {L n f b : Nat} {d : Int} (e : Entry L n f b d) (hn : 1 ≤ n) (hn' : n ≤ 2 ^ L) (hL : 5 ≤ L ∧ L ≤ 9) {s : Nat} (s1 : 2 ^ L ≤ s) (s2 : s < 2 * 2 ^ L) :
    let o := (s + b) % 2 ^ 32 / 2 ^ 16
    o ≤ L ∧ n ≤ s / 2 ^ o ∧ s / 2 ^ o < 2 * n := by
  rw [e.bits]
  have y : 2 ^ L ≤ 512 := Nat.pow_le_pow_right (n := 2) (by decide) hL.2
  by_cases h : n = 1
  · subst h
    rw [ite_eq_left rfl]
    have b : (s + (65536 * L - 2 ^ L)) % 2 ^ 32 / 2 ^ 16 = L := by omega
    dsimp only; rw [b]
    exact ⟨Nat.le_refl _, (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)⟩
  · rw [ite_eq_right h]
    have l1 := Nat.log2_self_le (n := n - 1) (by omega)
    have l2 := Nat.lt_log2_self (n := n - 1)
    rw [Nat.pow_succ] at l2
    exact out_bits (by omega) (by omega) ((Nat.log2_lt (by omega)).2 (by omega)) hL.2 s1 s2
/-- The first `u` cells are in the state table `next`, sorted by symbol. `cum` says where the next cell of each symbol goes. -/
structure Placed (L : Nat) (c : List Int) (u : Nat) (cum : List Int) (next : List Nat) : Prop where
  cum : ∀ j, j < c.length → cum.getD j 0 = first c j + before L c u j
  next : ∀ w, w < u → next.getD (first c (symbol (2 ^ L) c w) + before L c w (symbol (2 ^ L) c w)) 0 = 2 ^ L + w
/-- The first `i` symbols have their entries. -/
def Entries (L : Nat) (c : List Int) (i : Nat) (bits : List Nat) (find : List Int) : Prop :=
  ∀ j, j < i → c.getD j 0 ≠ 0 → Entry L (cells (c.getD j 0)) (first c j) (bits.getD j 0) (find.getD j 0)
theorem steps_of {L : Nat} {c : List Int} {T : Table} (v : Valid L c)
    (n : ∀ u, u < 2 ^ L → T.next (first c (symbol (2 ^ L) c u) + before L c u (symbol (2 ^ L) c u)) = 2 ^ L + u)
    (e : ∀ i, i < c.length → c.getD i 0 ≠ 0 → Entry L (cells (c.getD i 0)) (first c i) (T.bits i) (T.find i)) : T.Steps L c := by
  intro i s hi h0 s1 s2
  have e := e i hi h0
  have g := v.ge i
  have hn : 1 ≤ cells (c.getD i 0) := by unfold cells; split <;> omega
  have fit := v.first_fit hi
  have al := v.all hi
  have hs : Fse.cell L c = fun u => ⟨symbol (2 ^ L) c u, L - (cells (c.getD (symbol (2 ^ L) c u) 0) + before L c u (symbol (2 ^ L) c u)).log2,
    (cells (c.getD (symbol (2 ^ L) c u) 0) + before L c u (symbol (2 ^ L) c u)) * 2 ^ (L - (cells (c.getD (symbol (2 ^ L) c u) 0) + before L c u (symbol (2 ^ L) c u)).log2) - 2 ^ L⟩ := rfl
  obtain ⟨m, hm⟩ : ∃ m, cells (c.getD i 0) = m := ⟨_, rfl⟩
  rw [hm] at e hn fit al
  obtain ⟨o1, o2, o3⟩ := e.out hn (by omega) v.log s1 s2
  change T.out s i ≤ L at o1; change m ≤ s / 2 ^ T.out s i at o2; change s / 2 ^ T.out s i < 2 * m at o3
  have pl : T.place s i = (first c i + (s / 2 ^ T.out s i - m) : Nat) := by unfold Table.place; rw [e.find]; omega
  obtain ⟨u, u1, u2, u3⟩ := before_at (L := L) (c := c) (T := 2 ^ L) (i := i) (k := s / 2 ^ T.out s i - m) (by omega)
  have nx := n u u1
  rw [u2, u3] at nx
  have st : T.step s i = 2 ^ L + u := by unfold Table.step; rw [pl, Int.toNat_natCast, nx]
  refine ⟨o1, by omega, by omega, by omega, by omega, ?_⟩
  rw [st, hs, Nat.add_sub_cancel_left]; dsimp only
  rw [u2, u3, hm, show m + (s / 2 ^ T.out s i - m) = s / 2 ^ T.out s i by omega]
  generalize T.out s i = o at *
  have p := Nat.two_pow_pos o
  have lg : (s / 2 ^ o).log2 = L - o := by
    refine (Nat.log2_eq_iff (by omega)).2 ⟨(Nat.le_div_iff_mul_le p).2 ?_, (Nat.div_lt_iff_lt_mul p).2 ?_⟩
    · rw [← Nat.pow_add, show L - o + o = L by omega]; exact s1
    · rw [← Nat.pow_add, show L - o + 1 + o = L + 1 by omega, Nat.pow_succ]; omega
  rw [lg, show L - (L - o) = o by omega]
  refine ⟨rfl, rfl, ?_⟩
  have big : 2 ^ L ≤ s / 2 ^ o * 2 ^ o := by
    rw [show 2 ^ L = 2 ^ (L - o) * 2 ^ o by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le p).2 (by rw [← Nat.pow_add, show L - o + o = L by omega]; exact s1))
  have := Nat.div_add_mod' s (2 ^ o)
  omega
/-- What `init` starts from: the first cell of the symbol. -/
theorem start_of {L : Nat} {c : List Int} {T : Table} (v : Valid L c)
    (n : ∀ u, u < 2 ^ L → T.next (first c (symbol (2 ^ L) c u) + before L c u (symbol (2 ^ L) c u)) = 2 ^ L + u)
    (e : ∀ i, i < c.length → c.getD i 0 ≠ 0 → Entry L (cells (c.getD i 0)) (first c i) (T.bits i) (T.find i))
    {i : Nat} (hi : i < c.length) (h0 : c.getD i 0 ≠ 0) :
    T.bits i ≤ 65536 * T.lead i ∧ T.lead i ≤ L ∧ 0 ≤ T.first i ∧ (T.first i).toNat < 2 ^ L ∧ 2 ^ L ≤ T.next (T.first i).toNat ∧ T.next (T.first i).toNat < 2 * 2 ^ L ∧
      (Fse.cell L c (T.next (T.first i).toNat - 2 ^ L)).sym = i ∧ (Fse.cell L c (T.next (T.first i).toNat - 2 ^ L)).bits = L - (cells (c.getD i 0)).log2 := by
  have e := e i hi h0
  have g := v.ge i
  have fit := v.first_fit hi
  have al := v.all hi
  have hn : 1 ≤ cells (c.getD i 0) := by unfold cells; split <;> omega
  have hs : Fse.cell L c = fun u => ⟨symbol (2 ^ L) c u, L - (cells (c.getD (symbol (2 ^ L) c u) 0) + before L c u (symbol (2 ^ L) c u)).log2,
    (cells (c.getD (symbol (2 ^ L) c u) 0) + before L c u (symbol (2 ^ L) c u)) * 2 ^ (L - (cells (c.getD (symbol (2 ^ L) c u) 0) + before L c u (symbol (2 ^ L) c u)).log2) - 2 ^ L⟩ := rfl
  obtain ⟨m, hm⟩ : ∃ m, cells (c.getD i 0) = m := ⟨_, rfl⟩
  rw [hm] at e hn fit al
  have y : 2 ^ L ≤ 512 := Nat.pow_le_pow_right (n := 2) (by decide) v.log.2
  have y1 : 32 ≤ 2 ^ L := Nat.pow_le_pow_right (n := 2) (i := 5) (by decide) v.log.1
  have hb := e.bits
  have key : ∃ o, (T.bits i + 32768) / 65536 = o ∧ o ≤ L ∧ T.bits i ≤ 65536 * o ∧ (65536 * o - T.bits i) / 2 ^ o = m := by
    by_cases h1 : m = 1
    · subst h1; rw [ite_eq_left rfl] at hb
      have q : 65536 * L - (65536 * L - 2 ^ L) = 2 ^ L := by have := v.log.1; omega
      exact ⟨L, by rw [hb]; have := v.log.1; omega, Nat.le_refl _, by rw [hb]; omega, by rw [hb, q]; exact Nat.div_self (Nat.two_pow_pos L)⟩
    · rw [ite_eq_right h1] at hb
      have l1 := Nat.log2_self_le (n := m - 1) (by omega)
      have l2 := Nat.lt_log2_self (n := m - 1)
      have l3 : (m - 1).log2 < L := (Nat.log2_lt (by omega)).2 (by omega)
      generalize (m - 1).log2 = k at *
      have p : m * 2 ^ (L - k) ≤ 2 * 2 ^ L := by
        have : m * 2 ^ (L - k) ≤ 2 ^ (k + 1) * 2 ^ (L - k) := Nat.mul_le_mul_right _ (by omega)
        rw [← Nat.pow_add, show k + 1 + (L - k) = L + 1 by omega, Nat.pow_succ] at this; omega
      refine ⟨L - k, by rw [hb]; omega, by omega, by rw [hb]; omega, ?_⟩
      rw [hb, show 65536 * (L - k) - (65536 * (L - k) - m * 2 ^ (L - k)) = m * 2 ^ (L - k) by omega]
      exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  obtain ⟨o, o1, o2, o3, o4⟩ := key
  obtain ⟨u, u1, u2, u3⟩ := before_at (L := L) (c := c) (T := 2 ^ L) (i := i) (k := 0) (by omega)
  have nx := n u u1
  rw [u2, u3, Nat.add_zero] at nx
  unfold Table.first Table.lead
  rw [o1, o4, show ((m : Nat) : Int) + T.find i = (first c i : Nat) by rw [e.find]; omega, Int.toNat_natCast, nx, Nat.add_sub_cancel_left, hs]
  dsimp only
  rw [u2, u3, hm, Nat.add_zero]
  exact ⟨o3, o2, by omega, by omega, by omega, by omega, rfl, rfl⟩
/-- **The table that `buildCTable` makes is one for the decoding table of RFC 8878.** -/
theorem for_of {L : Nat} {c : List Int} {T : Table} (v : Valid L c)
    (n : ∀ u, u < 2 ^ L → T.next (first c (symbol (2 ^ L) c u) + before L c u (symbol (2 ^ L) c u)) = 2 ^ L + u)
    (e : ∀ i, i < c.length → c.getD i 0 ≠ 0 → Entry L (cells (c.getD i 0)) (first c i) (T.bits i) (T.find i)) : T.For L c :=
  ⟨steps_of v n e, fun _ hi h0 => by obtain ⟨a, b, c, d, e, f, g, -⟩ := start_of v n e hi h0; exact ⟨a, b, c, d, e, f, g⟩⟩
end Zstd.Enc
