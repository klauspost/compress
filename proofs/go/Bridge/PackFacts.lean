import Bridge.PackLoops
/-! Counting the bytes, and how many bits the codes may have. -/
namespace Zstd.Written
open Zstd.Huff

theorem Tally.start : Tally (List.replicate 256 0) [] := ⟨List.length_replicate, fun k => by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl⟩
theorem Tally.next {c c' l : List Nat} {v : Nat} (h : Tally c l) (s : c'.length = 256) (e : ∀ k, c'.getD k 0 = if k = v then c.getD v 0 + 1 else c.getD k 0) : Tally c' (l ++ [v]) := by
  refine ⟨s, fun k => ?_⟩
  rw [e, List.count_append, List.count_singleton]
  split
  next q => subst q; rw [h.2, ite_eq_left (by simp)]
  next q => rw [h.2, ite_eq_right (by simpa using Ne.symm q)]; rfl

theorem Topping.start {c lens : List Nat} {s : Nat} {use : Bool} : Topping c lens s s 0 0 use :=
  ⟨nofun, .inl rfl, by rw [ite_eq_left nofun], fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Topping.zero {c lens : List Nat} {s t i m : Nat} {use : Bool} (h : Topping c lens s t i m use) (z : c.getD i 0 = 0) : Topping c lens s t (i + 1) m use := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun k hk => ?_, h2.imp id fun ⟨k, a, b⟩ => ⟨k, by omega, b⟩, ?_, fun u k hk n => ?_⟩
  · by_cases q : k = i
    · rw [q, z]; exact Nat.zero_le _
    · exact h1 k (by omega)
  · by_cases a : ∀ k, k < i → c.getD k 0 = 0
    · rw [ite_eq_left a] at h3
      rw [ite_eq_left fun k hk => if q : k = i then q ▸ z else a k (by omega)]; exact h3
    · rw [ite_eq_right a] at h3
      rw [ite_eq_right fun b => a fun k hk => b k (by omega)]
      obtain ⟨p1, p2, p3, p4⟩ := h3
      exact ⟨p1, by omega, p3, fun k a b => if q : k = i then q ▸ z else p4 k a (by omega)⟩
  · exact h4 u k (if q : k = i then absurd (q ▸ z) n else by omega) n
theorem Topping.used {c lens : List Nat} {s t i m m' : Nat} {use use' : Bool} (h : Topping c lens s t i m use) (z : c.getD i 0 ≠ 0) (e : m' = max m (c.getD i 0))
    (u : use' = true → use = true ∧ i < lens.length ∧ lens.getD i 0 ≠ 0) : Topping c lens s (i + 1) (i + 1) m' use' := by
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨fun k hk => ?_, .inr ?_, ?_, fun a k hk n => ?_⟩
  · by_cases q : k = i
    · rw [q, e]; exact Nat.le_max_right _ _
    · have := h1 k (by omega); omega
  · by_cases q : m ≤ c.getD i 0
    · exact ⟨i, Nat.lt_succ_self _, by rw [e, Nat.max_eq_right q]⟩
    · obtain rfl | ⟨k, a, b⟩ := h2
      · exact absurd (Nat.zero_le _) q
      · exact ⟨k, Nat.lt_succ_of_lt a, by rw [e, Nat.max_eq_left (by omega), b]⟩
  · rw [ite_eq_right fun b => z (b i (by omega))]
    exact ⟨by omega, by omega, by simpa using z, fun k a b => by omega⟩
  · by_cases q : k = i
    · exact q ▸ (u a).2
    · exact h4 (u a).1 k (by omega) n

theorem upto_count {l : List Nat} {n : Nat} (h : ∀ b ∈ l, b < n) : upto (fun k => l.count k) n = l.length := by
  induction l with
  | nil => exact upto_zero fun _ _ => rfl
  | cons b l ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e := upto_update (f := fun k => (b :: l).count k) (g := fun k => l.count k) (h b List.mem_cons_self) fun j hj => List.count_cons_of_ne (Ne.symm hj)
    rw [List.count_cons_self, ih] at e
    rw [List.length_cons]; omega

/-- All counts up to the last used symbol are those of the input. -/
theorem Tally.sum {c src : List Nat} {n : Nat} (h : Tally c src) (l : Last c n) (b : ∀ x ∈ src, x < 256) : upto (fun k => c.getD k 0) n = src.length := by
  rw [← upto_beyond (n := 256) (fun k a _ => l.2.2.2 k a) l.2.1]
  simpa only [h.2] using upto_count b
theorem two_of {c src : List Nat} {n m : Nat} (h : Tally c src) (l : Last c n) (b : ∀ x ∈ src, x < 256) (t : ∀ k, c.getD k 0 ≤ m) (s : m < src.length) : ∃ i, i < n - 1 ∧ c.getD i 0 ≠ 0 := by
  refine Classical.byContradiction fun q => ?_
  have e := h.sum l b
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := l.1; omega⟩
  have z : upto (fun k => c.getD k 0) n = 0 := upto_zero fun k hk => Classical.byContradiction fun z => q ⟨k, by omega, z⟩
  simp only [upto] at e
  have := t n; omega
theorem used_len {c src : List Nat} {n : Nat} (h : Tally c src) (l : Last c n) (b : ∀ x ∈ src, x < 256) : usedTo c n ≤ src.length :=
  h.sum l b ▸ upto_mono fun k _ => by split <;> omega
theorem used_syms {c : List Nat} {n : Nat} : usedTo c n ≤ n := by
  unfold usedTo
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [upto]; split <;> omega
/-- Two symbols are used, if one is before the last. -/
theorem used_two {c : List Nat} {n : Nat} (l : Last c n) (t : ∃ i, i < n - 1 ∧ c.getD i 0 ≠ 0) : 2 ≤ usedTo c n := by
  obtain ⟨i, h1, h2⟩ := t
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have a := upto_single (f := fun j => if c.getD j 0 = 0 then 0 else 1) (show i < n by omega)
  simp only [ite_eq_right h2] at a
  have l := l.2.2.1
  simp only [usedTo, upto]
  rw [ite_eq_right (by simpa using l)]; omega
theorem enough_src {c src : List Nat} {n : Nat} (h : Tally c src) (l : Last c n) (b : ∀ x ∈ src, x < 256) : usedTo c n ≤ 2 ^ (src.length.log2 + 1) :=
  Nat.le_trans (used_len h l b) (Nat.le_of_lt Nat.lt_log2_self)
theorem enough_syms {c : List Nat} {n : Nat} : usedTo c n ≤ 2 ^ ((n - 1).log2 + 2) := by
  have := used_syms (c := c) (n := n)
  have : n - 1 < 2 ^ ((n - 1).log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ]; have := Nat.two_pow_pos ((n - 1).log2 + 1); omega
theorem enough_more {c : List Nat} {n a b : Nat} (h : usedTo c n ≤ 2 ^ a) (l : a ≤ b) : usedTo c n ≤ 2 ^ b := Nat.le_trans h (Nat.pow_le_pow_right (by decide) l)
/-- The bytes of the input have a code, if the symbols that are counted have one. -/
theorem known_of {c src lens : List Nat} (h : Tally c src) (k : ∀ k, k < 256 → c.getD k 0 ≠ 0 → k < lens.length ∧ lens.getD k 0 ≠ 0) (b : ∀ x ∈ src, x < 256) : Known lens src :=
  fun x hx => k x (b x hx) (by rw [h.2]; exact Nat.pos_iff_ne_zero.1 (List.count_pos_iff.2 hx))
end Zstd.Written
