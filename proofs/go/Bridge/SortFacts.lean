import Bridge.WrittenShare
/-! How huff0's `huffSort` sorts the symbols, highest count first: into buckets by the length of the count, and by insertion in each bucket. -/
namespace Zstd.Written
/-- The bucket of a count. -/
abbrev bucket (c : Nat) : Nat := Nat.log2 (c + 1)
/-- How many of the first `n` symbols have the bucket `r`. -/
abbrev inside (h : Nat → Nat) (r n : Nat) : Nat := upto (fun j => if bucket (h j) = r then 1 else 0) n
/-- How many of the first `n` have the bucket `r` or a higher one. -/
abbrev above (h : Nat → Nat) (r n : Nat) : Nat := upto (fun j => if r ≤ bucket (h j) then 1 else 0) n
variable {h c c' sy sy' cu cu' : Nat → Nat} {N i r q n pos : Nat}
theorem above_succ : above h r (n + 1) = above h r n + if r ≤ bucket (h n) then 1 else 0 := rfl
theorem inside_succ : inside h r (n + 1) = inside h r n + if bucket (h n) = r then 1 else 0 := rfl
theorem above_next : above h r n = above h (r + 1) n + inside h r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [above_succ, above_succ, inside_succ, ih]
    by_cases a : bucket (h n) = r
    · rw [if_pos (by omega), if_neg (by omega), if_pos a]; omega
    · by_cases b : r ≤ bucket (h n)
      · rw [if_pos b, if_pos (by omega), if_neg a]; omega
      · rw [if_neg b, if_neg (by omega), if_neg a]; omega
theorem above_anti (l : r ≤ q) : above h q n ≤ above h r n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    refine Nat.add_le_add ih ?_
    show (if q ≤ bucket (h n) then 1 else 0) ≤ if r ≤ bucket (h n) then 1 else 0
    split <;> split <;> omega
theorem above_zero : above h 0 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [above_succ, ih, if_pos (Nat.zero_le _)]
theorem above_top (t : ∀ j, j < n → bucket (h j) < r) : above h r n = 0 := upto_zero fun j hj => if_neg (by have := t j hj; omega)
theorem inside_mono (l : i ≤ n) : inside h r i ≤ inside h r n := by
  induction n with
  | zero => rw [Nat.le_zero.1 l]; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i = n + 1
    · subst e; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
theorem bucket_lt {x : Nat} (l : x ≤ 2 ^ 19 - 2) : bucket x < 19 := (Nat.log2_lt (by omega)).2 (by omega)
theorem bucket_mono {x y : Nat} (l : bucket x < bucket y) : x < y := by
  refine Classical.byContradiction fun g => ?_
  have a : 2 ^ bucket y ≤ y + 1 := Nat.log2_self_le (by omega)
  have b : x + 1 < 2 ^ bucket y := (Nat.log2_lt (by omega)).1 l
  omega
/-- The first `i` symbols are in their buckets. That of `r - 1` begins at `above h r N` and ends before `cu r`. A node `x` there has the symbol `sy x` and its count `c x`. -/
structure Sorting (h : Nat → Nat) (N i : Nat) (cu c sy : Nat → Nat) : Prop where
  cur : ∀ r, 1 ≤ r → r ≤ 19 → cu r = above h r N + inside h (r - 1) i
  own : ∀ r x, 1 ≤ r → r ≤ 19 → above h r N ≤ x → x < cu r → sy x < i ∧ c x = h (sy x) ∧ bucket (c x) + 1 = r
  desc : ∀ r x y, 1 ≤ r → r ≤ 19 → above h r N ≤ x → x < y → y < cu r → c y ≤ c x ∧ sy x ≠ sy y
/-- The first `n` nodes are the first `n` symbols, each with its count, and the highest first. -/
structure Sorted (h : Nat → Nat) (n : Nat) (c sy : Nat → Nat) : Prop where
  own : ∀ x, x < n → sy x < n ∧ c x = h (sy x)
  desc : ∀ x y, x < y → y < n → c y ≤ c x ∧ sy x ≠ sy y
theorem Sorting.start (e : ∀ r, 1 ≤ r → r ≤ 19 → cu r = above h r N) : Sorting h N 0 cu c sy :=
  ⟨e, fun r x a b l t => by rw [e r a b] at t; omega, fun r x y a b l t t' => by rw [e r a b] at t'; omega⟩
theorem Sorting.end_le (S : Sorting h N i cu c sy) (l : i ≤ N) (a : 1 ≤ r) (b : r ≤ 19) : cu r ≤ above h (r - 1) N := by
  have := above_next (h := h) (r := r - 1) (n := N); rw [show r - 1 + 1 = r by omega] at this
  rw [S.cur r a b, this]; exact Nat.add_le_add_left (inside_mono l) _
theorem Sorting.room (S : Sorting h N i cu c sy) (l : i < N) (b : bucket (h i) + 1 ≤ 19) : cu (bucket (h i) + 1) < above h (bucket (h i)) N := by
  rw [S.cur _ (by omega) b, above_next (r := bucket (h i)), Nat.add_sub_cancel]
  have := inside_mono (h := h) (r := bucket (h i)) (i := i + 1) (n := N) l
  have e : inside h (bucket (h i)) (i + 1) = inside h (bucket (h i)) i + 1 := by rw [inside_succ, if_pos rfl]
  omega
/-- The next symbol goes to `pos` in its bucket, and what was there moves up by one. -/
theorem Sorting.step (S : Sorting h N i cu c sy) (l : i < N) (hr : r = bucket (h i) + 1) (b : r ≤ 19) (p1 : above h r N ≤ pos) (p2 : pos ≤ cu r)
    (less : ∀ x, pos ≤ x → x < cu r → c x < h i) (more : pos = above h r N ∨ h i ≤ c (pos - 1))
    (at_ : c' pos = h i ∧ sy' pos = i) (up : ∀ x, pos < x → x ≤ cu r → c' x = c (x - 1) ∧ sy' x = sy (x - 1)) (rest : ∀ x, x < pos ∨ cu r < x → c' x = c x ∧ sy' x = sy x)
    (cr : cu' r = cu r + 1) (co : ∀ q, q ≠ r → cu' q = cu q) : Sorting h N (i + 1) cu' c' sy' := by
  have R := S.room l (hr ▸ b); rw [← hr] at R
  have other : ∀ q, 1 ≤ q → q ≤ 19 → q ≠ r → ∀ x, above h q N ≤ x → x < cu q → x < pos ∨ cu r < x := by
    intro q a' b' ne x l1 l2
    by_cases g : q < r
    · have := above_anti (h := h) (n := N) (r := q) (q := bucket (h i)) (by omega); omega
    · have := S.end_le (r := q) (by omega) a' b'; have := above_anti (h := h) (n := N) (r := r) (q := q - 1) (by omega); omega
  refine ⟨fun q a' b' => ?_, fun q x a' b' l1 l2 => ?_, fun q x y a' b' l1 l2 l3 => ?_⟩
  · by_cases e : q = r
    · subst e; rw [cr, S.cur q a' b']
      rw [inside_succ, if_pos (by omega)]; omega
    · rw [co q e, S.cur q a' b']
      rw [inside_succ, if_neg (by omega)]; omega
  · by_cases e : q = r
    · subst e; rw [cr] at l2
      by_cases e1 : x = pos
      · subst e1; rw [at_.1, at_.2]; exact ⟨by omega, rfl, hr.symm⟩
      by_cases e2 : pos < x
      · have := S.own q (x - 1) a' b' (by omega) (by omega); rw [(up x e2 (by omega)).1, (up x e2 (by omega)).2]; exact ⟨by omega, this.2⟩
      · have := S.own q x a' b' l1 (by omega); rw [(rest x (by omega)).1, (rest x (by omega)).2]; exact ⟨by omega, this.2⟩
    · rw [co q e] at l2
      have := S.own q x a' b' l1 l2; have o := rest x (other q a' b' e x l1 l2); rw [o.1, o.2]; exact ⟨by omega, this.2⟩
  · by_cases e : q = r
    · subst e; rw [cr] at l3
      have old : ∀ z, above h q N ≤ z → z < cu q → sy z ≠ i := fun z a b => by have := (S.own q z a' b' a b).1; omega
      by_cases e1 : y = pos
      · subst e1; rw [at_.1, at_.2, (rest x (by omega)).1, (rest x (by omega)).2]
        refine ⟨?_, old x l1 (by omega)⟩
        rcases more with g | g
        · omega
        · by_cases e : x = y - 1
          · rw [e]; exact g
          · exact Nat.le_trans g (S.desc q x (y - 1) a' b' l1 (by omega) (by omega)).1
      by_cases e2 : pos < y
      · rw [(up y e2 (by omega)).1, (up y e2 (by omega)).2]
        by_cases e3 : x = pos
        · subst e3; rw [at_.1, at_.2]; exact ⟨Nat.le_of_lt (less _ (by omega) (by omega)), (old _ (by omega) (by omega)).symm⟩
        by_cases e4 : pos < x
        · rw [(up x e4 (by omega)).1, (up x e4 (by omega)).2]; exact S.desc q _ _ a' b' (by omega) (by omega) (by omega)
        · rw [(rest x (by omega)).1, (rest x (by omega)).2]; exact S.desc q _ _ a' b' l1 (by omega) (by omega)
      · rw [(rest x (by omega)).1, (rest x (by omega)).2, (rest y (by omega)).1, (rest y (by omega)).2]; exact S.desc q _ _ a' b' l1 l2 (by omega)
    · rw [co q e] at l3
      have o := rest x (other q a' b' e x l1 (by omega)); have o' := rest y (other q a' b' e y (by omega) l3)
      rw [o.1, o.2, o'.1, o'.2]; exact S.desc q x y a' b' l1 l2 l3
/-- Each place is in a bucket. -/
theorem find_bucket {x : Nat} : ∀ r, above h r N ≤ x → x < N → ∃ q, 1 ≤ q ∧ q ≤ r ∧ above h q N ≤ x ∧ x < above h (q - 1) N
  | 0, a, b => by rw [above_zero] at a; omega
  | r + 1, a, b => by
    by_cases g : above h r N ≤ x
    · obtain ⟨q, q1, q2, q3⟩ := find_bucket r g b; exact ⟨q, q1, by omega, q3⟩
    · exact ⟨r + 1, by omega, Nat.le_refl _, a, by rw [Nat.add_sub_cancel]; omega⟩
theorem Sorting.done (S : Sorting h N N cu c sy) (t : ∀ j, j < N → h j ≤ 2 ^ 19 - 2) : Sorted h N c sy := by
  have z : above h 19 N = 0 := above_top fun j hj => bucket_lt (t j hj)
  have e : ∀ q, 1 ≤ q → q ≤ 19 → cu q = above h (q - 1) N := fun q a b => by
    have := above_next (h := h) (r := q - 1) (n := N); rw [show q - 1 + 1 = q by omega] at this; rw [S.cur q a b, this]
  have F : ∀ x, x < N → ∃ q, 1 ≤ q ∧ q ≤ 19 ∧ above h q N ≤ x ∧ x < cu q := fun x hx => by
    obtain ⟨q, a, b, l, l'⟩ := find_bucket (h := h) (N := N) (x := x) 19 (by omega) hx
    exact ⟨q, a, b, l, by rw [e q a b]; exact l'⟩
  refine ⟨fun x hx => ?_, fun x y l hy => ?_⟩
  · obtain ⟨q, a, b, l, l'⟩ := F x hx
    have := S.own q x a b l l'; exact ⟨this.1, this.2.1⟩
  · obtain ⟨q, a, b, l1, l2⟩ := F x (by omega)
    obtain ⟨p, a', b', l3, l4⟩ := F y hy
    by_cases g : p = q
    · subst g; exact S.desc p x y a b l1 l l4
    have X := S.own q x a b l1 l2; have Y := S.own p y a' b' l3 l4
    have lt : p < q := Classical.byContradiction fun g' => by
      have := above_anti (h := h) (n := N) (r := q) (q := p - 1) (by omega); rw [e p a' b'] at l4; omega
    have := bucket_mono (x := c y) (y := c x) (by omega)
    exact ⟨by omega, fun g => by rw [← g] at Y; omega⟩
end Zstd.Written
