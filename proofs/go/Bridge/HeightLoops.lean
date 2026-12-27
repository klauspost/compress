import Bridge.TreeState
/-! The steps of the loops in huff0's `setMaxHeight`, on the lengths alone. -/
namespace Zstd.Written
variable {L k n D c : Nat} {d d' d'' r r' : Nat → Nat} {cost : Int} {p : Int}
theorem need_same (h : ∀ x, x < n → d' x = d x) : need L d' n = need L d n := upto_congr fun x hx => by rw [h x hx]
theorem full_same (h : ∀ x, x < n → d' x = d x) : full L d' n = full L d n := upto_congr fun x hx => by rw [h x hx]
/-! The loop that cuts. -/
theorem Cutting.start (F : Filled k D d) (lt : L < D) (hk : k + 1 ≤ 2 ^ L) : Cutting L k k d d 0 := by
  refine ⟨Nat.le_refl _, fun x h => by rw [if_neg (by omega)], fun x h h' => by omega, ?_, ?_⟩
  · have := F.sum; rw [F.last, this]; simp
  · have := F.sum; rw [show D = L + (D - L) by omega] at this
    exact some_short this hk (by omega)
theorem Cutting.at (C : Cutting L k n d d' cost) : d' n = d n := by rw [C.2.1 n C.1, if_neg (by omega)]
theorem Cutting.next (F : Filled k D d) (C : Cutting L k n d d' cost) (h : L < d' n) (e : ∀ x, d'' x = if x = n then L else d' x) :
    1 ≤ n ∧ Cutting L k (n - 1) d d'' (cost + (2 ^ (D - L) - 2 ^ (D - d' n))) := by
  have a := C.at; obtain ⟨h1, h2, h3, h4, x, hx, lx⟩ := C
  have n1 : x ≠ n := fun g => by subst g; omega
  refine ⟨by omega, by omega, fun y hy => ?_, fun y hy hy' => ?_, ?_, x, by omega, lx⟩
  · rw [e]; by_cases g : y = n
    · rw [if_pos g, if_pos (by omega)]
    · rw [if_neg g, h2 y hy]; by_cases g' : n < y
      · rw [if_pos g', if_pos (by omega)]
      · rw [if_neg g', if_neg (by omega)]
  · by_cases g : y = n
    · subst g; omega
    · exact h3 y (by omega) hy'
  · have N := need_update (L := d k) (n := k + 1) (d := d') (d' := d'') (by omega : n < k + 1) fun y hy => by rw [e, if_neg hy]
    rw [e, if_pos rfl, F.last] at N; rw [F.last] at h4 ⊢
    have e1 : ((2 ^ (D - L) : Nat) : Int) = 2 ^ (D - L) := by simp
    have e2 : ((2 ^ (D - d' n) : Nat) : Int) = 2 ^ (D - d' n) := by simp
    omega
theorem Cutting.stop (F : Filled k D d) (lt : L < D) (hk : k + 1 ≤ 2 ^ L) (C : Cutting L k n d d' cost) (h : ¬ L < d' n) :
    Skipping L k n d' ∧ (∀ x, x ≤ k → d' x = min (d x) L) ∧ ∃ q : Nat, cost = q * 2 ^ (D - L) ∧ 1 ≤ q ∧ q < full L d' (k + 1) ∧ need L d' (k + 1) = 2 ^ L + q := by
  have a := C.at; obtain ⟨h1, h2, h3, h4, x, hx, lx⟩ := C
  have m : ∀ x, x ≤ k → d' x = min (d x) L := fun x hx => by
    rw [h2 x hx]; by_cases g : n < x
    · rw [if_pos g]; have := h3 x g hx; omega
    · rw [if_neg g]; have := F.order x n (by omega) h1; omega
  have S := F.sum; rw [show D = L + (D - L) by omega] at S
  obtain ⟨q, q1, q2, q3, q4⟩ := owed_cut (d := d) (d' := fun x => min (d x) L) (L := L) (B := D - L) (fun _ => rfl) (fun x hx => by have := (F.range x hx).2; omega) (by omega) (by rw [F.last]; omega) S
  rw [← need_same (d' := d') (fun x hx => m x (by omega))] at q1 q2
  rw [← full_same (d' := d') (fun x hx => m x (by omega))] at q4
  rw [show L + (D - L) = D by omega] at q2; rw [F.last, q2] at h4
  refine ⟨⟨h1, fun x a b => by rw [h2 x b, if_pos a], ?_⟩, m, q, ?_, q3, q4, q1⟩
  · obtain ⟨y, y1, y2⟩ := some_less hk (d := d') (by omega) fun x hx => by rw [m x hx]; omega
    exact ⟨y, Classical.byContradiction fun g => by rw [h2 y y1, if_pos (by omega)] at y2; omega, y2⟩
  · have e1 : ((2 ^ D : Nat) : Int) = 2 ^ D := by simp
    have e2 : ((q * 2 ^ (D - L) : Nat) : Int) = q * 2 ^ (D - L) := by simp
    omega
/-! The loops that skip the nodes with `L` bits. -/
theorem Skipping.next (S : Skipping L k n d) (h : d n = L) : 1 ≤ n ∧ Skipping L k (n - 1) d := by
  obtain ⟨a, b, x, h1, h2⟩ := S
  have : x ≠ n := fun g => by subst g; omega
  refine ⟨by omega, by omega, fun y hy hy' => ?_, x, by omega, h2⟩
  by_cases g : y = n
  · subst g; exact h
  · exact b y (by omega) hy'
/-! The loop that finds the last node of each length. -/
theorem Finding.start (S : Skipping L k n d) (h : ∀ j, j < 13 → r j = none') (hL : L ≤ 11) : Finding L k L n d r := by
  obtain ⟨a, b, -⟩ := S
  exact ⟨by omega, Nat.le_refl _, .inl rfl, fun x h1 h2 => by rw [b x (by omega) h2]; exact Nat.le_refl _, fun j _ hj => h j hj,
    fun i h1 h2 => .inl ⟨h i (by omega), fun x h3 h4 => by rw [b x (by omega) h4]; omega⟩⟩
theorem Finding.skip (o : ∀ x y, x ≤ y → y ≤ k → d x ≤ d y) (F : Finding L k c n d r) (h : c ≤ d n) : Finding L k c (n - 1) d r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F
  refine ⟨by omega, h2, h3.imp id fun ⟨y, a, b⟩ => ⟨y, by omega, b⟩, fun x a b => ?_, h5, fun i a b => ?_⟩
  · by_cases g : x = n
    · subst g; exact h
    · exact h4 x (by omega) b
  · rcases h6 i a b with ⟨g, g'⟩ | ⟨g, g'⟩
    · refine .inl ⟨g, fun x a' b' => ?_⟩
      by_cases e : x = n
      · subst e
        rcases h3 with h3 | ⟨y, y1, y2, y3⟩
        · omega
        · have := g' y y1 y2; have := o x y (by omega) y2; omega
      · exact g' x (by omega) b'
    · exact .inr ⟨by omega, g'⟩
theorem Finding.put (F : Finding L k c n d r) (h : d n < c) (h0 : 1 ≤ d n) (e : ∀ j, r' j = if j = L - d n then n else r j) : Finding L k (d n) (n - 1) d r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F
  refine ⟨by omega, by omega, .inr ⟨n, by omega, by omega, rfl⟩, fun x a b => ?_, fun j a b => by rw [e, if_neg (by omega)]; exact h5 j a b, fun i a b => ?_⟩
  · by_cases g : x = n
    · subst g; exact Nat.le_refl _
    · have := h4 x (by omega) b; omega
  · rw [e]; by_cases g : i = L - d n
    · rw [if_pos g]; exact .inr ⟨by omega, by omega, by omega, fun x a' b' => by have := h4 x (by omega) b'; omega⟩
    · rw [if_neg g]
      rcases h6 i a b with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · refine .inl ⟨g1, fun x a' b' => ?_⟩
        by_cases e : x = n
        · subst e; omega
        · exact g2 x (by omega) b'
      · exact .inr ⟨by omega, g2⟩
theorem Finding.lasts (F : Finding L k c p d r) (h : p < 0) : Lasts L k d r := fun i a b => by
  rcases F.2.2.2.2.2 i a b with ⟨g, g'⟩ | ⟨_, g⟩
  · exact .inl ⟨g, fun x hx => g' x (by omega) hx⟩
  · exact .inr g
/-! The loops that pay. -/
theorem Paying.start {q : Nat} (F : Filled k D d) (m : ∀ x, x ≤ k → d' x = min (d x) L) (hL : 1 ≤ L) (S : Skipping L k n d') (G : Finding L k c p d' r) (h : p < 0)
    (q1 : 1 ≤ q) (q2 : q < full L d' (k + 1)) (q3 : need L d' (k + 1) = 2 ^ L + q) : Paying L k n d' r q := by
  refine ⟨⟨fun x y a b => ?_, fun x a => ?_, by rw [q3]; simp, by omega, G.lasts h, fun _ => S.2.1, fun g => by omega⟩, S.1, G.2.2.2.2.1⟩
  · rw [m x (by omega), m y b]; have := F.order x y a b; omega
  · rw [m x a]; have := F.range x a; omega
theorem Paying.skipping (P : Paying L k n d r cost) (h : cost < 0) (h1 : r 1 = none') : Skipping L k n d := by
  obtain ⟨O, a, -⟩ := P
  obtain ⟨x, b, c⟩ := O.less h
  exact ⟨a, O.behind (.inr h1), x, Classical.byContradiction fun g => by have := O.behind (.inr h1) x (by omega) b; omega, c⟩
/-- What was owed when the loop began to look for the last node with less than `L` bits. -/
theorem Paying.moved {m : Nat} (P : Paying L k n d r cost) (S : Skipping L k m d) : Paying L k m d r cost := by
  obtain ⟨O, a, b⟩ := P
  exact ⟨⟨O.order, O.range, O.sum, O.many, O.lasts, fun _ => S.2.1, O.less⟩, S.1, b⟩
theorem Paying.done (P : Paying L k n d r 0) : Filled k L d := by
  obtain ⟨O, -, -⟩ := P
  obtain ⟨a, x, b, c⟩ := O.paid
  exact ⟨O.order, O.range, a, by have := O.order x k b (Nat.le_refl _); have := (O.range k (Nat.le_refl _)).2; omega⟩
end Zstd.Written
