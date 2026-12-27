import Bridge.WrittenShare
/-! Huffman's algorithm as huff0's `buildCTableLog` runs it, and why the lengths that it gives fill a table. Leaves are the nodes `0` to `k`, and
the inner ones begin at `st`. Leaves are taken from the last on, inner nodes from the first on. -/
namespace Zstd.Written
/-- The nodes below `m` are made. Of the leaves the first `s` are left, and of the inner nodes those from `n` on. `par` has the parent of each node that is taken. -/
inductive Built (k st : Nat) (par : Nat → Nat) : Nat → Nat → Nat → Prop
  | init : Built k st par st (k + 1) st
  | ss {m s n} : Built k st par m (s + 2) n → par (s + 1) = m → par s = m → Built k st par (m + 1) s n
  | sn {m s n} : Built k st par m (s + 1) n → n < m → par s = m → par n = m → Built k st par (m + 1) s (n + 1)
  | nn {m s n} : Built k st par m s n → n + 1 < m → par n = m → par (n + 1) = m → Built k st par (m + 1) s (n + 2)
/-- The nodes that have a parent. -/
def Took (k st s n x : Nat) : Prop := s ≤ x ∧ x ≤ k ∨ st ≤ x ∧ x < n
variable {k st m s n : Nat} {par par' : Nat → Nat} {w c d : Nat → Nat}
theorem Built.bounds (h : Built k st par m s n) : s ≤ k + 1 ∧ st ≤ n ∧ n ≤ m ∧ (st < m → n < m) ∧ s + 2 * m = k + 1 + st + n := by
  induction h <;> omega
/-- What the parents of other nodes are does not matter. -/
theorem Built.to (h : Built k st par m s n) (e : ∀ x, Took k st s n x → par' x = par x) : Built k st par' m s n := by
  induction h with
  | init => exact .init
  | ss h a b ih =>
    have B := h.bounds
    exact .ss (ih fun x t => e x (by unfold Took at *; omega)) (by rw [e _ (by unfold Took; omega), a]) (by rw [e _ (by unfold Took; omega), b])
  | sn h l a b ih =>
    have B := h.bounds
    exact .sn (ih fun x t => e x (by unfold Took at *; omega)) l (by rw [e _ (by unfold Took; omega), a]) (by rw [e _ (by unfold Took; omega), b])
  | nn h l a b ih =>
    have B := h.bounds
    exact .nn (ih fun x t => e x (by unfold Took at *; omega)) l (by rw [e _ (by unfold Took; omega), a]) (by rw [e _ (by unfold Took; omega), b])
/-- A parent is an inner node that was made later. -/
theorem Built.parent (hk : k < st) (h : Built k st par m s n) : ∀ x, Took k st s n x → st ≤ par x ∧ par x < m ∧ x < par x := by
  induction h with
  | init => intro x t; unfold Took at t; omega
  | @ss m s n h a b ih =>
    have B := h.bounds; intro x t
    by_cases e : x = s + 1
    · subst e; omega
    by_cases e : x = s
    · subst e; omega
    have := ih x (by unfold Took at *; omega); omega
  | @sn m s n h l a b ih =>
    have B := h.bounds; intro x t
    by_cases e : x = s
    · subst e; omega
    by_cases e : x = n
    · subst e; omega
    have := ih x (by unfold Took at *; omega); omega
  | @nn m s n h l a b ih =>
    have B := h.bounds; intro x t
    by_cases e : x = n
    · subst e; omega
    by_cases e : x = n + 1
    · subst e; omega
    have := ih x (by unfold Took at *; omega); omega
/-- An earlier leaf has a later parent, and an earlier inner node an earlier one. -/
theorem Built.order (hk : k < st) (h : Built k st par m s n) : (∀ x y, s ≤ x → x ≤ y → y ≤ k → par y ≤ par x) ∧ ∀ x y, st ≤ x → x ≤ y → y < n → par x ≤ par y := by
  induction h with
  | init => exact ⟨by omega, by omega⟩
  | @ss m s n h a b ih =>
    have B := h.bounds; have P := h.parent hk
    refine ⟨fun x y h1 h2 h3 => ?_, ih.2⟩
    have hy : par y ≤ m := by
      by_cases e : y = s
      · subst e; omega
      by_cases e : y = s + 1
      · subst e; omega
      have := P y (by unfold Took; omega); omega
    by_cases e : x = s
    · subst e; omega
    by_cases e : x = s + 1
    · subst e; omega
    exact ih.1 x y (by omega) h2 h3
  | @sn m s n h l a b ih =>
    have B := h.bounds; have P := h.parent hk
    constructor
    · intro x y h1 h2 h3
      by_cases e : x = s
      · subst e
        by_cases e : y = x
        · subst e; omega
        have := P y (by unfold Took; omega); omega
      exact ih.1 x y (by omega) h2 h3
    · intro x y h1 h2 h3
      by_cases e : y = n
      · subst e
        by_cases e : x = y
        · subst e; omega
        have := P x (by unfold Took; omega); omega
      exact ih.2 x y h1 h2 (by omega)
  | @nn m s n h l a b ih =>
    have B := h.bounds; have P := h.parent hk
    refine ⟨ih.1, fun x y h1 h2 h3 => ?_⟩
    have hx : par x ≤ m := by
      by_cases e : x = n
      · subst e; omega
      by_cases e : x = n + 1
      · subst e; omega
      have := P x (by unfold Took; omega); omega
    by_cases e : y = n
    · subst e; omega
    by_cases e : y = n + 1
    · subst e; omega
    exact ih.2 x y h1 h2 (by omega)
/-- The sum over the nodes that have no parent yet. -/
def opened (w : Nat → Nat) (m s n : Nat) : Nat := upto w s + upto (fun i => w (n + i)) (m - n)
theorem upto_front {f : Nat → Nat} {n : Nat} : upto f (n + 1) = f 0 + upto (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [upto]
  | succ n ih => rw [upto, ih, upto]; omega
theorem opened_new (h : n ≤ m) : opened w (m + 1) s n = opened w m s n + w m := by
  unfold opened; rw [Nat.succ_sub h, upto, show n + (m - n) = m by omega]; omega
theorem opened_leaf : opened w m (s + 1) n = opened w m s n + w s := by unfold opened; rw [upto]; omega
theorem opened_inner (h : n < m) : opened w m s n = opened w m s (n + 1) + w n := by
  have c : upto (fun i => w (n + (i + 1))) (m - (n + 1)) = upto (fun i => w (n + 1 + i)) (m - (n + 1)) := upto_congr fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1]
  unfold opened; rw [show m - n = (m - (n + 1)) + 1 by omega, upto_front, Nat.add_zero, c]; omega
/-- If each node has half of what its parent has, the nodes without a parent have as much as all leaves had. -/
theorem Built.sum (hk : k < st) (h : Built k st par m s n) (hw : ∀ x, Took k st s n x → 2 * w x = w (par x)) : opened w m s n = upto w (k + 1) := by
  induction h with
  | init => unfold opened; rw [Nat.sub_self]; rfl
  | @ss m s n h a b ih =>
    have B := h.bounds
    have h1 := hw (s + 1) (by unfold Took; omega); have h2 := hw s (by unfold Took; omega); rw [a] at h1; rw [b] at h2
    rw [← ih fun x t => hw x (by unfold Took at *; omega), opened_new B.2.2.1, opened_leaf, opened_leaf]; omega
  | @sn m s n h l a b ih =>
    have B := h.bounds
    have h1 := hw s (by unfold Took; omega); have h2 := hw n (by unfold Took; omega); rw [a] at h1; rw [b] at h2
    rw [← ih fun x t => hw x (by unfold Took at *; omega), opened_new (by omega), opened_leaf, opened_inner l]; omega
  | @nn m s n h l a b ih =>
    have B := h.bounds
    have h1 := hw n (by unfold Took; omega); have h2 := hw (n + 1) (by unfold Took; omega); rw [a] at h1; rw [b] at h2
    rw [← ih fun x t => hw x (by unfold Took at *; omega), opened_new (by omega), opened_inner (n := n) (by omega), show opened w m s (n + 1) = opened w m s (n + 2) + w (n + 1) from opened_inner l]; omega
/-- The depths, from the root down. -/
structure Depths (k st : Nat) (par d : Nat → Nat) : Prop where
  root : d (st + k - 1) = 0
  inner : ∀ x, st ≤ x → x < st + k - 1 → d x = d (par x) + 1
  leaf : ∀ x, x ≤ k → d x = d (par x) + 1
theorem Built.done (h : Built k st par (st + k) s n) (h1 : 1 ≤ k) : s = 0 ∧ n = st + k - 1 := by have := h.bounds; omega
/-- An earlier leaf has no longer code. -/
theorem Depths.order (D : Depths k st par d) (hk : k < st) (h1 : 1 ≤ k) (h : Built k st par (st + k) s n) : ∀ x y, x ≤ y → y ≤ k → d x ≤ d y := by
  obtain ⟨rfl, rfl⟩ := h.done h1
  have O := h.order hk; have P := h.parent hk
  have I : ∀ q x y, st + k - 1 - x ≤ q → st ≤ x → x ≤ y → y ≤ st + k - 1 → d y ≤ d x := by
    intro q
    induction q with
    | zero => intro x y a b c e; have : x = y := by omega
              subst this; exact Nat.le_refl _
    | succ q ih =>
      intro x y a b c e
      by_cases r : y = st + k - 1
      · subst r; rw [D.root]; exact Nat.zero_le _
      rw [D.inner x b (by omega), D.inner y (by omega) (by omega)]
      have p := P x (.inr ⟨b, by omega⟩); have q := P y (.inr ⟨by omega, by omega⟩)
      exact Nat.succ_le_succ (ih _ _ (by omega) p.1 (O.2 x y b c (by omega)) (by omega))
  intro x y a b
  rw [D.leaf x (by omega), D.leaf y b]
  have p := P x (.inl ⟨by omega, by omega⟩); have q := P y (.inl ⟨by omega, b⟩)
  exact Nat.succ_le_succ (I _ _ _ (Nat.le_refl _) q.1 (O.1 x y (Nat.zero_le _) a b) (by omega))
/-- The codes fill the table: the lengths satisfy Kraft's equation. `D` is any length that none is above. -/
theorem Depths.kraft {K : Nat} (D : Depths k st par d) (hk : k < st) (h1 : 1 ≤ k) (h : Built k st par (st + k) s n) (hK : ∀ x, x ≤ k → d x ≤ K) : upto (fun x => 2 ^ (K - d x)) (k + 1) = 2 ^ K := by
  obtain ⟨rfl, rfl⟩ := h.done h1
  have P := h.parent hk
  -- Inner nodes are above leaves, but a proof of that is longer than to use a larger length.
  have G : ∀ Q, (∀ x, x < st + k → d x ≤ Q) → upto (fun x => 2 ^ (Q - d x)) (k + 1) = 2 ^ Q := by
    intro Q hQ
    rw [← h.sum (w := fun x => 2 ^ (Q - d x)) hk]
    · unfold opened; rw [show st + k - (st + k - 1) = 1 by omega]; simp [upto, D.root]
    · intro x t
      have e : d x = d (par x) + 1 := by rcases t with t | t; exact D.leaf x t.2; exact D.inner x t.1 t.2
      have b := hQ x (by unfold Took at t; omega)
      show 2 * 2 ^ (Q - d x) = 2 ^ (Q - d (par x))
      rw [← Nat.pow_succ', show (Q - d x).succ = Q - d (par x) by omega]
  let Q := K + upto d (st + k)
  have hQ : ∀ x, x < st + k → d x ≤ Q := fun x hx => Nat.le_trans (upto_single hx) (Nat.le_add_left _ _)
  have g := G Q hQ
  have e : upto (fun x => 2 ^ (Q - d x)) (k + 1) = upto (fun x => 2 ^ (K - d x)) (k + 1) * 2 ^ (Q - K) := by
    have : ∀ j, j ≤ k + 1 → upto (fun x => 2 ^ (Q - d x)) j = upto (fun x => 2 ^ (K - d x)) j * 2 ^ (Q - K) := by
      intro j
      induction j with
      | zero => intro _; simp [upto]
      | succ j ih => intro hj; rw [upto, upto, ih (by omega), Nat.add_mul, ← Nat.pow_add]; have := hK j (by omega); have : K ≤ Q := Nat.le_add_right _ _; congr 2; omega
    exact this _ (Nat.le_refl _)
  rw [e, show (2 : Nat) ^ Q = 2 ^ K * 2 ^ (Q - K) by rw [← Nat.pow_add]; congr 1; have : K ≤ Q := Nat.le_add_right _ _; omega] at g
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) g
/-- What the counts `c` are while the tree is made: `hi` is at least that of each node that has a parent, and at most that of each that has none. -/
structure Counts (k st : Nat) (par c : Nat → Nat) (m s n hi : Nat) : Prop where
  low : ∀ x, Took k st s n x → c x ≤ hi
  leaves : ∀ x, x < s → hi ≤ c x
  inner : ∀ x, n ≤ x → x < m → hi ≤ c x ∧ c x ≤ 2 * hi
  grow : ∀ x y, n ≤ x → x ≤ y → y < m → c x ≤ c y
  once : ∀ x, Took k st s n x → c x ≤ c (par x)
  twice : ∀ x, Took k st s n x → Took k st s n (par x) → 2 * c x ≤ c (par (par x))
  sum : opened c m s n = upto c (k + 1)
/-- Two nodes `a` and `b` that no open one is below get the parent `m`. -/
theorem Counts.step {hi a b s' n' : Nat} (hk : k < st) (B : Built k st par m s n) (C : Counts k st par c m s n hi) (hs : s' ≤ s) (hn : n ≤ n' ∧ n' ≤ m)
    (t : ∀ x, Took k st s' n' x ↔ Took k st s n x ∨ x = a ∨ x = b) (na : ¬ Took k st s n a ∧ a < m) (nb : ¬ Took k st s n b ∧ b < m) (ne : a ≠ b)
    (pa : par a = m) (pb : par b = m) (cm : c m = c a + c b) (ab : c a ≤ c b) (ha : hi ≤ c a)
    (min : (∀ x, x < s' → c b ≤ c x) ∧ ∀ x, n' ≤ x → x < m → c b ≤ c x) (o : opened c m s n = opened c m s' n' + c a + c b) : Counts k st par c (m + 1) s' n' (c b) := by
  have P := B.parent hk
  have nm : ¬ Took k st s n m := fun h => by have := P m h; omega
  refine ⟨fun x h => ?_, min.1, fun x h1 h2 => ?_, fun x y h1 h2 h3 => ?_, fun x h => ?_, fun x h h' => ?_, ?_⟩
  · rcases (t x).1 h with h | rfl | rfl
    · have := C.low x h; omega
    · exact ab
    · exact Nat.le_refl _
  · by_cases e : x = m
    · subst e; omega
    have := min.2 x h1 (by omega); have := C.inner x (by omega) (by omega); omega
  · by_cases e : y = m
    · subst e
      by_cases e : x = y
      · subst e; exact Nat.le_refl _
      have := C.inner x (by omega) (by omega); omega
    exact C.grow x y (by omega) h2 (by omega)
  · rcases (t x).1 h with h | rfl | rfl
    · exact C.once x h
    · rw [pa, cm]; omega
    · rw [pb, cm]; omega
  · rcases (t x).1 h with h | rfl | rfl
    · rcases (t _).1 h' with h' | e | e
      · exact C.twice x h h'
      · rw [e, pa, cm]; have := C.low x h; omega
      · rw [e, pb, cm]; have := C.low x h; omega
    · rw [pa] at h'; rcases (t _).1 h' with h' | e | e
      · exact absurd h' nm
      · omega
      · omega
    · rw [pb] at h'; rcases (t _).1 h' with h' | e | e
      · exact absurd h' nm
      · omega
      · omega
  · rw [opened_new hn.2, cm, ← C.sum, o]; omega
/-- A code of `l` bits needs a count of `2^(l/2)` at the top: each second parent has twice the count. -/
theorem Counts.depth {hi : Nat} (D : Depths k st par d) (hk : k < st) (h1 : 1 ≤ k) (h : Built k st par (st + k) s n) (C : Counts k st par c (st + k) s n hi) :
    ∀ x, x < st + k → (x ≤ k ∨ st ≤ x) → 2 ^ (d x / 2) * c x ≤ upto c (k + 1) := by
  obtain ⟨rfl, rfl⟩ := h.done h1
  have P := h.parent hk
  have top : c (st + k - 1) = upto c (k + 1) := by
    rw [← C.sum]; unfold opened; rw [show st + k - (st + k - 1) = 1 by omega]; simp [upto]
  have G : ∀ q x, d x ≤ q → x < st + k → (x ≤ k ∨ st ≤ x) → 2 ^ (d x / 2) * c x ≤ upto c (k + 1) := by
    intro q
    induction q using Nat.strongRecOn with
    | _ q ih =>
      intro x hd hx hx'
      by_cases r : x = st + k - 1
      · subst r; rw [D.root, top]; simp
      have tk : Took k st 0 (st + k - 1) x := by unfold Took; omega
      have dx : d x = d (par x) + 1 := by rcases tk with t | t; exact D.leaf x t.2; exact D.inner x t.1 t.2
      have p := P x tk
      by_cases r' : par x = st + k - 1
      · rw [dx, r', D.root]; have := C.once x tk; rw [r', top] at this; simpa using this
      have tk' : Took k st 0 (st + k - 1) (par x) := by unfold Took; omega
      have dp : d (par x) = d (par (par x)) + 1 := D.inner _ p.1 (by omega)
      have p' := P _ tk'
      have a := ih (d (par (par x))) (by omega) _ (Nat.le_refl _) p'.2.1 (.inr p'.1)
      have b := C.twice x tk tk'
      rw [dx, dp, show (d (par (par x)) + 1 + 1) / 2 = d (par (par x)) / 2 + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ b) a
  exact fun x => G _ x (Nat.le_refl _)
theorem Counts.short {hi : Nat} (D : Depths k st par d) (hk : k < st) (h1 : 1 ≤ k) (h : Built k st par (st + k) s n) (C : Counts k st par c (st + k) s n hi)
    (hc : ∀ x, x ≤ k → 1 ≤ c x) (ht : upto c (k + 1) ≤ 2 ^ 19 - 2) : ∀ x, x ≤ k → d x ≤ 37 := by
  intro x hx
  have a := C.depth D hk h1 h x (by omega) (.inl hx)
  have b := Nat.le_trans (Nat.mul_le_mul_left (2 ^ (d x / 2)) (hc x hx)) (Nat.le_trans a ht)
  rw [Nat.mul_one] at b
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt b (by decide : 2 ^ 19 - 2 < 2 ^ 19)); omega
end Zstd.Written
