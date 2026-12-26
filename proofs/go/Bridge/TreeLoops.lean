import Bridge.TreeState
/-! The steps of the loops in huff0's `buildCTableLog` that make the tree, and what sorting the symbols does not change. -/
namespace Zstd.Written
/-! ### Sorted symbols are all the symbols -/
section
variable {f g : Nat → Nat} {N n v : Nat} {sym : Nat → Nat}
/-- `f` without the symbols of the first `n` nodes. -/
def without (f sym : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | n + 1 => fun v => if v = sym n then 0 else without f sym n v
theorem without_new (h : ∀ p, p < n → sym p ≠ v) : without f sym n v = f v := by
  induction n with
  | zero => rfl
  | succ n ih => show (if v = sym n then 0 else _) = _; rw [ite_eq_right fun e => h n (by omega) e.symm]; exact ih fun p hp => h p (by omega)
theorem without_sum (lt : ∀ p, p < N → sym p < N) (inj : ∀ p q, p < q → q < N → sym p ≠ sym q) (hn : n ≤ N) :
    upto (fun p => f (sym p)) n + upto (without f sym n) N = upto f N := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    have := ih (by omega)
    have U := upto_update (f := without f sym (n + 1)) (g := without f sym n) (lt n (by omega)) fun j hj => by show (if j = sym n then 0 else _) = _; rw [ite_eq_right hj]
    rw [without_new fun p hp => inj p n hp (by omega), show without f sym (n + 1) (sym n) = 0 from ite_eq_left rfl] at U
    show upto (fun p => f (sym p)) n + f (sym n) + _ = _
    omega
theorem without_some (h : without (fun _ => 1) sym n v = 0) : ∃ p, p < n ∧ sym p = v := by
  refine Classical.byContradiction fun g => ?_
  rw [without_new fun p hp e => g ⟨p, hp, e⟩] at h; omega
theorem upto_one : upto (fun _ => 1) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => show upto _ n + 1 = _; rw [ih]
/-- Each symbol is in a node. -/
theorem sym_onto (lt : ∀ p, p < N → sym p < N) (inj : ∀ p q, p < q → q < N → sym p ≠ sym q) (v : Nat) (hv : v < N) : ∃ p, p < N ∧ sym p = v := by
  have S := without_sum (f := fun _ => 1) lt inj (Nat.le_refl N)
  rw [upto_one] at S
  have := upto_single (f := without (fun _ => 1) sym N) hv
  exact without_some (by omega)
/-- A sum over the nodes is one over the symbols. -/
theorem sym_sum (lt : ∀ p, p < N → sym p < N) (inj : ∀ p q, p < q → q < N → sym p ≠ sym q) : upto (fun p => f (sym p)) N = upto f N := by
  have S := without_sum (f := f) lt inj (Nat.le_refl N)
  have : upto (without f sym N) N = 0 := upto_zero fun v hv => by
    obtain ⟨p, a, rfl⟩ := sym_onto lt inj v hv
    have : ∀ n, p < n → without f sym n (sym p) = 0 := fun n hn => by
      induction n with
      | zero => omega
      | succ n ih => show (if _ then _ else _) = _; split; rfl; next c => exact ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hn) fun e => c (by rw [e]))
    exact this N a
  omega
end
/-! ### The loop that makes the inner nodes -/
variable {k st m s n a b s' n' : Nat} {c c0 c' par par' d : Nat → Nat}
theorem opened_same {w w' : Nat → Nat} (hs : s ≤ m) (h : ∀ x, x < m → w' x = w x) (hn : n ≤ m) : opened w' m s n = opened w m s n := by
  unfold opened; rw [upto_congr fun j hj => h j (by omega), upto_congr (n := m - n) (f := fun i => w' (n + i)) (g := fun i => w (n + i)) fun j hj => h _ (by omega)]
/-- What the counts and parents of nodes are that are not made, or not taken, does not matter. -/
theorem Counts.to {hi : Nat} (hk : k < st) (B : Built k st par m s n) (C : Counts k st par c m s n hi) (hc : ∀ x, x < m → c' x = c x) (hp : ∀ x, Took k st s n x → par' x = par x) : Counts k st par' c' m s n hi := by
  have b := B.bounds; have P := B.parent hk
  have lt : ∀ x, Took k st s n x → x < m := fun x h => by unfold Took at h; omega
  refine ⟨fun x h => by rw [hc x (lt x h)]; exact C.low x h, fun x h => by rw [hc x (by omega)]; exact C.leaves x h, fun x h h' => by rw [hc x h']; exact C.inner x h h',
    fun x y h h' h'' => by rw [hc x (by omega), hc y h'']; exact C.grow x y h h' h'', fun x h => ?_, fun x h h' => ?_, ?_⟩
  · rw [hp x h, hc x (lt x h), hc _ (P x h).2.1]; exact C.once x h
  · rw [hp x h] at h' ⊢; rw [hp _ h', hc x (lt x h), hc _ (P _ h').2.1]; exact C.twice x h h'
  · rw [opened_same (by omega) hc b.2.2.1, C.sum]; exact (upto_congr fun j hj => hc j (by omega)).symm
/-- The nodes below `m` are made, the first `s` leaves and the inner nodes from `n` on are left. `c0` has the counts of the leaves. -/
structure Merging (k st : Nat) (c0 par c : Nat → Nat) (m s n : Nat) : Prop where
  lt : k < st
  built : Built k st par m s n
  counts : ∃ hi, Counts k st par c m s n hi
  same : ∀ x, x ≤ k → c x = c0 x
  some : (∀ x, x ≤ k → 1 ≤ c0 x) → ∀ x, st ≤ x → x < m → 1 ≤ c x
theorem Merging.start (lt : k < st) (same : ∀ x, x ≤ k → c x = c0 x) : Merging k st c0 par c st (k + 1) st := by
  refine ⟨lt, .init, ⟨0, ⟨fun x h => by unfold Took at h; omega, fun _ _ => Nat.zero_le _, fun x h h' => by omega, fun x y h h' h'' => by omega, fun x h => by unfold Took at h; omega, fun x h => by unfold Took at h; omega, ?_⟩⟩, same, fun _ x h h' => by omega⟩
  unfold opened; rw [Nat.sub_self]; rfl
/-- The two nodes that the loop takes next, when `x` leaves and the inner nodes from `y` on are left after them. -/
def Picked (c : Nat → Nat) (m s n a b s' n' : Nat) : Prop :=
  a = s - 1 ∧ b = s - 2 ∧ s' = s - 2 ∧ n' = n ∧ 2 ≤ s ∧ (n < m → c b ≤ c n) ∨
  a = s - 1 ∧ b = n ∧ s' = s - 1 ∧ n' = n + 1 ∧ 1 ≤ s ∧ n < m ∧ c a ≤ c b ∧ (2 ≤ s → c b ≤ c (s - 2)) ∨
  a = n ∧ b = s - 1 ∧ s' = s - 1 ∧ n' = n + 1 ∧ 1 ≤ s ∧ n < m ∧ c a ≤ c b ∧ (n + 1 < m → c b ≤ c (n + 1)) ∨
  a = n ∧ b = n + 1 ∧ s' = s ∧ n' = n + 2 ∧ n + 1 < m ∧ (1 ≤ s → c b ≤ c (s - 1))
theorem Merging.step (M : Merging k st c0 par c m s n) (desc : ∀ x y, x ≤ y → y ≤ k → c0 y ≤ c0 x) (P : Picked c m s n a b s' n')
    (hp : ∀ x, par' x = if x = a ∨ x = b then m else par x) (hc : ∀ x, c' x = if x = m then c a + c b else c x) : Merging k st c0 par' c' (m + 1) s' n' := by
  obtain ⟨lt, B, ⟨hi, C⟩, same, one⟩ := M
  have bd := B.bounds
  have de : ∀ x y, x ≤ y → y ≤ k → c y ≤ c x := fun x y h h' => by rw [same x (by omega), same y h']; exact desc x y h h'
  have nT : ∀ x, x = a ∨ x = b → ¬ Took k st s n x := fun x h t => by unfold Took at t; unfold Picked at P; omega
  have hp' : ∀ x, Took k st s n x → par' x = par x := fun x t => by rw [hp, ite_eq_right fun g => nT x g t]
  have hc' : ∀ x, x < m → c' x = c x := fun x h => by rw [hc, ite_eq_right (by omega)]
  have B' := B.to hp'
  have C' := C.to lt B hc' hp'
  have am : a < m := by unfold Picked at P; omega
  have bm : b < m := by unfold Picked at P; omega
  have pa : par' a = m := by rw [hp, ite_eq_left (.inl rfl)]
  have pb : par' b = m := by rw [hp, ite_eq_left (.inr rfl)]
  have cm : c' m = c' a + c' b := by rw [hc' a am, hc' b bm, hc, ite_eq_left rfl]
  have grow := C.grow
  have open' : ∀ x, x < s ∨ n ≤ x ∧ x < m → hi ≤ c x := fun x h => h.elim (C.leaves x) fun h => (C.inner x h.1 h.2).1
  have L1 : 1 ≤ s → opened c' m s n = opened c' m (s - 1) n + c' (s - 1) := fun h => by have := opened_leaf (w := c') (m := m) (s := s - 1) (n := n); rwa [show s - 1 + 1 = s by omega] at this
  have L2 : 2 ≤ s → opened c' m (s - 1) n = opened c' m (s - 2) n + c' (s - 2) := fun h => by have := opened_leaf (w := c') (m := m) (s := s - 2) (n := n); rwa [show s - 2 + 1 = s - 1 by omega] at this
  refine ⟨lt, ?_, ⟨c' b, ?_⟩, fun x h => by rw [hc' x (by omega)]; exact same x h, fun g x h h' => ?_⟩
  · unfold Picked at P
    rcases P with ⟨rfl, rfl, rfl, rfl, h, -⟩ | ⟨rfl, rfl, rfl, rfl, h, h', -⟩ | ⟨rfl, rfl, rfl, rfl, h, h', -⟩ | ⟨rfl, rfl, rfl, rfl, h, -⟩
    · obtain ⟨q, rfl⟩ : ∃ q, s = q + 2 := ⟨s - 2, by omega⟩; exact .ss B' pa pb
    · obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩; exact .sn B' h' pa pb
    · obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩; exact .sn B' h' pb pa
    · exact .nn B' h pa pb
  · refine Counts.step lt B' C' (a := a) (b := b) ?_ ?_ (fun x => ?_) ⟨nT a (.inl rfl), am⟩ ⟨nT b (.inr rfl), bm⟩ ?_ pa pb cm ?_ ?_ ⟨fun x h => ?_, fun x h h' => ?_⟩ ?_
    · unfold Picked at P; omega
    · unfold Picked at P; omega
    · unfold Took; unfold Picked at P; omega
    · unfold Picked at P; omega
    · rw [hc' a am, hc' b bm]
      rcases P with ⟨rfl, rfl, rfl, rfl, h, -⟩ | P | P | ⟨rfl, rfl, rfl, rfl, h, -⟩
      · exact de _ _ (by omega) (by omega)
      · exact P.2.2.2.2.2.2.1
      · exact P.2.2.2.2.2.2.1
      · exact grow _ _ (Nat.le_refl _) (by omega) h
    · rw [hc' a am]; exact open' a (by unfold Picked at P; omega)
    · rw [hc' b bm, hc' x (by unfold Picked at P; omega)]
      rcases P with ⟨rfl, rfl, rfl, rfl, h, -⟩ | ⟨rfl, rfl, rfl, rfl, h, h', -, g⟩ | ⟨rfl, rfl, rfl, rfl, h, h', -, g⟩ | ⟨rfl, rfl, rfl, rfl, h', g⟩
      · exact de _ _ (by omega) (by omega)
      · exact Nat.le_trans (g (by omega)) (de _ _ (by omega) (by omega))
      · exact de _ _ (by omega) (by omega)
      · exact Nat.le_trans (g (by omega)) (de _ _ (by omega) (by omega))
    · rw [hc' b bm, hc' x h']
      rcases P with ⟨rfl, rfl, rfl, rfl, h1, g⟩ | ⟨rfl, rfl, rfl, rfl, h1, h2, -, g⟩ | ⟨rfl, rfl, rfl, rfl, h1, h2, -, g⟩ | ⟨rfl, rfl, rfl, rfl, h2, g⟩
      · exact Nat.le_trans (g (by omega)) (grow _ _ (Nat.le_refl _) h h')
      · exact grow _ _ (Nat.le_refl _) (by omega) h'
      · exact Nat.le_trans (g (by omega)) (grow _ _ (by omega) h h')
      · exact grow _ _ (by omega) (by omega) h'
    · unfold Picked at P
      rcases P with ⟨rfl, rfl, rfl, rfl, h, -⟩ | ⟨rfl, rfl, rfl, rfl, h, h', -⟩ | ⟨rfl, rfl, rfl, rfl, h, h', -⟩ | ⟨rfl, rfl, rfl, rfl, h, -⟩
      · rw [L1 (by omega), L2 h]; omega
      · rw [L1 h, opened_inner h']; omega
      · rw [L1 h, opened_inner h']
      · rw [show a + 2 = a + 1 + 1 from rfl, opened_inner (show a < m by omega), opened_inner h]; omega
  · by_cases e : x = m
    · have : 1 ≤ c b := by
        by_cases l : b ≤ k
        · rw [same b l]; exact g b l
        · exact one g b (by unfold Picked at P; omega) bm
      rw [e, cm, hc' a am, hc' b bm]; omega
    · rw [hc' x (by omega)]; exact one g x h (by omega)
/-- No open node has a count above the sum of all. -/
theorem Merging.open_le (M : Merging k st c0 par c m s n) (x : Nat) (h : x < s ∨ n ≤ x ∧ x < m) : c x ≤ upto c0 (k + 1) := by
  obtain ⟨lt, B, ⟨hi, C⟩, same, one⟩ := M
  rw [← upto_congr (f := c) fun j hj => same j (by omega), ← C.sum]; unfold opened
  rcases h with h | h
  · have := upto_single (f := c) h; omega
  · have := upto_single (f := fun i => c (n + i)) (n := m - n) (k := x - n) (by omega); rw [show n + (x - n) = x by omega] at this; omega
/-- What stands at place `i` of the leaves that are left: the barrier, if there is none. -/
def front (c : Nat → Nat) (s : Nat) : Nat := if s = 0 then 2 ^ 31 else c (s - 1)
/-- The loop compares the last leaf with the first inner node, twice. Nodes that are not made have the count `2^30`. -/
theorem Merging.pick (M : Merging k st c0 par c m s n) (hm : st < m) (hr : m < st + k) (T : upto c0 (k + 1) < 2 ^ 30) (fake : c m = 2 ^ 30) :
    (front c s < c n → 1 ≤ s ∧ (front c (s - 1) < c n → Picked c m s n (s - 1) (s - 2) (s - 2) n ∧ 2 ≤ s) ∧ (¬ front c (s - 1) < c n → Picked c m s n (s - 1) n (s - 1) (n + 1))) ∧
    (¬ front c s < c n → (front c s < c (n + 1) → Picked c m s n n (s - 1) (s - 1) (n + 1) ∧ 1 ≤ s) ∧ (¬ front c s < c (n + 1) → Picked c m s n n (n + 1) s (n + 2))) := by
  have b := M.built.bounds; have O := M.open_le
  have n0 := O n (.inr ⟨Nat.le_refl _, by omega⟩)
  have s0 : ∀ q, 1 ≤ q → q ≤ s → front c q = c (q - 1) ∧ c (q - 1) < 2 ^ 30 := fun q h h' => ⟨ite_eq_right (by omega), by have := O (q - 1) (.inl (by omega)); omega⟩
  have z : front c 0 = 2 ^ 31 := rfl
  constructor
  · intro h1
    have s1 : 1 ≤ s := Classical.byContradiction fun g => by rw [show s = 0 by omega, z] at h1; omega
    rw [(s0 s s1 (Nat.le_refl _)).1] at h1
    refine ⟨s1, fun h2 => ?_, fun h2 => ?_⟩
    · have s2 : 2 ≤ s := Classical.byContradiction fun g => by rw [show s - 1 = 0 by omega, z] at h2; omega
      rw [(s0 (s - 1) (by omega) (by omega)).1, show s - 1 - 1 = s - 2 by omega] at h2
      exact ⟨.inl ⟨rfl, rfl, rfl, rfl, s2, fun _ => Nat.le_of_lt h2⟩, s2⟩
    · refine .inr (.inl ⟨rfl, rfl, rfl, rfl, s1, by omega, Nat.le_of_lt h1, fun s2 => ?_⟩)
      rw [(s0 (s - 1) (by omega) (by omega)).1, show s - 1 - 1 = s - 2 by omega] at h2; omega
  · intro h1
    have n1 : 1 ≤ s → c (s - 1) < 2 ^ 30 ∧ front c s = c (s - 1) := fun h => ⟨(s0 s h (Nat.le_refl _)).2, (s0 s h (Nat.le_refl _)).1⟩
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have s1 : 1 ≤ s := Classical.byContradiction fun g => by
        rw [show s = 0 by omega, z] at h2
        by_cases e : n + 1 = m
        · rw [e, fake] at h2; omega
        · have := O (n + 1) (.inr ⟨by omega, by omega⟩); omega
      rw [(n1 s1).2] at h1 h2
      exact ⟨.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, s1, by omega, by omega, fun _ => Nat.le_of_lt h2⟩)), s1⟩
    · have nm : n + 1 < m := Classical.byContradiction fun g => by
        have e : n + 1 = m := by omega
        rw [e, fake] at h2
        have := n1 (by omega); omega
      exact .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, nm, fun s1 => by rw [(n1 s1).2] at h2; omega⟩))
/-! ### The lengths -/
/-- The way up from `x` to the root `R`, with `f` as a limit. -/
def climb (par : Nat → Nat) (R : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x = R then 0 else climb par R f (par x) + 1
theorem climb_enough {R : Nat} (up : ∀ x, x ≠ R → x ≤ R → (x ≤ k ∨ st ≤ x) → st ≤ par x ∧ par x ≤ R ∧ x < par x) : ∀ f g x, R - x < f → R - x < g → x ≤ R → (x ≤ k ∨ st ≤ x) → climb par R f x = climb par R g x
  | 0, _, _, h, _, _, _ => by omega
  | _ + 1, 0, _, _, h, _, _ => by omega
  | f + 1, g + 1, x, h, h', hx, t => by
    show (if x = R then 0 else _) = if x = R then 0 else _
    by_cases e : x = R
    · rw [ite_eq_left e, ite_eq_left e]
    · have u := up x e hx t
      rw [ite_eq_right e, ite_eq_right e, climb_enough up f g (par x) (by omega) (by omega) u.2.1 (.inr u.1)]
theorem Depths.some (M : Merging k st c0 par c (st + k) s n) (h1 : 1 ≤ k) : ∃ d, Depths k st par d := by
  obtain ⟨rfl, rfl⟩ := M.built.done h1
  have P := M.built.parent M.lt; have lt := M.lt
  have up : ∀ x, x ≠ st + k - 1 → x ≤ st + k - 1 → (x ≤ k ∨ st ≤ x) → st ≤ par x ∧ par x ≤ st + k - 1 ∧ x < par x := fun x a b t => by have := P x (by unfold Took; omega); omega
  have next : ∀ x, x ≠ st + k - 1 → x ≤ st + k - 1 → (x ≤ k ∨ st ≤ x) → climb par (st + k - 1) (st + k) x = climb par (st + k - 1) (st + k) (par x) + 1 := fun x a b t => by
    have u := up x a b t
    obtain ⟨f, e⟩ : ∃ f, st + k = f + 1 := ⟨st + k - 1, by omega⟩
    have : climb par (st + k - 1) (f + 1) x = climb par (st + k - 1) f (par x) + 1 := ite_eq_right a
    rw [climb_enough up (st + k) f (par x) (by omega) (by omega) u.2.1 (.inr u.1), ← this, ← e]
  refine ⟨climb par (st + k - 1) (st + k), ?_, fun x a b => next x (by omega) (by omega) (.inr a), fun x a => next x (by omega) (by omega) (.inl a)⟩
  obtain ⟨f, e⟩ : ∃ f, st + k = f + 1 := ⟨st + k - 1, by omega⟩
  rw [e]; exact ite_eq_left rfl
/-- No way up is long. -/
theorem Merging.short (M : Merging k st c0 par c (st + k) s n) (D : Depths k st par d) (h1 : 1 ≤ k) (hc : ∀ x, x ≤ k → 1 ≤ c0 x) (ht : upto c0 (k + 1) ≤ 2 ^ 19 - 2) :
    (∀ x, x ≤ k → d x ≤ 37) ∧ ∀ x, st ≤ x → x < st + k → d x ≤ 37 := by
  obtain ⟨lt, B, ⟨hi, C⟩, same, one⟩ := M
  have s : upto c (k + 1) = upto c0 (k + 1) := upto_congr fun j hj => same j (by omega)
  have A := C.short D lt h1 B (fun x h => by rw [same x h]; exact hc x h) (by rw [s]; exact ht)
  refine ⟨A, fun x a b => ?_⟩
  have O := C.depth D lt h1 B x b (.inr a)
  have cx := one hc x a b
  have b' := Nat.le_trans (Nat.mul_le_mul_left (2 ^ (d x / 2)) cx) (Nat.le_trans O (s ▸ ht))
  rw [Nat.mul_one] at b'
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt b' (by decide : 2 ^ 19 - 2 < 2 ^ 19)); omega
end Zstd.Written
