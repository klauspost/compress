import Bridge.TreeLoops
/-! The rest of huff0's `buildCTableLog`: which nodes are used, the lengths that the tree gives them, and the codes. -/
open Go2Lean
namespace Zstd.Written
open Zstd.Huff
variable {h c c' c0 c0' par par' d sym : Nat → Nat} {N k L m s n s' n' f st x y : Nat} {a b : Slice UInt64}
/-! ### The used symbols -/
/-- The nodes `0` to `k` are the used ones of `N` symbols, the highest count first, and those behind are the others. -/
structure Leaves (h : Nat → Nat) (N k : Nat) (sym : Nat → Nat) : Prop where
  size : 1 ≤ k ∧ k < N ∧ N ≤ 256
  lt : ∀ p, p < N → sym p < N
  inj : ∀ p q, p < q → q < N → sym p ≠ sym q
  desc : ∀ x y, x ≤ y → y ≤ k → h (sym y) ≤ h (sym x)
  used : ∀ x, x < N → (h (sym x) ≠ 0 ↔ x ≤ k)
/-- The symbols behind node `k` are not used. -/
def Ending (h : Nat → Nat) (N k : Nat) (c sym : Nat → Nat) : Prop := Sorted h N c sym ∧ k < N ∧ ∀ x, k < x → x < N → c x = 0
theorem Sorted.lt (S : Sorted h N c sym) : ∀ p, p < N → sym p < N := fun p a => (S.own p a).1
theorem Sorted.inj (S : Sorted h N c sym) : ∀ p q, p < q → q < N → sym p ≠ sym q := fun p q a b => (S.desc p q a b).2
theorem Sorted.find (S : Sorted h N c sym) {v : Nat} (hv : v < N) (u : h v ≠ 0) (z : ∀ x, k < x → x < N → c x = 0) : ∃ p, p ≤ k ∧ p < N ∧ sym p = v := by
  obtain ⟨p, a, e⟩ := sym_onto S.lt S.inj v hv
  refine ⟨p, Classical.byContradiction fun g => u ?_, a, e⟩
  rw [← e, ← (S.own p a).2]; exact z p (by omega) a
theorem Ending.start (S : Sorted h N c sym) (h1 : 1 ≤ N) : Ending h N (N - 1) c sym := ⟨S, by omega, fun x a b => by omega⟩
theorem Ending.next (E : Ending h N k c sym) (A : Asked h N L) (z : c k = 0) : 1 ≤ k ∧ Ending h N (k - 1) c sym := by
  obtain ⟨S, lt, E⟩ := E
  have E' : ∀ x, k - 1 < x → x < N → c x = 0 := fun x a b => by
    by_cases t : x = k
    · rw [t]; exact z
    · exact E x (by omega) b
  have : 1 ≤ k := Classical.byContradiction fun g => by
    obtain ⟨p, a, b, e⟩ := S.find (k := 0) (v := N - 1) (by have := A.1; omega) A.2.2.1 fun x a b => E x (by omega) b
    apply A.2.2.1; rw [← e, ← (S.own p b).2, show p = k by omega]; exact z
  exact ⟨this, S, by omega, E'⟩
theorem Ending.done (E : Ending h N k c sym) (A : Asked h N L) (u : c k ≠ 0) : Leaves h N k sym := by
  obtain ⟨S, lt, E⟩ := E
  obtain ⟨i, i1, i2⟩ := A.2.2.2.1
  obtain ⟨p, p1, p2, p3⟩ := S.find (v := N - 1) (by omega) A.2.2.1 E
  obtain ⟨q, q1, q2, q3⟩ := S.find (v := i) (by omega) i2 E
  have d' : ∀ x y, x ≤ y → y < N → c y ≤ c x := fun x y a b => by
    by_cases t : x = y
    · rw [t]; exact Nat.le_refl _
    · exact (S.desc x y (by omega) b).1
  refine ⟨⟨?_, lt, A.2.1⟩, S.lt, S.inj, fun x y a b => ?_, fun x hx => ⟨fun g => ?_, fun g => ?_⟩⟩
  · have : p ≠ q := fun e => by rw [e, q3] at p3; omega
    omega
  · rw [← (S.own x (by omega)).2, ← (S.own y (by omega)).2]; exact d' x y a (by omega)
  · rw [← (S.own x hx).2] at g; exact Classical.byContradiction fun t => g (E x (by omega) hx)
  · rw [← (S.own x hx).2]; have := d' x k g lt; omega
theorem upto_part {f : Nat → Nat} {n m : Nat} (l : n ≤ m) : upto f n ≤ upto f m := by
  induction m with
  | zero => rw [show n = 0 by omega]; exact Nat.le_refl _
  | succ m ih =>
    by_cases e : n = m + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
theorem Leaves.sum (U : Leaves h N k sym) (A : Asked h N L) : upto (fun x => h (sym x)) (k + 1) ≤ 2 ^ 19 - 2 := by
  have := upto_part (f := fun x => h (sym x)) (n := k + 1) (m := N) (by have := U.size; omega)
  rw [sym_sum U.lt U.inj] at this; exact Nat.le_trans this A.2.2.2.2.1
theorem Leaves.room (U : Leaves h N k sym) (A : Asked h N L) : k + 1 ≤ 2 ^ L := by
  have z := U.size
  have := upto_part (f := fun x => if h (sym x) = 0 then 0 else 1) (n := k + 1) (m := N) (by omega)
  rw [sym_sum (f := fun j => if h j = 0 then 0 else 1) U.lt U.inj, upto_congr (g := fun _ => 1) fun j hj => ite_eq_right ((U.used j (by omega)).2 (by omega)), upto_one] at this
  exact Nat.le_trans this A.2.2.2.2.2.2.2
theorem Leaves.one (U : Leaves h N k sym) : ∀ x, x ≤ k → 1 ≤ h (sym x) := fun x hx => Nat.pos_of_ne_zero ((U.used x (by have := U.size; omega)).2 hx)
/-! ### The tree -/
theorem Merging.to (M : Merging k st c0 par c m s n) (hc : ∀ x, x < m → c' x = c x) (hp : ∀ x, Took k st s n x → par' x = par x) (e : ∀ x, x ≤ k → c0' x = c0 x) : Merging k st c0' par' c' m s n := by
  obtain ⟨lt, B, ⟨hi, C⟩, same, one⟩ := M
  have bd := B.bounds
  exact ⟨lt, B.to hp, ⟨hi, C.to lt B hc hp⟩, fun x hx => by rw [hc x (by omega), e x hx]; exact same x hx, fun g x a b => by rw [hc x b]; exact one (fun y hy => e y hy ▸ g y hy) x a b⟩
/-- The tree has the nodes below `m`. The first `s` leaves and the inner nodes from `n` on wait for a parent. The nodes from `m` to `f` have a count that no real one has. -/
structure Growing (h : Nat → Nat) (N k m s n f : Nat) (a : Slice UInt64) : Prop where
  size : a.data.size = 512
  leaves : Leaves h N k (sy a)
  merging : Merging k N (fun x => h (sy a x)) (pa a) (cs a) m s n
  low : N < m ∧ m ≤ N + k
  fake : ∀ x, m ≤ x → x < f → cs a x = 2 ^ 30
theorem Growing.first (z : b.data.size = 512) (U : Leaves h N k (sy a)) (own : ∀ x, x < N → cs a x = h (sy a x)) (e1 : ∀ q, sy b q = sy a q)
    (e2 : ∀ q, pa b q = if q = k ∨ q = k - 1 then N else pa a q) (e3 : ∀ q, cs b q = if q = N then cs a k + cs a (k - 1) else cs a q) : Growing h N k (N + 1) (k - 1) N (N + 1) b := by
  have z' := U.size
  have E : sy b = sy a := funext e1
  refine ⟨z, E ▸ U, ?_, by omega, fun x a b => by omega⟩
  rw [E]
  refine (Merging.start (par := pa a) (c := cs a) z'.2.1 fun x hx => own x (by omega)).step U.desc (a := k) (b := k - 1) (.inl ⟨by omega, by omega, by omega, rfl, by omega, fun g => absurd g (Nat.lt_irrefl _)⟩) e2 e3
theorem Growing.fill (G : Growing h N k m s n f a) (z : b.data.size = 512) (l : m ≤ f) (e1 : ∀ q, sy b q = sy a q) (e2 : ∀ q, pa b q = pa a q) (e3 : ∀ q, cs b q = if q = f then 2 ^ 30 else cs a q) :
    Growing h N k m s n (f + 1) b := by
  have E : sy b = sy a := funext e1
  refine ⟨z, E ▸ G.leaves, G.merging.to (fun x hx => by rw [e3, ite_eq_right (by omega)]) (fun x _ => e2 x) (fun x _ => by rw [E]), G.low, fun x l1 l2 => ?_⟩
  rw [e3]; by_cases t : x = f
  · rw [ite_eq_left t]
  · rw [ite_eq_right t]; exact G.fake x l1 (by omega)
theorem Growing.step (G : Growing h N k m s n f a) (P : Picked (cs a) m s n x y s' n') (l : m < N + k) (z : b.data.size = 512) (e1 : ∀ q, sy b q = sy a q)
    (e2 : ∀ q, pa b q = if q = x ∨ q = y then m else pa a q) (e3 : ∀ q, cs b q = if q = m then cs a x + cs a y else cs a q) : Growing h N k (m + 1) s' n' f b := by
  have E : sy b = sy a := funext e1
  refine ⟨z, E ▸ G.leaves, ?_, by have := G.low; omega, fun q l1 l2 => by rw [e3, ite_eq_right (by omega)]; exact G.fake q (by omega) l2⟩
  rw [E]; exact G.merging.step G.leaves.desc P e2 e3
/-- What the two comparisons say. -/
theorem Growing.pick (G : Growing h N k m s n (N + k) a) (A : Asked h N L) (l : m < N + k) :
    (front (cs a) s < cs a n → 1 ≤ s ∧ (front (cs a) (s - 1) < cs a n → Picked (cs a) m s n (s - 1) (s - 2) (s - 2) n ∧ 2 ≤ s) ∧ (¬ front (cs a) (s - 1) < cs a n → Picked (cs a) m s n (s - 1) n (s - 1) (n + 1))) ∧
    (¬ front (cs a) s < cs a n → (front (cs a) s < cs a (n + 1) → Picked (cs a) m s n n (s - 1) (s - 1) (n + 1) ∧ 1 ≤ s) ∧ (¬ front (cs a) s < cs a (n + 1) → Picked (cs a) m s n n (n + 1) s (n + 2))) := by
  have := G.leaves.sum A
  exact G.merging.pick G.low.1 (by omega) (by omega) (G.fake m (Nat.le_refl _) l)
/-! ### The lengths -/
theorem Merging.lengths (M : Merging k st c0 par c (st + k) s n) (h1 : 1 ≤ k) (hc : ∀ x, x ≤ k → 1 ≤ c0 x) (ht : upto c0 (k + 1) ≤ 2 ^ 19 - 2) :
    ∃ d, Depths k st par d ∧ Filled k (d k) d ∧ ∀ x, x ≤ k ∨ st ≤ x ∧ x < st + k → d x ≤ 37 := by
  obtain ⟨d, D⟩ := Depths.some M h1
  have S := M.short D h1 hc ht
  have o := D.order M.lt h1 M.built
  exact ⟨d, D, ⟨o, fun x hx => ⟨by rw [D.leaf x hx]; omega, o x k hx (Nat.le_refl _)⟩, D.kraft M.lt h1 M.built fun x hx => o x k hx (Nat.le_refl _), rfl⟩, fun x hx => hx.elim (S.1 x) fun g => S.2 x g.1 g.2⟩
/-- The inner nodes from `n` on have their lengths, and the first `m` leaves. -/
structure Spread (h : Nat → Nat) (N k n m : Nat) (a : Slice UInt64) : Prop where
  size : a.data.size = 512
  leaves : Leaves h N k (sy a)
  up : ∀ x, x ≤ k ∨ N ≤ x ∧ x < N + k - 1 → N ≤ pa a x ∧ pa a x < N + k ∧ x < pa a x
  lens : ∃ d, Depths k N (pa a) d ∧ Filled k (d k) d ∧ (∀ x, x ≤ k ∨ N ≤ x ∧ x < N + k → d x ≤ 37) ∧ (∀ x, n ≤ x → x < N + k → bs a x = d x) ∧ ∀ x, x < m → bs a x = d x
theorem Growing.done (G : Growing h N k (N + k) s n f a) (A : Asked h N L) (z : b.data.size = 512) (e1 : ∀ q, sy b q = sy a q) (e2 : ∀ q, pa b q = pa a q) (e3 : bs b (N + k - 1) = 0) : Spread h N k (N + k - 1) 0 b := by
  have E : sy b = sy a := funext e1
  have E' : pa b = pa a := funext e2
  have k1 := G.leaves.size
  obtain ⟨rfl, rfl⟩ := G.merging.built.done k1.1
  obtain ⟨d, D, F, S⟩ := G.merging.lengths k1.1 G.leaves.one (G.leaves.sum A)
  refine ⟨z, E ▸ G.leaves, fun x hx => ?_, d, E' ▸ D, F, S, fun x l1 l2 => ?_, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  · rw [E']; exact G.merging.built.parent G.merging.lt x (by unfold Took; omega)
  · rw [show x = N + k - 1 by omega, e3, D.root]
theorem Spread.inner (S : Spread h N k (n + 1) 0 a) (l1 : N ≤ n) (l2 : n < N + k - 1) (z : b.data.size = 512) (e1 : ∀ q, sy b q = sy a q) (e2 : ∀ q, pa b q = pa a q)
    (e3 : ∀ q, bs b q = if q = n then bs a (pa a n) + 1 else bs a q) : Spread h N k n 0 b := by
  have E : sy b = sy a := funext e1
  have E' : pa b = pa a := funext e2
  have u := S.up n (.inr ⟨l1, l2⟩)
  obtain ⟨d, D, F, M, I, J⟩ := S.lens
  refine ⟨z, E ▸ S.leaves, E' ▸ S.up, d, E' ▸ D, F, M, fun x g1 g2 => ?_, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  rw [e3]; by_cases t : x = n
  · rw [ite_eq_left t, t, D.inner n l1 l2, I _ (by omega) u.2.1]
  · rw [ite_eq_right t]; exact I x (by omega) g2
theorem Spread.leaf (S : Spread h N k N n a) (l : n ≤ k) (z : b.data.size = 512) (e1 : ∀ q, sy b q = sy a q) (e2 : ∀ q, pa b q = pa a q)
    (e3 : ∀ q, bs b q = if q = n then bs a (pa a n) + 1 else bs a q) : Spread h N k N (n + 1) b := by
  have E : sy b = sy a := funext e1
  have E' : pa b = pa a := funext e2
  have u := S.up n (.inl l); have k1 := S.leaves.size
  obtain ⟨d, D, F, M, I, J⟩ := S.lens
  refine ⟨z, E ▸ S.leaves, E' ▸ S.up, d, E' ▸ D, F, M, fun x g1 g2 => ?_, fun x hx => ?_⟩
  · rw [e3, ite_eq_right (by omega)]; exact I x g1 g2
  · rw [e3]; by_cases t : x = n
    · rw [ite_eq_left t, t, D.leaf n l, I _ u.1 u.2.1]
    · rw [ite_eq_right t]; exact J x (by omega)
/-- The length of a parent is small, so that one more fits in a byte. -/
theorem Spread.small (S : Spread h N k n m a) (l : x ≤ k ∨ N ≤ x ∧ x < N + k - 1) (g : n ≤ pa a x) : bs a (pa a x) ≤ 37 := by
  have u := S.up x l
  obtain ⟨d, -, -, M, I, -⟩ := S.lens
  rw [I _ g u.2.1]; exact M _ (.inr ⟨u.1, u.2.1⟩)
theorem Spread.filled (S : Spread h N k n (k + 1) a) : bs a k ≤ 37 ∧ Filled k (bs a k) (bs a) := by
  obtain ⟨d, -, F, M, -, J⟩ := S.lens
  have J : ∀ x, x ≤ k → bs a x = d x := fun x hx => J x (by omega)
  rw [J k (Nat.le_refl _)]
  exact ⟨M k (.inl (Nat.le_refl _)), fun x y l l' => by rw [J x (by omega), J y l']; exact F.order x y l l', fun x hx => by rw [J x hx]; exact F.range x hx,
    (upto_congr fun j hj => by rw [J j (by omega)]).trans F.sum, J k (Nat.le_refl _)⟩
/-! ### The codes -/
/-- The nodes `0` to `k` are the used symbols, with the lengths of a complete code whose longest has `L` bits. -/
structure Limited (h : Nat → Nat) (N k L : Nat) (a : Slice UInt64) : Prop where
  size : a.data.size = 512
  leaves : Leaves h N k (sy a)
  log : 1 ≤ L ∧ L ≤ 11
  filled : Filled k L (bs a)
/-- How many symbols have the weight `w`. -/
abbrev heavy (L k : Nat) (d : Nat → Nat) (w : Nat) : Nat := upto (fun x => if weight L (d x) = w then 1 else 0) (k + 1)
theorem Filled.whole (F : Filled k L d) : acc (heavy L k d) L = 2 ^ L := by rw [← need_acc fun x hx => F.range x (by omega)]; exact F.sum
theorem Filled.heavy_len (F : Filled k L d) {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ L) : heavy L k d (L + 1 - l) = upto (fun x => if d x = l then 1 else 0) (k + 1) :=
  upto_congr fun x hx => by
    have r := F.range x (by omega)
    rw [weight_of (by omega)]
    by_cases t : d x = l
    · rw [ite_eq_left t, ite_eq_left (by omega)]
    · rw [ite_eq_right t, ite_eq_right (by omega)]
/-- `v` is the first code of `n` bits, and `val` has that of each longer length. -/
structure Starting (L k : Nat) (d : Nat → Nat) (n v : Nat) (val : Nat → Nat) : Prop where
  le : n ≤ L
  here : v * 2 ^ (L - n) = acc (heavy L k d) (L - n)
  behind : ∀ l, n < l → l ≤ L → val l * 2 ^ (L - l) = acc (heavy L k d) (L - l)
theorem Starting.start {val : Nat → Nat} : Starting L k d L 0 val := ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl, fun l a b => by omega⟩
theorem Starting.small {v : Nat} {val : Nat → Nat} (S : Starting L k d n v val) (F : Filled k L d) : v ≤ 2 ^ n := by
  have := acc_mono (R := heavy L k d) (m := L - n) (n := L) (by omega)
  rw [← S.here, F.whole, show (2 : Nat) ^ L = 2 ^ n * 2 ^ (L - n) by rw [← Nat.pow_add]; congr 1; have := S.le; omega] at this
  exact Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos _)
theorem Starting.next {v : Nat} {val val' : Nat → Nat} (S : Starting L k d n v val) (F : Filled k L d) (h1 : 1 ≤ n) (e : ∀ l, val' l = if l = n then v else val l) :
    Starting L k d (n - 1) ((v + upto (fun x => if d x = n then 1 else 0) (k + 1)) / 2) val' := by
  refine ⟨by have := S.le; omega, ?_, fun l a b => ?_⟩
  · rw [← F.heavy_len h1 S.le]; exact start_next F.whole h1 S.le S.here
  · rw [e]; by_cases t : l = n
    · rw [ite_eq_left t, t]; exact S.here
    · rw [ite_eq_right t]; exact S.behind l (by omega) b
/-- The first `n` symbols have their codes `vals`, and `val` has the next one of each length. -/
structure Valued (L : Nat) (lens : List Nat) (n : Nat) (val vals : Nat → Nat) : Prop where
  next : ∀ l, 1 ≤ l → l ≤ L → ∃ v, v * 2 ^ (L - l) = acc (cnt (lens.map (weight L))) (L - l) ∧ val l = v + cnt ((lens.take n).map (weight L)) (weight L l)
  done : ∀ x, x < n → lens.getD x 0 ≠ 0 → vals x < 2 ^ lens.getD x 0 ∧ first (lens.map (weight L)) x = vals x * 2 ^ (L - lens.getD x 0)
theorem Valued.start {lens : List Nat} {val vals : Nat → Nat} (S : ∀ l, 0 < l → l ≤ L → val l * 2 ^ (L - l) = acc (heavy L k d) (L - l)) (G : Given L d sym (k + 1) lens) : Valued L lens 0 val vals := by
  refine ⟨fun l h1 h2 => ⟨val l, ?_, rfl⟩, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  rw [S l h1 h2]; exact acc_congr fun w a _ => (G.cnt w a).symm
theorem weight_inj {l l' : Nat} (h : l ≤ L) (h' : l' ≤ L) (e : weight L l = weight L l') : l = l' := by unfold weight at e; split at e <;> split at e <;> omega
theorem Valued.code {lens : List Nat} {val vals : Nat → Nat} (V : Valued L lens n val vals) (C : Complete L lens) (hn : n < lens.length) (u : lens.getD n 0 ≠ 0) :
    lens.getD n 0 ≤ L ∧ val (lens.getD n 0) < 2 ^ lens.getD n 0 ∧ first (lens.map (weight L)) n = val (lens.getD n 0) * 2 ^ (L - lens.getD n 0) := by
  have l : lens.getD n 0 ≤ L := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; exact C.2.2.1 _ (List.getElem_mem _)
  obtain ⟨v, e, e'⟩ := V.next _ (Nat.pos_of_ne_zero u) l
  rw [e']; exact ⟨l, code_of C.2.2.2.2.2 hn u l e⟩
theorem Valued.step {lens : List Nat} {val val' vals vals' : Nat → Nat} (V : Valued L lens n val vals) (C : Complete L lens) (hn : n < lens.length)
    (e : ∀ l, 1 ≤ l → l ≤ L → val' l = if l = lens.getD n 0 then val l + 1 else val l) (e' : ∀ x, vals' x = if x = n then val (lens.getD n 0) else vals x) : Valued L lens (n + 1) val' vals' := by
  have g : lens.getD n 0 = lens[n] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl
  refine ⟨fun l h1 h2 => ?_, fun x hx u => ?_⟩
  · obtain ⟨v, q, q'⟩ := V.next l h1 h2
    refine ⟨v, q, ?_⟩
    have ln : lens[n] ≤ L := C.2.2.1 _ (List.getElem_mem _)
    rw [e l h1 h2, List.take_succ_eq_append_getElem hn, List.map_append, Huff.cnt, List.count_append, List.map_singleton, List.count_singleton, q', g]
    by_cases t : l = lens[n]
    · rw [ite_eq_left t, ite_eq_left (by rw [t]; exact beq_self_eq_true _)]; rfl
    · rw [ite_eq_right t, ite_eq_right fun j => t (weight_inj h2 ln (eq_of_beq j).symm)]; rfl
  · rw [e']; by_cases t : x = n
    · subst t; rw [ite_eq_left rfl]; exact (V.code C hn u).2
    · rw [ite_eq_right t]; exact V.done x (by omega) u
/-- The lengths of the tree are what the symbols need. -/
theorem Limited.complete {lens : List Nat} (M : Limited h N k L a) (A : h (N - 1) ≠ 0) (G : Given L (bs a) (sy a) (k + 1) lens) (z : lens.length = N) : Complete L lens := by
  have U := M.leaves; have s := U.size
  obtain ⟨p, p1, p2⟩ := sym_onto U.lt U.inj (N - 1) (by omega)
  exact G.complete z (by omega) M.log M.filled.range M.filled.sum ⟨k, Nat.le_refl _, M.filled.last⟩ (fun p hp => U.lt p (by omega)) ⟨p, (U.used p p1).1 (p2 ▸ A), p2⟩
theorem Limited.coded {lens vals : List Nat} {val : Nat → Nat} (M : Limited h N k L a) (A : h (N - 1) ≠ 0) (G : Given L (bs a) (sy a) (k + 1) lens) (z : lens.length = N)
    (V : Valued L lens N val fun x => vals.getD x 0) : Chosen ((List.range N).map h) lens vals L := by
  have U := M.leaves; have s := U.size
  have len : ((List.range N).map h).length = N := by rw [List.length_map, List.length_range]
  have get : ∀ x, x < N → ((List.range N).map h).getD x 0 = h x := fun x hx => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]; rfl
  refine ⟨M.complete A G z, z.trans len.symm, fun x hx => ?_, fun x hx u => V.done x (len ▸ hx) u⟩
  rw [len] at hx; rw [get x hx]
  obtain ⟨p, p1, p2⟩ := sym_onto U.lt U.inj x hx
  by_cases t : p ≤ k
  · have a := G.set p (by omega); have b := M.filled.range p t; have c := (U.used p p1).2 t
    rw [p2] at a c; rw [a]; exact ⟨fun g => by omega, fun g => absurd g c⟩
  · have g := G.other x fun q hq e => by
      rcases Nat.lt_or_gt_of_ne (show p ≠ q by omega) with g | g
      · omega
      · exact U.inj q p g p1 (e.trans p2.symm)
    exact ⟨fun _ => Classical.byContradiction fun u => t ((U.used p p1).1 (p2.symm ▸ u)), fun _ => g⟩
end Zstd.Written
