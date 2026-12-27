import Bridge.CodeFacts
import TCB.Counts
/-! How `normalizeCount` of fse and of zstd shares out the `2^L` cells of a table, so that each symbol that is used gets one, and all of them add up. There must be more cells than symbols that
are used, and at most 512. -/
namespace Zstd.Written
open Zstd.Fse
variable {f g : Nat → Nat} {p q : Nat → Int} {n i L N : Nat}
theorem upto_congr (h : ∀ j, j < n → f j = g j) : upto f n = upto g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [upto, upto, ih fun j hj => h j (by omega), h n (by omega)]
theorem upto_le {m : Nat} (h : ∀ j, j < n → f j ≤ m) : upto f n ≤ n * m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [upto, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (ih fun j hj => h j (by omega)) (h n (by omega))
/-- One value is another one. -/
theorem upto_update {k : Nat} (hk : k < n) (h : ∀ j, j ≠ k → f j = g j) : upto f n + g k = upto g n + f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, upto]
    by_cases e : k = n
    · subst e; rw [upto_congr fun j hj => h j (by omega)]; omega
    · have := ih (by omega); rw [h n (by omega)]; omega
theorem upto_mono (h : ∀ j, j < n → f j ≤ g j) : upto f n ≤ upto g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [upto, upto]; exact Nat.add_le_add (ih fun j hj => h j (by omega)) (h n (by omega))
/-- How many symbols are used. -/
def used (f : Nat → Nat) (n : Nat) : Nat := upto (fun j => if f j = 0 then 0 else 1) n
theorem used_le : used f n ≤ n := by have := upto_le (n := n) (f := fun j => if f j = 0 then 0 else 1) (m := 1) fun j _ => by show (if f j = 0 then 0 else 1) ≤ 1; split <;> omega
                                     unfold used; omega
theorem used_count : used f n ≤ upto f n := upto_mono fun j _ => by show (if f j = 0 then 0 else 1) ≤ f j; split <;> omega
theorem upto_used {m : Nat} (h : ∀ j, j < n → f j ≤ m) : upto f n ≤ used f n * m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have a := ih fun j hj => h j (by omega)
    have b := h n (by omega)
    unfold used at *; rw [upto, upto, Nat.add_mul]
    split
    · omega
    · omega
theorem upto_single {k : Nat} (hk : k < n) : f k ≤ upto f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto]
    by_cases e : k = n
    · subst e; omega
    · have := ih (by omega); omega
theorem upto_zero (h : ∀ j, j < n → f j = 0) : upto f n = 0 := by have := upto_le (m := 0) fun j hj => Nat.le_of_eq (h j hj); omega
theorem upto_beyond {f : Nat → Nat} {m n : Nat} (h : ∀ k, m ≤ k → k < n → f k = 0) (l : m ≤ n) : upto f n = upto f m := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            rfl
  | succ n ih =>
    by_cases q : m = n + 1
    · rw [q]
    · simp only [upto, ih (fun k a b => h k a (by omega)) (by omega), h n (by omega) (by omega)]; omega
theorem first_upto {c : List Int} : ∀ {i : Nat}, i ≤ c.length → first c i = upto (fun j => cells (c.getD j 0)) i
  | 0, _ => rfl
  | i + 1, h => by rw [first_succ (by omega), upto, first_upto (by omega)]
theorem cells_other {p : Int} (h : p ≠ -1) : cells p = p.toNat := by unfold cells; exact if_neg h

/-! ### The first way: each its share, rounded, and the largest gets what is left. -/
/-- The share of a symbol that is not rare: at least one cell. -/
theorem share {c : Nat} (hN : 1 ≤ N) (hN' : N ≤ 2 ^ 17) (hL : 5 ≤ L ∧ L ≤ 9) (h : N / 2 ^ L < c) (h' : c ≤ N) : c * (2 ^ 62 / N) ≤ 2 ^ 62 ∧ 1 ≤ c * (2 ^ 62 / N) / 2 ^ (62 - L) ∧ c * (2 ^ 62 / N) / 2 ^ (62 - L) ≤ 2 ^ L := by
  have d := Nat.div_add_mod (2 ^ 62) N
  have m := Nat.mod_lt (2 ^ 62) (show 0 < N by omega)
  have big : N ≤ 2 ^ 62 / N := (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_trans (Nat.mul_le_mul hN' hN') (by decide))
  generalize 2 ^ 62 / N = s at *
  have up : c * s ≤ 2 ^ 62 := by have := Nat.mul_le_mul_right s h'; omega
  have hc : N + 1 ≤ 2 ^ L * c := by
    have := Nat.div_add_mod N (2 ^ L); have := Nat.mod_lt N (Nat.two_pow_pos L)
    have := Nat.mul_le_mul_left (2 ^ L) (show N / 2 ^ L + 1 ≤ c by omega)
    rw [Nat.mul_add] at this; omega
  have lo : 2 ^ 62 ≤ 2 ^ L * (c * s) := by
    have := Nat.mul_le_mul_right s hc
    rw [Nat.add_mul, Nat.mul_assoc] at this; omega
  generalize c * s = y at *
  obtain ⟨l1, l2⟩ := hL
  obtain rfl | rfl | rfl | rfl | rfl : L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
  all_goals refine ⟨up, ?_, ?_⟩ <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega
/-- After `i` symbols: `st` cells are left, and symbol `b` has the most, `bp`. -/
structure First (L N : Nat) (f : Nat → Nat) (p : Nat → Int) (i : Nat) (st : Int) (b : Nat) (bp : Int) : Prop where
  each : ∀ j, j < i → (p j = 0 ↔ f j = 0) ∧ -1 ≤ p j ∧ p j ≤ 513
  sum : st + upto (fun j => cells (p j)) i = ((2 ^ L : Nat) : Int)
  pos : 0 ≤ bp ∧ bp ≤ 513
  big : 0 < bp → b < i ∧ p b = bp
  rare : bp = 0 → b = 0 ∧ ∀ j, j < i → f j ≤ N / 2 ^ L
theorem First.start : First L N f p 0 ((2 ^ L : Nat) : Int) 0 0 := ⟨fun j h => by omega, by simp [upto], by omega, fun h => by omega, fun _ => ⟨rfl, fun j h => by omega⟩⟩
variable {st bp v : Int} {b : Nat}
theorem First.near (h : First L N f p i st b bp) : ((2 ^ L : Nat) : Int) - 513 * i ≤ st ∧ st ≤ ((2 ^ L : Nat) : Int) := by
  have := upto_le (n := i) (f := fun j => cells (p j)) (m := 513) fun j hj => by have := h.each j hj; show cells (p j) ≤ 513; unfold cells; split <;> omega
  have := h.sum; omega
private theorem First.step (h : First L N f p i st b bp) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = v) (h0 : v = 0 ↔ f i = 0) (h1 : -1 ≤ v) (h2 : v ≤ 513) {b' : Nat} {bp' : Int}
    (hb : b' = b ∧ bp' = bp ∧ (bp = 0 → f i ≤ N / 2 ^ L) ∨ b' = i ∧ bp' = v ∧ 0 < v) : First L N f q (i + 1) (st - cells v) b' bp' := by
  have s : upto (fun j => cells (q j)) i = upto (fun j => cells (p j)) i := upto_congr fun j hj => by show cells (q j) = cells (p j); rw [hq j (by omega)]
  refine ⟨fun j hj => ?_, by have := h.sum; rw [upto, s, hv]; omega, ?_, fun x => ?_, fun x => ?_⟩
  · by_cases e : j = i
    · subst e; rw [hv]; exact ⟨h0, h1, h2⟩
    · rw [hq j e]; exact h.each j (by omega)
  · have := h.pos; rcases hb with ⟨-, rfl, -⟩ | ⟨-, rfl, y⟩ <;> omega
  · rcases hb with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · obtain ⟨a, c⟩ := h.big x; exact ⟨by omega, by rw [hq _ (by omega)]; exact c⟩
    · exact ⟨by omega, hv⟩
  · rcases hb with ⟨rfl, rfl, z⟩ | ⟨rfl, rfl, z⟩
    · obtain ⟨a, c⟩ := h.rare x
      refine ⟨a, fun j hj => ?_⟩
      by_cases e : j = i
      · subst e; exact z x
      · exact c j (by omega)
    · omega
theorem First.none (h : First L N f p i st b bp) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = 0) (h0 : f i = 0) : First L N f q (i + 1) st b bp := by
  have := h.step hq hv (by simp [h0]) (by omega) (by omega) (Or.inl ⟨rfl, rfl, fun _ => by rw [h0]; exact Nat.zero_le _⟩)
  rwa [show st - ((cells 0 : Nat) : Int) = st from Int.sub_zero _] at this
theorem First.low (h : First L N f p i st b bp) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = -1) (h0 : f i ≠ 0) (h1 : f i ≤ N / 2 ^ L) : First L N f q (i + 1) (st - 1) b bp :=
  h.step hq hv ⟨fun x => by omega, fun x => absurd x h0⟩ (by omega) (by omega) (Or.inl ⟨rfl, rfl, fun _ => h1⟩)
theorem First.high (h : First L N f p i st b bp) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = v) (h0 : f i ≠ 0) (h1 : 1 ≤ v) (h2 : v ≤ 513) {b' : Nat} {bp' : Int} (hb : b' = b ∧ bp' = bp ∧ ¬ bp < v ∨ b' = i ∧ bp' = v) :
    First L N f q (i + 1) (st - v) b' bp' := by
  have := h.pos
  have := h.step hq hv ⟨fun x => by omega, fun x => absurd x h0⟩ (by omega) h2 (b' := b') (bp' := bp') (by rcases hb with ⟨a, b, c⟩ | ⟨a, b⟩; exact Or.inl ⟨a, b, fun _ => by omega⟩; exact Or.inr ⟨a, b, by omega⟩)
  rwa [cells_other (by omega), Int.toNat_of_nonneg (by omega)] at this
/-- Not all symbols are rare. -/
theorem few_cells (hf : upto f n = N) (hN : 1 ≤ N) (hu : used f n < 2 ^ L) (h : ∀ j, j < n → f j ≤ N / 2 ^ L) : False := by
  have a := upto_used h
  have b := Nat.div_mul_le_self N (2 ^ L)
  have c := Nat.mul_le_mul_right (N / 2 ^ L) hu
  rw [Nat.succ_mul, Nat.mul_comm (2 ^ L)] at c
  generalize N / 2 ^ L = m at *
  obtain rfl : m = 0 := by omega
  omega
theorem First.some (h : First L N f p n st b bp) (hf : upto f n = N) (hN : 1 ≤ N) (hu : used f n < 2 ^ L) : 0 < bp ∧ b < n ∧ p b = bp := by
  by_cases e : bp = 0
  · exact (few_cells hf hN hu (h.rare e).2).elim
  · have := h.pos; exact ⟨by omega, h.big (by omega)⟩
theorem First.done (h : First L N f p n st b bp) (hf : upto f n = N) (hN : 1 ≤ N) (hu : used f n < 2 ^ L) (hs : -st < bp / 2) (hq : ∀ j, j ≠ b → q j = p j) (hv : q b = bp + st) : Shared L n f q := by
  obtain ⟨a, hb, e⟩ := h.some hf hN hu
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases x : j = b
    · subst x; have := (h.each j hj).1; rw [hv]; omega
    · rw [hq j x]; have := h.each j hj; exact ⟨this.1, this.2.1⟩
  · have u := upto_update (f := fun j => cells (q j)) (g := fun j => cells (p j)) hb fun j hj => by show cells (q j) = cells (p j); rw [hq j hj]
    simp only [hv, e] at u
    rw [cells_other (show bp + st ≠ -1 by omega), cells_other (show bp ≠ -1 by omega)] at u
    have := h.sum; omega

/-! ### The second way: rare symbols get one cell, and the others share the rest. `-2` marks those that still wait. -/
/-- The counts of those that wait. -/
def waits (f : Nat → Nat) (p : Nat → Int) (j : Nat) : Nat := if p j = -2 then f j else 0
def had (f : Nat → Nat) (p : Nat → Int) (j : Nat) : Nat := if p j = -2 then 0 else f j
theorem waits_had : ∀ n, upto (waits f p) n + upto (had f p) n = upto f n
  | 0 => rfl
  | n + 1 => by have := waits_had n; rw [upto, upto, upto]; unfold waits had at *; split <;> omega
/-- After `i` symbols: `dist` cells are given to those with at most `one`, and `tot` is what the others count. -/
structure Rare (N one : Nat) (f : Nat → Nat) (p : Nat → Int) (i dist tot : Nat) : Prop where
  each : ∀ j, j < i → (p j = 0 ↔ f j = 0) ∧ -2 ≤ p j ∧ p j ≤ 1 ∧ (p j ≠ -2 → f j ≤ one)
  cells : dist = upto (fun j => cells (p j)) i
  count : tot + upto (had f p) i = N
theorem Rare.start {one : Nat} : Rare N one f p 0 0 N := ⟨fun j h => by omega, rfl, rfl⟩
variable {one dist tot : Nat}
theorem Rare.step (h : Rare N one f p i dist tot) (hq : ∀ j, j ≠ i → q j = p j) (hf : upto f i + f i ≤ N) {dist' tot' : Nat}
    (hv : q i = 0 ∧ f i = 0 ∧ dist' = dist ∧ tot' = tot ∨ (q i = -1 ∨ q i = 1) ∧ f i ≠ 0 ∧ f i ≤ one ∧ dist' = dist + 1 ∧ tot' = tot - f i ∨ q i = -2 ∧ f i ≠ 0 ∧ dist' = dist ∧ tot' = tot) :
    Rare N one f q (i + 1) dist' tot' := by
  have s : upto (fun j => Fse.cells (q j)) i = upto (fun j => Fse.cells (p j)) i := upto_congr fun j hj => by show Fse.cells (q j) = Fse.cells (p j); rw [hq j (by omega)]
  have s' : upto (had f q) i = upto (had f p) i := upto_congr fun j hj => by unfold had; rw [hq j (by omega)]
  have w := waits_had (f := f) (p := p) i
  have hc := h.count
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · by_cases e : j = i
    · subst e; rcases hv with ⟨a, b, -⟩ | ⟨a | a, b, c, -⟩ | ⟨a, b, -⟩ <;> rw [a] <;> omega
    · rw [hq j e]; exact h.each j (by omega)
  · rw [upto, s, ← h.cells]
    rcases hv with ⟨a, -, c, -⟩ | ⟨a | a, -, -, c, -⟩ | ⟨a, -, c, -⟩ <;> rw [a, c] <;> rfl
  · rw [upto, s']; unfold had at *
    rcases hv with ⟨a, b, -, d⟩ | ⟨a | a, -, -, -, d⟩ | ⟨a, -, -, d⟩ <;> rw [a, d] <;> simp <;> omega
/-- All symbols have been looked at: `dist` cells are given, and those that wait count `tot`, which is not 0. -/
structure Half (n : Nat) (f : Nat → Nat) (p : Nat → Int) (dist tot : Nat) : Prop where
  each : ∀ j, j < n → (p j = 0 ↔ f j = 0) ∧ -2 ≤ p j ∧ p j ≤ 1
  cells : dist = upto (fun j => cells (p j)) n
  count : tot = upto (waits f p) n
theorem Half.few (h : Half n f p dist tot) : dist ≤ n := by
  have := upto_le (n := n) (f := fun j => Fse.cells (p j)) (m := 1) fun j hj => by have := h.each j hj; show Fse.cells (p j) ≤ 1; unfold Fse.cells; split <;> omega
  have := h.cells; omega
theorem Rare.half (h : Rare N one f p n dist tot) (hf : upto f n = N) : Half n f p dist tot :=
  ⟨fun j hj => ⟨(h.each j hj).1, (h.each j hj).2.1, (h.each j hj).2.2.1⟩, h.cells, by have := h.count; have := waits_had (f := f) (p := p) n; omega⟩
theorem Rare.some (h : Rare N one f p n dist tot) (hn : n ≤ 12) (hN : 1 ≤ N) (hL : 5 ≤ L) (h1 : one = N * 3 / 2 ^ (L + 1)) : 0 < tot := by
  have a := upto_le (n := n) (f := had f p) (m := one) fun j hj => by unfold had; split; exact Nat.zero_le _; exact (h.each j hj).2.2.2 (by assumption)
  have b : one ≤ N * 3 / 64 := by rw [h1]; exact Nat.div_le_div_left (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 6 ≤ L + 1 by omega)) (show 0 < 64 by decide)
  have := Nat.mul_le_mul hn b
  have := h.count; omega
/-- One more that gets a single cell. -/
theorem Half.single (h : Half n f p dist tot) (hi : i < n) (hp : p i = -2) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = 1) : Half n f q (dist + 1) (tot - f i) ∧ f i ≤ tot := by
  have u := upto_update (f := fun j => Fse.cells (q j)) (g := fun j => Fse.cells (p j)) hi fun j hj => by show Fse.cells (q j) = Fse.cells (p j); rw [hq j hj]
  have w := upto_update (f := waits f q) (g := waits f p) hi fun j hj => by unfold waits; rw [hq j hj]
  simp only [hv, hp] at u
  simp only [waits, hv, hp] at w
  have c1 : Fse.cells 1 = 1 := rfl
  have c2 : Fse.cells (-2) = 0 := rfl
  rw [c1, c2] at u
  have := h.cells; have := h.count
  simp at w
  refine ⟨⟨fun j hj => ?_, by omega, by change _ = upto (waits f q) n; unfold waits at *; omega⟩, by unfold waits at *; omega⟩
  by_cases e : j = i
  · subst e; have := h.each j hj; rw [hv]; omega
  · rw [hq j e]; exact h.each j hj
/-- The last loop, after `i` symbols: `t` counts what is given to those that waited, `2^v` for a cell. -/
structure Rest (n v dist tot mid r : Nat) (f : Nat → Nat) (p : Nat → Int) (i t : Nat) : Prop where
  each : ∀ j, j < n → (p j = 0 ↔ f j = 0) ∧ -2 ≤ p j
  gone : ∀ j, j < i → p j ≠ -2
  cells : upto (fun j => cells (p j)) n = dist + t / 2 ^ v
  count : ∃ u, t = mid + r * u ∧ u + upto (waits f p) n = tot
variable {w mid r t : Nat}
theorem Half.rest (h : Half n f p dist tot) (hm : mid < 2 ^ w) : Rest n w dist tot mid r f p 0 mid :=
  ⟨fun j hj => ⟨(h.each j hj).1, (h.each j hj).2.1⟩, fun j hj => by omega, by rw [Nat.div_eq_of_lt hm, h.cells]; rfl, 0, by simp, by rw [h.count]; omega⟩
theorem Rest.skip (h : Rest n w dist tot mid r f p i t) (hp : p i ≠ -2) : Rest n w dist tot mid r f p (i + 1) t :=
  ⟨h.each, fun j hj => by by_cases e : j = i; subst e; exact hp; exact h.gone j (by omega), h.cells, h.count⟩
theorem Rest.most (h : Rest n w dist tot mid r f p i t) (hi : i < n) (hp : p i = -2) : t + f i * r ≤ mid + r * tot := by
  obtain ⟨u, rfl, e⟩ := h.count
  have := upto_single (f := waits f p) hi
  unfold waits at this e; simp only [hp, if_true] at this
  have := Nat.mul_le_mul_left r (show u + f i ≤ tot by omega)
  rw [Nat.mul_add] at this; rw [Nat.mul_comm (f i)]; omega
theorem Rest.give (h : Rest n w dist tot mid r f p i t) (hi : i < n) (hp : p i = -2) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = (((t + f i * r) / 2 ^ w - t / 2 ^ w : Nat) : Int)) (h1 : 1 ≤ (t + f i * r) / 2 ^ w - t / 2 ^ w) :
    Rest n w dist tot mid r f q (i + 1) (t + f i * r) := by
  have u := upto_update (f := fun j => Fse.cells (q j)) (g := fun j => Fse.cells (p j)) hi fun j hj => by show Fse.cells (q j) = Fse.cells (p j); rw [hq j hj]
  have x := upto_update (f := waits f q) (g := waits f p) hi fun j hj => by unfold waits; rw [hq j hj]
  have wq : waits f q i = 0 := by unfold waits; rw [if_neg (by rw [hv]; omega)]
  have wp : waits f p i = f i := by unfold waits; rw [if_pos hp]
  rw [wq, wp] at x
  have c2 : Fse.cells (-2) = 0 := rfl
  simp only [hv, hp] at u
  rw [c2, cells_other (by omega), Int.toNat_natCast] at u
  obtain ⟨y, e1, e2⟩ := h.count
  refine ⟨fun j hj => ?_, fun j hj => ?_, by have := h.cells; omega, y + f i, by rw [Nat.mul_add, e1, Nat.mul_comm (f i)]; omega, by omega⟩
  · by_cases e : j = i
    · subst e; have := (h.each j hj).1; rw [hv]; omega
    · rw [hq j e]; exact h.each j hj
  · by_cases e : j = i
    · subst e; rw [hv]; omega
    · rw [hq j e]; exact h.gone j (by omega)
/-- What is given at the end: exactly `D` cells. -/
theorem scale {D : Nat} (ht : 0 < tot) (hm : mid = 2 ^ (w - 1) - 1) (hw : 1 ≤ w) (hr : r = (2 ^ w * D + mid) / tot) (hs : tot ≤ mid) : (mid + r * tot) / 2 ^ w = D ∧ mid + r * tot ≤ 2 ^ w * D + 2 * mid ∧ mid < 2 ^ w := by
  have p : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have p0 := Nat.two_pow_pos (w - 1)
  have d := Nat.div_add_mod (2 ^ w * D + mid) tot
  have m := Nat.mod_lt (2 ^ w * D + mid) ht
  rw [← hr, Nat.mul_comm tot] at d
  refine ⟨Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.add_mul, Nat.mul_comm D]; omega), by omega, by omega⟩
theorem Rest.done (h : Rest n w dist tot mid r f p n t) (e : (mid + r * tot) / 2 ^ w = 2 ^ L - dist) (hd : dist ≤ 2 ^ L) : Shared L n f p := by
  obtain ⟨u, e1, e2⟩ := h.count
  have z : upto (waits f p) n = 0 := upto_zero fun j hj => by unfold waits; rw [if_neg (h.gone j hj)]
  obtain rfl : u = tot := by omega
  refine ⟨fun j hj => ⟨(h.each j hj).1, ?_⟩, ?_⟩
  · have := (h.each j hj).2; have := h.gone j hj; omega
  · rw [h.cells, e1, e]; omega
/-! ### In zstd, the second way never fails: each that waits gets a cell. It allows for more symbols than fse has, and all of them can be rare. -/
theorem Half.used (h : Half n f p dist tot) : dist ≤ used f n := by
  rw [h.cells]
  refine upto_mono fun j hj => ?_
  have := h.each j hj
  show Fse.cells (p j) ≤ if f j = 0 then 0 else 1
  unfold Fse.cells; split <;> split <;> omega
/-- What the first loop knows of the symbols that it has seen: those that wait count more than `one`, and those with -1 at most `N / 2^L`. -/
def Sifted (L N one : Nat) (f : Nat → Nat) (p : Nat → Int) (i : Nat) : Prop := ∀ j, j < i → (p j = -2 → one < f j) ∧ (p j = -1 → f j ≤ N / 2 ^ L)
theorem Sifted.step (h : Sifted L N one f p i) (hq : ∀ j, j ≠ i → q j = p j) (h1 : q i = -2 → one < f i) (h2 : q i = -1 → f i ≤ N / 2 ^ L) : Sifted L N one f q (i + 1) := fun j hj => by
  by_cases e : j = i
  · subst e; exact ⟨h1, h2⟩
  · rw [hq j e]; exact h j (by omega)
/-- Those with a cell count at least 1 each. -/
theorem Rare.less (h : Rare N one f p n dist tot) : tot + dist ≤ N := by
  have : dist ≤ upto (had f p) n := by
    rw [h.cells]
    refine upto_mono fun j hj => ?_
    have := h.each j hj
    show Fse.cells (p j) ≤ if p j = -2 then 0 else f j
    unfold Fse.cells; split <;> split <;> omega
  have := h.count; omega
/-- Each that waits counts enough for a cell: its part of `tot` is at least one of the cells that are left. -/
def Fair (L n : Nat) (f : Nat → Nat) (p : Nat → Int) (dist tot : Nat) : Prop := ∀ j, j < n → p j = -2 → tot ≤ f j * (2 ^ L - dist)
/-- Without the second loop. -/
theorem Sifted.fair (h : Sifted L N one f p n) (hd : dist < 2 ^ L) (c : ¬ one < tot / (2 ^ L - dist)) : Fair L n f p dist tot := fun j hj e => by
  have a := (h j hj).1 e
  have p := Nat.div_add_mod tot (2 ^ L - dist)
  have m := Nat.mod_lt tot (show 0 < 2 ^ L - dist by omega)
  have b := Nat.mul_le_mul_right (2 ^ L - dist) (show tot / (2 ^ L - dist) + 1 ≤ f j by omega)
  rw [Nat.succ_mul, Nat.mul_comm (tot / _)] at b
  omega
/-- With fewer codes than cells there is no second loop. -/
theorem Rare.no_second (h : Rare N one f p n dist tot) (hN : N < 2 ^ L) : tot / (2 ^ L - dist) = 0 := by have := h.less; exact Nat.div_eq_of_lt (by omega)
/-- The numbers of the second loop, which has taken `k` symbols. -/
theorem second {T D k o b c T' : Nat} (hb : b ≤ 2 * D) (ha : 3 * T ≤ 2 * (b * o)) (hk : 3 * k ≤ 2 * D) (hT : T' + k * o ≤ T) (hc : 3 * T ≤ 2 * (D * c)) (h0 : 0 < D) : T' ≤ c * (D - k) := by
  obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ D by omega)
  rw [Nat.add_sub_cancel_left]
  generalize hD : k + E = D at *
  have x1 := Nat.mul_le_mul_left D hT
  have x2 := Nat.mul_le_mul_left k ha
  have x3 := Nat.mul_le_mul_left (k * o) hb
  have x4 := Nat.mul_le_mul_left E hc
  have x5 := Nat.mul_le_mul_left T hk
  have x6 : T * D = T * k + T * E := by rw [← hD, Nat.mul_add]
  rw [Nat.mul_add] at x1
  rw [show k * (3 * T) = 3 * (T * k) by ac_rfl, show k * (2 * (b * o)) = 2 * (k * o * b) by ac_rfl] at x2
  rw [show k * o * (2 * D) = 2 * (D * (k * o)) by ac_rfl] at x3
  rw [show E * (3 * T) = 3 * (T * E) by ac_rfl, show E * (2 * (D * c)) = 2 * (D * (c * E)) by ac_rfl] at x4
  rw [show T * (3 * k) = 3 * (T * k) by ac_rfl, show T * (2 * D) = 2 * (T * D) by ac_rfl] at x5
  rw [Nat.mul_comm D T] at x1
  exact Nat.le_of_mul_le_mul_left (show D * T' ≤ D * (c * E) by omega) h0
/-- After `i` symbols of the second loop, which began with `dist` and `tot`: `k` more have a cell, and those that wait count more than `two`. -/
def Second (one two : Nat) (f : Nat → Nat) (p : Nat → Int) (i n dist tot dist' tot' : Nat) : Prop :=
  (∃ k, dist' = dist + k ∧ tot' + k * (one + 1) ≤ tot) ∧ (∀ j, j < n → p j = -2 → one < f j) ∧ ∀ j, j < i → p j = -2 → two < f j
variable {two dist' tot' : Nat}
theorem Sifted.second (h : Sifted L N one f p n) : Second one two f p 0 n dist tot dist tot := ⟨⟨0, rfl, by omega⟩, fun j hj => (h j hj).1, fun j hj => by omega⟩
theorem Second.skip (h : Second one two f p i n dist tot dist' tot') (e : p i = -2 → two < f i) : Second one two f p (i + 1) n dist tot dist' tot' :=
  ⟨h.1, h.2.1, fun j hj x => by by_cases y : j = i; subst y; exact e x; exact h.2.2 j (by omega) x⟩
theorem Second.take (h : Second one two f p i n dist tot dist' tot') (hi : i < n) (hp : p i = -2) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = 1) (hl : f i ≤ tot') : Second one two f q (i + 1) n dist tot (dist' + 1) (tot' - f i) := by
  obtain ⟨⟨k, a, b⟩, c, d⟩ := h
  have := c i hi hp
  refine ⟨⟨k + 1, by omega, by rw [Nat.succ_mul]; omega⟩, fun j hj x => ?_, fun j hj x => ?_⟩
  · by_cases y : j = i
    · subst y; rw [hv] at x; omega
    · rw [hq j y] at x; exact c j hj x
  · by_cases y : j = i
    · subst y; rw [hv] at x; omega
    · rw [hq j y] at x; exact d j (by omega) x
/-- After the second loop. At most half as many symbols are used as there are cells. -/
theorem Second.fair (h : Second one two f p n n dist tot dist' tot') (hh : Half n f p dist' tot') (hu : 2 * used f n ≤ 2 ^ L) (hN : tot ≤ N) (h1 : one = N * 3 / 2 ^ (L + 1)) (h2 : two = tot * 3 / ((2 ^ L - dist) * 2)) :
    Fair L n f p dist' tot' := fun j hj e => by
  obtain ⟨⟨k, a, b⟩, -, d⟩ := h
  have w := d j hj e
  have u := hh.used
  have z := Nat.two_pow_pos L
  have m1 := Nat.lt_mul_div_succ (N * 3) (Nat.two_pow_pos (L + 1))
  rw [← h1, Nat.pow_succ] at m1
  have m2 := Nat.lt_mul_div_succ (tot * 3) (show 0 < (2 ^ L - dist) * 2 by omega)
  rw [← h2] at m2
  have m3 := Nat.mul_le_mul_left ((2 ^ L - dist) * 2) (show two + 1 ≤ f j from w)
  rw [show 2 ^ L * 2 * (one + 1) = 2 * (2 ^ L * (one + 1)) by ac_rfl] at m1
  rw [show (2 ^ L - dist) * 2 * f j = 2 * ((2 ^ L - dist) * f j) by ac_rfl] at m3
  rw [show 2 ^ L - dist' = 2 ^ L - dist - k by omega]
  exact Written.second (b := 2 ^ L) (o := one + 1) (T := tot) (by omega) (by omega) (by omega) b (by omega) (by omega)
/-- So the last loop gives each at least one cell. -/
theorem Fair.cell {D c : Nat} (hc : tot ≤ c * D) (ht : 0 < tot) (hr : r = (2 ^ w * D + mid) / tot) (hs : tot ≤ mid) : 1 ≤ (t + c * r) / 2 ^ w - t / 2 ^ w := by
  have d := Nat.div_add_mod (2 ^ w * D + mid) tot
  have m := Nat.mod_lt (2 ^ w * D + mid) ht
  rw [← hr] at d
  have a := Nat.mul_le_mul_left c (show 2 ^ w * D ≤ tot * r by omega)
  have b := Nat.mul_le_mul_left (2 ^ w) hc
  rw [show c * (2 ^ w * D) = 2 ^ w * (c * D) by ac_rfl, show c * (tot * r) = tot * (c * r) by ac_rfl] at a
  have g : 2 ^ w ≤ c * r := Nat.le_of_mul_le_mul_left (show tot * 2 ^ w ≤ tot * (c * r) by rw [Nat.mul_comm tot (2 ^ w)]; omega) ht
  have := Nat.div_le_div_right (c := 2 ^ w) (Nat.add_le_add_left g t)
  rw [Nat.add_div_right _ (Nat.two_pow_pos w)] at this
  omega
/-- If none waits, `left` cells go in turns to the symbols that have more than none, not counting -1. There is one. -/
structure Round (L n : Nat) (f : Nat → Nat) (p : Nat → Int) (left : Nat) : Prop where
  each : ∀ j, j < n → (p j = 0 ↔ f j = 0) ∧ -1 ≤ p j
  sum : upto (fun j => cells (p j)) n + left = 2 ^ L
  one : ∃ j, j < n ∧ 0 < p j
variable {left : Nat}
theorem Half.round (h : Half n f p dist 0) (hs : ∀ j, j < n → p j = -1 → f j ≤ N / 2 ^ L) (hf : upto f n = N) (hN : 1 ≤ N) (hu : Written.used f n < 2 ^ L) : Round L n f p (2 ^ L - dist) := by
  have w : ∀ j, j < n → p j ≠ -2 := fun j hj e => by
    have := upto_single (f := waits f p) hj
    have := h.count; have := (h.each j hj).1
    unfold waits at *; simp only [e, if_true] at *; omega
  refine ⟨fun j hj => ⟨(h.each j hj).1, by have := h.each j hj; have := w j hj; omega⟩, by have := h.used; have := h.cells; omega, Classical.byContradiction fun x => ?_⟩
  refine few_cells hf hN hu fun j hj => ?_
  have := h.each j hj; have := w j hj
  by_cases e : p j = -1
  · exact hs j hj e
  · have : ¬ 0 < p j := fun y => x ⟨j, hj, y⟩
    rw [(h.each j hj).1.1 (by omega)]; exact Nat.zero_le _
theorem Round.up (h : Round L n f p left) (hi : i < n) (hp : 0 < p i) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = p i + 1) (hl : 0 < left) : Round L n f q (left - 1) := by
  have u := upto_update (f := fun j => Fse.cells (q j)) (g := fun j => Fse.cells (p j)) hi fun j hj => by show Fse.cells (q j) = Fse.cells (p j); rw [hq j hj]
  simp only [hv] at u
  rw [cells_other (show p i + 1 ≠ -1 by omega), cells_other (show p i ≠ -1 by omega)] at u
  refine ⟨fun j hj => ?_, by have := h.sum; omega, ?_⟩
  · by_cases e : j = i
    · subst e; have := (h.each j hj).1; rw [hv]; omega
    · rw [hq j e]; exact h.each j hj
  · exact ⟨i, hi, by omega⟩
theorem Round.done (h : Round L n f p 0) : Shared L n f p := ⟨h.each, by have := h.sum; omega⟩
/-! What that gives for the list of probabilities. -/
theorem Shared.valid {c : List Int} (h : Shared L c.length f fun j => c.getD j 0) (hL : 5 ≤ L ∧ L ≤ 9) : Valid L c := by
  refine ⟨hL, fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := (h.1 j hj).2
    simpa [List.getD_eq_getElem?_getD, hj] using this
  · have := h.2
    rw [← first_upto (Nat.le_refl _)] at this
    rwa [first, List.take_length] at this
end Zstd.Written
