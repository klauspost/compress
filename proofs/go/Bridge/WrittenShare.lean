import Bridge.CodeFacts
/-! How fse's `normalizeCount` shares out the `2^L` cells of a table among at most 12 symbols, so that each symbol that is used gets one, and all of them add up. -/
namespace Zstd.Written
open Zstd.Fse
/-- The sum of the first `n` values. -/
def upto (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => upto f n + f n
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
theorem upto_single {k : Nat} (hk : k < n) : f k ≤ upto f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto]
    by_cases e : k = n
    · subst e; omega
    · have := ih (by omega); omega
theorem upto_zero (h : ∀ j, j < n → f j = 0) : upto f n = 0 := by have := upto_le (m := 0) fun j hj => Nat.le_of_eq (h j hj); omega
theorem first_upto {c : List Int} : ∀ {i : Nat}, i ≤ c.length → first c i = upto (fun j => cells (c.getD j 0)) i
  | 0, _ => rfl
  | i + 1, h => by rw [first_succ (by omega), upto, first_upto (by omega)]
theorem cells_other {p : Int} (h : p ≠ -1) : cells p = p.toNat := by unfold cells; exact if_neg h

/-- All cells are shared out: `p` has the probabilities for the counts in `f`. -/
def Shared (L n : Nat) (f : Nat → Nat) (p : Nat → Int) : Prop := (∀ j, j < n → (p j = 0 ↔ f j = 0) ∧ -1 ≤ p j) ∧ upto (fun j => cells (p j)) n = 2 ^ L

/-! ### The first way: each its share, rounded, and the largest gets what is left. -/
/-- The share of a symbol that is not rare: at least one cell. -/
theorem share {c : Nat} (hN : 1 ≤ N) (hN' : N ≤ 2 ^ 16) (hL : L = 5 ∨ L = 6) (h : N / 2 ^ L < c) (h' : c ≤ N) : c * (2 ^ 62 / N) ≤ 2 ^ 62 ∧ 1 ≤ c * (2 ^ 62 / N) / 2 ^ (62 - L) ∧ c * (2 ^ 62 / N) / 2 ^ (62 - L) ≤ 2 ^ L := by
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
  refine ⟨up, ?_, ?_⟩ <;> rcases hL with rfl | rfl <;> simp only [Nat.reducePow, Nat.reduceSub] at * <;> omega
/-- After `i` symbols: `st` cells are left, and symbol `b` has the most, `bp`. -/
structure First (L N : Nat) (f : Nat → Nat) (p : Nat → Int) (i : Nat) (st : Int) (b : Nat) (bp : Int) : Prop where
  each : ∀ j, j < i → (p j = 0 ↔ f j = 0) ∧ -1 ≤ p j ∧ p j ≤ 65
  sum : st + upto (fun j => cells (p j)) i = ((2 ^ L : Nat) : Int)
  pos : 0 ≤ bp ∧ bp ≤ 65
  big : 0 < bp → b < i ∧ p b = bp
  rare : bp = 0 → b = 0 ∧ ∀ j, j < i → f j ≤ N / 2 ^ L
theorem First.start : First L N f p 0 ((2 ^ L : Nat) : Int) 0 0 := ⟨fun j h => by omega, by simp [upto], by omega, fun h => by omega, fun _ => ⟨rfl, fun j h => by omega⟩⟩
variable {st bp v : Int} {b : Nat}
theorem First.near (h : First L N f p i st b bp) : ((2 ^ L : Nat) : Int) - 65 * i ≤ st ∧ st ≤ ((2 ^ L : Nat) : Int) := by
  have := upto_le (n := i) (f := fun j => cells (p j)) (m := 65) fun j hj => by have := h.each j hj; show cells (p j) ≤ 65; unfold cells; split <;> omega
  have := h.sum; omega
private theorem First.step (h : First L N f p i st b bp) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = v) (h0 : v = 0 ↔ f i = 0) (h1 : -1 ≤ v) (h2 : v ≤ 65) {b' : Nat} {bp' : Int}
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
theorem First.high (h : First L N f p i st b bp) (hq : ∀ j, j ≠ i → q j = p j) (hv : q i = v) (h0 : f i ≠ 0) (h1 : 1 ≤ v) (h2 : v ≤ 65) {b' : Nat} {bp' : Int} (hb : b' = b ∧ bp' = bp ∧ ¬ bp < v ∨ b' = i ∧ bp' = v) :
    First L N f q (i + 1) (st - v) b' bp' := by
  have := h.pos
  have := h.step hq hv ⟨fun x => by omega, fun x => absurd x h0⟩ (by omega) h2 (b' := b') (bp' := bp') (by rcases hb with ⟨a, b, c⟩ | ⟨a, b⟩; exact Or.inl ⟨a, b, fun _ => by omega⟩; exact Or.inr ⟨a, b, by omega⟩)
  rwa [cells_other (by omega), Int.toNat_of_nonneg (by omega)] at this
/-- Not all symbols are rare. -/
theorem First.some (h : First L N f p n st b bp) (hf : upto f n = N) (hN : 1 ≤ N) (hn : n ≤ 12) (hL : 5 ≤ L) : 0 < bp ∧ b < n ∧ p b = bp := by
  by_cases e : bp = 0
  · have := upto_le (h.rare e).2
    rw [hf] at this
    have a : N / 2 ^ L ≤ N / 32 := Nat.div_le_div_left (Nat.pow_le_pow_right (show 0 < 2 by decide) hL) (show 0 < 32 by decide)
    have := Nat.mul_le_mul hn a
    omega
  · have := h.pos; exact ⟨by omega, h.big (by omega)⟩
theorem First.done (h : First L N f p n st b bp) (hf : upto f n = N) (hN : 1 ≤ N) (hn : n ≤ 12) (hL : 5 ≤ L) (hs : -st < bp / 2) (hq : ∀ j, j ≠ b → q j = p j) (hv : q b = bp + st) : Shared L n f q := by
  obtain ⟨a, hb, e⟩ := h.some hf hN hn hL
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
