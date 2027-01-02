import Bridge.TreeSpec
import Bridge.HeightFacts
import Bridge.WeightFacts
/-! From the lengths in the order of the tree to codes for the symbols, as huff0's `buildCTableLog` makes them. -/
namespace Zstd.Written
open Zstd.Huff
variable {L n k : Nat} {d sym : Nat → Nat} {lens ws : List Nat}
theorem weight_of {l : Nat} (h : l ≠ 0) : weight L l = L + 1 - l := if_neg h
/-- The first code of each length: those of `l - 1` bits begin where those of `l` bits end, without the last bit, which is 0 there. -/
theorem start_next {R : Nat → Nat} {v l : Nat} (t : acc R L = 2 ^ L) (h1 : 1 ≤ l) (hl : l ≤ L) (h : v * 2 ^ (L - l) = acc R (L - l)) :
    (v + R (L + 1 - l)) / 2 * 2 ^ (L - (l - 1)) = acc R (L - (l - 1)) := by
  obtain ⟨q, e⟩ := acc_dvd t (m := L - l + 1) (by omega)
  have a : acc R (L - l + 1) = (v + R (L + 1 - l)) * 2 ^ (L - l) := by rw [acc, ← h, Nat.add_mul, show L - l + 1 = L + 1 - l by omega]
  rw [a, Nat.pow_succ', ← Nat.mul_assoc] at e
  have b := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) e
  rw [show L - (l - 1) = L - l + 1 by omega, b, Nat.mul_div_cancel _ (by decide), a, b, Nat.mul_assoc, ← Nat.pow_succ']
/-- What a table needs for the first `n` symbols, by weights. -/
theorem need_acc (h : ∀ x, x < n → 1 ≤ d x ∧ d x ≤ L) : need L d n = acc (fun w => upto (fun x => if weight L (d x) = w then 1 else 0) n) L := by
  induction n with
  | zero => exact (acc_zero (m := 0) (Nat.zero_le _) fun r _ _ => rfl).symm
  | succ n ih =>
    have := h n (by omega)
    show need L d n + 2 ^ (L - d n) = _
    rw [ih fun x hx => h x (by omega)]
    have e := acc_one (R := fun w => upto (fun x => if weight L (d x) = w then 1 else 0) n) (Q := fun w => upto (fun x => if weight L (d x) = w then 1 else 0) (n + 1))
      (lw := L + 1 - d n) (n := L) (fun r => by
        show _ + _ = _ + _
        congr 1; show (if weight L (d n) = r then 1 else 0) = if r = L + 1 - d n then 1 else 0
        rw [weight_of (by omega)]
        by_cases c : r = L + 1 - d n
        · rw [if_pos c, if_pos c.symm]
        · rw [if_neg c, if_neg (Ne.symm c)]) (by omega) (by omega)
    rw [e]; congr 2; omega
/-- The symbols of the first `j` nodes have their lengths, and no other has one. -/
structure Given (L : Nat) (d sym : Nat → Nat) (j : Nat) (lens : List Nat) : Prop where
  set : ∀ p, p < j → lens.getD (sym p) 0 = d p
  other : ∀ x, (∀ p, p < j → sym p ≠ x) → lens.getD x 0 = 0
  cnt : ∀ w, 1 ≤ w → cnt (lens.map (weight L)) w = upto (fun p => if weight L (d p) = w then 1 else 0) j
theorem Given.start : Given L d sym 0 (List.replicate n 0) := by
  refine ⟨fun p h => absurd h (Nat.not_lt_zero p), fun x _ => ?_, fun w h => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · rw [List.map_replicate, Huff.cnt, List.count_replicate, if_neg (by simp [weight]; omega)]; rfl
theorem Given.step {j : Nat} (g : Given L d sym j lens) (hj : sym j < lens.length) (inj : ∀ p, p < j → sym p ≠ sym j) : Given L d sym (j + 1) (lens.set (sym j) (d j)) := by
  have z := g.other (sym j) inj
  have get : ∀ x, (lens.set (sym j) (d j)).getD x 0 = if x = sym j then d j else lens.getD x 0 := by
    intro x
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases c : sym j = x
    · rw [if_pos c, if_pos (by omega), if_pos c.symm]; rfl
    · rw [if_neg c, if_neg fun g => c g.symm, List.getD_eq_getElem?_getD]
  refine ⟨fun p hp => ?_, fun x hx => ?_, fun w hw => ?_⟩
  · rw [get]
    by_cases c : p = j
    · subst c; rw [if_pos rfl]
    · rw [if_neg (inj p (by omega))]; exact g.set p (by omega)
  · rw [get, if_neg fun e => hx j (by omega) e.symm]; exact g.other x fun p hp => hx p (by omega)
  · have e : (lens.map (weight L))[sym j]'(by rw [List.length_map]; exact hj) = 0 := by
      rw [List.getElem_map]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at z
      rw [show lens[sym j] = 0 from z]; rfl
    show List.count w _ = _
    rw [List.map_set, List.count_set (by rw [List.length_map]; exact hj), e]
    show _ = upto _ j + _
    rw [← g.cnt w hw]
    simp only [beq_iff_eq]
    rw [if_neg (show ¬ 0 = w by omega), Nat.sub_zero]
/-- All together: the lengths of the tree, given to the symbols, are those of a complete code. -/
theorem Given.complete {N : Nat} (g : Given L d sym (k + 1) lens) (hN : lens.length = N) (h2 : 2 ≤ N ∧ N ≤ 256) (hL : 1 ≤ L ∧ L ≤ 11) (r : ∀ x, x ≤ k → 1 ≤ d x ∧ d x ≤ L)
    (sum : need L d (k + 1) = 2 ^ L) (top : ∃ x, x ≤ k ∧ d x = L) (lt : ∀ p, p ≤ k → sym p < N) (last : ∃ p, p ≤ k ∧ sym p = N - 1) : Complete L lens := by
  have R : ∀ l ∈ lens, l ≤ L := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hl
    have e : lens[x] = lens.getD x 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl
    rw [e]
    by_cases c : ∃ p, p < k + 1 ∧ sym p = x
    · obtain ⟨p, a, rfl⟩ := c; rw [g.set p a]; exact (r p (by omega)).2
    · rw [g.other x fun p a b => c ⟨p, a, b⟩]; exact Nat.zero_le _
  have has : ∀ p, p ≤ k → d p ∈ lens := by
    intro p hp
    have a := lt p hp
    have e := g.set p (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at e
    rw [← show lens[sym p]'(by omega) = d p from e]; exact List.getElem_mem _
  refine ⟨by omega, by omega, R, ?_, ?_, hL, ?_, ?_⟩
  · obtain ⟨x, a, b⟩ := top; rw [← b]; exact has x a
  · obtain ⟨p, a, b⟩ := last
    have e := g.set p (by omega)
    rw [b] at e
    rw [List.getLast?_eq_getElem?, hN, ← List.getD_eq_getElem?_getD, e]; have := r p a; omega
  · rw [acc_congr (Q := fun w => upto (fun x => if weight L (d x) = w then 1 else 0) (k + 1)) fun w a _ => g.cnt w a, ← need_acc fun x hx => r x (by omega), sum]
  · intro w hw
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hw
    unfold weight; split <;> omega
/-- The code of a symbol: the first of its length, and one more for each symbol before it with that length. -/
theorem code_of {v x : Nat} (W : Whole L (lens.map (weight L))) (hx : x < lens.length) (hl : lens.getD x 0 ≠ 0) (hL : lens.getD x 0 ≤ L)
    (hv : v * 2 ^ (L - lens.getD x 0) = acc (cnt (lens.map (weight L))) (L - lens.getD x 0)) :
    let val := v + cnt ((lens.take x).map (weight L)) (weight L (lens.getD x 0))
    val < 2 ^ lens.getD x 0 ∧ first (lens.map (weight L)) x = val * 2 ^ (L - lens.getD x 0) := by
  intro val
  have e : (lens.map (weight L)).getD x 0 = weight L (lens.getD x 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl
  have w1 : weight L (lens.getD x 0) - 1 = L - lens.getD x 0 := by rw [weight_of hl]; omega
  have w2 : weight L (lens.getD x 0) = L - lens.getD x 0 + 1 := by rw [weight_of hl]; omega
  have f : first (lens.map (weight L)) x = val * 2 ^ (L - lens.getD x 0) := by
    unfold first; rw [e, w1, Nat.add_mul, hv, List.map_take]
  refine ⟨?_, f⟩
  have lt := cnt_take_lt (ws := lens.map (weight L)) (n := x) (by rw [List.length_map]; exact hx)
  rw [e, ← List.map_take] at lt
  have m := acc_mono (R := cnt (lens.map (weight L))) (m := L - lens.getD x 0 + 1) (n := L) (by omega)
  rw [W.sum, acc, ← hv, ← w2, ← Nat.add_mul] at m
  have a : val * 2 ^ (L - lens.getD x 0) < 2 ^ L := by
    refine Nat.lt_of_lt_of_le ?_ m
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).2 (by omega)
  rw [show (2 : Nat) ^ L = 2 ^ lens.getD x 0 * 2 ^ (L - lens.getD x 0) by rw [← Nat.pow_add]; congr 1; omega] at a
  exact Nat.lt_of_mul_lt_mul_right a
end Zstd.Written
