import Bridge.TurnsFacts
import Bridge.HuffLoop4
/-! The bits of a stream that is read from its end, as a list and as Go's reader sees them: the bits of a number below a place in it. -/
namespace Zstd.Input
open Zstd.Fse
/-- The lowest `p` bits of `N`, the highest first. -/
def below (N p : Nat) : List Bool := (List.range p).map fun i => N.testBit (p - 1 - i)
@[simp] theorem below_length {N p : Nat} : (below N p).length = p := by simp [below]
theorem below_get {N p i : Nat} (h : i < p) : (below N p)[i]? = some (N.testBit (p - 1 - i)) := by simp [below, h]
theorem below_drop {N p n : Nat} : (below N p).drop n = below N (p - n) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_drop]
  by_cases h : n + i < p
  · rw [below_get h, below_get (by omega)]; congr 2; omega
  · rw [List.getElem?_eq_none (by rw [below_length]; omega), List.getElem?_eq_none (by rw [below_length]; omega)]
theorem below_succ {N p : Nat} : below N (p + 1) = N.testBit p :: below N p := by
  refine List.ext_getElem? fun i => ?_
  cases i with
  | zero => rw [below_get (by omega)]; simp
  | succ i =>
    rw [List.getElem?_cons_succ]
    by_cases h : i < p
    · rw [below_get (by omega), below_get h]; congr 2; omega
    · rw [List.getElem?_eq_none (by rw [below_length]; omega), List.getElem?_eq_none (by rw [below_length]; omega)]

/-- Bits as a number, the highest first. -/
def num (l : List Bool) : Nat := l.foldl (fun a b => 2 * a + b.toNat) 0
theorem num_snoc {l : List Bool} {b : Bool} : num (l ++ [b]) = 2 * num l + b.toNat := by simp [num]
theorem num_zeros {l : List Bool} : ∀ m, num (l ++ List.replicate m false) = num l * 2 ^ m
  | 0 => by simp
  | m + 1 => by rw [List.replicate_succ', ← List.append_assoc, num_snoc, num_zeros m, Nat.pow_succ, Bool.toNat_false, Nat.add_zero, Nat.mul_left_comm, Nat.mul_comm 2]
theorem bit_div {A : Nat} (n : Nat) : A % 2 ^ (n + 1) = 2 * (A / 2 % 2 ^ n) + (A.testBit 0).toNat := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mod_mul, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one A with h | h <;> simp [h] <;> omega
/-- The first `n` of them. -/
theorem num_take {N p : Nat} : ∀ n, n ≤ p → num ((below N p).take n) = N / 2 ^ (p - n) % 2 ^ n
  | 0, _ => by simp [num, Nat.mod_one]
  | n + 1, h => by
    rw [List.take_add_one, below_get (by omega), Option.toList_some, num_snoc, num_take n (by omega), bit_div, Nat.testBit_div_two_pow, Nat.zero_add]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, show (p - (n + 1)).succ = p - n by omega, show p - 1 - n = p - (n + 1) by omega]
/-- A state that is there. -/
theorem value_below {N p n : Nat} (h : n ≤ p) : value n (below N p) = N / 2 ^ (p - n) % 2 ^ n := by
  rw [← num_take n h]; unfold value num
  rw [List.take_append_of_le_length (by rw [below_length]; exact h)]
/-- One that is only there in part. -/
theorem value_short {N p n : Nat} (h : p ≤ n) : value n (below N p) = N % 2 ^ p * 2 ^ (n - p) := by
  have a := num_take (N := N) (p := p) p (Nat.le_refl _)
  rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, List.take_of_length_le (by rw [below_length]; exact Nat.le_refl _)] at a
  rw [← a, ← num_zeros]; unfold value num
  rw [List.take_append, below_length, List.take_of_length_le (by rw [below_length]; exact h), List.take_replicate, Nat.min_eq_left (by omega)]
theorem value_lt {n : Nat} {bs : List Bool} : value n bs < 2 ^ n := by
  have h : ∀ (l : List Bool) (a : Nat), l.foldl (fun a b => 2 * a + b.toNat) a < (a + 1) * 2 ^ l.length := fun l => by
    induction l with
    | nil => intro a; simp
    | cons b l ih =>
      intro a
      refine Nat.lt_of_lt_of_le (ih _) ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by have := b.toNat_lt; dsimp only; omega)
  have g : ∀ l : List Bool, num l < 2 ^ l.length := fun l => by have := h l 0; rwa [Nat.zero_add, Nat.one_mul] at this
  have := g ((bs ++ List.replicate n false).take n)
  rwa [List.length_take, List.length_append, List.length_replicate, Nat.min_eq_left (by omega)] at this
theorem below_mark {N s : Nat} (h : N.testBit s = true) : ∀ k, (∀ i, s < i → N.testBit i = false) → ((below N (s + 1 + k)).dropWhile (!·)).drop 1 = below N s
  | 0, _ => by rw [Nat.add_zero, below_succ, List.dropWhile_cons, h]; simp
  | k + 1, g => by rw [← Nat.add_assoc, below_succ, List.dropWhile_cons, g _ (by omega)]; exact below_mark h k g
theorem bits_below {l : List Nat} (hl : ∀ b ∈ l, b < 256) : (bits l).reverse = below (Huff.stream l) (8 * l.length) := by
  refine List.ext_getElem? fun i => ?_
  by_cases h : i < 8 * l.length
  · have e := bits_length l
    rw [below_get h, List.getElem?_reverse (by omega), e, Huff.stream_bit hl, ← bits_get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_reverse, bits_length]; omega), List.getElem?_eq_none (by rw [below_length]; omega)]
/-- **The stream that is read from its end**, for a last byte that has the mark. -/
theorem backward_eq {l : List Nat} (hl : ∀ b ∈ l, b < 256) (h0 : l.getLastD 0 ≠ 0) : backward l = below (Huff.stream l) (Huff.start l) := by
  have pos : 0 < l.length := (Huff.start_le hl h0).2
  have e : l.getLastD 0 = l.getD (l.length - 1) 0 := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have lt : l.getLastD 0 < 256 := by rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact hl _ (List.getElem_mem _)
  have g := (Nat.log2_lt h0 (k := 8)).2 lt
  have s : Huff.start l = 8 * (l.length - 1) + Nat.log2 (l.getLastD 0) := rfl
  have t : ∀ i, 8 * (l.length - 1) ≤ i → i < 8 * l.length → (Huff.stream l).testBit i = (l.getLastD 0).testBit (i - 8 * (l.length - 1)) := fun i h1 h2 => by
    rw [Huff.stream_bit hl, e, show i / 8 = l.length - 1 by omega, show i % 8 = i - 8 * (l.length - 1) by omega]
  unfold backward
  rw [bits_below hl, show 8 * l.length = Huff.start l + 1 + (8 * l.length - Huff.start l - 1) by omega]
  refine below_mark ?_ _ fun i hi => ?_
  · rw [t _ (by omega) (by omega), s, Nat.add_sub_cancel_left]; exact Nat.testBit_log2 h0
  · by_cases h : i < 8 * l.length
    · rw [t _ (by omega) h]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := l.getLastD 0)) (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Huff.stream_lt hl) (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ### Two states that take turns -/
/-- From the start `whole`, the symbols `out` have come, and states `a` and `b` are next, with the lowest `p` bits of `N`. -/
def Turned (t : Nat → Cell) (whole : Nat → Option (List Nat)) (N : Nat) (out : List Nat) (a b p : Nat) : Prop :=
  ∀ r, whole (out.length + r) = (turns t a b (below N p) r).map (out ++ ·)
variable {t : Nat → Cell} {whole : Nat → Option (List Nat)} {N a b p : Nat} {out : List Nat}
theorem Turned.start : Turned t (turns t a b (below N p)) N [] a b p := fun r => by simp
/-- A state that has its bits gives its symbol. -/
theorem Turned.step (h : Turned t whole N out a b p) (hb : (t a).bits ≤ p) : Turned t whole N (out ++ [(t a).sym]) b ((t a).base + value (t a).bits (below N p)) (p - (t a).bits) := fun r => by
  have := h (r + 1)
  rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 r, this]
  cases r with
  | zero => simp [turns]
  | succ r =>
    rw [turns_step (by rw [below_length]; exact hb), below_drop, Option.map_map]
    congr 1; funext l; simp
/-- One that does not have them is the end. -/
theorem Turned.last (h : Turned t whole N out a b p) (hb : p < (t a).bits) {r : Nat} (hr : out.length + 2 ≤ r) : whole r = some (out ++ [(t a).sym, (t b).sym]) := by
  have := h (r - out.length)
  rw [show out.length + (r - out.length) = r by omega, show r - out.length = r - out.length - 2 + 2 by omega, turns_end (by rw [below_length]; exact hb)] at this
  exact this
/-- There are always two more. -/
theorem Turned.over (h : Turned t whole N out a b p) {r : Nat} (hr : r < out.length + 2) (hr' : out.length ≤ r) : whole r = none := by
  have := h (r - out.length)
  rw [show out.length + (r - out.length) = r by omega] at this
  rw [this]
  rcases (show r - out.length = 0 ∨ r - out.length = 1 by omega) with e | e <;> rw [e] <;> simp [turns]
end Zstd.Input
