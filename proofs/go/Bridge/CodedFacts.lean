import Bridge.CodedSpec
/-! A symbol that `compress1xDo` adds to a stream is the first that a decoder gets, and the others come after it as before. -/
namespace Zstd.Written
open Zstd.Huff
variable {T : Table} {N M p q v n L b : Nat} {lens vals out : List Nat}
/-- What stands at bit `p` and above does not matter to a reader that is at `p` or below. -/
theorem peek_add (h : q ≤ p) : peek (N + v * 2 ^ p) q L = peek N q L := by
  unfold peek
  have e : (N + v * 2 ^ p) * 2 ^ L = N * 2 ^ L + 2 ^ q * (v * 2 ^ (p - q) * 2 ^ L) := by
    rw [Nat.add_mul, show 2 ^ p = 2 ^ q * 2 ^ (p - q) by rw [← Nat.pow_add]; congr 1; omega]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos q), Nat.add_mul_mod_self_right]
theorem pos_le : ∀ k, pos T N p k ≤ p
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (Nat.sub_le _ _) (pos_le k)
theorem pos_add : ∀ k, pos T (N + v * 2 ^ p) p k = pos T N p k
  | 0 => rfl
  | k + 1 => by simp only [pos, pos_add k, peek_add (pos_le k)]
theorem sym_add {k : Nat} : sym T (N + v * 2 ^ p) p k = sym T N p k := by simp only [sym, pos_add, peek_add (pos_le k)]
/-- After its first symbol, a reader goes on from below it. -/
theorem pos_next : ∀ k, pos T N q (k + 1) = pos T N (q - T.entry (peek N q T.L) % 256) k
  | 0 => rfl
  | k + 1 => by rw [pos, pos_next k, pos]
theorem sym_next {k : Nat} : sym T N q (k + 1) = sym T N (q - T.entry (peek N q T.L) % 256) k := by simp only [sym, pos_next]
/-- The bits that a reader sees at the end of the stream begin with the last code. -/
theorem peek_top (hN : N < 2 ^ p) (hv : v < 2 ^ n) (hn : n ≤ L) : ∃ t, t < 2 ^ (L - n) ∧ peek (N + v * 2 ^ p) (p + n) L = v * 2 ^ (L - n) + t := by
  have eL : 2 ^ L = 2 ^ (L - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  have e : (N + v * 2 ^ p) * 2 ^ L / 2 ^ (p + n) = v * 2 ^ (L - n) + N * 2 ^ (L - n) / 2 ^ p := by
    rw [eL, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos n), Nat.add_mul, Nat.mul_right_comm v, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p), Nat.add_comm]
  have ht : N * 2 ^ (L - n) / 2 ^ p < 2 ^ (L - n) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), Nat.mul_comm (2 ^ (L - n))]
    exact Nat.mul_lt_mul_of_pos_right hN (Nat.two_pow_pos _)
  refine ⟨_, ht, ?_⟩
  unfold peek
  rw [e, Nat.mod_eq_of_lt]
  have := Nat.mul_le_mul_right (2 ^ (L - n)) (show v + 1 ≤ 2 ^ n from hv)
  rw [Nat.mul_comm (2 ^ n), ← eL, Nat.add_mul] at this
  omega
/-- The entry that a reader finds for a code is that of its symbol. -/
theorem entry_code (c : Code lens vals L) (r : Reads T lens L) (hb : b < lens.length ∧ lens.getD b 0 ≠ 0) (hN : N < 2 ^ p) :
    T.entry (peek (N + vals.getD b 0 * 2 ^ p) (p + lens.getD b 0) T.L) = lens.getD b 0 + 256 * b := by
  obtain ⟨c1, c2⟩ := c.code b hb.1 hb.2
  have hl : lens.getD b 0 ≤ L := c.complete.2.2.1 _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb.1]; exact List.getElem_mem hb.1)
  obtain ⟨t, ht, e⟩ := peek_top hN c1 hl
  have w : (lens.map (weight L)).getD b 0 = L + 1 - lens.getD b 0 := by
    have hb0 := hb.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hb.1, Option.map_some, Option.getD_some] at hb0 ⊢
    unfold weight; rw [ite_eq_right hb0]
  rw [r.1, e, ← c2, r.2 b (by simpa using hb.1) (by rw [w]; omega) t (by rw [w]; rwa [show L + 1 - lens.getD b 0 - 1 = L - lens.getD b 0 by omega]), w]
  omega
/-- The step of `compress1xDo`. -/
theorem push (c : Code lens vals L) (r : Reads T lens L) (hb : b < lens.length ∧ lens.getD b 0 ≠ 0) (hs : lens.getD b 0 < 256) (hN : N < 2 ^ p) (d : Decodes T N p out) :
    Decodes T (N + vals.getD b 0 * 2 ^ p) (p + lens.getD b 0) (b :: out) := by
  have e := entry_code c r hb hN
  have m : (lens.getD b 0 + 256 * b) % 256 = lens.getD b 0 := by omega
  have g : p + lens.getD b 0 - T.entry (peek (N + vals.getD b 0 * 2 ^ p) (p + lens.getD b 0) T.L) % 256 = p := by rw [e, m]; omega
  refine ⟨fun i hi => ?_, by rw [List.length_cons, pos_next, g, pos_add]; exact d.2⟩
  match i with
  | 0 => refine ⟨?_, ?_⟩
         · show b = T.entry _ / 256; simp only [pos]; rw [e]; omega
         · simp only [pos]; rw [e, m]; omega
  | i + 1 =>
    obtain ⟨d1, d2⟩ := d.1 i (by simpa using hi)
    rw [sym_next, pos_next, g, sym_add, pos_add, peek_add (pos_le i)]
    exact ⟨d1, d2⟩
theorem empty : Decodes T N 0 [] := ⟨fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
end Zstd.Written
