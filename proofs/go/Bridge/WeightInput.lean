import Bridge.InputSpec
import Bridge.WeightFacts
/-! What huff0's `ReadTable` reads: the weights that `InputSpec` says are written, and none if they don't make a table. -/
namespace Zstd.Huff
open Zstd.Input
/-- The weights of all symbols make a table. The last weight isn't in the input: it is not 0, and fills the table. Some code has all `L` bits. -/
def Codes (ws : List Nat) : Prop := ∃ L, Whole L ws ∧ 1 ∈ ws ∧ ws.getLast?.getD 0 ≠ 0
/-- `ws` are the weights that `inp` begins with, and the last one, and `rest` is what comes behind them. For compressed weights this says only where they end. -/
def Taken (inp ws rest : List Nat) : Prop := ∃ h tl, inp = h :: tl ∧ Codes ws ∧ (128 ≤ h → ∃ used, Weights h tl ws.dropLast used ∧ rest = tl.drop used) ∧ (h < 128 → rest = tl.drop h)
/-- `inp` doesn't begin with the weights of a table, of 4 bits each. -/
def Bad (inp : List Nat) : Prop := ∀ h tl ws last used, inp = h :: tl → 128 ≤ h → Weights h tl ws used → ¬ Codes (ws ++ [last])

/-- Two weights from each byte. -/
abbrev halves (inp : List Nat) : List Nat := inp.flatMap fun b => [b / 16, b % 16]
theorem halves_get : ∀ (l : List Nat) (i : Nat), (halves l).getD i 0 = if i % 2 = 0 then l.getD (i / 2) 0 / 16 else l.getD (i / 2) 0 % 16
  | [], i => by simp [halves]
  | b :: l, i => by
    have e : halves (b :: l) = b / 16 :: b % 16 :: halves l := rfl
    rw [e]
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      have := halves_get l i
      rw [List.getD_cons_succ, List.getD_cons_succ, this, show (i + 2) % 2 = i % 2 by omega, show (i + 2) / 2 = i / 2 + 1 by omega, List.getD_cons_succ]
theorem halves_length : ∀ l : List Nat, (halves l).length = 2 * l.length
  | [] => rfl
  | b :: l => by rw [show halves (b :: l) = b / 16 :: b % 16 :: halves l from rfl, List.length_cons, List.length_cons, halves_length l, List.length_cons]; omega
theorem halves_lt {l : List Nat} (h : ∀ b ∈ l, b < 256) : ∀ v ∈ halves l, v < 16 := by
  intro v hv
  obtain ⟨b, h1, h2⟩ := List.mem_flatMap.1 hv
  have := h b h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  omega

theorem weights_direct {h : Nat} {tl ws : List Nat} {used : Nat} (w : Weights h tl ws used) (hh : 128 ≤ h) : (h - 127 + 1) / 2 ≤ tl.length ∧ ws = (halves tl).take (h - 127) ∧ used = (h - 127 + 1) / 2 := by
  cases w with
  | direct _ b => exact ⟨b, rfl, rfl⟩
  | fse a => omega
/-- What is left for the last weight. -/
theorem Codes.sum {ws : List Nat} {x : Nat} (c : Codes (ws ++ [x])) : ∃ L, 1 ≤ L ∧ L ≤ 11 ∧ 1 ≤ x ∧ x ≤ L ∧ (∀ w ∈ ws, w ≤ 11) ∧ acc (cnt ws) 15 + 2 ^ (x - 1) = 2 ^ L ∧ 2 ≤ cnt (ws ++ [x]) 1 ∧ cnt (ws ++ [x]) 1 % 2 = 0 := by
  obtain ⟨L, w, one, last⟩ := c
  have x1 : 1 ≤ x := by simp at last; omega
  have xL := w.low x (List.mem_append_right _ (List.mem_singleton.2 rfl))
  have l := w.log
  have e : acc (cnt (ws ++ [x])) 15 = 2 ^ L := by
    rw [← w.sum]
    exact acc_zero (by omega) fun r h _ => List.count_eq_zero.2 fun q => by have := w.low r q; omega
  rw [acc_one (R := cnt ws) (lw := x) (fun r => by rw [cnt_append, cnt_one]) x1 (by omega)] at e
  obtain ⟨k, d⟩ := acc_rest (R := cnt (ws ++ [x])) (m := 1) l.1
  rw [w.sum] at d
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have a1 : acc (cnt (ws ++ [x])) 1 = cnt (ws ++ [x]) 1 := by simp [acc]
  have p : 0 < cnt (ws ++ [x]) 1 := List.count_pos_iff.2 one
  rw [a1, Nat.pow_succ] at d
  exact ⟨m + 1, l.1, l.2, x1, xL, fun v hv => Nat.le_trans (w.low v (List.mem_append_left _ hv)) l.2, e, by omega, by omega⟩
/-- The log is the one that Go finds, and so is the last weight. -/
theorem Codes.log {ws : List Nat} {x T : Nat} (c : Codes (ws ++ [x])) (hT : T = acc (cnt ws) 15) :
    T ≠ 0 ∧ T.log2 + 1 ≤ 11 ∧ x = (2 ^ (T.log2 + 1) - T).log2 + 1 ∧ 2 ^ (2 ^ (T.log2 + 1) - T).log2 = 2 ^ (T.log2 + 1) - T := by
  obtain ⟨L, l1, l2, x1, x2, -, s, -⟩ := c.sum
  rw [← hT] at s
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have p : 2 ^ (x - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have p0 := Nat.two_pow_pos (x - 1)
  have p1 := Nat.two_pow_pos m
  rw [Nat.pow_succ] at s
  have t0 : T ≠ 0 := by omega
  have e : T.log2 = m := (Nat.log2_eq_iff t0).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩
  have r : 2 ^ (T.log2 + 1) - T = 2 ^ (x - 1) := by rw [e, Nat.pow_succ]; omega
  exact ⟨t0, by omega, by rw [r, Nat.log2_two_pow]; omega, by rw [r, Nat.log2_two_pow]⟩
end Zstd.Huff
