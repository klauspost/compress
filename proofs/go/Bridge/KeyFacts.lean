import TCB.Coded
import Bridge.WeightFacts
import Bridge.ValueFacts
/-! The code that `ReadTable` makes for an encoder, from the start of each symbol's entries in the decoding table. -/
namespace Zstd.Written
open Zstd.Huff
/-- The code of symbol `k` for the weights `ws`: `v`, in `l` bits. -/
def Key (L : Nat) (ws : List Nat) (k l v : Nat) : Prop := l = length L (ws.getD k 0) ∧ (ws.getD k 0 ≠ 0 → v < 2 ^ l ∧ first ws k = v * 2 ^ (ws.getD k 0 - 1))
theorem Key.none {L k v : Nat} {ws : List Nat} (h : ws.getD k 0 = 0) : Key L ws k 0 v := ⟨by rw [h]; rfl, fun n => absurd h n⟩
/-- The next symbol: its first entry, without the bits that tell its entries apart. -/
theorem laid_key {L n : Nat} {ws r e : List Nat} (g : Laid L ws r e n) (h : n < ws.length) (z : ws.getD n 0 ≠ 0) :
    r.getD (ws.getD n 0) 0 / 2 ^ (ws.getD n 0 - 1) < 2 ^ L ∧ Key L ws n (L + 1 - ws.getD n 0) (r.getD (ws.getD n 0) 0 / 2 ^ (ws.getD n 0 - 1)) := by
  obtain ⟨w1, w2, w3⟩ := g.room h z
  obtain ⟨m, hm⟩ : ∃ m, ws.getD n 0 = m + 1 := ⟨ws.getD n 0 - 1, by omega⟩
  have f : first ws n = r.getD (ws.getD n 0) 0 := by unfold first; rw [hm, g.ranks m (by omega), Nat.add_sub_cancel]
  obtain ⟨q, hq⟩ := acc_dvd g.all.sum (show m ≤ L by omega)
  have p := Nat.two_pow_pos m
  have e : r.getD (ws.getD n 0) 0 = (q + cnt (ws.take n) (m + 1)) * 2 ^ m := by rw [hm, g.ranks m (by omega), hq, Nat.add_mul]
  have d : r.getD (ws.getD n 0) 0 / 2 ^ (ws.getD n 0 - 1) = q + cnt (ws.take n) (m + 1) := by rw [e, hm, Nat.add_sub_cancel, Nat.mul_div_cancel _ p]
  refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by have := Nat.two_pow_pos (ws.getD n 0 - 1); omega), by rw [length, ite_eq_right z], fun _ => ⟨?_, by rw [f, d, e, hm, Nat.add_sub_cancel]⟩⟩
  rw [d]
  rw [e, hm, Nat.add_sub_cancel] at w3
  rw [show L = (L + 1 - ws.getD n 0) + m by omega, Nat.pow_add] at w3
  have : (q + cnt (ws.take n) (m + 1) + 1) * 2 ^ m ≤ 2 ^ (L + 1 - ws.getD n 0) * 2 ^ m := by rw [Nat.add_mul, Nat.one_mul]; exact w3
  exact Nat.le_of_mul_le_mul_right this p
theorem weights_back {L : Nat} {ws : List Nat} (h : ∀ w ∈ ws, w ≤ L) : (ws.map (length L)).map (weight L) = ws := by
  rw [List.map_map]
  refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
  have := h w hw
  simp only [Function.comp_apply, length, weight, id]
  split
  · next z => simp [z]
  · rw [ite_eq_right (by omega)]; omega
/-- **All codes, at the end.** -/
theorem keys_code {L : Nat} {ws lens vals : List Nat} (W : Whole L ws) (C : Zstd.Huff.Codes ws) (n : ws.length ≤ 256) (h1 : lens.length = ws.length) (h : ∀ k, k < ws.length → Key L ws k (lens.getD k 0) (vals.getD k 0)) : lens = ws.map (length L) ∧ Code lens vals L := by
  have e : lens = ws.map (length L) := by
    refine List.ext_getElem (by rw [h1, List.length_map]) fun k a b => ?_
    have := (h k (by omega)).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getElem_map]; exact this
  have B := weights_back W.low
  obtain ⟨-, -, one, last⟩ := C
  have at' : ∀ k, k < ws.length → ws.getD k 0 ≤ L := fun k hk => W.low _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
  refine ⟨e, ⟨?_, by omega, ?_, ?_, ?_, by rw [e, B]; exact W⟩, fun k hk z => ?_⟩
  · rw [h1]
    match ws, one, W with
    | [x], one, W =>
      obtain rfl : 1 = x := by simpa using one
      have a := acc_one (R := fun _ => 0) (Q := cnt [1]) (lw := 1) (n := L) (fun r => by rw [cnt_one, Nat.zero_add]) (Nat.le_refl _) W.log.1
      rw [W.sum, acc_zero (m := 0) (Nat.zero_le _) (fun _ _ _ => rfl)] at a
      have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) W.log.1
      rw [show acc (fun _ => 0) 0 = 0 from rfl, show 1 - 1 = 0 from rfl, Nat.pow_zero] at a; omega
    | _ :: _ :: _, _, _ => simp
  · rw [e]; intro l hl
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hl
    unfold length; split <;> omega
  · rw [e]; exact List.mem_map.2 ⟨1, one, by simp [length]⟩
  · rw [e, List.getLast?_map]
    cases q : ws.getLast? with
    | none => rw [q] at last; exact absurd rfl last
    | some w =>
      rw [q] at last
      have := W.low w (List.mem_of_getLast? q)
      have last : w ≠ 0 := last
      show length L w ≠ 0
      rw [length, ite_eq_right last]; omega
  · have hk : k < ws.length := by omega
    obtain ⟨a, b⟩ := h k hk
    have nz : ws.getD k 0 ≠ 0 := fun q => z (by rw [a, q]; rfl)
    obtain ⟨b1, b2⟩ := b nz
    refine ⟨b1, ?_⟩
    rw [e, B, ← e, b2, a, length, ite_eq_right nz]
    have := at' k hk
    congr 2; omega
end Zstd.Written
