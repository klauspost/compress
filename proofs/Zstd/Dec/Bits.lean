import Zstd.Tac
import Zstd.Spec.Seq
/-! The arithmetic of Go's bit reader: 8 bytes of the stream from byte `c` on, of which `r` bits are used. -/
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq

/-- The 8 bytes of `N` from byte `c` on. -/
def word (N c : Nat) : Nat := N / 2 ^ (8 * c) % 2 ^ 64
/-- `g` is what a read of `b` bits gives. If the reader has too few, all that is sure is that it is below `2 ^ b`. -/
structure Got (N c r b g : Nat) : Prop where
  lt : g < 2 ^ b
  eq : r + b ≤ 64 → g = N / 2 ^ (8 * c + 64 - r - b) % 2 ^ b

theorem word_lt (N c : Nat) : word N c < 2 ^ 64 := Nat.mod_lt _ (by decide)
/-- Bits of a word are bits of the stream. -/
theorem word_bits {N c r b : Nat} (h : r + b ≤ 64) : word N c / 2 ^ (64 - r - b) % 2 ^ b = N / 2 ^ (8 * c + 64 - r - b) % 2 ^ b := by
  obtain ⟨k, d, ek, e⟩ : ∃ k d, 64 - r - b = k ∧ 64 = k + (b + d) := ⟨64 - r - b, r, rfl, by omega⟩
  rw [word, ek, show 8 * c + 64 - r - b = 8 * c + k by omega, Nat.pow_add 2 (8 * c) k, ← Nat.div_div_eq_div_mul]
  rw [show (2 : Nat) ^ 64 = 2 ^ k * 2 ^ (b + d) by rw [← Nat.pow_add, ← e], Nat.mod_mul_right_div_self, Nat.pow_add, Nat.mod_mul_right_mod]
/-- The read of plain amd64 and of arm64: shift the used bits out, then all but `b` of the others. -/
theorem got_shift {N c r b : Nat} (hb : b < 64) : Got N c r b (word N c * 2 ^ (r % 64) % W64 / 2 ^ 1 / 2 ^ ((b ^^^ 63) % 64)) := by
  have x : b ^^^ 63 = 63 - b := by
    have : ∀ b : Fin 64, b.val ^^^ 63 = 63 - b.val := by decide
    exact this ⟨b, hb⟩
  rw [x, Nat.mod_eq_of_lt (show 63 - b < 64 by omega), Nat.div_div_eq_div_mul, ← Nat.pow_add, show 1 + (63 - b) = 64 - b by omega]
  refine ⟨?_, fun h => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, show b + (64 - b) = 64 by omega]; exact Nat.mod_lt _ (by decide)
  · by_cases r64 : r = 64
    · subst r64; obtain rfl : b = 0 := by omega
      rw [Nat.pow_zero, Nat.mod_one]; exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [Nat.mod_eq_of_lt (show r < 64 by omega), ← word_bits h]
    generalize word N c = v
    rw [show W64 = 2 ^ (64 - r) * 2 ^ r by rw [← Nat.pow_add, show 64 - r + r = 64 by omega], Nat.mul_mod_mul_right,
      show 64 - b = (64 - r - b) + r by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide)),
      show (2 : Nat) ^ (64 - r) = 2 ^ (64 - r - b) * 2 ^ b by rw [← Nat.pow_add, show 64 - r - b + b = 64 - r by omega], Nat.mod_mul_right_div_self]
/-- The read of BMI2: turn the word so that the `b` bits are the lowest. -/
theorem got_rol {N c r b : Nat} (hb : b < 64) :
    Got N c r b ((word N c * 2 ^ ((r + b) % 64) % W64 ||| word N c / 2 ^ (64 - (r + b) % 64)) % 2 ^ b) := by
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), fun h => ?_⟩
  rw [← word_bits h]
  have vl := word_lt N c
  generalize word N c = v at *
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, show W64 = 2 ^ 64 from rfl]
  by_cases ib : i < b
  · by_cases s : r + b = 64
    · simp [s, ib, show 64 - r - b = 0 by omega, show i < 64 by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le vl (Nat.pow_le_pow_right (by decide) (show 64 ≤ i + 64 by omega)))]
    · rw [Nat.mod_eq_of_lt (show r + b < 64 by omega)]
      simp [ib, show ¬ r + b ≤ i by omega, show 64 - (r + b) = 64 - r - b by omega]
  · simp [ib]

/-- One more byte. -/
theorem word_byte {N c : Nat} (h : 1 ≤ c) : word N c * 2 ^ 8 % W64 ||| N / 2 ^ (8 * (c - 1)) % 256 = word N (c - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  simp only [word, Nat.add_sub_cancel]
  rw [show 8 * (d + 1) = 8 * d + 8 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize N / 2 ^ (8 * d) = x
  have h8 : x % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  rw [show x / 2 ^ 8 % 2 ^ 64 * 2 ^ 8 % W64 = 2 ^ 8 * (x / 2 ^ 8 % 2 ^ 56) by omega, ← Nat.two_pow_add_eq_or_of_lt h8]; omega

/-- A read that `take` allows is one that the reader has the bits for. -/
theorem Got.take {N c r b g : Nat} (h : Got N c r b g) (hr : r + b ≤ 64) : take N (8 * c + 64 - r) b = some (g, 8 * c + 64 - (r + b)) := by
  rw [Seq.take, ite_eq_left (by omega), h.eq hr, show 8 * c + 64 - r - b = 8 * c + 64 - (r + b) by omega]
/-- At the start of the stream, a read of more bits than there are is one that `take` does not allow. -/
theorem take_none {N r b : Nat} (hr : r ≤ 64) (h : 64 < r + b) : take N (8 * 0 + 64 - r) b = none := by rw [Seq.take, ite_eq_right (by omega)]
/-- BMI2 reads the bits of all three states at once. What it takes for each is in range, and is right if there are enough for all three. -/
theorem Got.split {N c r a b d g : Nat} (h : Got N c r (a + b + d) g) :
    (g / 2 ^ d / 2 ^ b < 2 ^ a ∧ g / 2 ^ d % 2 ^ b < 2 ^ b ∧ g % 2 ^ d < 2 ^ d) ∧
    (r + a + b + d ≤ 64 → Got N c r a (g / 2 ^ d / 2 ^ b) ∧ Got N c (r + a) b (g / 2 ^ d % 2 ^ b) ∧ Got N c (r + a + b) d (g % 2 ^ d)) := by
  have p : ∀ n, 0 < 2 ^ n := fun n => Nat.pow_pos (by decide)
  have l1 : g / 2 ^ d / 2 ^ b < 2 ^ a := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos (p _) (p _)), ← Nat.pow_add, ← Nat.pow_add, show a + (d + b) = a + b + d by omega]; exact h.lt
  have l2 := Nat.mod_lt (g / 2 ^ d) (p b)
  have l3 := Nat.mod_lt g (p d)
  refine ⟨⟨l1, l2, l3⟩, fun q => ?_⟩
  have e := h.eq (by omega)
  obtain ⟨k, ek⟩ : ∃ k, 8 * c + 64 - r - (a + b + d) = k := ⟨_, rfl⟩
  rw [ek] at e
  refine ⟨⟨l1, fun _ => ?_⟩, ⟨l2, fun _ => ?_⟩, ⟨l3, fun _ => ?_⟩⟩
  · rw [e, show 8 * c + 64 - r - a = k + d + b by omega, show (2 : Nat) ^ (a + b + d) = 2 ^ d * (2 ^ b * 2 ^ a) by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.pow_add, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  · rw [e, show 8 * c + 64 - (r + a) - b = k + d by omega, show (2 : Nat) ^ (a + b + d) = 2 ^ d * (2 ^ b * 2 ^ a) by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.pow_add, Nat.div_div_eq_div_mul]
  · rw [e, show 8 * c + 64 - (r + a + b) - d = k by omega, show (2 : Nat) ^ (a + b + d) = 2 ^ d * 2 ^ (a + b) by rw [← Nat.pow_add]; congr 1; omega, Nat.mod_mul_right_mod]
end Zstd.Dec
