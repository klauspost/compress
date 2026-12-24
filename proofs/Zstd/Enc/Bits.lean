import Zstd.Tac
import Zstd.Spec.Enc
/-! The arithmetic of the encoder's bit container, which holds the bits that are not yet in memory. -/
namespace Zstd.Enc
open Zstd.Asm

theorem or_shift {x v n : Nat} (h : x < 2 ^ n) : x ||| v * 2 ^ n = x + v * 2 ^ n := by
  rw [Nat.or_comm, Nat.mul_comm, Nat.add_comm]; exact (Nat.two_pow_add_eq_or_of_lt h v).symm
/-- The three ways in which the code keeps the low `n` bits. -/
theorem low_and {n : Nat} (h : n < 64) : ((((1 * 2 ^ (n % 64) % W64 : Nat) : Int) - 1) % W64).toNat = 2 ^ n - 1 := by
  have p : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have q : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rw [Nat.mod_eq_of_lt h, Nat.one_mul, Nat.mod_eq_of_lt p]
  omega
theorem low_bic {v n : Nat} (h : n < 64) : v &&& (18446744073709551615 - 18446744073709551615 * 2 ^ (n % 64) % W64) = v % 2 ^ n := by
  have p : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have q : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rw [Nat.mod_eq_of_lt h, show 18446744073709551615 - 18446744073709551615 * 2 ^ n % W64 = 2 ^ n - 1 by omega]
  exact Nat.and_two_pow_sub_one_eq_mod ..
theorem low_bzhi {v n : Nat} (h : n < 64) : (if n % 256 < 64 then v % 2 ^ (n % 256) else v) = v % 2 ^ n := by
  rw [Nat.mod_eq_of_lt (show n < 256 by omega), ite_eq_left h]

/-- `x` holds the bits of `b` from bit `8 * k` on, and they are `n`. -/
structure Hold (b : Bits) (k x n : Nat) : Prop where
  len : b.len = 8 * k + n
  val : x = b.val / 2 ^ (8 * k)
  lt : b.val < 2 ^ b.len
theorem Hold.xlt {b k x n} (h : Hold b k x n) : x < 2 ^ n := by
  rw [h.val, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, Nat.add_comm, ← h.len]; exact h.lt
theorem Hold.add {b k x n} (h : Hold b k x n) {v m : Nat} (hm : n + m ≤ 64) : Hold (b.add v m) k (x ||| v % 2 ^ m * 2 ^ (n % 64) % W64) (n + m) := by
  have xl := h.xlt
  have vl : v % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have e : v % 2 ^ m * 2 ^ (n % 64) % W64 = v % 2 ^ m * 2 ^ n := by
    by_cases c : n = 64
    · obtain rfl : m = 0 := by omega
      rw [Nat.pow_zero, Nat.mod_one]; simp
    · rw [Nat.mod_eq_of_lt (show n < 64 by omega)]
      refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right vl (Nat.pow_pos (by decide))) ?_)
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (show m + n ≤ 64 by omega)
  rw [e, or_shift xl]
  refine ⟨by simp only [Bits.add, h.len]; omega, ?_, ?_⟩
  · simp only [Bits.add]
    rw [h.len, Nat.pow_add, Nat.mul_comm (2 ^ (8 * k)), ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), ← h.val]
  · simp only [Bits.add]
    have := h.lt
    calc _ < 2 ^ b.len + v % 2 ^ m * 2 ^ b.len := Nat.add_lt_add_right this _
      _ = (v % 2 ^ m + 1) * 2 ^ b.len := by rw [Nat.succ_mul, Nat.add_comm]
      _ ≤ 2 ^ m * 2 ^ b.len := Nat.mul_le_mul_right _ vl
      _ = _ := by rw [← Nat.pow_add, Nat.add_comm]
theorem Hold.flush {b k x n} (h : Hold b k x n) : Hold b (k + n / 8) (x / 2 ^ (n / 8 * 8 % 64)) (n % 8) ∨ 64 ≤ n := by
  by_cases c : 64 ≤ n
  · exact .inr c
  refine .inl ⟨by have := h.len; omega, ?_, h.lt⟩
  rw [Nat.mod_eq_of_lt (show n / 8 * 8 < 64 by omega), h.val, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
/-- Byte `i` of the container. -/
theorem Hold.byte {b k x n} (h : Hold b k x n) (i : Nat) : byteOf x i = byteOf b.val (k + i) := by
  simp only [byteOf]
  rw [h.val, Nat.div_div_eq_div_mul, Nat.pow_mul, show 2 ^ 8 = 256 from rfl, ← Nat.pow_add]
/-- What is in memory stays right when bits are added above it. -/
theorem add_byte {b : Bits} {v m i : Nat} (h : 8 * i + 8 ≤ b.len) : byteOf (b.add v m).val i = byteOf b.val i := by
  simp only [byteOf, Bits.add]
  obtain ⟨d, e⟩ : ∃ d, b.len = 8 * i + 8 + d := ⟨b.len - (8 * i + 8), by omega⟩
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, e, show 8 * i + 8 + d = d + 8 + 8 * i by omega, Nat.pow_add, Nat.pow_mul, show 2 ^ 8 = 256 from rfl, ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.pow_add, show 2 ^ 8 = 256 from rfl, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
theorem place_eq {x v : Nat} {ix : Int} (hx : x < 65536) (hv : v < 65536) (e : ix = (x : Int) + (BitVec.ofNat 16 v).toInt) (h : 0 ≤ ix) : (x + sx16 v) % W64 = ix.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 16 from hv)] at e
  unfold sx16; split <;> split at e <;> omega
end Zstd.Enc
