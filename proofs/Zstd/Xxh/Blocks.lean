import Zstd.Xxh.Sum
/-! A run of `writeBlocks`: it stays inside its bytes and the state, and returns how many bytes there are in whole blocks. -/
namespace Zstd.Xxh
open Zstd.Asm

/-- Without its low 5 bits, a number is a multiple of 32. -/
theorem and_32 {n : Nat} (h : n < W64) : n &&& 18446744073709551584 = n / 32 * 32 := by
  have mask : ∀ i, i < 64 → Nat.testBit 18446744073709551584 i = decide (5 ≤ i) := by decide
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show n / 32 * 32 = (n >>> 5) <<< 5 by rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq], Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases c : i < 64
  · rw [mask i c]
    by_cases d : 5 ≤ i
    · rw [show 5 + (i - 5) = i by omega]; simp [d]
    · simp [d]
  · have e : ∀ j, 64 ≤ j → n.testBit j = false := fun j hj => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (show 2 ^ 64 ≤ 2 ^ j from Nat.pow_le_pow_right (by decide) hj))
    rw [e i (by omega), show 5 + (i - 5) = i by omega, e i (by omega)]; simp

theorem blocks {W : World} {n : Nat} (a : Arch) (F : Fx W n) (l0 : W.len .k0 = 32) (h0 : W.base .k0 + 32 < 281474976710656) (w0 : W.wr .k0 = true) (l : 32 ≤ n)
    (a0 : W.arg 0 = W.base .k0) (a1 : W.arg 1 = W.base .k1) (a2 : W.arg 2 = n) (s : St) :
    Run (Blocks.code a) W (fun t => t.rt = n / 32 * 32) (Blocks.code a .entry) s := by
  have ⟨len, hi, five⟩ := F
  cases a
  · uc; repeat (h1; try simp only [a0, a1, a2])
    refine .jmp (loop .amd64 rfl len hi (fun t f k => ?_) _ 0 _ rfl (by omega) ⟨rfl, rfl⟩ rfl)
    obtain ⟨f1, f2⟩ := f
    simp only [Same] at k
    repeat (h1; try simp only [f1, k, a1])
    exact .ret (by dsimp only; omega)
  · uc; repeat (h1; try simp only [a0, a1, a2])
    refine .jmp (loop .arm64 rfl len hi (fun t f k => ?_) _ 0 _ rfl (by omega) ⟨rfl, by dsimp only; omega⟩ ⟨rfl, rfl⟩)
    obtain ⟨k1, k2⟩ := k
    simp only at k1 k2
    repeat (h1; try simp only [k1, k2])
    refine .ret ?_
    dsimp only
    exact and_32 (by omega)
end Zstd.Xxh
