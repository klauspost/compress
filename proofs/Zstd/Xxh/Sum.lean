import Zstd.Xxh.Loop
import Zstd.Sum.Code
/-! A run of `Sum64`: it stays inside its bytes, and returns. -/
namespace Zstd.Xxh
open Zstd.Asm

variable {W : World} {n : Nat} {Q : St → Prop}
/-- What a run is given: `n` bytes, which are region `k1`, and Go's constants. -/
structure Fx (W : World) (n : Nat) : Prop where
  len : W.len .k1 = n
  hi : W.base .k1 + n < 281474976710656
  five : W.len .k9 = 40

/-! ### amd64: a loop for 8 bytes, one for a byte, and signed compares of the pointer with the end, less what is next -/
theorem amd64_loop1 (F : Fx W n) (q : ∀ s, Q s) : ∀ d i s, n - i = d → i < n → s.si = W.base .k1 + i → s.bx = W.base .k1 + n →
    Run (Sum.code .amd64) W Q (Sum.code .amd64 .loop1) s := by
  obtain ⟨len, hi, five⟩ := F
  intro d
  induction d with
  | zero => intro i s e f; omega
  | succ d ih =>
    intro i s e f b1 b2
    uc; repeat (h1; try simp only [b1, b2])
    xl c
    · exact ih (i + 1) _ (by omega) (by omega) (by dsimp only; omega) rfl
    · refine .jmp ?_
      uc; xs; exact .ret (q _)
/-- `x` is the end of the bytes less `k`. This may be below 0, which signed compares take right. The rest of the proof has it as a variable, as Lean is slow with
large numbers. -/
def Less (W : World) (n k x : Nat) : Prop := (x + k) % W64 = W.base .k1 + n ∧ x < W64
theorem Less.cmp {k x : Nat} (h : Less W n k x) (hi : W.base .k1 + n < 281474976710656) (hk : k ≤ 32) (a : Nat) (ha : a < 281474976710656) :
    slt a x = decide (a + k < W.base .k1 + n) ∧ (a = x ↔ a + k = W.base .k1 + n) := by
  obtain ⟨h1, h2⟩ := h; rw [slt_def, decide_eq_decide]; omega
theorem Less.add {k j x : Nat} (h : Less W n k x) (hj : j ≤ k) : Less W n (k - j) ((x + j) % W64) := by
  obtain ⟨h1, h2⟩ := h; unfold Less; omega
/-- A jump if the pointer, `a`, is above that end. -/
macro "xe" c:ident h:term:max hi:term:max a:term:max : tactic => `(tactic|
  (have E := Less.cmp $h $hi (by decide) $a (by omega)
   xj $c <;> rw [E.1, E.2] at $c:ident <;> clear E <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at $c:ident))

/-- Up to 7 bytes are left. -/
theorem amd64_try4 (F : Fx W n) (q : ∀ s, Q s) {i x s} (l : i ≤ n) (f : n < i + 8) (b1 : s.si = W.base .k1 + i) (b2 : s.bx = x) (b3 : Less W n 8 x) :
    Run (Sum.code .amd64) W Q (Sum.code .amd64 .try4) s := by
  have ⟨len, hi, five⟩ := F
  have try1 : ∀ i x s, i ≤ n → s.si = W.base .k1 + i → s.bx = x → Less W n 4 x → Run (Sum.code .amd64) W Q (Sum.code .amd64 .try1) s := by
    intro i x s l b1 b2 b3
    uc; repeat (h1; try simp only [b1, b2])
    rw [show (x + 4) % W64 = W.base .k1 + n from b3.1]
    xl c
    · uc; xs; exact .ret (q _)
    · exact .jmp (amd64_loop1 F q _ i _ rfl (by omega) rfl rfl)
  have b4 := b3.add (j := 4) (by decide)
  uc; repeat (h1; try simp only [b1, b2])
  generalize (x + 4) % W64 = y at *
  xe c b4 hi (W.base .k1 + i)
  · exact try1 i y _ l rfl rfl b4
  · repeat (h1; try simp only [b1, b2])
    exact .jmp (try1 (i + 4) y _ (by omega) (by dsimp only; omega) rfl b4)
theorem amd64_loop8 (F : Fx W n) (q : ∀ s, Q s) {x : Nat} (b3 : Less W n 8 x) : ∀ d i s, n / 8 - i / 8 = d → i + 8 ≤ n → s.si = W.base .k1 + i → s.bx = x →
    Run (Sum.code .amd64) W Q (Sum.code .amd64 .loop8) s := by
  have ⟨len, hi, five⟩ := F
  intro d
  induction d with
  | zero => intro i s e f; omega
  | succ d ih =>
    intro i s e f b1 b2
    uc; repeat (h1; try simp only [b1, b2])
    xe c b3 hi (W.base .k1 + i + 8)
    · exact ih (i + 8) _ (by omega) (by omega) (by dsimp only; omega) rfl
    · exact .jmp (amd64_try4 F q (i := i + 8) (by omega) (by omega) (by dsimp only; omega) rfl b3)
/-- Behind the blocks. -/
theorem amd64_after (F : Fx W n) (q : ∀ s, Q s) {i x s} (l : i ≤ n) (b1 : s.si = W.base .k1 + i) (b2 : s.bx = x) (b3 : Less W n 32 x) :
    Run (Sum.code .amd64) W Q (Sum.code .amd64 .afterBlocks) s := by
  have ⟨len, hi, five⟩ := F
  have b4 := b3.add (j := 24) (by decide)
  uc; repeat (h1; try simp only [b1, b2])
  generalize (x + 24) % W64 = y at *
  xe c b4 hi (W.base .k1 + i)
  · exact amd64_try4 F q l (by omega) rfl rfl b4
  · exact .jmp (amd64_loop8 F q b4 _ i _ rfl (by omega) rfl rfl)
theorem amd64_sum (F : Fx W n) (q : ∀ s, Q s) (a0 : W.arg 0 = W.base .k1) (a1 : W.arg 1 = n) (s : St) : Run (Sum.code .amd64) W Q (Sum.code .amd64 .entry) s := by
  have ⟨len, hi, five⟩ := F
  uc; repeat (h1; try simp only [a0, a1])
  xl c
  · uc; xs
    exact .jmp (amd64_after F q (i := 0) (by omega) rfl rfl (by unfold Less; dsimp only; omega))
  · repeat h1
    refine .jmp (loop .amd64 rfl len hi (fun t f _ => ?_) _ 0 _ rfl (by omega) ⟨rfl, rfl⟩ rfl)
    obtain ⟨f1, f2⟩ := f
    repeat h1
    exact .jmp (amd64_after F q (i := n / 32 * 32) (by omega) f1 f2 (by unfold Less; omega))

/-! ### arm64: the bits of the length say how much is left -/
theorem arm64_after (F : Fx W n) (q : ∀ s, Q s) {i s} (l : i + n % 32 = n) (b1 : s.bx = W.base .k1 + i) (b2 : s.t3 = n) :
    Run (Sum.code .arm64) W Q (Sum.code .arm64 .afterLoop) s := by
  have ⟨len, hi, five⟩ := F
  have try1 : ∀ i s, i + n % 2 = n → s.bx = W.base .k1 + i → s.t3 = n → Run (Sum.code .arm64) W Q (Sum.code .arm64 .try1) s := by
    intro i s l b1 b2
    uc; xj c <;> rw [b2] at c
    · uc; xs; exact .ret (q _)
    · repeat (h1; try simp only [b1, b2])
      refine .jmp ?_; uc; xs; exact .ret (q _)
  have try2 : ∀ i s, i + n % 4 = n → s.bx = W.base .k1 + i → s.t3 = n → Run (Sum.code .arm64) W Q (Sum.code .arm64 .try2) s := by
    intro i s l b1 b2
    uc; xj c <;> rw [b2] at c
    · exact try1 i _ (by omega) b1 b2
    · repeat (h1; try simp only [b1, b2])
      exact .jmp (try1 (i + 2) _ (by omega) (by dsimp only; omega) rfl)
  have try4 : ∀ i s, i + n % 8 = n → s.bx = W.base .k1 + i → s.t3 = n → Run (Sum.code .arm64) W Q (Sum.code .arm64 .try4) s := by
    intro i s l b1 b2
    uc; xj c <;> rw [b2] at c
    · exact try2 i _ (by omega) b1 b2
    · repeat (h1; try simp only [b1, b2])
      exact .jmp (try2 (i + 4) _ (by omega) (by dsimp only; omega) rfl)
  have try8 : ∀ i s, i + n % 16 = n → s.bx = W.base .k1 + i → s.t3 = n → Run (Sum.code .arm64) W Q (Sum.code .arm64 .try8) s := by
    intro i s l b1 b2
    uc; xj c <;> rw [b2] at c
    · exact try4 i _ (by omega) b1 b2
    · repeat (h1; try simp only [b1, b2])
      exact .jmp (try4 (i + 8) _ (by omega) (by dsimp only; omega) rfl)
  uc; h1
  xj c <;> rw [b2] at c
  · exact try8 i _ (by omega) b1 b2
  · repeat (h1; try simp only [b1, b2])
    exact .jmp (try8 (i + 16) _ (by omega) (by dsimp only; omega) rfl)
theorem arm64_sum (F : Fx W n) (q : ∀ s, Q s) (a0 : W.arg 0 = W.base .k1) (a1 : W.arg 1 = n) (s : St) : Run (Sum.code .arm64) W Q (Sum.code .arm64 .entry) s := by
  have ⟨len, hi, five⟩ := F
  uc; repeat (h1; try simp only [a0, a1])
  xl c
  · exact arm64_after F q (i := 0) (by omega) rfl rfl
  · repeat h1
    refine .jmp (loop .arm64 rfl len hi (fun t f _ => ?_) _ 0 _ rfl (by omega) ⟨rfl, by dsimp only; omega⟩ ⟨rfl, rfl⟩)
    obtain ⟨f1, f2, f3⟩ := f
    repeat h1
    exact .jmp (arm64_after F q (i := n / 32 * 32) (by omega) f1 f2)
theorem sum (a : Arch) (F : Fx W n) (q : ∀ s, Q s) (a0 : W.arg 0 = W.base .k1) (a1 : W.arg 1 = n) (s : St) : Run (Sum.code a) W Q (Sum.code a .entry) s := by
  cases a
  · exact amd64_sum F q a0 a1 s
  · exact arm64_sum F q a0 a1 s
end Zstd.Xxh
