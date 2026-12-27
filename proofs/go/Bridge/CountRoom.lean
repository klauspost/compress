import Bridge.WrittenCount
/-! How much zstd's `writeCount` can write, for tables of 32 to 512 cells and any number of codes: at most `L` bits for each code, and `L + 11`. Its buffer has room for that, and for no bit more. -/
namespace Zstd.Written
open Zstd.Fse
/-- The bits beyond `L` for each code are at most `e`, when `u` cells are given. A pair of a zero and a small number takes two more at first. Later one pair takes one more only if the number
doubles `u - 3`. -/
def Extra (L u e : Nat) : Prop := u ≤ 4 ∧ e ≤ 4 + 2 * u ∨ (∃ j, 2 ^ j + 3 ≤ u ∧ e ≤ 12 + j) ∨ 2 ^ L + 2 < 2 * u ∧ e ≤ L + 11
/-- `P` bits are written for `i` codes, and `most` is as in `Counting`. With `a`, the bits that say how many zeros follow are owed, and with `b` they are just paid. -/
def Room (L i P most : Nat) (a b : Bool) : Prop :=
  ∃ e, Extra L (2 ^ L + 1 - most) e ∧ P + (if (a || b) = true ∧ 4 ≤ 2 ^ L + 1 - most then 1 else 0) ≤ L * i + e + (if b = true then 2 else 0)
variable {L i j k P most u e : Nat} {b : Bool}
theorem Extra.small (h : Extra L u e) (hL : 5 ≤ L) (hu : u ≤ 2 ^ L) : e ≤ L + 11 := by
  obtain ⟨h, g⟩ | ⟨j, h, g⟩ | ⟨-, g⟩ := h
  · omega
  · have : j < L := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).1 (show 2 ^ j < 2 ^ L by omega)
    omega
  · exact g
theorem Extra.more {v : Nat} (h : Extra L u e) (hv : u ≤ v) : Extra L v e := by
  obtain ⟨h, g⟩ | ⟨j, h, g⟩ | ⟨h, g⟩ := h
  · by_cases q : v ≤ 4
    · exact .inl ⟨q, by omega⟩
    · exact .inr (.inl ⟨0, by omega, by omega⟩)
  · exact .inr (.inl ⟨j, by omega, g⟩)
  · exact .inr (.inr ⟨by omega, g⟩)
theorem Room.start : Room L 0 4 (2 ^ L + 1) false false := ⟨4, .inl ⟨by omega, by omega⟩, by simp⟩
theorem Room.three (h : Room L i P most true false) (hL : 5 ≤ L) : Room L (i + 3) (P + 2) most true false := by
  obtain ⟨e, h, g⟩ := h
  have : L * (i + 3) = L * i + 3 * L := by rw [Nat.mul_add]; omega
  exact ⟨e, h, by simp only [Bool.or_false, true_and, Bool.false_eq_true, ite_false] at *; omega⟩
theorem Room.last (h : Room L i P most true false) (h1 : i ≤ j) : Room L j (P + 2) most false true := by
  obtain ⟨e, h, g⟩ := h
  have := Nat.mul_le_mul_left L h1
  exact ⟨e, h, by simp only [Bool.or_false, Bool.or_true, true_and, Bool.false_eq_true, ite_false, ite_true] at *; omega⟩
/-- Which power of 2 is below `most`. -/
theorem power_below (hL : 5 ≤ L) (top : most ≤ 2 ^ L + 1) (t1 : 2 ^ k ≤ most) (t2 : most < 2 * 2 ^ k) :
    k = L ∧ 2 ^ k = 2 ^ L ∨ k + 1 = L ∧ 2 * 2 ^ k = 2 ^ L ∨ k + 2 ≤ L ∧ 4 * 2 ^ k ≤ 2 ^ L := by
  by_cases a : L < k
  · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show L + 1 ≤ k from a)
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hL
    rw [Nat.pow_succ] at *; omega
  · by_cases b : k = L
    · subst b; exact .inl ⟨rfl, rfl⟩
    · by_cases c : k + 1 = L
      · subst c; exact .inr (.inl ⟨rfl, by rw [Nat.pow_succ]; omega⟩)
      · have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k + 2 ≤ L by omega)
        rw [Nat.pow_add] at this
        exact .inr (.inr ⟨by omega, by omega⟩)
/-- One number of `n` bits: `x` is what Go adds, as in `Counting.number`. -/
theorem Room.number {x n : Nat} {p : Int} (h : Room L i P most false b) (hL : 5 ≤ L) (hp : b = false ∨ p ≠ 0) (g : -1 ≤ p) (fit : cells p < most) (top : most ≤ 2 ^ L + 1)
    (t1 : 2 ^ k ≤ most) (t2 : most < 2 * 2 ^ k)
    (hx : x = (let max := 2 * 2 ^ k - 1 - most; let u := (p + 1).toNat; if 2 ^ k ≤ u then u + max else u)) (hn : n = if x < 2 * 2 ^ k - 1 - most then k else k + 1) :
    Room L (i + 1) (P + n) (most - cells p) (decide (p = 0)) false := by
  obtain ⟨e, h, le⟩ := h
  have T := Nat.pow_le_pow_right (show 0 < 2 by decide) hL
  have M : L * (i + 1) = L * i + L := Nat.mul_succ ..
  have K := power_below hL top t1 t2
  have u' : 2 ^ L + 1 - (most - cells p) = 2 ^ L + 1 - most + cells p := by omega
  rw [Room, u']
  dsimp only at hx
  simp only [Bool.false_or, Bool.or_false, decide_eq_true_eq, Bool.false_eq_true, ite_false, Nat.add_zero] at le ⊢
  by_cases z : p = 0
  · subst z
    refine ⟨e, h, ?_⟩
    have b0 : b = false := hp.resolve_right (absurd rfl)
    subst b0
    have c0 : cells 0 = 0 := rfl
    have x0 : ((0 : Int) + 1).toNat = 1 := rfl
    rw [x0] at hx
    simp only [Bool.false_eq_true, false_and, ite_false, Nat.add_zero] at le
    rw [c0] at *
    generalize 2 ^ L = t at *
    generalize 2 ^ k = s at *
    split at hx <;> split at hn <;> split <;> omega
  · -- `d` is what `b` allows.
    have d : ∃ d, P ≤ L * i + e + d ∧ d ≤ 2 ∧ (4 ≤ 2 ^ L + 1 - most → d ≤ 1) := by
      cases b
      · exact ⟨0, by simpa using le, by omega, fun _ => by omega⟩
      · by_cases f : 4 ≤ 2 ^ L + 1 - most
        · exact ⟨1, by simp [f] at le; omega, by omega, fun _ => by omega⟩
        · exact ⟨2, by simp [f] at le; omega, by omega, fun g => absurd g f⟩
    obtain ⟨d, le, d2, d1⟩ := d
    suffices ∃ e', Extra L (2 ^ L + 1 - most + cells p) e' ∧ e + d + n ≤ L + e' by
      obtain ⟨e', a, c⟩ := this
      exact ⟨e', a, by rw [ite_eq_right (fun q => z q.1)]; omega⟩
    have v : p = -1 ∧ cells p = 1 ∨ 1 ≤ p ∧ cells p = p.toNat := by
      unfold cells
      by_cases q : p = -1
      · exact .inl ⟨q, by simp [q]⟩
      · exact .inr ⟨by omega, by simp [q]⟩
    generalize cells p = w at *
    -- Without powers, which `omega` can't take here.
    have E3 : ∀ z, 2 ^ L + 2 < 2 * z → Extra L z (L + 11) := fun z q => .inr (.inr ⟨q, Nat.le_refl _⟩)
    have E2 : ∀ z, 4 ≤ z → Extra L z 12 := fun z q => .inr (.inl ⟨0, q, Nat.le_refl _⟩)
    have E1 : ∀ z, 5 ≤ z → Extra L z 13 := fun z q => .inr (.inl ⟨1, q, Nat.le_refl _⟩)
    have H : 2 ^ L + 1 - most ≤ 4 ∧ e ≤ 4 + 2 * (2 ^ L + 1 - most) ∨ (∃ j q, 1 ≤ q ∧ q + 3 ≤ 2 ^ L + 1 - most ∧ e ≤ 12 + j ∧ ∀ z, 2 * q + 3 ≤ z → Extra L z (13 + j)) ∨
        2 ^ L + 2 < 2 * (2 ^ L + 1 - most) ∧ e ≤ L + 11 := by
      obtain h | ⟨j, h, g⟩ | h := h
      · exact .inl h
      · exact .inr (.inl ⟨j, 2 ^ j, Nat.two_pow_pos j, h, g, fun z q => .inr (.inl ⟨j + 1, by rw [Nat.pow_succ, Nat.mul_comm]; exact q, by omega⟩)⟩)
      · exact .inr (.inr h)
    generalize 2 ^ L = t at *
    generalize 2 ^ k = s at *
    generalize hu : t + 1 - most = u at *
    rcases H with ⟨g1, g2⟩ | ⟨j, q, q1, g1, g2, g3⟩ | ⟨g1, g2⟩
    all_goals
      -- Below 4 cells each number makes room for its two bits. (`Unit` hides the `∃` from `omega`.)
      have low (_ : Unit) (hu4 : u < 4) (hn : n ≤ L) : ∃ e', Extra L (u + w) e' ∧ e + d + n ≤ L + e' := by
        by_cases q : u + w ≤ 4
        · exact ⟨4 + 2 * (u + w), .inl ⟨q, Nat.le_refl _⟩, by omega⟩
        · exact ⟨12, E2 _ (by omega), by omega⟩
      have same (_ : Unit) (hn : d + n ≤ L) : ∃ e', Extra L (u + w) e' ∧ e + d + n ≤ L + e' := ⟨e, h.more (Nat.le_add_right _ _), by omega⟩
      by_cases big : x < 2 * s - 1 - most
      · rw [ite_eq_left big] at hn
        by_cases u4 : u < 4
        · exact low () u4 (by omega)
        · exact same () (by have := d1 (by omega); omega)
      · rw [ite_eq_right big] at hn
        rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
        · have hp : t + 2 < 2 * (u + w) := by split at hx <;> omega
          exact ⟨L + 11, E3 _ hp, by omega⟩
        · by_cases u4 : u < 4
          · exact low () u4 (by omega)
          · have d1 := d1 (by omega)
            have hv : 2 * u ≤ u + w + 3 := by split at hx <;> omega
            first
              | exact ⟨13, E1 _ (by omega), by omega⟩
              | exact ⟨13 + j, g3 _ (by omega), by omega⟩
              | omega
        · exact same () (by have := d1 (by omega); omega)
/-- 24 zeros at once, in 16 bits. -/
theorem Room.far (h : Room L i P most true false) (hL : 5 ≤ L) : Room L (i + 24) (P + 16) most true false := by
  obtain ⟨e, h, g⟩ := h
  have : L * (i + 24) = L * i + 24 * L := by rw [Nat.mul_add]; omega
  exact ⟨e, h, by rw [this]; omega⟩
theorem Room.total {a : Bool} (h : Room L i P most a b) (hL : 5 ≤ L) (h1 : 1 ≤ most) : P ≤ L * i + L + 11 + if b = true then 2 else 0 := by
  obtain ⟨e, h, g⟩ := h
  have := Nat.two_pow_pos L
  have := h.small hL (by omega)
  omega
/-- Where Go writes two bytes there is room for them, in `n * L / 8 + 5` bytes: when more than 16 bits wait, and at the end. -/
theorem Room.two {a : Bool} {o nb n : Nat} (h : Room L i (8 * o + nb) most a b) (hL : 5 ≤ L ∧ L ≤ 9) (h1 : 1 ≤ most) (hi : i ≤ n) (h16 : 16 < nb) : o + 2 ≤ n * L / 8 + 5 := by
  have t := h.total hL.1 h1
  have m := Nat.mul_le_mul_left L hi
  rw [Nat.mul_comm n L]
  split at t <;> omega
theorem Room.two_end {o nb n : Nat} (h : Room L n (8 * o + nb) most false false) (hL : 5 ≤ L ∧ L ≤ 9) (h1 : 1 ≤ most) : o + 2 ≤ n * L / 8 + 5 := by
  have t := h.total hL.1 h1
  rw [Nat.mul_comm n L]
  simp only [Bool.false_eq_true, ite_false] at t; omega
end Zstd.Written
