import Zstd.Dec.One
/-! What holds of the cells that the code comes to, and of the repeated offsets. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq

/-- The words of the tables. -/
def tabw (W : World) (M : K → Nat → Byte) (p : Part) (i : Nat) : Nat := le (M (kt p)) (W.base (kt p) + 8 * i) 8
def tab (W : World) (M : K → Nat → Byte) (p : Part) (i : Nat) : Cell := cell p (tabw W M p i)
/-- A good word. In a loop that refills once, the bits that it takes are also at most `lim p`. -/
structure Okw (sz lim : Part → Nat) (z : Fills) (p : Part) (w : Nat) : Prop where
  lt : w < W64
  v : Valid (sz p) p (cell p w)
  few : z = .one → (cell p w).extra + (cell p w).bits ≤ lim p
/-- All words that the code can come to are good. -/
structure Ks (W : World) (M : K → Nat → Byte) (z : Fills) (sz lim : Part → Nat) : Prop where
  le : ∀ p, sz p ≤ 512
  ok : ∀ p i, i < sz p → Okw sz lim z p (tabw W M p i)
  few : z = .one → lim .ll + lim .ml + lim .off ≤ 56
variable {sz lim : Part → Nat} {z : Fills}

theorem bits_le {b n : Nat} (h : n + 2 ^ b ≤ 512) : b ≤ 9 := by
  refine Nat.le_of_not_lt fun c => ?_
  have : 2 ^ 10 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) c
  omega
theorem Okw.bits {p w} (h : Okw sz lim z p w) (l : sz p ≤ 512) : w % 256 ≤ 9 := bits_le (n := w / 65536 % 65536) (Nat.le_trans h.v.next l)
theorem Okw.good {p w} (h : Okw sz lim z p w) (l : sz p ≤ 512) : Good w :=
  ⟨h.lt, by have := h.bits l; omega, fun g hg => by have := h.v.next; simp only [cell] at this; omega⟩
theorem Okw.next {W M p w g} (G : Ks W M z sz lim) (h : Okw sz lim z p w) (hg : g < 2 ^ (w % 256)) : Okw sz lim z p (tabw W M p (w / 65536 % 65536 + g)) :=
  G.ok p _ (by have := h.v.next; simp only [cell] at this; omega)
theorem Okw.ll {w g} (h : Okw sz lim z .ll w) (hg : g < 2 ^ (w / 256 % 256)) : w / 256 % 256 ≤ 16 ∧ w / 4294967296 + g < 131072 := by
  have := h.v.num; simp only [cell] at this; omega
theorem Okw.ml {w g} (h : Okw sz lim z .ml w) (hg : g < 2 ^ (w / 256 % 256)) : w / 256 % 256 ≤ 16 ∧ 3 ≤ w / 4294967296 + g ∧ w / 4294967296 + g ≤ 131074 := by
  have := h.v.num; simp only [cell] at this; omega
theorem Okw.off {w g} (h : Okw sz lim z .off w) (hg : g < 2 ^ (w / 256 % 256)) :
    w / 256 % 256 ≤ 30 ∧ (w / 256 % 256 ≤ 1 → w / 4294967296 + g ≤ 2) ∧ (1 < w / 256 % 256 → 1 ≤ w / 4294967296 + g) := by
  have := h.v.num; simp only [cell] at this
  refine ⟨this.1, fun c => ?_, fun c => ?_⟩
  · rcases (by omega : w / 256 % 256 = 0 ∨ w / 256 % 256 = 1) with e | e <;> rw [e] at this hg <;> simp at this hg <;> omega
  · rw [ite_eq_right (by omega)] at this
    have : 2 ^ 2 ≤ 2 ^ (w / 256 % 256) := Nat.pow_le_pow_right (by decide) c
    omega

/-- The repeated offsets are never 0. -/
def Prev.Ok (x : Prev) : Prop := (1 ≤ x.r1 ∧ x.r1 < W64) ∧ (1 ≤ x.r2 ∧ x.r2 < W64) ∧ 1 ≤ x.r3 ∧ x.r3 < W64
theorem offset_ok {V l : Nat} {x : Prev} (h : Prev.Ok x) (hV : V < W64) (h0 : (offset V l x).1 ≠ 0) : Prev.Ok (offset V l x).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  revert h0
  unfold offset
  by_cases c : 3 < V
  · rw [ite_eq_left c]; exact fun _ => ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, h1, h2⟩
  · rw [ite_eq_right c]
    split
    · exact fun _ => ⟨h1, h2, h3⟩
    · exact fun _ => ⟨h2, h1, h3⟩
    · exact fun _ => ⟨h3, h1, h2⟩
    · exact fun h0 => ⟨⟨by dsimp only at h0 ⊢; omega, by dsimp only; omega⟩, h1, h2⟩
/-- The offset that a sequence gets if Go has the number `o` for it, and `l` literals. With at most one extra bit, it is among the last three. `A` is what is to be shown of
it: the code sees the number `c`, or takes the last offset. -/
theorem offset_old {A : Nat × Prev → Prop} {o l : Nat} {x : Prev} (o2 : o ≤ 2) (go : A (offset (o + 1) l x)) :
    (∀ c, l = 0 ∧ c = o + 1 ∨ l ≠ 0 ∧ c = o ∧ o ≠ 0 →
      c = 1 ∧ A (x.r2, ⟨x.r2, x.r1, x.r3⟩) ∨ c = 2 ∧ A (x.r3, ⟨x.r3, x.r1, x.r2⟩) ∨ c = 3 ∧ A (x.r1 - 1, ⟨x.r1 - 1, x.r1, x.r2⟩)) ∧ (l ≠ 0 → o = 0 → A (x.r1, x)) := by
  have oc : o = 0 ∨ o = 1 ∨ o = 2 := by omega
  refine ⟨fun c h => ?_, fun h z => ?_⟩
  · rcases h with ⟨h, rfl⟩ | ⟨h, rfl, z⟩ <;> rcases oc with rfl | rfl | rfl <;> simp [offset, h] at go ⊢ <;> first | exact go | exact absurd rfl z
  · subst z; simpa [offset, h] using go
/-- With more, it is a new one. -/
theorem offset_new {o l : Nat} {x : Prev} (h : 1 ≤ o) : offset (o + 3) l x = (o, ⟨o, x.r1, x.r2⟩) := by
  simp only [offset, show 3 < o + 3 by omega, ite_true, Nat.add_sub_cancel]

/-- Before a sequence, as the format has it: `p` bits of the stream are left. -/
def at' (w : Part → Nat) (x : Prev) (L p : Nat) : State := ⟨p, fun p => cell p (w p), x, L⟩
theorem all_succ (T : Part → Nat → Cell) (N n : Nat) (x : State) :
    all T N (n + 1) x = (one T N (n == 0) x).bind fun y => (all T N n y.2).bind fun a => some (y.1 :: a.1, a.2) := rfl
/-- How many bytes sequences make. -/
def total (l : List Seq) : Nat := (l.map fun e => e.ll + e.ml).sum
theorem total_cons (e : Seq) (l) : total (e :: l) = e.ll + e.ml + total l := by simp [total]
end Zstd.Dec
