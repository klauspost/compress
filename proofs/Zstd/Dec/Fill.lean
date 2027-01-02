import Zstd.Dec.Read
import Zstd.Huff.Bits
/-! How the reader is refilled: for `decode` and `decodeSync`, on each kind of processor. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)
variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {N c r : Nat}

/-- A part of a long number. -/
theorem le_part {m : Nat → Byte} {a n o w : Nat} (h : o + w ≤ n) : le m (a + o) w = le m a n / 2 ^ (8 * o) % 2 ^ (8 * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = o + (w + k) := ⟨n - o - w, by omega⟩
  rw [Huff.le_split m a o, Huff.le_split m (a + o) w, Nat.pow_mul, Nat.pow_mul, show 2 ^ 8 = 256 from rfl,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (le_lt m a o), Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (le_lt ..)]

/-- The stream, whose number is `N`, and how much of it is left at most. -/
structure Str (u : U) (W : World) (N c : Nat) (s : St) : Prop where
  num : N = le (s.mem (ks u)) (W.base (ks u)) (W.len (ks u))
  hi : W.base (ks u) + W.len (ks u) < 281474976710656
  /-- A full reader has read 8 bytes of the stream. If the stream is shorter, the reader is at its start. -/
  c : c = 0 ∨ c + 8 ≤ W.len (ks u)

/-- What a refill leaves: the reader at the same bit, with at least 57 bits, or all bits that are left. -/
def Full (u : U) (v : V) (W : World) (Q : St → Prop) (code : Lab → List (Ln Lab)) (fin : Lab) (N c r : Nat) (s : St) : Prop :=
  ∀ s' c' r', Rdr v N c' r' s' → s'.get (rp u v) = W.base (ks u) + c' → 8 * c' + r = 8 * c + r' → r' ≤ 64 → r' ≤ 7 ∨ c' = 0 → c' ≤ c → Keep (tmp u v) s s' →
    Run code W Q (code fin) s'

theorem slow_ok (u : U) (v : V) {slow chk fin over : Lab} (hs : code slow = slc u v slow chk fin) (hc : code chk = chc v over fin) :
    ∀ c r s, Rdr v N c r s → s.get (rp u v) = W.base (ks u) + c → Str u W N c s → r ≤ 64 ∨ c = 0 → r < 256 → Full u v W Q code fin N c r s →
      (c = 0 → 64 < r → ∀ s', Keep (tmp u v) s s' → Run code W Q (code over) s') → Run code W Q (code slow) s := by
  intro c
  induction c with
  | zero =>
    intro r s h hp S hr r2 go bad
    obtain ⟨h1, h2, h3⟩ := h
    rw [hs]
    cases u <;> cases v <;> dsimp only [rv, rr, rc, rp, St.get] at h1 h2 h3 hp <;> simp only [slc, rc, rr, rp, rv, rg] <;>
    · x1
      refine Run.br true (by simp only [holds, h3, slt_nn (show 0 < 9223372036854775808 by decide) (show 0 < 9223372036854775808 by decide)]; rfl) (fun _ => ?_) fun q => by cases q
      rw [hc]; simp only [chc, rr]
      x1
      xj q <;> rw [h2] at q
      · exact bad rfl (by omega) _ (by kp)
      · exact .jmp (go _ 0 r ⟨h1, h2, h3⟩ hp rfl (by omega) (.inr rfl) (Nat.le_refl _) (by kp))
  | succ c ih =>
    intro r s h hp S hr r2 go bad
    have r3 : r ≤ 64 := by omega
    have S1 := S.c; have S2 := S.hi; have S3 := S.num
    have S4 : c + 1 + 8 ≤ W.len (ks u) := by omega
    have b : le (s.mem (ks u)) (W.base (ks u) + c) 1 = N / 2 ^ (8 * c) % 256 := by rw [S3]; exact le_part (by omega)
    have wb : word N (c + 1) * 2 ^ 8 % W64 ||| N / 2 ^ (8 * c) % 256 = word N c := word_byte (N := N) (c := c + 1) (by omega)
    obtain ⟨h1, h2, h3⟩ := h
    by_cases q7 : r ≤ 7
    · rw [hs]
      cases u <;> cases v <;> dsimp only [rv, rr, rc, rp, St.get] at h1 h2 h3 hp <;> simp only [slc, rc, rr, rp, rv, rg] <;>
      · x1
        refine Run.br false (by simp only [holds, h3, slt_nn (show c + 1 < 9223372036854775808 by omega) (show 0 < 9223372036854775808 by decide)]; simp) (fun q => by cases q) fun _ => ?_
        x1
        refine Run.br true (by simp only [holds, h2, slt_nn (show r < 9223372036854775808 by omega) (show 7 < 9223372036854775808 by decide)]; simp; omega) (fun _ => ?_) fun q => by cases q
        exact go _ (c + 1) r ⟨h1, h2, h3⟩ hp rfl (by omega) (.inl q7) (Nat.le_refl _) (by kp)
    · have key : ∀ s', Rdr v N c (r - 8) s' → s'.get (rp u v) = W.base (ks u) + c → Keep (tmp u v) s s' → Run code W Q (code slow) s' := by
        intro s' R' p' K
        refine ih (r - 8) s' R' p' ⟨by rw [K.m]; exact S3, S2, by omega⟩ (by omega) (by omega) (fun s2 c2 r2 R2 p2 e l1 l2 l3 K2 => ?_) fun e l => absurd l (by omega)
        exact go s2 c2 r2 R2 p2 (by omega) l1 l2 (by omega) (K.trans K2)
      rw [hs]
      cases u <;> cases v <;> dsimp only [rv, rr, rc, rp, ks, St.get, St.mem] at h1 h2 h3 hp key b S2 S4 <;> simp only [slc, rc, rr, rp, rv, rg, ks] <;>
      · x1
        refine Run.br false (by simp only [holds, h3, slt_nn (show c + 1 < 9223372036854775808 by omega) (show 0 < 9223372036854775808 by decide)]; simp) (fun q => by cases q) fun _ => ?_
        x1
        refine Run.br false (by simp only [holds, h2, slt_nn (show r < 9223372036854775808 by omega) (show 7 < 9223372036854775808 by decide)]; simp; omega) (fun q => by cases q) fun _ => ?_
        repeat (x1; try simp only [h1, h2, h3, hp, b, wb, Nat.add_sub_cancel, show W.base .k7 + (c + 1) - 1 = W.base .k7 + c by omega, show W.base .k6 + (c + 1) - 1 = W.base .k6 + c by omega])
        exact .jmp (key _ ⟨rfl, rfl, rfl⟩ rfl (by kp))

set_option maxHeartbeats 400000 in
/-- The whole refill. -/
theorem fill_ok (u : U) (v : V) {slow chk fin over : Lab} (hs : code slow = slc u v slow chk fin) (hc : code chk = chc v over fin) (R : Rdr v N c r s)
    (hp : s.get (rp u v) = W.base (ks u) + c) (S : Str u W N c s) (hr : r ≤ 64 ∨ c = 0) (r2 : r < 256) (go : Full u v W Q code fin N c r s)
    (bad : c = 0 → 64 < r → ∀ s', Keep (tmp u v) s s' → Run code W Q (code over) s') : Run code W Q (flc u v slow fin) s := by
  have S1 := S.c; have S2 := S.hi; have S3 := S.num
  by_cases c8 : c < 8
  · have key := fun s' R' p' (K : Keep (tmp u v) s s') => slow_ok (s := s') u v hs hc c r R' p' ⟨by rw [K.m]; exact S3, S2, S1⟩ hr r2
      (fun s2 c2 r2 R2 p2 e l1 l2 l3 K2 => go s2 c2 r2 R2 p2 e l1 l2 l3 (K.trans K2)) fun e l s2 K2 => bad e l s2 (K.trans K2)
    obtain ⟨h1, h2, h3⟩ := R
    cases u <;> cases v <;> dsimp only [rv, rr, rc, rp, St.get] at h1 h2 h3 hp <;> simp only [flc, rc] <;>
    · x1
      refine Run.br true (by simp only [holds, h3, slt_nn (show c < 9223372036854775808 by omega) (show 8 < 9223372036854775808 by decide)]; simpa using c8) (fun _ => ?_) fun q => by cases q
      exact key _ ⟨h1, h2, h3⟩ hp (by kp)
  · have S4 : c + 8 ≤ W.len (ks u) := by omega
    have b : le (s.mem (ks u)) (W.base (ks u) + (c - r / 8)) 8 = word N (c - r / 8) := by rw [S3]; exact le_part (by omega)
    have e7 : r &&& 7 = r % 8 := Nat.and_two_pow_sub_one_eq_mod r 3
    have key := fun s' R' p' K => go s' (c - r / 8) (r % 8) R' p' (by omega) (by omega) (.inl (by omega)) (by omega) K
    obtain ⟨h1, h2, h3⟩ := R
    cases u <;> cases v <;> dsimp only [rv, rr, rc, rp, ks, St.get, St.mem] at h1 h2 h3 hp key b S2 S4 <;>
      simp only [flc, fast, rc, rr, rp, rv, rg, ks, List.cons_append, List.nil_append] <;>
    · x1
      refine Run.br false (by simp only [holds, h3, slt_nn (show c < 9223372036854775808 by omega) (show 8 < 9223372036854775808 by decide)]; simpa using c8) (fun q => by cases q) fun _ => ?_
      repeat (x1; try simp only [h2, h3, hp, e7, Nat.reducePow, show W.base .k7 + c - r / 8 = W.base .k7 + (c - r / 8) by omega, show W.base .k6 + c - r / 8 = W.base .k6 + (c - r / 8) by omega, b])
      exact .jmp (key _ ⟨rfl, rfl, rfl⟩ rfl (by kp))
end Zstd.Dec
