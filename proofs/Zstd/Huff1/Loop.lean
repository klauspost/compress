import Zstd.Huff.Fn
import Zstd.Huff1.Symbol
/-! The loops around the groups of symbols, and the blocks before and after them. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Huff1
open Zstd.Asm Zstd.Huff

theorem and56 {x c : Nat} (h : x % 256 = c) (hc : c < 64) : x &&& 56 = c / 8 * 8 := by
  have a : ∀ y, y < 64 → y &&& 56 = y / 8 * 8 := by decide
  rw [show (56 : Nat) = 63 &&& 56 from rfl, ← Nat.and_assoc, show x &&& 63 = x % 64 from Nat.and_two_pow_sub_one_eq_mod x 6, a _ (by omega)]; omega
theorem and7 {x c : Nat} (h : x % 256 = c) : x &&& 7 = c % 8 := by
  rw [show x &&& 7 = x % 8 from Nat.and_two_pow_sub_one_eq_mod x 3]; omega
theorem xor63 {c : Nat} (hc : c < 64) : c / 8 * 8 ^^^ 63 = 63 - c / 8 * 8 := by
  have a : ∀ y, y < 8 → y * 8 ^^^ 63 = 63 - y * 8 := by decide
  exact a _ (by omega)
/-- A field of `At` that a block leaves as it is. -/
local macro "fld" : tactic => `(tactic| first | rfl | assumption | (dsimp only [vw]; assumption))
theorem ite_min {a b : Nat} : (if a < b then a else b) = min a b := by split <;> omega

variable {W : World} {T : Table} {z : Z} {N n cap p : Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {k j o c : Nat} {Q : St → Prop}

/-- How many instructions a symbol takes. -/
def V.size : V → Nat | .amd64 => 8 | _ => 6
/-- What follows the symbols in the inner loop. -/
def tail (v : V) (z : Z) : List (Ln Lab) := (code v z .inner_loop).drop (z.n * V.size v)
theorem inner_eq (v : V) (z : Z) : code v z .inner_loop = (List.range' 0 z.n).flatMap (symc v) ++ tail v z := by cases v <;> cases z <;> rfl

set_option maxHeartbeats 1000000 in
/-- The refill, and the end of the inner loop. -/
theorem refill_ok (v : V) (G : Fx W T z N n cap M2 M4) {s : St} {I : Nat} (h : At W T N n cap p M0 M1 M2 M3 M4 k z.n o c (vw v s) s)
    (hi : (vw v s).inner = W.base .k3 + I) (o8 : 8 ≤ o) (hk : k + z.n ≤ cap)
    (go : ∀ s', At W T N n cap p M0 M1 M2 M3 M4 (k + z.n) 0 (o - c / 8) (c % 8) (vw v s') s' → (vw v s').inner = W.base .k3 + I →
      (k + z.n < I → Run (code v z) W Q (code v z .inner_loop) s') ∧ (¬ k + z.n < I → Run (code v z) W Q (code v z .outer_loop) s')) :
    Run (code v z) W Q (tail v z) s := by
  have cl : c < 64 := by
    have := Nat.mul_le_mul (Nat.le_refl z.n) G.log; have : z.n * z.log ≤ 56 := by cases z <;> decide
    have := h.cl; omega
  obtain ⟨h1, h2, h3, h4, h5, m0, m1, m2, m4, h6, h7, h8, h9, h10, h11, -, h13, h14, h15⟩ := h
  have e1 := and56 h9 cl; have e2 := and7 h9; have e3 := xor63 cl
  have e4 : le M4 (W.base .k4 + o - 8) 8 = win N (o - 8) := by
    rw [G.num, ← le_win (by omega)]; congr 1; omega
  have e5 := refill (N := N) (o := o) cl o8
  have e6 : (63 - c / 8 * 8) % 64 = 63 - c / 8 * 8 := by omega
  have e7 : c % 8 % 64 = c % 8 := by omega
  have e8 : c / 8 * 8 / 8 = c / 8 := by omega
  have u3 := G.hi .k3; have u4 := G.hi .k4; have l3 := G.l3; have l4 := G.l4
  have wl := win_lt N (o - 8)
  cases v <;> cases z <;> dsimp only [vw, Z.n] at * <;>
  · uc
    repeat (x1; try simp only [m4, h7, h8, h6, e1, e2, e3, e4, e5, e6, e7, e8])
    refine Run.br _ rfl (fun q => (go _ ?_ ?_).1 ?_) fun q => .jmp ((go _ ?_ ?_).2 ?_) <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, hi] at q <;>
      first
        | exact ⟨h1, h2, h3, h4, h5, m0, m1, m2, by fld, by dsimp only [vw]; omega, by dsimp only [vw]; omega, rfl, by dsimp only [vw]; omega,
            by dsimp only [vw]; omega, by rw [Nat.add_zero, ← h11]; omega, by omega, by omega, h14, h15⟩
        | exact hi
        | omega

/-- The inner loop, for `m + 1` groups. -/
theorem inner_loop (v : V) (G : Fx W T z N n cap M2 M4)
    (out : ∀ k' o c s, k < k' → k' ≤ cap → c ≤ 7 → At W T N n cap p M0 M1 M2 M3 M4 k' 0 o c (vw v s) s → Run (code v z) W Q (code v z .outer_loop) s) :
    ∀ m k1 o c s, k ≤ k1 → c ≤ 7 → At W T N n cap p M0 M1 M2 M3 M4 k1 0 o c (vw v s) s → (vw v s).inner = W.base .k3 + (k1 + z.n * (m + 1)) →
      k1 + z.n * (m + 1) ≤ cap → 8 * (m + 1) ≤ o → Run (code v z) W Q (code v z .inner_loop) s := by
  have np : 0 < z.n := by cases z <;> decide
  intro m
  induction m with
  | zero =>
    intro k1 o c s hk hc h hi hcap ho
    rw [inner_eq]
    refine group v G (by omega) (fun c' s' h' i' => refill_ok v G h' i' (by omega) (by omega) fun t ht it => ⟨fun q => by omega, fun _ => ?_⟩)
      z.n 0 c s (by omega) h hi
    exact out _ _ _ t (by omega) (by omega) (by omega) ht
  | succ m ih =>
    intro k1 o c s hk hc h hi hcap ho
    have e : z.n * (m + 1 + 1) = z.n * (m + 1) + z.n := Nat.mul_succ ..
    have e' : z.n * (m + 1) = z.n * m + z.n := Nat.mul_succ ..
    have := Nat.zero_le (z.n * m)
    rw [inner_eq]
    refine group v G (by omega) (fun c' s' h' i' => refill_ok v G h' i' (by omega) (by omega) fun t ht it => ⟨fun _ => ?_, fun q => by omega⟩)
      z.n 0 c s (by omega) h hi
    have cl : c' ≤ 63 := by
      have := Nat.mul_le_mul (Nat.le_refl z.n) G.log; have : z.n * z.log ≤ 56 := by cases z <;> decide
      have := h'.cl; omega
    exact ih _ _ _ t (by omega) (by omega) ht (by rw [it]; omega) (by omega) (by omega)

/-- What the function leaves, after `k` symbols: the window at byte `o` with `c` bits consumed, and the two structures. It stops when there is no room
for another group, or less than 8 bytes are below the window. -/
structure Fin (W : World) (T : Table) (z : Z) (N n cap p : Nat) (M0 M1 M3 : Nat → Byte) (k o c : Nat) (u : St) : Prop where
  room : k ≤ cap
  stop : cap - k < 2 ^ z.sh ∨ o < 8
  cl : c ≤ 7
  ol : o + 8 ≤ n
  at' : 8 * o + 64 - c = pos T N p k
  out : ∀ i, i < k → u.m3 (W.base .k3 + i) = BitVec.ofNat 8 (sym T N p i)
  rest : ∀ i, k ≤ i → u.m3 (W.base .k3 + i) = M3 (W.base .k3 + i)
  m0 : u.m0 = put M0 (W.base .k0 + 40) 8 (byteOf k)
  m1 : ∃ b, b % 256 = c ∧ u.m1 = put (put (put M1 (W.base .k1 + 24) 8 (byteOf o)) (W.base .k1 + 32) 8 (byteOf (cont N o c))) (W.base .k1 + 40) 1 (byteOf b)

/-- The last block. -/
theorem done (v : V) (G : Fx W T z N n cap M2 M4) (p1 : le M0 (W.base .k0) 8 = W.base .k1) (p3 : le M0 (W.base .k0 + 16) 8 = W.base .k3)
    (p4 : le M1 (W.base .k1) 8 = W.base .k4) {s : St} (hk : k ≤ cap) (hs : cap - k < 2 ^ z.sh ∨ o < 8) (hc : c ≤ 7)
    (h : At W T N n cap p M0 M1 M2 M3 M4 k 0 o c (vw v s) s) (go : ∀ u, Fin W T z N n cap p M0 M1 M3 k o c u → Q u) :
    Run (code v z) W Q (code v z .done) s := by
  obtain ⟨h1, h2, h3, h4, h5, m0, m1, m2, m4, h6, h7, h8, h9, h10, h11, -, h13, h14, h15⟩ := h
  have u0 := G.hi .k0; have u1 := G.hi .k1; have u3 := G.hi .k3; have u4 := G.hi .k4
  have l0 := G.l0; have l1 := G.l1; have l3 := G.l3; have l4 := G.l4; have w0 := G.w0; have w1 := G.w1
  have a1 : W.base .k4 + o - W.base .k4 = o := by omega
  have a2 : W.base .k3 + k - W.base .k3 = k := by omega
  cases v <;> cases z <;> dsimp only [vw] at * <;>
  · uc
    repeat (x1; try simp only [m0, m1, h1, h6, h7, h8, p1, p3, p4, a1, a2])
    exact .ret (go _ ⟨hk, hs, hc, h13, h11, h14, h15, rfl, _, h9, rfl⟩)

set_option maxHeartbeats 1000000 in
/-- The outer loop. -/
theorem outer_loop (v : V) (G : Fx W T z N n cap M2 M4) (p1 : le M0 (W.base .k0) 8 = W.base .k1) (p3 : le M0 (W.base .k0 + 16) 8 = W.base .k3)
    (p4 : le M1 (W.base .k1) 8 = W.base .k4) (go : ∀ k o c u, Fin W T z N n cap p M0 M1 M3 k o c u → Q u) :
    ∀ d k o c s, cap - k = d → k ≤ cap → c ≤ 7 → At W T N n cap p M0 M1 M2 M3 M4 k 0 o c (vw v s) s → Run (code v z) W Q (code v z .outer_loop) s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro k o c s hd hk hc h
  have fin := fun hs s' h' => done v G (Q := Q) p1 p3 p4 (s := s') hk hs hc h' (go k o c)
  have inn := inner_loop v G (Q := Q) (k := k) (fun k' o c s a b hc h => ih (cap - k') (by omega) k' o c s rfl b hc h)
    (min (o / 8) ((cap - k) / 2 ^ z.sh) - 1) k o c
  obtain ⟨h1, h2, h3, h4, h5, m0, m1, m2, m4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have u3 := G.hi .k3; have u4 := G.hi .k4; have l3 := G.l3; have l4 := G.l4
  have a1 : W.base .k4 + o - W.base .k4 = o := by omega
  have a2 : W.base .k3 + cap - (W.base .k3 + k) = cap - k := by omega
  cases v <;> cases z <;> dsimp only [vw, Z.n, Z.sh, Nat.reducePow] at * <;>
  · uc
    repeat (x1; try simp only [h4, h5, h6, h7, a1, a2])
    refine Run.br _ rfl (fun q => ?_) fun q => ?_ <;> rw [slt_nn (by omega) (by omega)] at q <;>
      simp only [Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at q
    · exact fin (by omega) _ ⟨by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, h9, h10, h11, h12, h13, h14, h15⟩
    · repeat (x1; try simp only [h4, h5, h6, h7, a1, a2, holds, Option.some.injEq, decide_eq_true_eq, ite_min])
      refine Run.br _ rfl (fun q => ?_) fun q => ?_ <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at q
      · exact fin (by omega) _ ⟨by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, h9, h10, h11, h12, h13, h14, h15⟩
      · repeat (x1; try simp only [h4, h5, h6, h7, a1, a2])
        exact .jmp (inn _ (Nat.le_refl _) hc
          ⟨by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, by fld, h9, h10, h11, h12, h13, h14, h15⟩ (by dsimp only [vw]; omega) (by omega) (by omega))
end Zstd.Huff1
