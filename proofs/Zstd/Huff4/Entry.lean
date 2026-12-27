import Zstd.Huff4.Outer
/-! The first block, and with it the whole function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff
variable {W : World} {T : Table} {z : Z} {N n e lim cap : Nat} {st : S → Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {v : V} {o c : S → Nat} {Q : St → Prop}

theorem entry_eq (v : V) (z : Z) : code v z .entry = code v .n5 .entry := by cases v <;> cases z <;> rfl
/-- Go's four readers, as the function finds them. -/
structure Rdr (W : World) (N n : Nat) (o c : S → Nat) (M0 M1 : Nat → Byte) : Prop where
  ip : ∀ i : S, le M0 (W.base .k0 + (64 + 8 * i.n)) 8 = W.base .k4 + o i
  val : ∀ i : S, le M1 (W.base .k1 + (48 * i.n + 32)) 8 = cont N (o i) (c i)
  br : ∀ i : S, le M1 (W.base .k1 + (48 * i.n + 40)) 1 = c i
  ol : ∀ i, o i + 8 ≤ n
  cl : ∀ i, c i ≤ 7

theorem start {N o c : Nat} (h : c ≤ 7) : cont N o c ||| 2 ^ (c % 64) = scont N o c := by
  rw [← scont_start, Nat.mod_eq_of_lt (show c < 64 by omega), Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show c < 64 by omega))]
theorem start' {N o c : Nat} (h : c ≤ 7) : cont N o c ||| 1 * 2 ^ (c % 64) % W64 = scont N o c := by
  rw [← scont_start, Nat.mod_eq_of_lt (show c < 64 by omega), Nat.one_mul]

set_option maxHeartbeats 2000000 in
theorem entry (G : Fx W T z N n e lim cap M2 M4) (A : Ptr W n lim st M0 M1) (R : Rdr W N n o c M0 M1)
    (pk : le M0 (W.base .k0 + 8) 1 = 64 - T.L) (pe : le M0 (W.base .k0 + 24) 8 = e) (pt : le M0 (W.base .k0 + 32) 8 = W.base .k2)
    (go : ∀ k o' c' u, Fin W T z N n e lim (fun i => 8 * o i + 64 - c i) st M0 M1 M3 k o' c' u → Q u)
    (s : St) (m0 : s.m0 = M0) (m1 : s.m1 = M1) (m2 : s.m2 = M2) (m3 : s.m3 = M3) (m4 : s.m4 = M4) :
    Run (code v z) W Q (code v z .entry) s := by
  have u0 := G.hi .k0; have u1 := G.hi .k1; have u3 := G.hi .k3; have l0 := G.l0; have l1 := G.l1; have l3 := G.l3; have q2 := G.room
  have next := fun t h => outer_loop (v := v) G (M3 := M3) (Q := Q) A go lim 0 o c t rfl (Nat.zero_le _) R.cl h
  have h7 := R.ol
  obtain ⟨a0, a1, a2, -, -, -⟩ := A
  have i0 := R.ip .s0; have i1 := R.ip .s1; have i2 := R.ip .s2; have i3 := R.ip .s3
  have v0 := R.val .s0; have v1 := R.val .s1; have v2 := R.val .s2; have v3 := R.val .s3
  have b0 := R.br .s0; have b1 := R.br .s1; have b2 := R.br .s2; have b3 := R.br .s3
  have c0 := start (N := N) (o := o .s0) (R.cl .s0); have c1 := start (N := N) (o := o .s1) (R.cl .s1)
  have c2 := start (N := N) (o := o .s2) (R.cl .s2); have c3 := start (N := N) (o := o .s3) (R.cl .s3)
  have d0 := start' (N := N) (o := o .s0) (R.cl .s0); have d1 := start' (N := N) (o := o .s1) (R.cl .s1)
  have d2 := start' (N := N) (o := o .s2) (R.cl .s2); have d3 := start' (N := N) (o := o .s3) (R.cl .s3)
  simp only [S.n, Nat.reduceMul, Nat.reduceAdd] at i0 i1 i2 i3 v0 v1 v2 v3 b0 b1 b2 b3
  have fin : ∀ t : St, t.get (rp v) = 64 - T.L → t.dx = W.base .k2 → t.m0 = M0 → t.m1 = M1 → t.m2 = M2 → t.m3 = M3 → t.m4 = M4 →
      (∀ i, t.get (ro v i) = W.base .k3 + e * i.n) → (∀ i, t.get (ri i) = W.base .k4 + o i) → (∀ i, t.get (rb v i) = scont N (o i) (c i)) →
      Run (code v z) W Q (code v z .outer_loop) t := fun t h1 h2 m0 m1 m2 m3 m4 h3 h4 h5 =>
    next t ⟨h1, h2, m0, m1, m2, m4, h3, h4, h5, fun _ => rfl, h7, fun _ a q => absurd q (Nat.not_lt_zero a), fun a _ => by rw [m3]⟩
  clear next R
  rw [entry_eq]
  cases v <;>
  · uc
    repeat (x1; try simp only [m0, m1, a0, a1, a2, pk, pe, pt, i0, i1, i2, i3, v0, v1, v2, v3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3])
    exact .jmp (fin _ rfl rfl (by first | rfl | exact m0) (by first | rfl | exact m1) m2 m3 m4 (fun i => by cases i <;> dsimp only [ro, St.get, S.n] <;> omega)
      (fun | .s0 => rfl | .s1 => rfl | .s2 => rfl | .s3 => rfl) (fun | .s0 => rfl | .s1 => rfl | .s2 => rfl | .s3 => rfl))
end Zstd.Huff4
