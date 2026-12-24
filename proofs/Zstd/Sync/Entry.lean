import Zstd.Sync.Loop
/-! The first block, and with it the whole function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Sync
open Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Huff (V)
open Zstd.Dec (Rdy uz Ks Okw Prev.Ok word kt)
variable {W : World} {M : K → Nat → Asm.Byte} {v : V} {k : Kind} {H T0 win S0 N n c r L : Nat} {w : Part → Nat} {x : Prev} {l0 o : List Asm.Byte}
  {sz lim : Part → Nat} {Q : St → Prop} {s : St}

/-- What the arguments lead to in memory. -/
structure Ctx (W : World) (M : K → Nat → Asm.Byte) (H T0 win N n c r L : Nat) (w : Part → Nat) (x : Prev) : Prop where
  inp : le (M .k1) (W.base .k1) 8 = W.base .k6
  val : le (M .k1) (W.base .k1 + 24) 8 = word N c
  cur : le (M .k1) (W.base .k1 + 32) 8 = c
  bits : le (M .k1) (W.base .k1 + 40) 1 = r
  t0 : le (M .k2) (W.base .k2) 8 = W.base .k3
  t1 : le (M .k2) (W.base .k2 + 24) 8 = W.base .k4
  t2 : le (M .k2) (W.base .k2 + 48) 8 = W.base .k5
  w0 : le (M .k2) (W.base .k2 + 72) 8 = w .ll
  w1 : le (M .k2) (W.base .k2 + 80) 8 = w .ml
  w2 : le (M .k2) (W.base .k2 + 88) 8 = w .off
  it : le (M .k2) (W.base .k2 + 96) 8 = n
  L : le (M .k2) (W.base .k2 + 104) 8 = L
  out : le (M .k2) (W.base .k2 + 112) 8 = W.base .k7
  cap : le (M .k2) (W.base .k2 + 128) 8 = W.len .k7
  T : le (M .k2) (W.base .k2 + 136) 8 = T0
  lit : le (M .k2) (W.base .k2 + 144) 8 = W.base .k8
  his : le (M .k2) (W.base .k2 + 176) 8 = W.base .k9
  H : le (M .k2) (W.base .k2 + 184) 8 = H
  win : le (M .k2) (W.base .k2 + 200) 8 = win
  p : Prv (M .k0) (M .k0) (W.base .k0) x

theorem entry_ok (G : Fx W H) (B : Beg W M T0 S0) (KT : Ks W M (fls k) sz lim) (hN : N = le (M .k6) (W.base .k6) (W.len .k6)) (hwin : win < 9223372036854775808)
    (C : Ctx W M H T0 win N n c r L w x) (hn : n < 9223372036854775808) (hx : Prev.Ok x) (hp : x.r1 < 9223372036854775808 ∧ x.r2 < 9223372036854775808 ∧ x.r3 < 9223372036854775808)
    (ll : l0.length = L) (p2 : W.base .k8 + L + (slk k).n ≤ W.base .k8 + W.len .k8) (lit : ∀ j, j < L → l0.getD j 0 = M .k8 (W.base .k8 + j)) (hw : ∀ p, Okw sz lim (fls k) p (w p))
    (hr : r ≤ 64 ∨ c = 0) (hr' : r < 200) (hc : c + 8 ≤ W.len .k6 ∨ c = 0) (V : Is (view (M .k9) (W.base .k9) H (M .k7) (W.base .k7)) o) (ol : o.length = H + T0) (t1 : T0 ≤ W.len .k7)
    (hm : ∀ k, s.mem k = M k) (go : ∀ u, Res W M (slk k) H T0 win S0 N l0 (left W M N (n + 1) c r L w x) T0 l0 o u → Q u) : Run (code v k) W Q (code v k .entry) s := by
  have h1 := G.hi .k1; have h2 := G.hi .k2; have h6 := G.hi .k6; have h7 := G.hi .k7; have h9 := G.hi .k9; have b1 := G.l1; have b2 := G.l2; have b9 := G.l9
  have a1 := G.a1; have a2 := G.a2
  have m1 : s.m1 = M .k1 := hm .k1
  have m2 : s.m2 = M .k2 := hm .k2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, cp⟩ := C
  have key : ∀ s', Rdy W M .sync v N n w c r s' → s'.get (uz .sync v) = W.base .k6 + c → (∀ k, s'.mem k = M k) → s'.get (rq .sync v) = W.base .k7 + T0 → s'.get (ro .sync v) = T0 →
      s'.get (rl .sync v) = W.base .k8 → s'.get (rh .sync v) = H → s'.get (rz .sync v) = W.base .k9 + H → s'.get (rw' .sync v) = win → s'.get (eo v) = W.base .k7 + W.len .k7 →
      Run (code v k) W Q (code v k .main_loop) s' := fun s' Y hz m e1 e2 e3 e4 e5 e6 e7 =>
    loop_ok G B KT hN hwin n T0 (W.base .k8) L x s' c r w l0 o hn Y hz
      ⟨⟨e1, e2, e3, e4, e5, e6, e7, by rw [m]; exact cp, by rw [m]; exact ⟨c12, fun _ _ => rfl⟩, fun k _ _ _ => m k⟩, hx, hp, ll, by simp, by omega, Nat.le_refl _, p2, lit, hw, hr, hr', hc,
        by rw [m]; exact V, ol, Nat.le_refl _, t1, fun _ _ => by rw [m]⟩ go
  clear go lit cp B
  cases v <;>
  · ub
    repeat (x1; try simp only [a1, a2, m1, m2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c13, c14, c15, c16, c17, c18, c19])
    refine .jmp (key _ ⟨⟨rfl, rfl, rfl⟩, ⟨fun p => by cases p <;> rfl, fun p => by cases p <;> first | exact hm .k3 | exact hm .k4 | exact hm .k5⟩, fun p => by cases p <;> rfl, rfl, hm .k6⟩
      rfl (fun k => by cases k <;> first | rfl | exact hm .k0 | exact hm .k3 | exact hm .k4 | exact hm .k5 | exact hm .k6 | exact hm .k7 | exact hm .k8 | exact hm .k9 | exact m1 | exact m2) ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> dsimp only [rq, ro, rl, rh, rz, rw', eo, St.get] <;> omega
end Zstd.Sync
