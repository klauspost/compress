import Zstd.Dec.Loop
/-! The first block, and with it the whole function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)
variable {W : World} {M : K → Nat → Byte} {v : V} {z : Fills} {sz lim : Part → Nat} {cnt S L : Nat} {w : Part → Nat} {x : Prev} {Q : St → Prop} {s : St} {N c r : Nat}

/-- What the arguments lead to in memory. -/
structure Ctx (W : World) (M : K → Nat → Byte) (cnt N c r S L : Nat) (w : Part → Nat) (x : Prev) : Prop where
  inp : le (M .k1) (W.base .k1) 8 = W.base .k7
  val : le (M .k1) (W.base .k1 + 24) 8 = word N c
  cur : le (M .k1) (W.base .k1 + 32) 8 = c
  bits : le (M .k1) (W.base .k1 + 40) 1 = r
  t0 : le (M .k2) (W.base .k2) 8 = W.base .k3
  t1 : le (M .k2) (W.base .k2 + 24) 8 = W.base .k4
  t2 : le (M .k2) (W.base .k2 + 48) 8 = W.base .k5
  w0 : le (M .k2) (W.base .k2 + 72) 8 = w .ll
  w1 : le (M .k2) (W.base .k2 + 80) 8 = w .ml
  w2 : le (M .k2) (W.base .k2 + 88) 8 = w .off
  it : le (M .k2) (W.base .k2 + 96) 8 = cnt
  out : le (M .k2) (W.base .k2 + 104) 8 = W.base .k6
  L : le (M .k2) (W.base .k2 + 128) 8 = L
  p1 : le (M .k0) (W.base .k0 + 144) 8 = x.r1
  p2 : le (M .k0) (W.base .k0 + 152) 8 = x.r2
  p3 : le (M .k0) (W.base .k0 + 160) 8 = x.r3
  S : le (M .k0) (W.base .k0 + 256) 8 = S

theorem entry_ok (G : Fx W (cnt + 1)) (T : Ks W M z sz lim) (hN : N = le (M .k7) (W.base .k7) (W.len .k7)) (C : Ctx W M cnt N c r S L w x) (hx : Prev.Ok x)
    (hL : L < 9223372036854775808) (hw : ∀ p, Okw sz lim z p (w p)) (hr : r ≤ 64 ∨ c = 0) (hr' : r < 200) (hc : c + 8 ≤ W.len .k7 ∨ c = 0) (hm : ∀ k, s.mem k = M k)
    (go : ∀ u, Res W M N (cnt + 1) (W.base .k6) S (M .k6) (if r ≤ 64 then all (tab W M) N (cnt + 1) (at' w x L (8 * c + 64 - r)) else none) u → Q u) :
    Run (code v z) W Q (code v z .entry) s := by
  have h0 := G.hi .k0; have h1 := G.hi .k1; have h2 := G.hi .k2; have h7 := G.hi .k7; have l0 := G.l0; have l1 := G.l1; have l2 := G.l2; have l6 := G.l6
  have a0 := G.a0; have a1 := G.a1; have a2 := G.a2
  have m0 : s.m0 = M .k0 := hm .k0
  have m1 : s.m1 = M .k1 := hm .k1
  have m2 : s.m2 = M .k2 := hm .k2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := C
  have key : ∀ s', Env W M v cnt (W.base .k6) S L w x (M .k6) s' → Rdr v N c r s' → s'.get (rz v) = W.base .k7 + c → Run (code v z) W Q (code v z .main_loop) s' :=
    fun s' E R hz => loop_ok G T hN cnt _ S L w x _ s' c r E R hz (Nat.le_refl _) (by omega) (by omega) hx hL hw hr hr' hc go
  clear go
  have u0 : Upd (M .k0) (M .k0) (W.base .k0 + 256) S := ⟨c17, fun _ _ => rfl⟩
  have u2 : Upd (M .k2) (M .k2) (W.base .k2 + 128) L := ⟨c13, fun _ _ => rfl⟩
  cases v <;> cases z <;>
  · uc
    repeat (x1; try simp only [a0, a1, a2, m0, m1, m2, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c14, c15, c16])
    exact .jmp (key _ ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun p => by cases p <;> rfl, fun | .ll => hm .k3 | .ml => hm .k4 | .off => hm .k5⟩, fun p => by cases p <;> rfl,
      by first | rfl | exact m1, hm .k7, hm .k6, by first | exact u0 | (rw [m0]; exact u0), by first | exact u2 | (rw [m2]; exact u2)⟩ ⟨rfl, rfl, rfl⟩ rfl)
end Zstd.Dec
