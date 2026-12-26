import Zstd.Sync.Pieces
/-! What `decodeSync` keeps where, between two sequences and during the reads. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Sync
open Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Huff (V)
open Zstd.Dec (Rdr Rdy Sto Keep Same Upd chg)

/-- `m` is `m0`, but for the three repeated offsets in `s`, which are `x`. -/
structure Prv (m m0 : Nat → Asm.Byte) (a : Nat) (x : Prev) : Prop where
  p1 : le m (a + 144) 8 = x.r1
  p2 : le m (a + 152) 8 = x.r2
  p3 : le m (a + 160) 8 = x.r3
  rest : ∀ i, i < a + 144 ∨ a + 168 ≤ i → m i = m0 i

/-- What is in the registers and in memory, besides what the reads need: `T` bytes of the output are there, behind `H` bytes that lie before it, and the next
literal is at `p`, with `L` left. The repeated offsets are `x`. -/
structure Bas (W : World) (M : K → Nat → Asm.Byte) (v : V) (H win T p L : Nat) (x : Prev) (s : St) : Prop where
  q : s.get (rq .sync v) = W.base .k7 + T
  T : s.get (ro .sync v) = T
  p : s.get (rl .sync v) = p
  h : s.get (rh .sync v) = H
  z : s.get (rz .sync v) = W.base .k9 + H
  w : s.get (rw' .sync v) = win
  e : s.get (eo v) = W.base .k7 + W.len .k7
  m0 : Prv (s.mem .k0) (M .k0) (W.base .k0) x
  m2 : Upd (s.mem .k2) (M .k2) (W.base .k2 + 104) L
  m : ∀ k, k ≠ .k0 → k ≠ .k2 → k ≠ .k7 → s.mem k = M k

variable {W : World} {M : K → Nat → Asm.Byte} {v : V} {H win T p L N n c r : Nat} {x : Prev} {w : Part → Nat} {Q : St → Prop} {code' : Lab → List (Ln Lab)} {s : St}

/-- The registers that it is about. -/
def bas (v : V) : List R := [rq .sync v, ro .sync v, rl .sync v, rh .sync v, rz .sync v, rw' .sync v, eo v]
theorem Bas.same (B : Bas W M v H win T p L x s) {s' : St} (hr : ∀ r, r ∈ bas v → s'.get r = s.get r) (hm : ∀ k, s'.mem k = s.mem k) : Bas W M v H win T p L x s' :=
  ⟨(hr _ (by simp [bas])).trans B.q, (hr _ (by simp [bas])).trans B.T, (hr _ (by simp [bas])).trans B.p, (hr _ (by simp [bas])).trans B.h, (hr _ (by simp [bas])).trans B.z,
    (hr _ (by simp [bas])).trans B.w, (hr _ (by simp [bas])).trans B.e, by rw [hm]; exact B.m0, by rw [hm]; exact B.m2, fun k a b c => (hm k).trans (B.m k a b c)⟩

/-- And those that the reads of the next sequence need. -/
def rdy (v : V) : List R := [Dec.rv v, Dec.rr v, Dec.rc v, Dec.ui .sync v, Dec.rs v .ll, Dec.rs v .ml, Dec.rs v .off, Dec.rt .sync v .ll, Dec.rt .sync v .ml, Dec.rt .sync v .off]
theorem _root_.Zstd.Dec.Rdy.out (Y : Rdy W M .sync v N n w c r s) {s' : St} (hr : ∀ r, r ∈ rdy v → s'.get r = s.get r) (hm : ∀ k, k ∈ [K.k3, .k4, .k5, .k6] → s'.mem k = s.mem k) :
    Rdy W M .sync v N n w c r s' :=
  ⟨Y.R.same fun r h => hr r (List.mem_append_left (as := [Dec.rv v, Dec.rr v, Dec.rc v]) _ h),
    ⟨fun p => (hr _ (by cases p <;> simp [rdy])).trans (Y.T.a p), fun p => (hm _ (by cases p <;> decide)).trans (Y.T.m p)⟩, fun p => (hr _ (by cases p <;> simp [rdy])).trans (Y.w p),
    (hr _ (by simp [rdy])).trans Y.i, (hm .k6 (by decide)).trans Y.k⟩

/-- With the numbers `l` in their registers. The output is as it was at first, `m7`. -/
structure Inv (W : World) (M : K → Nat → Asm.Byte) (v : V) (H win T p L : Nat) (x : Prev) (m7 : Nat → Asm.Byte) (l : List (Part × Nat)) (s : St) : Prop where
  b : Bas W M v H win T p L x s
  o : s.mem .k7 = m7
  l : ∀ p y, l.lookup p = some y → s.get (nv v p) = y
theorem inv_ok {m7 : Nat → Asm.Byte} : Sto code' W Q .sync v (sto v) (Inv W M v H win T p L x m7) where
  keep I K := ⟨I.b.same (fun r h => K.r r (by cases v <;> revert r <;> decide)) K.m, (K.m _).trans I.o, fun p y h => (K.r _ (by cases v <;> cases p <;> decide)).trans (I.l p y h)⟩
  st p l s y rest I hy _ go := by
    subst hy
    have key := fun s' (K : Keep [nv v p] s s') (e : s'.get (nv v p) = s.get (Dec.rg v)) =>
      go s' ⟨fun r h => K.r r (by cases v <;> cases p <;> revert r <;> decide), fun _ => K.m _, K.m _⟩
        ⟨I.b.same (fun r h => K.r r (by cases v <;> cases p <;> revert r <;> decide)) K.m, (K.m _).trans I.o, fun p' y h => by
          rw [List.lookup_cons] at h
          by_cases c : p' = p
          · subst c; simp only [beq_self_eq_true] at h; exact e.trans (Option.some.inj h)
          · rw [beq_false_of_ne c] at h
            exact (K.r _ (by cases v <;> cases p <;> cases p' <;> first | exact absurd rfl c | decide)).trans (I.l p' y h)⟩
    simp only [sto, List.cons_append, List.nil_append]
    cases v <;> cases p <;> dsimp only [nv, Dec.rg] at key ⊢ <;>
    · x1
      exact key _ (by kp) rfl

/-- What is where. -/
structure Fx (W : World) (H : Nat) : Prop where
  l0 : W.len .k0 = 264
  l1 : W.len .k1 = 41
  l2 : W.len .k2 = 232
  lt : ∀ p, W.len (Dec.kt p) = 4096
  l9 : W.len .k9 = H
  w0 : W.wr .k0 = true
  w1 : W.wr .k1 = true
  w2 : W.wr .k2 = true
  w7 : W.wr .k7 = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
  a0 : W.arg 0 = W.base .k0
  a1 : W.arg 1 = W.base .k1
  a2 : W.arg 2 = W.base .k2

/-- What the function leaves alone, whatever happens: of the output, the `T0` bytes that were there. -/
structure Fr (W : World) (M : K → Nat → Asm.Byte) (T0 : Nat) (u : St) : Prop where
  m0 : ∀ i, i < W.base .k0 + 144 ∨ (W.base .k0 + 168 ≤ i ∧ i < W.base .k0 + 256) ∨ W.base .k0 + 264 ≤ i → u.mem .k0 i = M .k0 i
  m1 : ∀ i, i < W.base .k1 + 24 ∨ W.base .k1 + 41 ≤ i → u.mem .k1 i = M .k1 i
  m2 : ∀ i, i < W.base .k2 + 104 ∨ (W.base .k2 + 112 ≤ i ∧ i < W.base .k2 + 136) ∨ (W.base .k2 + 144 ≤ i ∧ i < W.base .k2 + 168) ∨
    (W.base .k2 + 176 ≤ i ∧ i < W.base .k2 + 208) ∨ W.base .k2 + 232 ≤ i → u.mem .k2 i = M .k2 i
  old : ∀ i, i < T0 → u.mem .k7 (W.base .k7 + i) = M .k7 (W.base .k7 + i)
/-- An error. -/
def Err (u : St) : Prop := u.rt = 1 ∨ u.rt = 3 ∨ u.rt = 4 ∨ u.rt = 5 ∨ u.rt = 6
end Zstd.Sync
