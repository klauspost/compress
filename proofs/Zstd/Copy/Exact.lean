import Zstd.Any
import Zstd.Copy.Blocks
import Zstd.Copy.View
/-! The copies that write no byte too many. The registers are variables: a copy is proved once, and not for each place that has one. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
-- `simp` must not take these apart, as it does where the registers are known.
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

/-- Which registers differ. -/
def Rs.Ok (g : Rs) : Prop := Sep [g.p, g.q, g.n, g.a, g.b, .v0, .t1, .t2] ∧ Sep [g.p, g.q, g.n, g.a, g.e, .v0, .t1, .t2]

/-- Where a copy is: `n` bytes, from `p` to `q`. -/
structure Fit (W : World) (k o : K) (p q n : Nat) : Prop where
  p1 : W.base k ≤ p
  p2 : p + n ≤ W.base k + W.len k
  q1 : W.base o ≤ q
  q2 : q + n ≤ W.base o + W.len o
  wr : W.wr o = true
  hp : W.base k + W.len k < 281474976710656
  hq : W.base o + W.len o < 281474976710656
  /-- One in the output does not run into what it makes. -/
  no : k = o → p + n ≤ q
/-- What a copy may change, besides the output. -/
def Rs.cl (g : Rs) : List R := [g.p, g.q, g.a, g.b, g.e, .v0, .t1, .t2]
/-- What a copy leaves. -/
structure Ends (g : Rs) (p q n : Nat) (s s' : St) : Prop where
  ep : s'.get g.p = p + n
  eq : s'.get g.q = q + n
  b : But g.cl g.o s s'
  cp : Cp (s.mem g.o) (s'.mem g.o) q n fun j => s.mem g.k (p + j)

variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {g : Rs} {m : Bool} {p q n : Nat}
theorem mv_ok (D : g.Ok) (F : Fit W g.k g.o p q n) {w : Nat} (n1 : w ≤ n) (n2 : n ≤ 2 * w) (ep : s.get g.p = p) (eq : s.get g.q = q) (en : s.get g.n = n)
    {fin : Lab} (go : ∀ s', Ends g p q n s s' → Run code W Q (code fin) s') : Run code W Q (mvc m g w fin) s := by
  obtain ⟨p1, p2, q1, q2, wr, hi1, hi2, _⟩ := F
  have cp : Cp (s.mem g.o) (put (put (s.mem g.o) q w (byteOf (le (s.mem g.k) p w))) (q + n - w) w (byteOf (le (s.mem g.k) (p + n - w) w))) q n
      fun j => s.mem g.k (p + j) := by
    have a := (Cp.nil (m := s.mem g.o) (q := q) (f := fun j => s.mem g.k (p + j))).put (i := 0) (w := w) (v := le (s.mem g.k) p w) (Nat.le_refl _)
      (fun j hj => by rw [byteOf_le _ _ _ _ hj, Nat.zero_add]) (a := q) rfl
    have b := a.put (i := n - w) (w := w) (v := le (s.mem g.k) (p + n - w) w) (by omega) (fun j hj => by rw [byteOf_le _ _ _ _ hj]; congr 1; omega) (a := q + n - w) (by omega)
    rwa [show n - w + w = n by omega] at b
  have key := fun s' a b r (e : s'.mem g.o = _) => go s' ⟨a, b, r, by rw [e]; exact cp⟩
  clear go cp
  unfold Rs.Ok at D; sp D
  cases m <;> simp only [mvc, edc, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, ep, eq, en]
    refine .jmp (key _ ?_ ?_ (by bt [Rs.cl]) ?_) <;> rd [D, ep, eq, en]

theorem m1_ok (D : g.Ok) (F : Fit W g.k g.o p q n) (n1 : 1 ≤ n) (n2 : n ≤ 2) (ep : s.get g.p = p) (eq : s.get g.q = q) (en : s.get g.n = n)
    {fin : Lab} (go : ∀ s', Ends g p q n s s' → Run code W Q (code fin) s') : Run code W Q (m1c m g fin) s := by
  obtain ⟨p1, p2, q1, q2, wr, hi1, hi2, _⟩ := F
  have cp : ∀ x y, Cp (s.mem g.o) (put (put (s.mem g.o) q 1 (byteOf (x / 256 * 256 + le (s.mem g.k) p 1))) (q + n - 1) 1
      (byteOf (y / 256 * 256 + le (s.mem g.k) (p + n - 1) 1))) q n fun j => s.mem g.k (p + j) := by
    intro x y
    have a := (Cp.nil (m := s.mem g.o) (q := q) (f := fun j => s.mem g.k (p + j))).put (i := 0) (w := 1) (v := x / 256 * 256 + le (s.mem g.k) p 1) (Nat.le_refl _)
      (fun j hj => by rw [byteOf_low8 _ _ _ _ hj, Nat.zero_add]) (a := q) rfl
    have b := a.put (i := n - 1) (w := 1) (v := y / 256 * 256 + le (s.mem g.k) (p + n - 1) 1) (by omega) (fun j hj => by rw [byteOf_low8 _ _ _ _ hj]; congr 1; omega)
      (a := q + n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at b
  have key := fun s' a b r x y (e : s'.mem g.o = _) => go s' ⟨a, b, r, by rw [e]; exact cp x y⟩
  clear go cp
  unfold Rs.Ok at D; sp D
  cases m <;> simp only [m1c, edc, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, ep, eq, en]
    refine .jmp (key _ ?_ ?_ (by bt [Rs.cl]) (s.get g.a) (s.get g.b) ?_) <;> rd [D, ep, eq, en]

theorem m3_ok (D : g.Ok) (F : Fit W g.k g.o p q n) (n3 : n = 3) (ep : s.get g.p = p) (eq : s.get g.q = q) (en : s.get g.n = n)
    {fin : Lab} (go : ∀ s', Ends g p q n s s' → Run code W Q (code fin) s') : Run code W Q (m3c m g fin) s := by
  obtain ⟨p1, p2, q1, q2, wr, hi1, hi2, _⟩ := F
  have cp : ∀ x, Cp (s.mem g.o) (put (put (s.mem g.o) q 2 (byteOf (le (s.mem g.k) p 2))) (q + 2) 1
      (byteOf (x / 256 * 256 + le (s.mem g.k) (p + 2) 1))) q n fun j => s.mem g.k (p + j) := by
    intro x
    have a := (Cp.nil (m := s.mem g.o) (q := q) (f := fun j => s.mem g.k (p + j))).put (i := 0) (w := 2) (v := le (s.mem g.k) p 2) (Nat.le_refl _)
      (fun j hj => by rw [byteOf_le _ _ _ _ hj, Nat.zero_add]) (a := q) rfl
    have b := a.put (i := 2) (w := 1) (v := x / 256 * 256 + le (s.mem g.k) (p + 2) 1) (by omega) (fun j hj => by rw [byteOf_low8 _ _ _ _ hj]; congr 1; omega)
      (a := q + 2) (by omega)
    rwa [show 2 + 1 = n by omega] at b
  have key := fun s' a b r x (e : s'.mem g.o = _) => go s' ⟨a, b, r, by rw [e]; exact cp x⟩
  clear go cp
  unfold Rs.Ok at D; sp D
  cases m <;> simp only [m3c, edc, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, ep, eq, en]
    refine .jmp (key _ ?_ ?_ (by bt [Rs.cl]) (s.get g.e) ?_) <;> rd [D, ep, eq, en]
end Zstd.Copy
