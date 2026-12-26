import Zstd.Copy.Exact
/-! The copy of 16 bytes at a time, and with it a whole copy that writes no byte too many. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls
variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {g : Rs} {m : Bool} {p q n : Nat}

/-- In the loop: `i` bytes are done, and the register has how many are left after 16 more, which may be less than 0. -/
structure Mid (g : Rs) (p q n i : Nat) (s0 s : St) : Prop where
  ep : s.get g.p = p + i
  eq : s.get g.q = q + i
  t : s.get g.a = (((n : Int) - (i + 16 : Nat)) % W64).toNat
  b : But g.cl g.o s0 s
  cp : Cp (s0.mem g.o) (s.mem g.o) q i fun j => s0.mem g.k (p + j)

/-- The source is as it was, even if it is in the output. -/
theorem Fit.src (F : Fit W g.k g.o p q n) {s s' : St} (b : But g.cl g.o s s') (o : ∀ i, i < q → s'.mem g.o i = s.mem g.o i) {j : Nat} (h : j < n) :
    s'.mem g.k (p + j) = s.mem g.k (p + j) := by
  by_cases c : g.k = g.o
  · have := F.no c; rw [c]; exact o _ (by omega)
  · rw [b.m _ c]

/-- The last 16 bytes. -/
theorem tl_ok (D : g.Ok) (F : Fit W g.k g.o p q n) {s0 : St} {i : Nat} (I : Mid g p q n i s0 s) (n16 : 16 ≤ n) (l1 : i ≤ n) (l2 : n < i + 16) {fin : Lab}
    (go : ∀ s', Ends g p q n s0 s' → Run code W Q (code fin) s') : Run code W Q (ltc m g fin) s := by
  have src := fun j h => F.src I.b I.cp.old (j := j) h
  obtain ⟨p1, p2, q1, q2, wr, hi1, hi2, _⟩ := F
  obtain ⟨ep, eq, et, eb, cp⟩ := I
  have c1 := (cp.put (i := n - 16) (w := 16) (v := le (s.mem g.k) (p + n - 16) 16) (by omega)
    (fun j hj => by rw [byteOf_le _ _ _ _ hj, show p + n - 16 + j = p + (n - 16 + j) by omega]; exact src _ (by omega)) (a := q + n - 16) (by omega)).less (k := n) (by omega)
  have key := fun s' a b r (e : s'.mem g.o = _) => go s' ⟨a, b, eb.trans r, by rw [e]; exact c1⟩
  generalize ht : (((n : Int) - (i + 16 : Nat)) % W64).toNat = t at et
  have w1 : ((p + i + t) % W64 + 16) % W64 = p + n := by omega
  have w2 : ((q + i + t) % W64 + 16) % W64 = q + n := by omega
  have w3 : (((p + i + t + 16 : Nat) : Int) % W64).toNat = p + n := by omega
  have w4 : (((q + i + t + 16 : Nat) : Int) % W64).toNat = q + n := by omega
  clear go c1 cp src eb ht
  unfold Rs.Ok at D; sp D
  cases m <;> simp only [ltc, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, ep, eq, et, w1, w2, w3, w4, Int.natCast_zero, Int.sub_zero]
    refine .jmp (key _ ?_ ?_ (by bt [Rs.cl]) ?_) <;> rd [D, ep, eq, et]

/-- One turn of the loop. -/
theorem lp_step (D : g.Ok) (F : Fit W g.k g.o p q n) {s0 : St} {i : Nat} (I : Mid g p q n i s0 s) (l : i + 16 ≤ n) {loop fin : Lab}
    (go : ∀ s', Mid g p q n (i + 16) s0 s' → (i + 32 ≤ n → Run code W Q (code loop) s') ∧ (n < i + 32 → Run code W Q (ltc m g fin) s')) :
    Run code W Q (lpc m g loop fin) s := by
  have src := fun j h => F.src I.b I.cp.old (j := j) h
  obtain ⟨p1, p2, q1, q2, wr, hi1, hi2, _⟩ := F
  obtain ⟨ep, eq, et, eb, cp⟩ := I
  have c1 := cp.put (i := i) (w := 16) (v := le (s.mem g.k) (p + i) 16) (Nat.le_refl _)
    (fun j hj => by rw [byteOf_le _ _ _ _ hj, Nat.add_assoc]; exact src _ (by omega)) (a := q + i) rfl
  have key := fun s' a b t r (e : s'.mem g.o = _) => go s' ⟨a, b, t, eb.trans r, by rw [e]; exact c1⟩
  have et' : s.get g.a = n - i - 16 := by omega
  clear go c1 cp src eb et
  unfold Rs.Ok at D; sp D
  simp only [lpc]
  iterate 5 y1 [D, ep, eq, et']
  refine Run.br (decide (i + 32 ≤ n)) (by simp only [holds, St.fls]; exact congrArg some (by show (!decide _) = _; rw [← decide_not]; exact decide_eq_decide.mpr (by omega)))
    (fun h => ?_) fun h => ?_
  · refine (key _ ?_ ?_ ?_ (by bt [Rs.cl]) ?_).1 (of_decide_eq_true h) <;> rd [D, ep, eq, et'] <;> omega
  · refine (key _ ?_ ?_ ?_ (by bt [Rs.cl]) ?_).2 (by have := of_decide_eq_false h; omega) <;> rd [D, ep, eq, et'] <;> omega
end Zstd.Copy
