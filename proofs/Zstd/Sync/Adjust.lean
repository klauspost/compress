import Zstd.Sync.Regs
/-! The offset of a sequence, and the repeated offsets, which `decodeSync` keeps in memory. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Sync
open Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Huff (V)
open Zstd.Dec (ue)

/-- Shows the code of a block that all variants of a processor have. -/
macro "ub" : tactic => `(tactic| (rw [ctl_eq _ _ _ (by simp [ctl])]; uc))

variable {W : World} {M : K → Nat → Asm.Byte} {v : V} {k : Kind} {H : Nat} {x : Prev} {Q : St → Prop} {s : St} {m m0 : Nat → Asm.Byte} {a : Nat}

/-! ### Memory -/
theorem le_shift {m m' : Nat → Asm.Byte} : ∀ {n a b : Nat}, (∀ j, j < n → m (a + j) = m' (b + j)) → le m a n = le m' b n
  | 0, _, _, _ => by rw [le_zero, le_zero]
  | n + 1, a, b, h => by
    rw [le_succ, le_succ, le_shift (m' := m') (a := a + 1) (b := b + 1) fun j hj => by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1]; exact h _ (by omega)]
    have := h 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
theorem Prv.one (h : Prv m m0 a x) (l1 : x.r1 < W64) (l2 : x.r2 < W64) : Prv (put (put m (a + 152) 8 (byteOf x.r1)) (a + 144) 8 (byteOf x.r2)) m0 a ⟨x.r2, x.r1, x.r3⟩ :=
  ⟨le_put l2, by rw [le_put_ne (by omega)]; exact le_put l1, by rw [le_put_ne (by omega), le_put_ne (by omega)]; exact h.p3,
    fun i hi => by simp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.rest i hi⟩
theorem Prv.all (h : Prv m m0 a x) (l1 : x.r1 < W64) (l2 : x.r2 < W64) {z : Nat} (l3 : z < W64) :
    Prv (put (put (put m (a + 160) 8 (byteOf x.r2)) (a + 152) 8 (byteOf x.r1)) (a + 144) 8 (byteOf z)) m0 a ⟨z, x.r1, x.r2⟩ :=
  ⟨le_put l3, by rw [le_put_ne (by omega)]; exact le_put l1, by rw [le_put_ne (by omega), le_put_ne (by omega)]; exact le_put l2,
    fun i hi => by simp only [put]; repeat rw [ite_eq_right (by omega)]
                   exact h.rest i hi⟩
/-- Two of them moved at once. -/
theorem Prv.two (h : Prv m m0 a x) {z : Nat} (l3 : z < W64) : Prv (put (put m (a + 144) 8 (byteOf z)) (a + 152) 16 (byteOf (le m (a + 144) 16))) m0 a ⟨z, x.r1, x.r2⟩ := by
  have mv : ∀ d, d + 8 ≤ 16 → le (put (put m (a + 144) 8 (byteOf z)) (a + 152) 16 (byteOf (le m (a + 144) 16))) (a + 152 + d) 8 = le m (a + 144 + d) 8 := fun d hd => by
    rw [le_shift (m' := m) (b := a + 144 + d)]
    intro j hj
    simp only [put]; rw [ite_eq_left (by omega), byteOf_le m 16 (a + 144) _ (by omega)]; exact congrArg m (by omega)
  refine ⟨by rw [le_put_ne (by omega)]; exact le_put l3, (mv 0 (by decide)).trans h.p1, (mv 8 (by decide)).trans h.p2, fun i hi => ?_⟩
  simp only [put]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.rest i hi

/-! ### The blocks -/
/-- What they may change. -/
def adl (v : V) : List R := [ue .sync v, .cx, no .sync v, .r14, .r15, .v0, .t1, .t2]
/-- What `after_adjust` starts from, when the offset is `r.1` and the repeated offsets are `r.2`. -/
def Adj (W : World) (M : K → Nat → Asm.Byte) (Q : St → Prop) (v : V) (k : Kind) (s : St) (r : Nat × Prev) : Prop :=
  ∀ s', s'.get (no .sync v) = r.1 → Prv (s'.mem .k0) (M .k0) (W.base .k0) r.2 → But (adl v) .k0 s s' → Run (code v k) W Q (code v k .after_adjust) s'
theorem Adj.keep {r : Nat × Prev} (h : Adj W M Q v k s r) {s' : St} (K : But (adl v) .k0 s s') : Adj W M Q v k s' r := fun t a b K' => h t a b (K.trans K')
macro "kb" : tactic => `(tactic| exact ⟨fun r h => by cases r <;> first | rfl | exact absurd (by decide) h, fun k h => by cases k <;> first | rfl | exact absurd rfl h⟩)

theorem cs {a b : Nat} {b' : Bool} {A B : Nat} (h : decide (a = b) = b') {i} : @ite _ ((some (decide (a = b)) : Option Bool) = some true) i A B = if b' = true then A else B := by
  subst h; by_cases c : a = b <;> simp [c]
set_option maxHeartbeats 1000000 in
/-- The offsets that are found among the last three. -/
theorem nonzero_ok (G : Fx W H) (P : Prv (s.mem .k0) (M .k0) (W.base .k0) x) (hc : s.cx = W.base .k0) (h1 : 1 ≤ x.r1) (l1 : x.r1 < W64) (l2 : x.r2 < W64) (l3 : x.r3 < W64)
    {o : Nat} (ho : s.get (no .sync v) = o)
    (go : o = 1 ∧ Adj W M Q v k s (x.r2, ⟨x.r2, x.r1, x.r3⟩) ∨ o = 2 ∧ Adj W M Q v k s (x.r3, ⟨x.r3, x.r1, x.r2⟩) ∨ o = 3 ∧ Adj W M Q v k s (x.r1 - 1, ⟨x.r1 - 1, x.r1, x.r2⟩)) :
    Run (code v k) W Q (code v k .adjust_offset_nonzero) s := by
  have h0 := G.hi .k0; have l0 := G.l0; have w0 := G.w0
  have p1 := P.p1; have p2 := P.p2; have p3 := P.p3
  have q1 := P.one l1 l2; have q2 := P.all l1 l2 l3; have q3 := P.all l1 l2 (z := x.r1 - 1) (by omega)
  cases v <;> dsimp only [no, St.get, St.mem] at ho p1 p2 p3 q1 q2 q3 <;>
  · ub
    rcases go with ⟨o1, go⟩ | ⟨o1, go⟩ | ⟨o1, go⟩ <;> subst o1 <;>
    · iterate 5 x1
      rw [cs (by rw [ho])]
      x1
      rw [cs (by rw [ho])]
      simp only [ho, hc, Nat.reduceEqDiff, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
      repeat (x1; try simp (disch := omega) only [hc, p1, p2, p3, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, le_put_ne])
      first
        | refine Run.br true (by simp [holds]) (fun _ => ?_) fun q => by cases q
          ub
          repeat (x1; try simp (disch := omega) only [p1, p2, p3, le_put_ne])
          exact .jmp (go _ rfl q1 (by kb))
        | refine Run.br false (by simp [holds]) (fun q => by cases q) fun _ => ?_
          iterate 2 (x1; try simp only [p1, p2, p3])
          refine .jmp ?_
          ub
          repeat (x1; try simp (disch := omega) only [p1, p2, p3, le_put_ne])
          first
            | exact .jmp (go _ rfl q2 (by kb))
            | rw [show (18446744073709551615 + x.r1) % 18446744073709551616 = x.r1 - 1 by omega]
              exact .jmp (go _ rfl q3 (by kb))

/-- The offset that the format's rule gives, from the number `o` that Go has for it. -/
theorem adjust_ok (G : Fx W H) (P : Prv (s.mem .k0) (M .k0) (W.base .k0) x) {o l e : Nat} (ho : s.get (nv v .off) = o) (hl : s.get (nv v .ll) = l) (he : s.get (ue .sync v) = e)
    (h1 : e ≤ 1 → o ≤ 2) (h2 : 1 < e → 1 ≤ o) (h3 : o < 8589934592) (p1 : 1 ≤ x.r1 ∧ x.r1 < W64) (l2 : x.r2 < W64) (l3 : x.r3 < W64)
    (go : Adj W M Q v k s (offset (o + if e ≤ 1 then 1 else 3) l x)) : Run (code v k) W Q (code v k .skip_update) s := by
  have h0 := G.hi .k0; have l0 := G.l0; have w0 := G.w0; have a0 := G.a0
  have m1 := P.p1
  by_cases c : e ≤ 1
  · have o2 := h1 c
    rw [ite_eq_left c] at go
    have nz : ∀ s' : St, But (adl v) .k0 s s' → s'.mem .k0 = s.mem .k0 → s'.cx = W.base .k0 → l = 0 ∧ s'.get (no .sync v) = o + 1 ∨ l ≠ 0 ∧ s'.get (no .sync v) = o ∧ o ≠ 0 →
        Run (code v k) W Q (code v k .adjust_offset_nonzero) s' := by
      intro s' K a1 a2 h
      have go' := go.keep K
      refine nonzero_ok G (x := x) (by rw [a1]; exact P) a2 p1.1 p1.2 l2 l3 rfl ?_
      have oc : o = 0 ∨ o = 1 ∨ o = 2 := by omega
      rcases h with ⟨h, e⟩ | ⟨h, e, z⟩ <;> rw [e] <;> rcases oc with rfl | rfl | rfl <;> simp only [offset, h, ite_true, ite_false] at go'
      · exact .inl ⟨rfl, go'⟩
      · exact .inr (.inl ⟨rfl, go'⟩)
      · exact .inr (.inr ⟨rfl, go'⟩)
      · exact absurd rfl z
      · exact .inl ⟨rfl, go'⟩
      · exact .inr (.inl ⟨rfl, go'⟩)
    have zr : l ≠ 0 → o = 0 → Adj W M Q v k s (x.r1, x) := by
      intro h h'; subst h'; simp only [offset, h, ite_false] at go; exact go
    clear go
    cases v <;> dsimp only [ue, Dec.rp, nv, no, St.get, St.mem] at * <;>
    · ub
      repeat (x1; try simp only [a0])
      refine Run.br true (by simp only [holds, he]; simp; omega) (fun _ => ?_) fun q => by cases q
      ub
      x1
      by_cases z : l = 0
      · refine Run.br false (by simp only [holds, hl]; simp [z]) (fun q => by cases q) fun _ => ?_
        x1
        exact .jmp (nz _ (by kb) rfl rfl (.inl ⟨z, by dsimp only; omega⟩))
      · refine Run.br true (by simp only [holds, hl]; simp [z]) (fun _ => ?_) fun q => by cases q
        ub
        x1
        by_cases o0 : o = 0
        · refine Run.br false (by simp only [holds, ho]; simp [o0]) (fun q => by cases q) fun _ => ?_
          x1
          exact .jmp (zr z o0 _ m1 P (by kb))
        · refine Run.br true (by simp only [holds, ho]; simp [o0]) (fun _ => ?_) fun q => by cases q
          exact nz _ (by kb) rfl rfl (.inr ⟨z, ho, o0⟩)
  · have o1 := h2 (by omega)
    rw [ite_eq_right c] at go
    simp only [offset, show 3 < o + 3 by omega, ite_true, Nat.add_sub_cancel] at go
    have P' := P.two (z := o) (by omega)
    subst ho
    cases v <;> dsimp only [ue, Dec.rp, nv, no, St.get, St.mem] at * <;>
    · ub
      repeat (x1; try simp only [a0])
      refine Run.br false (by simp only [holds, he]; simp; omega) (fun q => by cases q) fun _ => ?_
      repeat x1
      exact .jmp (go _ rfl P' (by kb))
end Zstd.Sync
