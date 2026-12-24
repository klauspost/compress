import Zstd.Dec.Regs
/-! The repeated offsets. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)
variable {W : World} {M : K → Nat → Byte} {v : V} {z : Fills} {n q S L : Nat} {w : Part → Nat} {x : Prev} {m : Nat → Byte} {Q : St → Prop} {s : St}

/-- What these blocks may change. -/
def adl (v : V) : List R := [re v, .cx, .t2, r1 v, r2 v, r3 v]
/-- What `after_adjust` starts from, when the offset is `r.1` and the repeated offsets are `r.2`. -/
def Adj (W : World) (Q : St → Prop) (v : V) (z : Fills) (s : St) (r : Nat × Prev) : Prop :=
  ∀ s', s'.get .cx = r.1 → s'.get (r1 v) = r.2.r1 → s'.get (r2 v) = r.2.r2 → s'.get (r3 v) = r.2.r3 → Keep (adl v) s s' → Run (code v z) W Q (code v z .after_adjust) s'
theorem Adj.keep {r : Nat × Prev} (h : Adj W Q v z s r) {s' : St} (K : Keep (adl v) s s') : Adj W Q v z s' r :=
  fun t a b c d K' => h t a b c d (K.trans K')

/-- The offsets that are found among the last three. -/
theorem nonzero_ok (p1 : s.get (r1 v) = x.r1) (p2 : s.get (r2 v) = x.r2) (p3 : s.get (r3 v) = x.r3) (h1 : 1 ≤ x.r1) (l1 : x.r1 < W64) {o : Nat} (ho : s.cx = o)
    (go : o = 1 ∧ Adj W Q v z s (x.r2, ⟨x.r2, x.r1, x.r3⟩) ∨ o = 2 ∧ Adj W Q v z s (x.r3, ⟨x.r3, x.r1, x.r2⟩) ∨ o = 3 ∧ Adj W Q v z s (x.r1 - 1, ⟨x.r1 - 1, x.r1, x.r2⟩)) :
    Run (code v z) W Q (code v z .adjust_offset_nonzero) s := by
  cases v <;> cases z <;> dsimp only [r1, r2, r3, St.get] at p1 p2 p3 <;>
  · uc
    x1
    refine Run.br false (by simp only [holds, ho]; simp; omega) (fun q => by cases q) fun _ => ?_
    rcases go with ⟨o1, go⟩ | ⟨o1, go⟩ | ⟨o1, go⟩ <;> subst o1
    · refine Run.br true (by simp [holds, ho]) (fun _ => ?_) fun q => by cases q
      uc; x1; refine .jmp ?_; uc; iterate 5 x1
      exact .jmp (go _ (by exact p2) (by exact p2) (by exact p1) (by simp only [ho, holds]; exact p3) (by kp))
    · refine Run.br false (by simp [holds, ho]) (fun q => by cases q) fun _ => ?_
      x1
      refine Run.br false (by simp [holds, ho]) (fun q => by cases q) fun _ => .jmp ?_
      uc; x1; refine .jmp ?_; uc; iterate 5 x1
      exact .jmp (go _ (by exact p3) (by exact p3) (by exact p1) (by simp only [ho, holds]; exact p2) (by kp))
    · refine Run.br false (by simp [holds, ho]) (fun q => by cases q) fun _ => ?_
      x1
      refine Run.br true (by simp [holds, ho]) (fun _ => ?_) fun q => by cases q
      have e : x.r1 + 0 - 1 = x.r1 - 1 := rfl
      uc; x1; refine .jmp ?_; uc; iterate 5 x1
      exact .jmp (go _ (by dsimp only [St.get]; rw [← p1]) (by dsimp only [St.get, r1]; rw [← p1]) (by exact p1) (by simp only [ho, holds]; exact p2) (by kp))

/-- The offset that the format's rule gives, from the number `o` that Go has for it. -/
theorem adjust_ok (E : Env W M v n q S L w x m s) (hq : W.base .k6 ≤ q ∧ q + 24 ≤ W.base .k6 + W.len .k6) (hi : W.base .k6 + W.len .k6 < 281474976710656) {o l e : Nat}
    (ho : le m (q + 16) 8 = o) (hl : le m q 8 = l) (he : s.get (re v) = e) (h1 : e ≤ 1 → o ≤ 2) (h2 : 1 < e → 1 ≤ o) (p : 1 ≤ x.r1) (l1 : x.r1 < W64)
    (go : Adj W Q v z s (offset (o + if e ≤ 1 then 1 else 3) l x)) : Run (code v z) W Q (code v z .skip_update) s := by
  have q1 := E.p1; have q2 := E.p2; have q3 := E.p3; have qq := E.q; have m6 := E.m6
  subst qq
  by_cases c : e ≤ 1
  · have o2 := h1 c
    rw [ite_eq_left c] at go
    have nz : ∀ s' : St, Keep (adl v) s s' → s'.get (r1 v) = x.r1 → s'.get (r2 v) = x.r2 → s'.get (r3 v) = x.r3 → l = 0 ∧ s'.cx = o + 1 ∨ l ≠ 0 ∧ s'.cx = o ∧ o ≠ 0 →
        Run (code v z) W Q (code v z .adjust_offset_nonzero) s' := by
      intro s' K a1 a2 a3 h
      have go' := go.keep K
      refine nonzero_ok a1 a2 a3 p l1 rfl ?_
      have oc : o = 0 ∨ o = 1 ∨ o = 2 := by omega
      rcases h with ⟨h, e⟩ | ⟨h, e, z⟩ <;> rw [e] <;> rcases oc with rfl | rfl | rfl <;> simp only [offset, h, if_true, if_false] at go'
      · exact .inl ⟨rfl, go'⟩
      · exact .inr (.inl ⟨rfl, go'⟩)
      · exact .inr (.inr ⟨rfl, go'⟩)
      · exact absurd rfl z
      · exact .inl ⟨rfl, go'⟩
      · exact .inr (.inl ⟨rfl, go'⟩)
    have zr : l ≠ 0 → o = 0 → Adj W Q v z s (x.r1, x) := by
      intro h h'; subst h'; simp only [offset, h, if_false] at go; exact go
    have ol : o + 1 < W64 := by omega
    have ov : le s.m6 (s.get (rq v) + 16) 8 + 1 < W64 := by rw [m6, ho]; exact ol
    clear go
    cases v <;> cases z <;> dsimp only [re, rq, r1, r2, r3, St.get] at * <;>
    · uc
      iterate 2 x1
      refine Run.br true (by simp only [holds, he]; simp; omega) (fun _ => ?_) fun q => by cases q
      uc
      repeat x1
      by_cases l0 : l = 0
      · refine Run.br false (by simp only [holds, m6, hl]; simp [l0]) (fun q => by cases q) fun _ => ?_
        x1
        exact .jmp (nz _ (by kp) q1 q2 q3 (.inl ⟨l0, by dsimp only; rw [m6, ho]⟩))
      · refine Run.br true (by simp only [holds, m6, hl]; simp [l0]) (fun _ => ?_) fun q => by cases q
        uc
        x1
        by_cases o0 : o = 0
        · refine Run.br false (by simp only [holds, m6, ho]; simp [o0]) (fun q => by cases q) fun _ => ?_
          x1
          exact .jmp (zr l0 o0 _ q1 q1 q2 q3 (by kp))
        · refine Run.br true (by simp only [holds, m6, ho]; simp [o0]) (fun _ => ?_) fun q => by cases q
          exact nz _ (by kp) q1 q2 q3 (.inr ⟨l0, by dsimp only; rw [m6, ho], o0⟩)
  · have o1 := h2 (by omega)
    rw [ite_eq_right c] at go
    simp only [offset, show 3 < o + 3 by omega, if_true, Nat.add_sub_cancel] at go
    cases v <;> cases z <;> dsimp only [re, rq, r1, r2, r3, St.get] at * <;>
    · uc
      iterate 2 x1
      refine Run.br false (by simp only [holds, he]; simp; omega) (fun q => by cases q) fun _ => ?_
      iterate 3 x1
      exact .jmp (go _ (by dsimp only [St.get]; rw [m6, ho]) (by dsimp only [St.get, r1]; rw [m6, ho]) q1 q2 (by kp))
end Zstd.Dec
