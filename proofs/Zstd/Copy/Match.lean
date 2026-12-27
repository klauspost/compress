import Zstd.Copy.Whole
import Zstd.Copy.Self
/-! A whole match: in the output, before it, or both. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
open Zstd.Huff (V)
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

/-- All registers that the copies may change. -/
def clr (u : U) (v : V) : List R := [rq u v, ro u v, rl u v, nl u v, nm u v, no u v, rx u v, ry u, .r14, .r15, b2 u v .part, .v0, .v1, .t1, .t2]
theorem rs_ok (u : U) (v : V) (c : C) : (rs u v c).Ok := by unfold Rs.Ok; cases u <;> cases v <;> cases c <;> decide
theorem rs_cl (u : U) (v : V) (c : C) : ∀ r, r ∈ (rs u v c).cl → r ∈ clr u v := by cases u <;> cases v <;> cases c <;> decide
theorem rs_no (u : U) (v : V) (c : C) (r : R) (h : r ∈ [ro u v, no u v, rl u v]) (h' : c ≠ .lit ∨ r ≠ rl u v) (h'' : c = .part ∨ r ≠ no u v) :
    r ∉ (rs u v c).cl := by revert r; cases u <;> cases v <;> cases c <;> decide
theorem ovl_cl (u : U) (v : V) : ∀ r, r ∈ ovl u v → r ∈ clr u v := by cases u <;> cases v <;> decide

variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {u : U} {v : V} {z : Slack} {L : Labs Lab} {a p q n off T : Nat}
/-- `cp_ok`, for the code as it is. -/
theorem bgn_ok (c : C) {one : Bool} (F : Fit W (kc u c) (ko u) p q n) {loop small m3 m12 m47 m816 fin : Lab} (X : Exact code (arm v) (rs u v c) one loop small m3 m12 m47 m816 fin)
    (n1 : 1 ≤ n) (n3 : one = false → 3 ≤ n) (hp : s.get (rp u v c) = p) (hq : s.get (rq u v) = q) (hn : s.get (rn u v c) = n)
    (go : ∀ s', Ends (rs u v c) p q n s s' → Run code W Q (code fin) s') : Run code W Q (bgn u v c loop small) s := by
  have h := fun mv => cp_ok (s := s) (rs_ok u v c) F X n1 n3 hp hq hn go mv
  cases u <;> cases v <;> cases c <;> first | exact h true | exact h false

/-- A match that begins in the output. -/
theorem same_ok (X : Blocks code u v z L) (F : Room W u a q n off z.n) (n1 : 1 ≤ n) (o1 : 1 ≤ off) (hq : s.get (rq u v) = q) (hn : s.get (nm u v) = n) (ho : s.get (no u v) = off)
    (hT : s.get (ro u v) = T) (hl : T + n < W64)
    (go : ∀ s', But (clr u v) (ko u) s s' → s'.get (rq u v) = q + n → s'.get (ro u v) = T + n → s'.get (rl u v) = s.get (rl u v) →
      Cp (s.mem (ko u)) (s'.mem (ko u)) q n (fun j => s'.mem (ko u) (a + j)) → Run code W Q (code L.done) s') : Run code W Q (code L.same) s := by
  have D := regs u v
  sp D
  have F' := F
  obtain ⟨a1, aq, q2, wr, hi⟩ := F
  have done : ∀ s1 s2, But (clr u v) (ko u) s s1 → s1.mem (ko u) = s.mem (ko u) → s1.get (ro u v) = T + n → s1.get (rl u v) = s.get (rl u v) →
      Did u v a q n s1 s2 → Run code W Q (code L.done) s2 := fun s1 s2 b m e1 e2 d =>
    go s2 (b.trans (d.b.mono (ovl_cl u v))) d.eq ((d.b.r _ (by simp [ovl, D])).trans e1) ((d.b.r _ (by simp [ovl, D])).trans e2) (by rw [← m]; exact d.cp)
  have big : ∀ s', s'.get (rx u v) = a → s'.get (rq u v) = q → s'.get (nm u v) = n → s'.get (no u v) = off → s'.get (ro u v) = T → s'.get (rl u v) = s.get (rl u v) →
      But (clr u v) (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → off < n → Run code W Q (code L.over) s' := by
    intro s' e1 e2 e3 e4 e5 e6 b m l
    have slow : ∀ t, t.get (rx u v) = a → t.get (rq u v) = q → t.get (nm u v) = n → t.get (ro u v) = T + n → t.get (rl u v) = s.get (rl u v) → But (clr u v) (ko u) s' t →
        t.mem (ko u) = s'.mem (ko u) → Run code W Q (code L.slow) t := fun t f1 f2 f3 f4 f5 b' m' =>
      ov1_ok F' X.slow o1 (done t · (b.trans b') (m'.trans m) f4 f5) _ 0 t rfl (by omega) ⟨f1, f2, f3, .rfl, .nil⟩
    rw [X.over]
    unfold ovr
    iterate 2 y1 [D, e1, e2, e3, e4, e5]
    refine Run.br (decide (off < 16)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => ?_
    · refine slow _ ?_ ?_ ?_ ?_ ?_ (by bt [clr]) ?_ <;> rd [D, e1, e2, e3, e4, e5, e6]
    · have h := of_decide_eq_false h
      have R := X.rest
      cases z with
      | over =>
        obtain ⟨-, -, -, -, h3⟩ := R
        iterate 2 y1 [D, e1, e2, e3, e4, e5]
        refine .jmp (ov3_ok F' h3 (by omega) (done _ · (b.trans (by bt [clr])) ?_ ?_ ?_) _ 0 _ rfl (by omega) ?_ ⟨?_, ?_, ?_, .rfl, .nil⟩) <;>
          rd [D, e1, e2, e3, e4, e5, e6, m]
      | exact =>
        obtain ⟨-, -, -, -, -, h3⟩ := R
        refine .jmp (ovb_ok F' h3 X.slow (by omega) (done _ · (b.trans (by bt [clr])) ?_ ?_ ?_) _ 0 _ rfl (by omega) ⟨?_, ?_, ?_, .rfl, .nil⟩) <;>
          rd [D, e1, e2, e3, e4, e5, e6, m]
  have small : ∀ s', s'.get (rx u v) = a → s'.get (rq u v) = q → s'.get (nm u v) = n → s'.get (ro u v) = T + n → s'.get (rl u v) = s.get (rl u v) →
      But (clr u v) (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → n ≤ off →
      Run code W Q (sm2 u v L z) s' := by
    intro s' e1 e2 e3 e5 e6 b m l
    have R := X.rest
    cases z with
    | over =>
      obtain ⟨-, -, h2, h3, -⟩ := R
      exact pl1_ok F' h2 h3 l e1 e2 e3 (done s' · b m e5 e6)
    | exact =>
      obtain ⟨-, -, -, h2, h3, -⟩ := R
      refine bgn_ok .plain (p := a) (q := q) (n := n) ⟨a1, by simp only [kc, Slack.n] at *; omega, by omega, q2, wr, hi, hi, fun _ => by omega⟩ h2 n1 (fun h => by cases h) e1 e2 e3 fun t E => ?_
      rw [h3]
      have c := E.cp
      refine .jmp (go t (b.trans (E.b.mono (rs_cl u v _))) E.eq ((E.b.r _ (rs_no u v _ _ (by simp) (by simp) (.inr (by simp [D])))).trans e5)
        ((E.b.r _ (rs_no u v _ _ (by simp) (by simp) (.inr (by simp [D])))).trans e6) (by rw [← m]; exact c.congr fun j hj => (c.old _ (by omega)).symm))
  clear go done
  rw [X.same]
  cases v <;> simp only [smt, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, hq, hn, ho, hT, show q - off = a by omega]
    refine Run.br (decide (off < n)) (by simp only [holds, St.fls]; exact ja_iff) (fun h => ?_) fun h => ?_
    · refine big _ ?_ ?_ ?_ ?_ ?_ ?_ (by bt [clr]) ?_ (of_decide_eq_true h) <;> rd [D, hq, hn, ho, hT, show q - off = a by omega]
    · y1 [D, hq, hn, ho, hT, show q - off = a by omega]
      refine small _ ?_ ?_ ?_ ?_ ?_ (by bt [clr]) ?_ (Nat.le_of_not_lt (of_decide_eq_false h)) <;> rd [D, hq, hn, ho, hT, show q - off = a by omega]

/-- What stays the same: how long what lies before the output is, where it ends, and the window. -/
def rh : U → V → R | .exe, _ => .r10 | .sync, .arm64 => .f6 | .sync, _ => .f9
def rz : U → V → R | .exe, _ => .r9 | .sync, .arm64 => .f7 | .sync, _ => .f10
def rw' : U → V → R | .exe, _ => .r8 | .sync, .arm64 => .f10 | .sync, _ => .f11
theorem fix_no (u : U) (v : V) : ∀ r, r ∈ [rh u v, rz u v, rw' u v] → r ∉ clr u v := by cases u <;> cases v <;> decide

/-- Whether the offset is one that the format allows. The numbers are compared as signed. -/
theorem rng_ok {H w : Nat} {rest : List (Ln Lab)} (hT : s.get (ro u v) = T) (ho : s.get (no u v) = off) (hH : s.get (rh u v) = H) (hw : s.get (rw' u v) = w)
    (l1 : T + H < 9223372036854775808) (l2 : off < 9223372036854775808) (l3 : w < 9223372036854775808)
    (bad : H + T < off ∨ w < off → ∀ s', But [rx u v, .t2] (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → Run code W Q (code L.bad) s')
    (go : off ≤ H + T → off ≤ w → ∀ s', But [rx u v, .t2] (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → Run code W Q rest s') : Run code W Q (rng u v L ++ rest) s := by
  have g1 : ∀ x y : Nat, x < 9223372036854775808 → y < 9223372036854775808 → ((some (slt x y) : Option Bool).bind fun l => Option.map (fun z => !(l || z)) (some (decide (x = y)))) =
      some (decide (y < x)) := fun x y hx hy => by rw [slt_nn hx hy]; exact ja_iff
  cases u <;> cases v <;> simp only [rng, rx, ro, List.cons_append, List.nil_append] <;> dsimp only [ro, no, rh, rw', rx] at * <;>
  · repeat y1 [hT, ho, hH, hw]
    refine Run.br (decide (T + H < off)) (by simp only [holds, St.fls]; exact g1 _ _ (by omega) (by omega)) (fun h => ?_) fun h => ?_
    · refine bad (.inl (by have := of_decide_eq_true h; omega)) _ (by bt []) ?_ <;> rd []
    · repeat y1 [hT, ho, hH, hw]
      refine Run.br (decide (w < off)) (by simp only [holds, St.fls]; exact g1 _ _ (by omega) (by omega)) (fun h' => ?_) fun h' => ?_
      · refine bad (.inr (of_decide_eq_true h')) _ (by bt []) ?_ <;> rd []
      · refine go (by have := of_decide_eq_false h; omega) (by have := of_decide_eq_false h'; omega) _ (by bt []) ?_ <;> rd []
end Zstd.Copy
