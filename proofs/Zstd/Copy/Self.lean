import Zstd.Copy.Over
/-! Matches in the output: those that write too many bytes, and those that run into themselves. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
open Zstd.Huff (V)
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

/-- What such a copy may change, besides the output. -/
def ovl (u : U) (v : V) : List R := [rq u v, rx u v, ry u, nm u v, .v0, .v1]
/-- In a copy that goes to `q`, from `a`: `i` bytes are done. The register `d` is where the next go. -/
structure Rep (u : U) (v : V) (d : R) (a q n i : Nat) (s0 s : St) : Prop where
  ex : s.get (rx u v) = a + i
  ed : s.get d = q + i
  em : s.get (nm u v) = n - i
  b : But (ovl u v) (ko u) s0 s
  cp : Cp (s0.mem (ko u)) (s.mem (ko u)) q i fun j => s.mem (ko u) (a + j)
/-- After all. -/
structure Did (u : U) (v : V) (a q n : Nat) (s0 s : St) : Prop where
  eq : s.get (rq u v) = q + n
  b : But (ovl u v) (ko u) s0 s
  cp : Cp (s0.mem (ko u)) (s.mem (ko u)) q n fun j => s.mem (ko u) (a + j)
/-- Where it is: `o` bytes may be written behind it. -/
structure Room (W : World) (u : U) (a q n off o : Nat) : Prop where
  a1 : W.base (ko u) ≤ a
  aq : a + off = q
  q2 : q + n + o ≤ W.base (ko u) + W.len (ko u)
  wr : W.wr (ko u) = true
  hq : W.base (ko u) + W.len (ko u) < 281474976710656

theorem ja_iff {a k : Nat} : (some (decide (a < k)) : Option Bool).bind (fun c => Option.map (fun z => !(c || z)) (some (decide (a = k)))) = some (decide (k < a)) := by
  refine congrArg some ?_
  show (!(decide _ || decide _)) = _
  rw [← Bool.decide_or, ← decide_not]; exact decide_eq_decide.mpr (by omega)

variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {u : U} {v : V} {a q n off : Nat} {loop fin slow long : Lab}

/-- 16 bytes at a time, from 16 bytes back or more. -/
theorem ov3_ok (F : Room W u a q n off 32) (hl : code loop = ov3 u v loop fin) (o16 : 16 ≤ off) {s0 : St} (go : ∀ s', Did u v a q n s0 s' → Run code W Q (code fin) s') :
    ∀ d i s, d = n - i → i < n → s.get (rq u v) = q + n → Rep u v (ry u) a q n i s0 s → Run code W Q (code loop) s := by
  intro d
  have D := regs u v
  sp D
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i s e l eq R
    obtain ⟨ex, ey, em, B, cp⟩ := R
    obtain ⟨a1, aq, q2, wr, hq⟩ := F
    have c1 := cp.rep1 (k := 16) (w := 16) (v := le (s.mem (ko u)) (a + i) 16) aq o16 (Nat.le_refl _) fun j hj => byteOf_le _ _ _ _ hj
    have key : ∀ s', s'.get (rq u v) = q + n → s'.get (rx u v) = a + (i + 16) → s'.get (ry u) = q + (i + 16) → s'.get (nm u v) = (((n - i : Nat) - (16 : Nat) : Int) % W64).toNat →
        But (ovl u v) (ko u) s s' → s'.mem (ko u) = _ →
        (16 < n - i → Run code W Q (code loop) s') ∧ (¬ 16 < n - i → Run code W Q (code fin) s') := fun s' e1 e2 e3 e4 b c =>
      ⟨fun h => ih (n - (i + 16)) (by omega) (i + 16) s' rfl (by omega) e1 ⟨e2, e3, by rw [e4]; omega, B.trans b, by rw [c]; exact c1⟩,
        fun h => go s' ⟨e1, B.trans b, by rw [c]; exact c1.less (by omega)⟩⟩
    clear ih go c1 cp B
    rw [hl]
    simp only [ov3]
    iterate 5 y1 [D, eq, ex, ey, em]
    refine Run.br (decide (16 < n - i)) (by simp only [holds, St.fls]; exact ja_iff) (fun h => ?_) fun h => .jmp ?_
    · refine (key _ ?_ ?_ ?_ ?_ (by bt [ovl]) ?_).1 (of_decide_eq_true h) <;> rd [D, eq, ex, ey, em] <;> try omega
    · refine (key _ ?_ ?_ ?_ ?_ (by bt [ovl]) ?_).2 (of_decide_eq_false h) <;> rd [D, eq, ex, ey, em] <;> try omega

/-- One byte at a time. -/
theorem ov1_ok {o : Nat} (F : Room W u a q n off o) (hl : code slow = ov1 u v slow fin) (o1 : 1 ≤ off) {s0 : St} (go : ∀ s', Did u v a q n s0 s' → Run code W Q (code fin) s') :
    ∀ d i s, d = n - i → i < n → Rep u v (rq u v) a q n i s0 s → Run code W Q (code slow) s := by
  intro d
  have D := regs u v
  sp D
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i s e l R
    obtain ⟨ex, eq, em, B, cp⟩ := R
    obtain ⟨a1, aq, q2, wr, hq⟩ := F
    have c1 := cp.rep1 (k := 1) (w := 1) (v := le (s.mem (ko u)) (a + i) 1) aq o1 (Nat.le_refl _) fun j hj => byteOf_le _ _ _ _ hj
    have key : ∀ s', s'.get (rx u v) = a + (i + 1) → s'.get (rq u v) = q + (i + 1) → s'.get (nm u v) = n - i - 1 → But (ovl u v) (ko u) s s' → s'.mem (ko u) = _ →
        (n - i ≠ 1 → Run code W Q (code slow) s') ∧ (¬ n - i ≠ 1 → Run code W Q (code fin) s') := fun s' e2 e3 e4 b c =>
      ⟨fun h => ih (n - (i + 1)) (by omega) (i + 1) s' rfl (by omega) ⟨e2, e3, by rw [e4]; omega, B.trans b, by rw [c]; exact c1⟩,
        fun h => go s' ⟨by rw [e3]; omega, B.trans b, by rw [c]; exact c1.less (by omega)⟩⟩
    clear ih go c1 cp B
    rw [hl]
    cases v <;> simp only [ov1, List.cons_append, List.nil_append] <;>
    · iterate 5 y1 [D, eq, ex, em]
      refine Run.br (decide (n - i ≠ 1)) (by simp only [holds, St.fls]; exact congrArg some (by show (!decide _) = _; rw [← decide_not]; try exact decide_eq_decide.mpr (by omega)))
        (fun h => ?_) fun h => .jmp ?_
      · refine (key _ ?_ ?_ ?_ (by bt [ovl]) ?_).1 (of_decide_eq_true h) <;> rd [D, eq, ex, em] <;> try omega
      · refine (key _ ?_ ?_ ?_ (by bt [ovl]) ?_).2 (of_decide_eq_false h) <;> rd [D, eq, ex, em] <;> try omega

/-- 16 at a time, and the rest one at a time. -/
theorem ovb_ok (F : Room W u a q n off 0) (hb : code loop = ovb u v loop slow fin) (hl : code slow = ov1 u v slow fin) (o16 : 16 ≤ off) {s0 : St}
    (go : ∀ s', Did u v a q n s0 s' → Run code W Q (code fin) s') :
    ∀ d i s, d = n - i → i + 16 ≤ n → Rep u v (rq u v) a q n i s0 s → Run code W Q (code loop) s := by
  intro d
  have D := regs u v
  sp D
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i s e l R
    have F' := F
    obtain ⟨ex, eq, em, B, cp⟩ := R
    obtain ⟨a1, aq, q2, wr, hq⟩ := F
    have c1 := cp.rep1 (k := 16) (w := 16) (v := le (s.mem (ko u)) (a + i) 16) aq o16 (Nat.le_refl _) fun j hj => byteOf_le _ _ _ _ hj
    have key : ∀ s', s'.get (rx u v) = a + (i + 16) → s'.get (rq u v) = q + (i + 16) → s'.get (nm u v) = n - i - 16 → But (ovl u v) (ko u) s s' → s'.mem (ko u) = _ →
        (16 ≤ n - i - 16 → Run code W Q (code loop) s') ∧ (n - i - 16 = 0 → Run code W Q (code fin) s') ∧ (¬ n - i - 16 = 0 → Run code W Q (code slow) s') :=
      fun s' e2 e3 e4 b c =>
        have R' : Rep u v (rq u v) a q n (i + 16) s0 s' := ⟨e2, e3, by rw [e4]; omega, B.trans b, by rw [c]; exact c1⟩
        ⟨fun h => ih (n - (i + 16)) (by omega) (i + 16) s' rfl (by omega) R', fun h => go s' ⟨by rw [e3]; omega, B.trans b, by rw [c]; exact c1.less (by omega)⟩,
          fun h => ov1_ok F' hl (by omega) go _ (i + 16) s' rfl (by omega) R'⟩
    clear ih go c1 cp B
    rw [hb]
    simp only [ovb]
    iterate 6 y1 [D, eq, ex, em]
    refine Run.br (decide (16 ≤ n - i - 16)) (by simp only [holds, St.fls]; exact congrArg some (by show (!decide _) = _; rw [← decide_not]; exact decide_eq_decide.mpr (by omega)))
      (fun h => ?_) fun h => ?_
    · refine (key _ ?_ ?_ ?_ (by bt [ovl]) ?_).1 (of_decide_eq_true h) <;> rd [D, eq, ex, em] <;> try omega
    · y1 [D, eq, ex, em]
      refine Run.br (decide (n - i - 16 = 0)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => .jmp ?_
      · refine (key _ ?_ ?_ ?_ (by bt [ovl]) ?_).2.1 (of_decide_eq_true h) <;> rd [D, eq, ex, em] <;> try omega
      · refine (key _ ?_ ?_ ?_ (by bt [ovl]) ?_).2.2 (of_decide_eq_false h) <;> rd [D, eq, ex, em] <;> try omega

/-- 32 at a time, if the match does not run into itself. -/
theorem pl3_ok (F : Room W u a q n off 32) (hl : code loop = pl3 u v loop fin) (no : n ≤ off) {s0 : St} (go : ∀ s', Did u v a q n s0 s' → Run code W Q (code fin) s') :
    ∀ d i s, d = n - i → i < n → 32 ≤ i → s.get (rq u v) = q + n → Rep u v (ry u) a q n i s0 s → Run code W Q (code loop) s := by
  intro d
  have D := regs u v
  sp D
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i s e l l32 eq R
    obtain ⟨ex, ey, em, B, cp⟩ := R
    obtain ⟨a1, aq, q2, wr, hq⟩ := F
    have c1 := cp.rep2 (k := 32) (v := le (s.mem (ko u)) (a + i) 16) (v' := le (s.mem (ko u)) (a + i + 16) 16) aq (by omega) (Nat.le_refl _)
      (fun j hj => byteOf_le _ _ _ _ hj) fun j hj => byteOf_le _ _ _ _ hj
    have key : ∀ s', s'.get (rq u v) = q + n → s'.get (rx u v) = a + (i + 32) → s'.get (ry u) = q + (i + 32) → s'.get (nm u v) = (((n - i : Nat) - (32 : Nat) : Int) % W64).toNat →
        But (ovl u v) (ko u) s s' → s'.mem (ko u) = _ →
        (32 < n - i → Run code W Q (code loop) s') ∧ (¬ 32 < n - i → Run code W Q (code fin) s') := fun s' e1 e2 e3 e4 b c =>
      ⟨fun h => ih (n - (i + 32)) (by omega) (i + 32) s' rfl (by omega) (by omega) e1 ⟨e2, e3, by rw [e4]; omega, B.trans b, by rw [c]; exact c1⟩,
        fun h => go s' ⟨e1, B.trans b, by rw [c]; exact c1.less (by omega)⟩⟩
    clear ih go c1 cp B
    rw [hl]
    cases v <;> simp only [pl3, two, List.cons_append, List.nil_append] <;>
    · repeat y1 [D, eq, ex, ey, em]
      refine Run.br (decide (32 < n - i)) (by simp only [holds, St.fls]; exact ja_iff) (fun h => ?_) fun h => .jmp ?_
      · refine (key _ ?_ ?_ ?_ ?_ (by bt [ovl]) ?_).1 (of_decide_eq_true h) <;> rd [D, eq, ex, ey, em] <;> try omega
      · refine (key _ ?_ ?_ ?_ ?_ (by bt [ovl]) ?_).2 (of_decide_eq_false h) <;> rd [D, eq, ex, ey, em] <;> try omega

theorem pl1_ok (F : Room W u a q n off 32) (h2 : code long = pl2 u v loop) (hl : code loop = pl3 u v loop fin) (no : n ≤ off) (ex : s.get (rx u v) = a)
    (eq : s.get (rq u v) = q) (em : s.get (nm u v) = n) (go : ∀ s', Did u v a q n s s' → Run code W Q (code fin) s') : Run code W Q (pl1 u v long fin) s := by
  have D := regs u v
  sp D
  have F' := F
  obtain ⟨a1, aq, q2, wr, hq⟩ := F
  have c1 := fun k h1 h2 => (Cp.nil (m := s.mem (ko u)) (q := q) (f := fun j => s.mem (ko u) (a + j))).rep2 (k := k) (v := le (s.mem (ko u)) a 16) (v' := le (s.mem (ko u)) (a + 16) 16)
    aq h1 h2 (fun j hj => byteOf_le _ _ _ _ hj) fun j hj => byteOf_le _ _ _ _ hj
  simp only [Nat.zero_add, Nat.add_zero] at c1
  have key : ∀ s', s'.get (rx u v) = a → s'.get (nm u v) = n → But (ovl u v) (ko u) s s' →
      s'.mem (ko u) = put (put (s.mem (ko u)) q 16 (byteOf (le (s.mem (ko u)) a 16))) (q + 16) 16 (byteOf (le (s.mem (ko u)) (a + 16) 16)) →
      (32 < n → s'.get (rq u v) = q → Run code W Q (code long) s') ∧ (¬ 32 < n → s'.get (rq u v) = q + n → Run code W Q (code fin) s') := by
    refine fun s' e2 e4 b c => ⟨fun h e => ?_, fun h e => go s' ⟨e, b, by rw [c]; exact c1 n no (by omega)⟩⟩
    have key : ∀ t, t.get (rq u v) = q + n → t.get (rx u v) = a + 32 → t.get (ry u) = q + 32 → t.get (nm u v) = n - 32 → But (ovl u v) (ko u) s' t →
        t.mem (ko u) = s'.mem (ko u) → Run code W Q (code loop) t := fun t f1 f2 f3 f4 b' m =>
      pl3_ok F' hl no go _ 32 t rfl h (Nat.le_refl _) f1 ⟨f2, f3, f4, b.trans b', by rw [m, c]; exact c1 32 (by omega) (Nat.le_refl _)⟩
    clear go c1 b c
    rw [h2]
    cases v <;> simp only [pl2] <;>
    · repeat y1 [D, e, e2, e4]
      refine .jmp (key _ ?_ ?_ ?_ ?_ (by bt [ovl]) ?_) <;> rd [D, e, e2, e4]
  clear go c1
  cases v <;> simp only [pl1, two, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, eq, ex, em]
    refine Run.br (decide (32 < n)) (by simp only [holds, St.fls]; exact ja_iff) (fun h => ?_) fun h => ?_
    · refine (key _ ?_ ?_ (by bt [ovl]) ?_).1 (of_decide_eq_true h) ?_ <;> rd [D, eq, ex, em]
    · y1 [D, eq, ex, em]
      refine .jmp ((key _ ?_ ?_ (by bt [ovl]) ?_).2 (of_decide_eq_false h) ?_) <;> rd [D, eq, ex, em]
end Zstd.Copy
