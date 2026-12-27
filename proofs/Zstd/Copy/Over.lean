import Zstd.Any
import Zstd.Copy.Blocks
import Zstd.Copy.View
/-! The copies that may write too many bytes, and those of a match that runs into itself. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
open Zstd.Huff (V)
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

/-- Which registers differ. -/
theorem regs (u : U) (v : V) : Sep [rq u v, ro u v, rl u v, nl u v, nm u v, no u v, .r14, .v0, .v1, .t1, .t2] ∧
    Sep [rq u v, ro u v, rl u v, nm u v, rx u v, ry u, .r14, .v0, .v1, .t1, .t2] ∧ Sep [rx u v, no u v] ∧ Sep [nl u v, ry u] := by cases u <;> cases v <;> decide
theorem kos (u : U) : ¬ ko u = kl u ∧ ¬ kl u = ko u ∧ ¬ ko u = kh u ∧ ¬ kh u = ko u := by cases u <;> decide

variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {u : U} {v : V} {p q n off : Nat}

/-! ### Literals -/
theorem lit2_ok {loop fin : Lab} (hl : code loop = lit2 u v loop fin) {s0 : St} (P1 : W.base (kl u) ≤ p) (P2 : p + n + 16 ≤ W.base (kl u) + W.len (kl u))
    (Q1 : W.base (ko u) ≤ q) (Q2 : q + n + 16 ≤ W.base (ko u) + W.len (ko u)) (wr : W.wr (ko u) = true) (hp : W.base (kl u) + W.len (kl u) < 281474976710656)
    (hq : W.base (ko u) + W.len (ko u) < 281474976710656) (ep : s0.get (rl u v) = p) (eq : s0.get (rq u v) = q) (en : s0.get (nl u v) = n)
    (go : ∀ s', But [.r14, .v0, .t1] (ko u) s0 s' → Cp (s0.mem (ko u)) (s'.mem (ko u)) q n (fun j => s0.mem (kl u) (p + j)) → Run code W Q (code fin) s') :
    ∀ d i s, d = n - i → i < n → s.get .r14 = i → But [.r14, .v0, .t1] (ko u) s0 s → Cp (s0.mem (ko u)) (s.mem (ko u)) q i (fun j => s0.mem (kl u) (p + j)) →
      Run code W Q (code loop) s := by
  intro d
  have D := regs u v; have K := kos u
  sp D
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i s e l ei B cp
    have c1 := cp.put (i := i) (w := 16) (v := le (s.mem (kl u)) (p + i) 16) (Nat.le_refl _)
      (fun j hj => by rw [byteOf_le _ _ _ _ hj, Nat.add_assoc, B.m _ K.2.1]) (a := q + i) rfl
    have ep := (B.r (rl u v) (by simp [D])).trans ep; have eq := (B.r (rq u v) (by simp [D])).trans eq; have en := (B.r (nl u v) (by simp [D])).trans en
    have key : ∀ s', s'.get .r14 = i + 16 → But [.r14, .v0, .t1] (ko u) s s' → s'.mem (ko u) = _ →
        (i + 16 < n → Run code W Q (code loop) s') ∧ (¬ i + 16 < n → Run code W Q (code fin) s') := fun s' a b c =>
      ⟨fun h => ih (n - (i + 16)) (by omega) (i + 16) s' rfl h a (B.trans b) (by rw [c]; exact c1), fun h => go s' (B.trans b) (by rw [c]; exact c1.less (by omega))⟩
    clear ih go c1 cp B
    rw [hl]
    cases v <;> simp only [lit2, List.cons_append, List.nil_append] <;>
    · repeat y1 [D, K, ep, eq, en, ei]
      refine Run.br (decide (i + 16 < n)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => .jmp ?_
      · refine (key _ ?_ (by bt []) ?_).1 (of_decide_eq_true h) <;> rd [D, K, ep, eq, en, ei]
      · refine (key _ ?_ (by bt []) ?_).2 (of_decide_eq_false h) <;> rd [D, K, ep, eq, en, ei]

theorem lit1_ok {loop fin : Lab} (hl : code loop = lit2 u v loop fin) (P1 : W.base (kl u) ≤ p) (P2 : p + n + 16 ≤ W.base (kl u) + W.len (kl u))
    (Q1 : W.base (ko u) ≤ q) (Q2 : q + n + 16 ≤ W.base (ko u) + W.len (ko u)) (wr : W.wr (ko u) = true) (hp : W.base (kl u) + W.len (kl u) < 281474976710656)
    (hq : W.base (ko u) + W.len (ko u) < 281474976710656) (ep : s.get (rl u v) = p) (eq : s.get (rq u v) = q) (en : s.get (nl u v) = n)
    (go : ∀ s', But [.r14, .v0, .t1] (ko u) s s' → Cp (s.mem (ko u)) (s'.mem (ko u)) q n (fun j => s.mem (kl u) (p + j)) → Run code W Q (code fin) s') :
    Run code W Q (lit1 u v loop fin) s := by
  have c1 := (Cp.nil (m := s.mem (ko u)) (q := q) (f := fun j => s.mem (kl u) (p + j))).put (i := 0) (w := 16) (v := le (s.mem (kl u)) p 16) (Nat.le_refl _)
    (fun j hj => by rw [byteOf_le _ _ _ _ hj, Nat.zero_add]) (a := q) rfl
  have long := fun s' a b (c : s'.mem (ko u) = _) h => lit2_ok (s0 := s) hl P1 P2 Q1 Q2 wr hp hq ep eq en go _ 16 s' rfl h a b (by rw [c]; exact c1)
  have short := fun s' b (c : s'.mem (ko u) = _) (h : n ≤ 16) => go s' b (by rw [c]; exact c1.less h)
  clear go c1
  have D := regs u v; have K := kos u
  sp D
  simp only [lit1]
  iterate 3 y1 [D, K, ep, eq, en]
  refine Run.br (decide (n ≤ 16)) (by simp only [holds, St.fls]; exact congrArg some (by show (decide _ || decide _) = _; rw [← Bool.decide_or]; exact decide_eq_decide.mpr (by omega))) (fun h => ?_) fun h => ?_
  · refine short _ (by bt []) ?_ (of_decide_eq_true h) <;> rd [D, K, ep, eq, en]
  · y1 [D, K, ep, eq, en]
    refine .jmp (long _ ?_ (by bt []) ?_ (by have := of_decide_eq_false h; omega)) <;> rd [D, K, ep, eq, en]
end Zstd.Copy
