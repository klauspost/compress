import Zstd.Tac
/-! Steps of code whose registers are variables, so that one proof is about every place that has the same code with other registers. What is known of
the registers is only which of them differ. -/
namespace Zstd.Asm
theorem St.get_same (s : St) (r : R) (v : Nat) : (s.set r v).get r = v := by cases r <;> rfl
theorem St.get_ne (s : St) {r d : R} (v : Nat) (h : ¬ r = d) : (s.set d v).get r = s.get r := by
  cases d <;> cases r <;> first | rfl | exact absurd rfl h
theorem St.mem_set (s : St) (r : R) (v : Nat) (k : K) : (s.set r v).mem k = s.mem k := by cases r <;> cases k <;> rfl
theorem St.get_setm (s : St) (r : R) (k : K) (m : Nat → Byte) : (s.setm k m).get r = s.get r := by cases k <;> cases r <;> rfl
theorem St.mem_same (s : St) (k : K) (m : Nat → Byte) : (s.setm k m).mem k = m := by cases k <;> rfl
theorem St.mem_ne (s : St) {k j : K} (m : Nat → Byte) (h : ¬ j = k) : (s.setm k m).mem j = s.mem j := by
  cases k <;> cases j <;> first | rfl | exact absurd rfl h
theorem St.get_fls (s : St) (r : R) (a b c d : Option Bool) : (s.fls a b c d).get r = s.get r := by cases r <;> rfl
theorem St.mem_fls (s : St) (k : K) (a b c d : Option Bool) : (s.fls a b c d).mem k = s.mem k := by cases k <;> rfl

theorem St.rt_set (s : St) (r : R) (v : Nat) : (s.set r v).rt = s.rt := by cases r <;> rfl
theorem St.rt_setm (s : St) (k : K) (m : Nat → Byte) : (s.setm k m).rt = s.rt := by cases k <;> rfl
theorem St.rt_fls (s : St) (a b c d : Option Bool) : (s.fls a b c d).rt = s.rt := rfl
/-- What the two instructions that store a result do. -/
theorem Run.res {Lab} {code : Lab → List (Ln Lab)} {W Q s} {v : Nat} {i : I} {c} (h : ok W s i) (e : next W s i = { s with rt := v })
    (go : ∀ t : St, t.rt = v → (∀ r, t.get r = s.get r) → (∀ k, t.mem k = s.mem k) → Run code W Q c t) : Run code W Q (.i i :: c) s :=
  .i h (by rw [e]; exact go _ rfl (fun r => by cases r <;> rfl) fun k => by cases k <;> rfl)

/-- The registers `l` differ from each other. `sp` takes this apart for `simp`. -/
def Sep (l : List R) : Prop := l.Pairwise fun a b => ¬ a = b ∧ ¬ b = a
instance {l : List R} : Decidable (Sep l) := inferInstanceAs (Decidable (List.Pairwise _ l))
macro "sp" h:ident : tactic => `(tactic| simp only [Sep, List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, forall_eq, or_false, List.Pairwise.nil, and_true,
  false_implies, implies_true, reduceCtorEq, not_false_eq_true, true_and] at $h:ident)

/-- All registers but those of `cl`, and all regions but `o`, are as they were. -/
structure But (cl : List R) (o : K) (s s' : St) : Prop where
  r : ∀ r, r ∉ cl → s'.get r = s.get r
  m : ∀ k, k ≠ o → s'.mem k = s.mem k
theorem But.trans {cl o s s' s''} (a : But cl o s s') (b : But cl o s' s'') : But cl o s s'' :=
  ⟨fun r h => (b.r r h).trans (a.r r h), fun k h => (b.m k h).trans (a.m k h)⟩
theorem But.mono {cl cl' o s s'} (a : But cl o s s') (h : ∀ r, r ∈ cl → r ∈ cl') : But cl' o s s' := ⟨fun r n => a.r r fun q => n (h r q), a.m⟩
theorem But.rfl {cl o s} : But cl o s s := ⟨fun _ _ => Eq.refl _, fun _ _ => Eq.refl _⟩
theorem But.set {cl o s s' d v} (h : But cl o s s') (m : d ∈ cl) : But cl o s (s'.set d v) :=
  ⟨fun r n => (s'.get_ne v fun e => n (by rw [e]; exact m)).trans (h.r r n), fun k n => (s'.mem_set ..).trans (h.m k n)⟩
theorem But.fls {cl o s s' a b c d} (h : But cl o s s') : But cl o s (s'.fls a b c d) :=
  ⟨fun r n => (s'.get_fls ..).trans (h.r r n), fun k n => (s'.mem_fls ..).trans (h.m k n)⟩
theorem But.setm {cl o s s' m} (h : But cl o s s') : But cl o s (s'.setm o m) :=
  ⟨fun r n => (s'.get_setm ..).trans (h.r r n), fun k n => (s'.mem_ne m n).trans (h.m k n)⟩

/-! The tactics work where `St.get`, `St.set`, `St.setm`, `St.mem` and `St.fls` are irreducible, so that `simp` does not take them apart. -/
/-- Reads what the steps so far have left. The facts are which registers differ, and what the registers held at first. -/
syntax "rd" "[" term,* "]" : tactic
macro_rules
  | `(tactic| rd [$ts,*]) => `(tactic| (try simp only [St.get_same, St.get_ne, St.get_setm, St.fl, St.get_fls, St.mem_set, St.mem_same, St.mem_ne, St.mem_fls, St.rt_set, St.rt_setm, St.rt_fls,
      not_false_eq_true, reduceCtorEq, $[$ts:term],*]; nw))
/-- One instruction. -/
syntax "y1" "[" term,* "]" : tactic
macro_rules
  | `(tactic| y1 [$ts,*]) => `(tactic|
      (refine Run.i ?_ ?_
       · first | exact trivial | (dsimp only [ok, Rd, St.src, St.idx, Sc.mul, St.ea]; rd [$ts,*]; first | omega | (refine And.intro ?_ ?_ <;> first | assumption | omega))
       dsimp only [next, St.src, St.idx, Sc.mul, St.ea]
       rd [$ts,*]))
/-- Proves a `But`, given how to see that a register is in its list. -/
syntax "bt" "[" term,* "]" : tactic
macro_rules
  | `(tactic| bt [$ts,*]) => `(tactic| repeat with_reducible first
      | exact But.rfl | refine But.fls ?_ | refine But.setm ?_ | refine But.set ?_ (by simp only [List.mem_cons, true_or, or_true, $[$ts:term],*]))
end Zstd.Asm
