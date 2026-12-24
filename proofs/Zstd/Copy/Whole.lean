import Zstd.Copy.Long
/-! A whole copy that writes no byte too many. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {g : Rs} {m one : Bool} {p q n : Nat}

theorem lp_ok (D : g.Ok) (F : Fit W g.k g.o p q n) (n16 : 16 ≤ n) {loop fin : Lab} (hl : code loop = lpc m g loop fin) {s0 : St}
    (go : ∀ s', Ends g p q n s0 s' → Run code W Q (code fin) s') : ∀ d i s, d = n - i → Mid g p q n i s0 s → i + 16 ≤ n → Run code W Q (code loop) s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i s e I l
    rw [hl]
    exact lp_step D F I l fun s' I' => ⟨fun h => ih (n - (i + 16)) (by omega) (i + 16) s' rfl I' (by omega), fun h => tl_ok D F I' n16 l (by omega) go⟩

theorem sm_ok (D : g.Ok) (F : Fit W g.k g.o p q n) {loop small m3 m12 m47 m816 fin : Lab} (X : Exact code m g one loop small m3 m12 m47 m816 fin) (n1 : 1 ≤ n) (n3 : one = false → 3 ≤ n) (n2 : n < 16)
    (hp : s.get g.p = p) (hq : s.get g.q = q) (hn : s.get g.n = n) (go : ∀ s', Ends g p q n s s' → Run code W Q (code fin) s') :
    Run code W Q (code small) s := by
  have k3 : ∀ s' : St, (∀ r, s'.get r = s.get r) → (∀ k, s'.mem k = s.mem k) → ∀ t, Ends g p q n s' t → Run code W Q (code fin) t := by
    intro s' h h' t ⟨a, b, c, e⟩
    exact go t ⟨a, b, ⟨fun r hr => (c.r r hr).trans (h r), fun k hk => (c.m k hk).trans (h' k)⟩, by rw [← h', ← h']; exact e⟩
  have a3 : ∀ s' : St, n = 3 → (∀ r, s'.get r = s.get r) → (∀ k, s'.mem k = s.mem k) → Run code W Q (code m3) s' := fun s' e h h' => by
    rw [X.m3]; exact m3_ok D F e ((h _).trans hp) ((h _).trans hq) ((h _).trans hn) (k3 s' h h')
  have a4 : ∀ s' : St, 4 ≤ n → n < 8 → (∀ r, s'.get r = s.get r) → (∀ k, s'.mem k = s.mem k) → Run code W Q (code m47) s' := fun s' e e' h h' => by
    rw [X.m47]; exact mv_ok D F e (by omega) ((h _).trans hp) ((h _).trans hq) ((h _).trans hn) (k3 s' h h')
  have a8 : ∀ s' : St, 8 ≤ n → (∀ r, s'.get r = s.get r) → (∀ k, s'.mem k = s.mem k) → Run code W Q (code m816) s' := fun s' e h h' => by
    rw [X.m816]; exact mv_ok D F e (by omega) ((h _).trans hp) ((h _).trans hq) ((h _).trans hn) (k3 s' h h')
  have a1 : ∀ s' : St, n < 3 → (∀ r, s'.get r = s.get r) → (∀ k, s'.mem k = s.mem k) → Run code W Q (code m12) s' := fun s' e h h' => by
    have o1 : one = true := by cases one with | true => rfl | false => exact absurd (n3 rfl) (by omega)
    rw [X.m12 o1]; exact m1_ok D F n1 (by omega) ((h _).trans hp) ((h _).trans hq) ((h _).trans hn) (k3 s' h h')
  rw [X.small]
  have e0 : ∀ r (s : St), (∀ a b c d, (s.fls a b c d).get r = s.get r) := fun r s a b c d => by cases r <;> rfl
  have e1 : ∀ k (s : St), (∀ a b c d, (s.fls a b c d).mem k = s.mem k) := fun r s a b c d => by cases r <;> rfl
  have last : ∀ s' : St, 4 ≤ n → (∀ r, s'.get r = s.get r) → (∀ k, s'.mem k = s.mem k) →
      Run code W Q [.i (.cmp g.n (.i 8)), .jcc .b m47, .jmp m816] s' := by
    intro s' h h1 h2
    refine .i trivial (Run.br (decide (n < 8)) (by dsimp only [next, holds, St.src]; rw [h1, hn]) (fun q => ?_) fun q => .jmp ?_)
    · exact a4 _ h (of_decide_eq_true q) (fun r => (e0 ..).trans (h1 r)) fun k => (e1 ..).trans (h2 k)
    · exact a8 _ (by have := of_decide_eq_false q; omega) (fun r => (e0 ..).trans (h1 r)) fun k => (e1 ..).trans (h2 k)
  refine .i trivial (Run.br (decide (n = 3)) (by dsimp only [next, holds, St.src]; rw [hn]) (fun q => ?_) fun q => ?_)
  · exact a3 _ (of_decide_eq_true q) (fun r => e0 ..) fun k => e1 ..
  · have q := of_decide_eq_false q
    have big : ¬ n < 3 → 4 ≤ n := by omega
    have go2 := fun (l : ¬ n < 3) => last (next W s (.cmp g.n (.i 3))) (big l) (fun r => e0 ..) fun k => e1 ..
    have few := fun (l : n < 3) => a1 (next W s (.cmp g.n (.i 3))) l (fun r => e0 ..) fun k => e1 ..
    have br : Run code W Q ([.jcc .b m12] ++ [.i (.cmp g.n (.i 8)), .jcc .b m47, .jmp m816]) (next W s (.cmp g.n (.i 3))) :=
      Run.br (decide (n < 3)) (by dsimp only [next, holds, St.src]; rw [hn]) (fun q => few (of_decide_eq_true q)) fun q => go2 (of_decide_eq_false q)
    cases one with
    | false => exact go2 (by have := n3 rfl; omega)
    | true => exact br

/-- **A whole copy.** The two forms of its beginning are what comes before the jumps. -/
theorem cp_ok (D : g.Ok) (F : Fit W g.k g.o p q n) {loop small m3 m12 m47 m816 fin : Lab} (X : Exact code m g one loop small m3 m12 m47 m816 fin) (n1 : 1 ≤ n)
    (n3 : one = false → 3 ≤ n) (hp : s.get g.p = p) (hq : s.get g.q = q) (hn : s.get g.n = n) (go : ∀ s', Ends g p q n s s' → Run code W Q (code fin) s') (mv : Bool) :
    Run code W Q ((if mv then [.i (.mov g.a (.r g.n)), .i (.subs g.a g.a (.i 16))] else [.i (.subs g.a g.n (.i 16))]) ++ [.jcc .b small, .jmp loop]) s := by
  have nl : n < 281474976710656 := by have := F.p2; have := F.hp; omega
  have key : ∀ s' : St, s'.get g.p = p → s'.get g.q = q → s'.get g.n = n → s'.get g.a = (((n : Int) - (16 : Nat)) % W64).toNat → (∀ r, r ≠ g.a → s'.get r = s.get r) →
      (∀ k, s'.mem k = s.mem k) → (n < 16 → Run code W Q (code small) s') ∧ (16 ≤ n → Run code W Q (code loop) s') := by
    intro s' h1 h2 h3 h4 h5 h6
    have B : But g.cl g.o s s' := ⟨fun r h => h5 r fun e => h (by rw [e]; simp [Rs.cl]), fun k _ => h6 k⟩
    exact ⟨fun l => sm_ok D F X n1 n3 l h1 h2 h3 fun t E => go t ⟨E.ep, E.eq, B.trans E.b, by rw [← h6, ← h6]; exact E.cp⟩,
      fun l => lp_ok D F l X.loop go _ 0 s' rfl ⟨h1, h2, by simpa using h4, B, by rw [h6]; exact .nil⟩ (by omega)⟩
  clear go F X
  unfold Rs.Ok at D; sp D
  cases mv <;> simp only [ite_true, ite_false, Bool.false_eq_true, List.cons_append, List.nil_append] <;>
  · repeat y1 [D, hp, hq, hn]
    refine Run.br (decide (n < 16)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => .jmp ?_
    · refine (key _ ?_ ?_ ?_ ?_ (fun r h => ?_) fun k => ?_).1 (of_decide_eq_true h) <;> rd [D, hp, hq, hn, h]
    · refine (key _ ?_ ?_ ?_ ?_ (fun r h => ?_) fun k => ?_).2 (Nat.le_of_not_lt (of_decide_eq_false h)) <;> rd [D, hp, hq, hn, h]
end Zstd.Copy
