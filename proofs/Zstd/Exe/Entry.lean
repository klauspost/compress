import Zstd.Exe.Loop
/-! The loop, and the first blocks, and with them the whole function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Exe
open Zstd.Asm Zstd.Copy
open Zstd.Seq (Seq exec)
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls
variable {W : World} {M : K → Nat → Asm.Byte} {Q : St → Prop} {s : St} {a : Arch} {z : Slack} {cnt H win : Nat}

theorem loop_ok (G : Fx W cnt H) (hw : win < 9223372036854775808) (pl : le (M .k0) (W.base .k0 + 80) 8 = W.base .k4) {T0 : Nat} {l0 : List Asm.Byte}  :
    ∀ n i T p l o s, Lp W M a cnt H win i T p s → i + (n + 1) = cnt → Can W M z H i (n + 1) T p l → Is (view (M .k3) (W.base .k3) H (s.mem .k2) (W.base .k2)) o → o.length = H + T →
      l = l0.drop (p - W.base .k4) ∧ p - W.base .k4 ≤ l0.length → T0 ≤ T → (∀ j, j < T0 → s.mem .k2 (W.base .k2 + j) = M .k2 (W.base .k2 + j)) →
      (∀ u, Res W M cnt H T0 l0 (exec win (sqs W M i (n + 1)) l o) u → Q u) → Run (code a z) W Q (code a z .main_loop) s := by
  have h1 := G.hi .k1; have h2 := G.hi .k2; have h4 := G.hi .k4; have l1 := G.l1
  intro n
  induction n with
  | zero =>
    intro i T p l o s I hi C V hl ⟨el, pl0⟩ hT old go
    have ln : l.length = l0.length - (p - W.base .k4) := by rw [el, List.length_drop]
    have c5 := C.o; have c4 := C.p2; have c2 := C.nl
    rw [sqs_succ, nb_cons] at c5; rw [sqs_succ, nl_cons] at c2
    refine step_ok G hw I hi C V hl (fun e s' f1 f2 f3 m0 o' => ?_) fun l' o' e s' T' p' I' C' V' hl' ⟨k, k1, k2, k3⟩ hT' o2 => ⟨fun h => absurd rfl h, fun _ => ?_⟩
    · rw [bad_eq]
      refine fin_ok G (by decide) (by omega) (by omega) f1 f2 f3 m0 pl (by have := C.p1; omega) (by omega) fun u g1 g2 g3 g4 _ _ => go u ?_
      rw [e]; exact ⟨g3, fun j hj => by rw [g2, o' j (by omega)]; exact old j hj, g1, by omega⟩
    · rw [done_eq]
      have := C'.o; have := C'.p2; have := C'.p1
      refine fin_ok G (by decide) (by omega) (by omega) I'.dx I'.T I'.p (I'.m _ (by decide)) pl C'.p1 (by omega) fun u g1 g2 g3 g4 g5 g6 => go u ?_
      rw [e, show sqs W M (i + 1) 0 = [] from rfl]
      refine ⟨g3, fun j hj => by rw [g2, o2 j (by omega)]; exact old j hj, g1, by omega, T', p' - W.base .k4, g5, g6, hl', by rw [g2]; exact V', ⟨?_, by have := C.p1; omega⟩, by omega⟩
      rw [k1, el, List.drop_drop]; congr 1; have := C.p1; omega
  | succ n ih =>
    intro i T p l o s I hi C V hl ⟨el, pl0⟩ hT old go
    have ln : l.length = l0.length - (p - W.base .k4) := by rw [el, List.length_drop]
    have c5 := C.o; have c4 := C.p2; have c2 := C.nl
    rw [sqs_succ, nb_cons] at c5; rw [sqs_succ, nl_cons] at c2
    refine step_ok G hw I hi C V hl (fun e s' f1 f2 f3 m0 o' => ?_) fun l' o' e s' T' p' I' C' V' hl' ⟨k, k1, k2, k3⟩ hT' o2 => ⟨fun _ => ?_, fun h => by omega⟩
    · rw [bad_eq]
      refine fin_ok G (by decide) (by omega) (by omega) f1 f2 f3 m0 pl (by have := C.p1; omega) (by omega) fun u g1 g2 g3 g4 _ _ => go u ?_
      rw [e]; exact ⟨g3, fun j hj => by rw [g2, o' j (by omega)]; exact old j hj, g1, by omega⟩
    · refine ih (i + 1) T' p' l' o' s' I' (by omega) C' V' hl' ⟨?_, by have := C.p1; omega⟩ (by omega) (fun j hj => by rw [o2 j (by omega)]; exact old j hj) (by rw [← e]; exact go)
      rw [k1, el, List.drop_drop]; congr 1; have := C.p1; omega

/-- What the argument leads to in memory. -/
structure Ctx (W : World) (M : K → Nat → Asm.Byte) (cnt H win T : Nat) : Prop where
  sq : le (M .k0) (W.base .k0) 8 = W.base .k1
  cnt : le (M .k0) (W.base .k0 + 8) 8 = cnt
  i : le (M .k0) (W.base .k0 + 24) 8 = 0
  out : le (M .k0) (W.base .k0 + 32) 8 = W.base .k2
  his : le (M .k0) (W.base .k0 + 56) 8 = W.base .k3
  H : le (M .k0) (W.base .k0 + 64) 8 = H
  lit : le (M .k0) (W.base .k0 + 80) 8 = W.base .k4
  T : le (M .k0) (W.base .k0 + 104) 8 = T
  P : le (M .k0) (W.base .k0 + 112) 8 = 0
  win : le (M .k0) (W.base .k0 + 120) 8 = win

/-- The second block, which loads the numbers of `ctx`, and then gives the hint for the first sequence. -/
def loads : Arch → List (Ln Lab)
  | .amd64 => [.i (.mov .f0 (.r .dx)), .i (.ld 8 .dx ⟨.k0, .r10, none, 24, 0, .x1⟩), .i (.ld 8 .bx ⟨.k0, .r10, none, 32, 0, .x1⟩),
      .i (.ld 8 .si ⟨.k0, .r10, none, 80, 0, .x1⟩), .i (.ld 8 .di ⟨.k0, .r10, none, 104, 0, .x1⟩), .i (.ld 8 .r8 ⟨.k0, .r10, none, 120, 0, .x1⟩),
      .i (.ld 8 .r9 ⟨.k0, .r10, none, 56, 0, .x1⟩), .i (.ld 8 .r10 ⟨.k0, .r10, none, 64, 0, .x1⟩), .i (.add .r9 .r9 (.r .r10)),
      .i (.lea .r11 ⟨.k0, .dx, some .dx, 0, 0, .x2⟩), .i (.shl .r11 .r11 3), .i (.add .ax .ax (.r .r11)), .i (.add .bx .bx (.r .di)), .i (.mov .f1 (.r .bx)),
      .i (.mov .r11 (.r .bx)), .i (.sub .r11 .r11 (.r .di)), .i (.mov .f2 (.r .r11)), .i (.neg .r11 .r11), .i (.add .r11 .r11 (.r .r9)),
      .i (.mov .f3 (.r .r11))]
  | .arm64 => [.i (.ld 8 .dx ⟨.k0, .r10, none, 24, 0, .x1⟩), .i (.ld 8 .bx ⟨.k0, .r10, none, 32, 0, .x1⟩), .i (.ld 8 .si ⟨.k0, .r10, none, 80, 0, .x1⟩),
      .i (.ld 8 .di ⟨.k0, .r10, none, 104, 0, .x1⟩), .i (.ld 8 .r8 ⟨.k0, .r10, none, 120, 0, .x1⟩), .i (.ld 8 .r9 ⟨.k0, .r10, none, 56, 0, .x1⟩),
      .i (.ld 8 .r10 ⟨.k0, .r10, none, 64, 0, .x1⟩), .i (.add .r9 .r9 (.r .r10)), .i (.adds .r11 .dx .dx 1), .i (.shl .r11 .r11 3),
      .i (.add .ax .ax (.r .r11)), .i (.add .bx .bx (.r .di)), .i (.mov .f0 (.r .bx)), .i (.sub .f3 .bx (.r .di)), .i (.mov .f2 (.r .f3)), .i (.neg .f3 .f3),
      .i (.add .f3 .f3 (.r .r9))]
theorem off_eq (a : Arch) (z : Slack) : code a z .prefetch_off = loads a ++ hnt a (24 * 0) (inp 0) (skp 0) := by cases a <;> cases z <;> rfl
/-- Where the first block has the end of the sequences that get hints. -/
def rd0 : Arch → R | .amd64 => .dx | .arm64 => .f1

/-- All hints before the loop. -/
theorem hints_ok (G : Fx W cnt H) {i T p : Nat} (hi : i ≤ cnt) (go : ∀ s', Lp W M a cnt H win i T p s' → s'.mem .k2 = M .k2 → Run (code a z) W Q (code a z .main_loop) s') :
    ∀ n k s, n + k = 7 → Lp W M a cnt H win i T p s → s.mem .k2 = M .k2 → Run (code a z) W Q (code a z (skp k)) s := by
  intro n
  induction n with
  | zero =>
    intro k s hk I m
    obtain rfl : k = 7 := by omega
    rw [skp7_eq]; exact .jmp (go s I m)
  | succ n ih =>
    intro k s hk I m
    rw [skp_eq a z k (by omega)]
    exact I.hint G (by omega) hi fun s' b e => ih (k + 1) s' (by omega) (I.same b) (e.trans m)

theorem entry_ok (G : Fx W cnt H) (hw : win < 9223372036854775808) {T : Nat} (C : Ctx W M cnt H win T) (hc : cnt < 9223372036854775808) {l0 o : List Asm.Byte}
    (K : Can W M z H 0 cnt T (W.base .k4) l0) (V : Is (view (M .k3) (W.base .k3) H (M .k2) (W.base .k2)) o) (hl : o.length = H + T) (m : ∀ k, s.mem k = M k)
    (go : ∀ u, Res W M cnt H T l0 (exec win (sqs W M 0 cnt) l0 o) u → Q u) : Run (code a z) W Q (code a z .entry) s := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := C
  have h0 := G.hi .k0; have h1 := G.hi .k1; have h2 := G.hi .k2; have h3 := G.hi .k3; have h4 := G.hi .k4; have l0' := G.l0; have l1 := G.l1; have l3 := G.l3; have a0 := G.a0
  have c5 := K.o; have m0 := m .k0
  -- No sequences.
  have empty : ∀ s', cnt = 0 → (∀ k, s'.mem k = M k) → Run (code a z) W Q (code a z .empty_seqs) s' := by
    intro s' hc m
    have fin : ∀ u : St, u.rt = 1 → (∀ k, u.mem k = s'.mem k) → Q u := by
      refine fun u r mu => go u ?_
      subst hc
      refine ⟨fun i _ => by rw [mu, m], fun i _ => by rw [mu, m], r, by rw [mu, m]; exact e3, T, 0, by rw [mu, m]; exact e8, by rw [mu, m]; exact e9, hl, by rw [mu, m]; exact V, ⟨rfl, Nat.zero_le _⟩, by omega⟩
    rw [show code a z .empty_seqs = match a with | .amd64 => [.i (.retb (.i 1)), .ret] | .arm64 => [.i (.mov .t2 (.i 1)), .i (.retb (.r .t2)), .ret] by cases a <;> cases z <;> rfl]
    clear go
    cases a
    · exact Run.res trivial rfl fun t e _ em => .ret (fin t e em)
    · dsimp only
      y1 []
      exact Run.res trivial rfl fun t e _ em => .ret (fin t (by simpa only [St.src, St.get_same] using e) fun k => (em k).trans (St.mem_set ..))
  have rest : ∀ s' e, s'.get .cx = cnt → s'.get .ax = W.base .k1 → s'.get .r10 = W.base .k0 → s'.get (rd0 a) = e → e = W.base .k1 ∨ e = W.base .k1 + 24 * cnt → 0 < cnt →
      (∀ k, s'.mem k = M k) → Run (code a z) W Q (code a z .prefetch_off) s' := by
    intro s' e f1 f2 f3 f4 he hc m
    have key : ∀ t, Lp W M a cnt H win 0 T (W.base .k4) t → t.mem .k2 = M .k2 → Run (code a z) W Q (hnt a (24 * 0) (inp 0) (skp 0)) t := by
      intro t I mt
      refine I.hint G (by decide) (by omega) fun t' b e => hints_ok G (by omega) (fun t2 I2 m2 => ?_) 7 0 t' rfl (I.same b) (e.trans mt)
      obtain ⟨n, rfl⟩ : ∃ n, cnt = n + 1 := ⟨cnt - 1, by omega⟩
      exact loop_ok G hw e7 n 0 T _ l0 o t2 I2 (by omega) K (by rw [m2]; exact V) hl ⟨by simp, by simp⟩ (Nat.le_refl _) (fun _ _ => by rw [m2]) go
    have m0 := m .k0
    clear go empty
    rw [off_eq]
    generalize hnt a (24 * 0) (inp 0) (skp 0) = h0 at key ⊢
    cases a <;> dsimp only [rd0] at f4 <;> simp only [loads, List.cons_append, List.nil_append] <;>
    · repeat y1 [f1, f2, f3, f4, m0, e1, e2, e3, e4, e5, e6, e7, e8, e10]
      refine key _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k _ => ?_⟩ ?_ <;> rd [f1, f2, f3, f4, m, re]
      all_goals first | exact he | omega
  have f := G.w0
  clear go
  rw [show code a z .entry = [.i (.arg .r10 0), .i (.ld 8 .cx ⟨.k0, .r10, none, 8, 0, .x1⟩), .i (.tst .cx), .jcc .e .empty_seqs, .i (.ld 8 .ax ⟨.k0, .r10, none, 0, 0, .x1⟩),
    .i (.mov (rd0 a) (.r .ax)), .i (.ld 1 .r11 ⟨.k0, .r10, none, 128, 0, .x1⟩), .i (.tst .r11), .jcc .e .prefetch_off] ++ (match a with
      | .amd64 => [.i (.lea .dx ⟨.k0, .cx, some .cx, 0, 0, .x2⟩), .i (.shl .dx .dx 3), .i (.add .dx .dx (.r .ax)), .jmp .prefetch_off]
      | .arm64 => [.i (.adds .f1 .cx .cx 1), .i (.shl .f1 .f1 3), .i (.add .f1 .f1 (.r .ax)), .jmp .prefetch_off]) by cases a <;> cases z <;> rfl]
  cases a <;> simp only [rd0, List.cons_append, List.nil_append] at rest ⊢ <;>
  · iterate 3 y1 [a0, m0, e2]
    refine Run.br (decide (cnt = 0)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => ?_
    · refine empty _ (of_decide_eq_true h) fun k => ?_
      rd [m]
    · have h := of_decide_eq_false h
      iterate 4 y1 [a0, m0, e1, e2]
      refine Run.br _ (by simp only [holds, St.fls]; rfl) (fun _ => ?_) fun _ => ?_
      · refine rest _ (W.base .k1) ?_ ?_ ?_ ?_ (.inl rfl) (by omega) fun k => ?_ <;> rd [m]
      · iterate 3 y1 [a0, m0, e1, e2]
        refine .jmp (rest _ (W.base .k1 + 24 * cnt) ?_ ?_ ?_ ?_ (.inr rfl) (by omega) fun k => ?_) <;> rd [m] <;> omega
end Zstd.Exe
