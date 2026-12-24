import Zstd.Exe.Pieces
/-! A sequence, the loop over them, and the end of the function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Exe
open Zstd.Asm Zstd.Copy
open Zstd.Seq (Seq exec)
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

/-- What is where, for `cnt` sequences and `H` bytes before the output. -/
structure Fx (W : World) (cnt H : Nat) : Prop where
  l0 : W.len .k0 = 136
  l1 : W.len .k1 = 24 * cnt
  l3 : W.len .k3 = H
  w0 : W.wr .k0 = true
  w2 : W.wr .k2 = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
  a0 : W.arg 0 = W.base .k0
/-- Sequence `i` in memory. -/
def sq (W : World) (M : K → Nat → Asm.Byte) (i : Nat) : Seq := ⟨le (M .k1) (W.base .k1 + 24 * i) 8, le (M .k1) (W.base .k1 + 24 * i + 8) 8, le (M .k1) (W.base .k1 + 24 * i + 16) 8⟩
def sqs (W : World) (M : K → Nat → Asm.Byte) (i n : Nat) : List Seq := (List.range' i n).map (sq W M)
theorem sqs_succ (W M i n) : sqs W M i (n + 1) = sq W M i :: sqs W M (i + 1) n := by simp [sqs, List.range'_succ]
/-- How many literals sequences take, and how many bytes they make. -/
def nl (l : List Seq) : Nat := (l.map fun e => e.ll).sum
def nb (l : List Seq) : Nat := (l.map fun e => e.ll + e.ml).sum
theorem nl_cons (e : Seq) (l) : nl (e :: l) = e.ll + nl l := by simp [nl]
theorem nb_cons (e : Seq) (l) : nb (e :: l) = e.ll + e.ml + nb l := by simp [nb]

/-- What is left, if the format gives `y`. The output had `T0` bytes before, and the literals were `l0`. -/
structure Res (W : World) (M : K → Nat → Asm.Byte) (cnt H T0 : Nat) (l0 : List Asm.Byte) (y : Option (List Asm.Byte × List Asm.Byte)) (u : St) : Prop where
  m0 : ∀ i, i < W.base .k0 + 24 ∨ (W.base .k0 + 32 ≤ i ∧ i < W.base .k0 + 104) ∨ W.base .k0 + 120 ≤ i → u.mem .k0 i = M .k0 i
  old : ∀ i, i < T0 → u.mem .k2 (W.base .k2 + i) = M .k2 (W.base .k2 + i)
  res : match y with
    | none => u.rt = 0 ∧ le (u.mem .k0) (W.base .k0 + 24) 8 < cnt
    | some (l, o) => u.rt = 1 ∧ le (u.mem .k0) (W.base .k0 + 24) 8 = cnt ∧ ∃ T P, le (u.mem .k0) (W.base .k0 + 104) 8 = T ∧ le (u.mem .k0) (W.base .k0 + 112) 8 = P ∧
        o.length = H + T ∧ Is (view (M .k3) (W.base .k3) H (u.mem .k2) (W.base .k2)) o ∧ (l = l0.drop P ∧ P ≤ l0.length) ∧ T ≤ W.len .k2

variable {W : World} {M : K → Nat → Asm.Byte} {Q : St → Prop} {s : St} {a : Arch} {z : Slack} {cnt H win : Nat}

/-- The code that returns, with `r`. -/
theorem fin_ok (G : Fx W cnt H) {r i T p : Nat} (hr : r < 256) (hi : i < W64) (hT : T < W64) (hx : s.get .dx = i) (ht : s.get .di = T) (hp : s.get .si = p)
    (m0 : s.mem .k0 = M .k0) (pl : le (M .k0) (W.base .k0 + 80) 8 = W.base .k4) (p1 : W.base .k4 ≤ p) (p2 : p < W64)
    (go : ∀ u, u.rt = r → u.mem .k2 = s.mem .k2 → (∀ i, i < W.base .k0 + 24 ∨ (W.base .k0 + 32 ≤ i ∧ i < W.base .k0 + 104) ∨ W.base .k0 + 120 ≤ i → u.mem .k0 i = M .k0 i) →
      le (u.mem .k0) (W.base .k0 + 24) 8 = i → le (u.mem .k0) (W.base .k0 + 104) 8 = T → le (u.mem .k0) (W.base .k0 + 112) 8 = p - W.base .k4 → Q u) :
    Run (code a z) W Q (fin a r) s := by
  have h0 := G.hi .k0; have l0 := G.l0; have w0 := G.w0; have a0 := G.a0
  have key : ∀ u : St, u.rt = r → u.mem .k2 = s.mem .k2 → u.mem .k0 = put (put (put (M .k0) (W.base .k0 + 24) 8 (byteOf i)) (W.base .k0 + 104) 8 (byteOf T)) (W.base .k0 + 112) 8
      (byteOf (p - W.base .k4)) → Q u := by
    intro u e1 e2 e3
    refine go u e1 e2 (fun j hj => ?_) ?_ ?_ ?_ <;> rw [e3]
    · simp only [put]; repeat rw [ite_eq_right (by omega)]
    · rw [le_put_ne (by omega), le_put_ne (by omega)]; exact le_put hi
    · rw [le_put_ne (by omega)]; exact le_put hT
    · exact le_put (by omega)
  have pl' : le (put (put (M .k0) (W.base .k0 + 24) 8 (byteOf i)) (W.base .k0 + 104) 8 (byteOf T)) (W.base .k0 + 80) 8 = W.base .k4 := by
    rw [le_put_ne (by omega), le_put_ne (by omega)]; exact pl
  have sub : (((p : Int) - (W.base .k4 : Nat)) % W64).toNat = p - W.base .k4 := by omega
  clear go
  cases a <;> simp only [fin]
  · refine Run.res trivial rfl fun t e er em => ?_
    have hx := (er _).trans hx; have ht := (er _).trans ht; have hp := (er _).trans hp; have m0 := (em _).trans m0; have m2 := em .k2
    simp only [St.src, Nat.mod_eq_of_lt hr] at e
    repeat y1 [hx, ht, hp, a0, m0, pl', sub]
    refine .ret (key _ ?_ ?_ ?_) <;> rd [e, m0, m2]
  · y1 []
    refine Run.res trivial rfl fun t e er em => ?_
    have hx := (er _).trans ((St.get_ne _ _ (by decide)).trans hx); have ht := (er _).trans ((St.get_ne _ _ (by decide)).trans ht)
    have hp := (er _).trans ((St.get_ne _ _ (by decide)).trans hp); have m0 := (em _).trans ((St.mem_set ..).trans m0); have m2 := (em .k2).trans (St.mem_set ..)
    simp only [St.src, St.get_same, Nat.mod_eq_of_lt hr] at e
    repeat y1 [hx, ht, hp, a0, m0, pl', sub]
    refine .ret (key _ ?_ ?_ ?_) <;> rd [e, m0, m2]

/-- Between two sequences: `n` are left, of which `i` is the first. `T` bytes of the output are there, and the next literal is at `p`. -/
structure Lp (W : World) (M : K → Nat → Asm.Byte) (a : Arch) (cnt H win i T p : Nat) (s : St) : Prop where
  ax : s.get .ax = W.base .k1 + 24 * i
  cx : s.get .cx = cnt
  dx : s.get .dx = i
  q : s.get .bx = W.base .k2 + T
  T : s.get .di = T
  p : s.get .si = p
  w : s.get .r8 = win
  z : s.get .r9 = W.base .k3 + H
  h : s.get .r10 = H
  /-- All sequences get hints, or none does. -/
  e : s.get (re a) = W.base .k1 ∨ s.get (re a) = W.base .k1 + 24 * cnt
  m : ∀ k, k ≠ .k2 → s.mem k = M k
/-- What the pieces may change. -/
def cl (a : Arch) : List R := [.r11, .r12, .r13, .r14, .r15, .t3, .bp, .v0, .v1, .t1, .t2] ++ hcl a
theorem Lp.same {i T p : Nat} (I : Lp W M a cnt H win i T p s) {s' : St} (b : But (cl a) .k2 s s') : Lp W M a cnt H win i T p s' := by
  have f : ∀ r, r ∈ [.ax, .cx, .dx, .bx, .di, .si, .r8, .r9, .r10, re a] → s'.get r = s.get r := fun r h => b.r r (by cases a <;> revert r <;> decide)
  exact ⟨(f _ (by simp)).trans I.ax, (f _ (by simp)).trans I.cx, (f _ (by simp)).trans I.dx, (f _ (by simp)).trans I.q, (f _ (by simp)).trans I.T, (f _ (by simp)).trans I.p,
    (f _ (by simp)).trans I.w, (f _ (by simp)).trans I.z, (f _ (by simp)).trans I.h, by rw [f _ (by simp)]; exact I.e, fun k h => (b.m k h).trans (I.m k h)⟩

/-- The hint for the sequence `k` ahead. -/
theorem Lp.hint (G : Fx W cnt H) {i T p k : Nat} (I : Lp W M a cnt H win i T p s) (hk : k < 9) (hi : i ≤ cnt)
    (go : ∀ s', But (cl a) .k2 s s' → s'.mem .k2 = s.mem .k2 → Run (code a z) W Q (code a z (skp k)) s') : Run (code a z) W Q (hnt a (24 * k) (inp k) (skp k)) s := by
  have h1 := G.hi .k1; have l1 := G.l1; have e := I.e
  refine hnt_ok (inp_eq a z k hk) I.ax rfl (by omega) (fun h => ?_) h1 (by omega) fun s' b m => go s' (b.mono fun r h => List.mem_append_right _ h) m
  rcases e with e | e <;> rw [e] at h <;> omega

/-- What holds of all sequences, of which `n` are left, and `l` of the literals. -/
structure Can (W : World) (M : K → Nat → Asm.Byte) (z : Slack) (H i n T p : Nat) (l : List Asm.Byte) : Prop where
  sq : ∀ j, i ≤ j → j < i + n → 3 ≤ (Exe.sq W M j).ml ∧ 1 ≤ (Exe.sq W M j).off ∧ (Exe.sq W M j).off < 9223372036854775808
  nl : Exe.nl (sqs W M i n) ≤ l.length
  p1 : W.base .k4 ≤ p
  p2 : p + l.length + z.n ≤ W.base .k4 + W.len .k4
  o : T + nb (sqs W M i n) + z.n ≤ W.len .k2
  lit : ∀ j, j < l.length → l.getD j 0 = M .k4 (p + j)

theorem step_ok (G : Fx W cnt H) (hw : win < 9223372036854775808) {i T p n : Nat} {l o : List Asm.Byte} (I : Lp W M a cnt H win i T p s) (hi : i + (n + 1) = cnt)
    (C : Can W M z H i (n + 1) T p l) (V : Is (view (M .k3) (W.base .k3) H (s.mem .k2) (W.base .k2)) o) (hl : o.length = H + T)
    (bad : exec win (sqs W M i (n + 1)) l o = none → ∀ s', s'.get .dx = i → s'.get .di = T + (sq W M i).ll → s'.get .si = p + (sq W M i).ll → s'.mem .k0 = M .k0 →
      (∀ j, j < T → s'.mem .k2 (W.base .k2 + j) = s.mem .k2 (W.base .k2 + j)) → Run (code a z) W Q (code a z .error_match_off_too_big) s')
    (go : ∀ l' o', exec win (sqs W M i (n + 1)) l o = exec win (sqs W M (i + 1) n) l' o' → ∀ s' T' p', Lp W M a cnt H win (i + 1) T' p' s' → Can W M z H (i + 1) n T' p' l' →
      Is (view (M .k3) (W.base .k3) H (s'.mem .k2) (W.base .k2)) o' → o'.length = H + T' → (∃ k, l' = l.drop k ∧ p' = p + k ∧ k ≤ l.length) → T ≤ T' →
      (∀ j, j < T → s'.mem .k2 (W.base .k2 + j) = s.mem .k2 (W.base .k2 + j)) →
      (n ≠ 0 → Run (code a z) W Q (code a z .main_loop) s') ∧ (n = 0 → Run (code a z) W Q (code a z .loop_finished) s')) :
    Run (code a z) W Q (code a z .main_loop) s := by
  have h1 := G.hi .k1; have h2 := G.hi .k2; have h3 := G.hi .k3; have h4 := G.hi .k4; have l1 := G.l1; have l3 := G.l3
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := C
  rw [sqs_succ] at c2 c5 bad go
  rw [nl_cons] at c2; rw [nb_cons] at c5
  obtain ⟨m3, o1, o2⟩ := c1 i (Nat.le_refl _) (by omega)
  generalize hs : sq W M i = e at c2 c5 bad go m3 o1 o2
  obtain ⟨ll, ml, off⟩ := e
  have hs' := hs
  simp only [sq, Seq.Seq.mk.injEq] at hs'
  obtain ⟨d1, d2, d3⟩ := hs'
  dsimp only at c2 c5 bad go m3 o1 o2
  rw [main_eq]
  refine I.hint G (by decide) (by omega) fun s1 b1 e1 => ?_
  have I1 := I.same b1
  rw [skp8_eq]
  have m1 := I1.m .k1 (by decide)
  have x1 := I1.ax
  iterate 3 y1 [x1, m1, d1, d2, d3]
  simp only [d2]
  refine seq_ok (H := H) (win := win) (T := T) (ll := ll) (ml := ml) (off := off) (p := p) (blocks a z) ⟨by show H ≤ W.len .k3; omega, by show _ ≤ W.len .k2; omega, G.w2, G.hi⟩
    c3 (by show _ ≤ W.base .k4 + W.len .k4; omega) m3 o1 o2 hw ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun h s2 b f1 f2 f3 => ?_) fun h s2 b f0 f1 f2 f3 f4 => ?_
  · show St.get _ .bx = W.base .k2 + T; rd [I1.q]
  · show St.get _ .di = T; rd [I1.T]
  · show St.get _ .si = p; rd [I1.p]
  · show St.get _ .r11 = ll; rd []
  · show St.get _ .r13 = ml; rd []
  · show St.get _ .r12 = off; rd []
  · show St.get _ .r10 = H; rd [I1.h]
  · show St.get _ .r9 = W.base .k3 + H; rd [I1.z]
  · show St.get _ .r8 = win; rd [I1.w]
  all_goals
    have b' : But (cl a) .k2 s1 (((s1.set .r11 ll).set .r12 off).set .r13 ml) := by bt [cl, List.cons_append]
    have fr : ∀ r, r ∈ [.ax, .cx, .dx, .r8, .r9, .r10, re a] → s2.get r = s1.get r := fun r h => (b.r r (by cases a <;> revert r <;> decide)).trans (b'.r r (by cases a <;> revert r <;> decide))
    have fm : ∀ k, k ≠ .k2 → s2.mem k = M k := fun k h => (b.m k h).trans ((b'.m k h).trans (I1.m k h))
  · refine bad ?_ s2 ((fr _ (by simp)).trans I1.dx) f1 f2 (fm _ (by decide)) fun j hj => ?_
    · simp only [exec]; exact ite_eq_left (by omega)
    · refine (f3 (W.base .k2 + j) (Nat.add_lt_add_left hj _)).trans ?_
      rw [show St.mem _ (ko .exe) = s1.mem .k2 by show St.mem _ .k2 = _; rd [], e1]
  · have old : ∀ (o l : List Asm.Byte), Is (view (M .k3) (W.base .k3) H (s.mem .k2) (W.base .k2)) o → o.length = H + T → ll ≤ l.length → (∀ j, j < ll → l.getD j 0 = M .k4 (p + j)) →
        Is (view (M .k3) (W.base .k3) H (s2.mem .k2) (W.base .k2)) (Seq.copy off ml (o ++ l.take ll)) := by
      intro o l h1 h2 h3 h4
      have := f3 o l (by
        show Is (view (St.mem _ .k3) (W.base .k3) H (St.mem _ .k2) (W.base .k2)) o
        rd [I1.m .k3 (by decide), e1]; exact h1) h2 h3 fun j hj => by
          rw [h4 j hj]; show _ = St.mem _ .k4 _; rd [I1.m .k4 (by decide)]
      change Is (view (s2.mem .k3) (W.base .k3) H (s2.mem .k2) (W.base .k2)) _ at this
      rwa [fm .k3 (by decide)] at this
    have ex : exec win (⟨ll, ml, off⟩ :: sqs W M (i + 1) n) l o = exec win (sqs W M (i + 1) n) (l.drop ll) (Seq.copy off ml (o ++ l.take ll)) := by
      simp only [exec]; exact ite_eq_right (by omega)
    have pre : ∀ j, j < T → s2.mem .k2 (W.base .k2 + j) = s.mem .k2 (W.base .k2 + j) := fun j hj => by
      refine (f4 j hj).trans ?_
      rw [show St.mem _ (ko .exe) = s1.mem .k2 by show St.mem _ .k2 = _; rd [], e1]; rfl
    have dl : (l.drop ll).length = l.length - ll := List.length_drop
    have key : ∀ s', Lp W M a cnt H win (i + 1) (T + ll + ml) (p + ll) s' → s'.mem .k2 = s2.mem .k2 → _ := fun s' I' e =>
      go _ _ ex s' (T + ll + ml) (p + ll) I' ⟨fun j h h' => c1 j (by omega) (by omega), by rw [dl]; omega, by omega, by rw [dl]; omega, by omega, fun j hj => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, c6 _ (by omega)]; congr 1; omega⟩
        (by rw [e]; exact old o l V hl (by omega) fun j hj => c6 j (by omega)) (by rw [copy_len, List.length_append, List.length_take]; omega) ⟨ll, rfl, rfl, by omega⟩ (by omega)
        (fun j hj => by rw [e]; exact pre j hj)
    show Run (code a z) W Q (code a z .handle_loop) s2
    rw [nxt_eq]
    have g1 := (fr .ax (by simp)).trans I1.ax; have g2 := (fr .cx (by simp)).trans I1.cx; have g3 := (fr .dx (by simp)).trans I1.dx
    have fin : ∀ s', s'.get .ax = W.base .k1 + 24 * (i + 1) → s'.get .dx = i + 1 → But [.ax, .dx] .k2 s2 s' → s'.mem .k2 = s2.mem .k2 → Lp W M a cnt H win (i + 1) (T + ll + ml) (p + ll) s' :=
      fun s' a1 a2 b' _ => ⟨a1, (b'.r _ (by decide)).trans g2, a2, (b'.r _ (by decide)).trans (f0.trans (by show W.base .k2 + _ = _; omega)), (b'.r _ (by decide)).trans f1,
        (b'.r _ (by decide)).trans f2, (b'.r _ (by decide)).trans ((fr _ (by simp)).trans I1.w), (b'.r _ (by decide)).trans ((fr _ (by simp)).trans I1.z),
        (b'.r _ (by decide)).trans ((fr _ (by simp)).trans I1.h), by rw [b'.r _ (by cases a <;> decide), fr _ (by simp)]; exact I1.e, fun k h => (b'.m k h).trans (fm k h)⟩
    cases a <;> simp only [nxt] <;>
    · repeat y1 [g1, g2, g3]
      refine Run.br (decide (i + 1 < cnt)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => .jmp ?_
      · refine (key _ (fin _ ?_ ?_ (by bt []) ?_) ?_).1 (by have := of_decide_eq_true h; omega) <;> rd [] <;> omega
      · refine (key _ (fin _ ?_ ?_ (by bt []) ?_) ?_).2 (by have := of_decide_eq_false h; omega) <;> rd [] <;> omega
end Zstd.Exe
