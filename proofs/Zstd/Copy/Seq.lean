import Zstd.Copy.Match
/-! A whole sequence: its literals, and its match. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Copy
open Zstd.Asm
open Zstd.Huff (V)
set_option allowUnsafeReducibility true in
attribute [local irreducible] St.get St.set St.setm St.mem St.fls

variable {Lab : Type} {W : World} {Q : St → Prop} {code : Lab → List (Ln Lab)} {s : St} {u : U} {v : V} {z : Slack} {L : Labs Lab} {n off T H : Nat}

/-- Where a sequence is: `T` bytes behind the start of the output, with `n` more bytes to come, behind the `H` bytes that lie before it. -/
structure Geo (W : World) (u : U) (z : Slack) (H T n : Nat) : Prop where
  h : H ≤ W.len (kh u)
  o : T + n + z.n ≤ W.len (ko u)
  wr : W.wr (ko u) = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
/-- All bytes that a match may take, as one. -/
def all (W : World) (u : U) (H : Nat) (s : St) : Nat → Asm.Byte := view (s.mem (kh u)) (W.base (kh u)) H (s.mem (ko u)) (W.base (ko u))

theorem all_same {s s' : St} (h : ∀ k, k ≠ ko u → s'.mem k = s.mem k) : all W u H s' = view (s.mem (kh u)) (W.base (kh u)) H (s'.mem (ko u)) (W.base (ko u)) := by
  unfold all; rw [h _ (kos u).2.2.2]

theorem match_ok (X : Blocks code u v z L) (G : Geo W u z H T n) (n3 : 3 ≤ n) (o1 : 1 ≤ off) (o2 : off ≤ H + T) (hq : s.get (rq u v) = W.base (ko u) + T) (hn : s.get (nm u v) = n)
    (ho : s.get (no u v) = off) (hT : s.get (ro u v) = T) (hz : s.get (rz u v) = W.base (kh u) + H)
    (go : ∀ s', But (clr u v) (ko u) s s' → s'.get (rq u v) = W.base (ko u) + (T + n) → s'.get (ro u v) = T + n → s'.get (rl u v) = s.get (rl u v) →
      Mat (all W u H s) (all W u H s') (H + T) off n → Run code W Q (code L.done) s') : Run code W Q (spl u v L) s := by
  obtain ⟨g1, g2, wr, hi⟩ := G
  have h1 := hi (kh u); have h2 := hi (ko u); have K := kos u
  -- The match begins in the output.
  have same : off ≤ T → ∀ s', But (clr u v) (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → s'.get (rq u v) = W.base (ko u) + T → s'.get (nm u v) = n → s'.get (no u v) = off →
      s'.get (ro u v) = T → s'.get (rl u v) = s.get (rl u v) → Run code W Q (code L.same) s' := by
    intro l s' b m e1 e2 e3 e4 e5
    refine same_ok (a := W.base (ko u) + T - off) X ⟨by omega, by omega, by omega, wr, h2⟩ (by omega) o1 e1 e2 e3 e4 (by omega) fun t b' f1 f2 f3 c => ?_
    refine go t (b.trans b') (by omega) f2 (f3.trans e5) ?_
    rw [all_same (b.trans b').m, all]; rw [m] at c; exact mat_out l c
  -- It lies before it.
  have whole : ∀ V, off = T + V → n ≤ V → ∀ s', But (clr u v) (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → s'.get .r14 = W.base (kh u) + H - V → s'.get (rq u v) = W.base (ko u) + T →
      s'.get (nm u v) = n → s'.get (ro u v) = T → s'.get (rl u v) = s.get (rl u v) → Run code W Q (bgn u v .all L.l4 L.s4) s' := by
    intro V l l' s' b m e0 e1 e2 e4 e5
    refine bgn_ok .all (q := W.base (ko u) + T) ⟨show W.base (kh u) ≤ _ by omega, show _ ≤ W.base (kh u) + W.len (kh u) by omega, by omega, by omega, wr, h1, h2,
      fun e => absurd e K.2.2.2⟩ X.all (by omega) (fun _ => n3) e0 e1 e2 fun t E => ?_
    have f1 := (E.b.r _ (rs_no u v .all (ro u v) (by simp) (by simp) (.inr (by cases u <;> cases v <;> decide)))).trans e4
    have f2 := (E.b.r _ (rs_no u v .all (rl u v) (by simp) (by simp) (.inr (by cases u <;> cases v <;> decide)))).trans e5
    have f3 := (E.b.r _ (show nm u v ∉ _ by cases u <;> cases v <;> decide)).trans e2
    have b' := b.trans (E.b.mono (rs_cl u v .all))
    have M : Mat (all W u H s) (all W u H t) (H + T) off n := by
      rw [all_same b'.m, all]; refine mat_his l (by omega) l' ?_
      have c := E.cp; rw [show (rs u v .all).o = ko u from rfl, show (rs u v .all).k = kh u from rfl, m, b.m _ K.2.2.2] at c; exact c
    have eq := E.eq; change t.get (rq u v) = _ at eq
    clear same E e0 e1 e2 e4 e5
    have D := regs u v
    sp D
    have key : ∀ t', But (clr u v) (ko u) t t' → t'.mem (ko u) = t.mem (ko u) → t'.get (rq u v) = t.get (rq u v) → t'.get (ro u v) = T + n → t'.get (rl u v) = t.get (rl u v) →
        Run code W Q (code L.done) t' := fun t' b2 m' d1 d2 d3 =>
      go t' (b'.trans b2) (by rw [d1, eq]; omega) d2 (d3.trans f2) (by rw [all_same b2.m, m']; exact M)
    rw [X.end4]
    y1 [D, f1, f3]
    cases u with
    | exe => refine key _ (by bt [clr]) ?_ ?_ ?_ ?_ <;> rd [D]
    | sync => refine .jmp (key _ (by bt [clr]) ?_ ?_ ?_ ?_) <;> rd [D]
  -- It begins there, and ends in the output.
  have part : ∀ V, off = T + V → 1 ≤ V → V < n → ∀ s', But (clr u v) (ko u) s s' → s'.mem (ko u) = s.mem (ko u) → s'.get .r14 = W.base (kh u) + H - V → s'.get (rq u v) = W.base (ko u) + T →
      s'.get (nm u v) = n → s'.get (rx u v) = V → s'.get (no u v) = off → s'.get (ro u v) = T → s'.get (rl u v) = s.get (rl u v) → Run code W Q (code L.part) s' := by
    intro V l v1 l' s' b m e0 e1 e2 e3 e6 e4 e5
    rw [X.bgn5]
    refine bgn_ok .part (q := W.base (ko u) + T) ⟨show W.base (kh u) ≤ _ by omega, show _ ≤ W.base (kh u) + W.len (kh u) by omega, by omega, by omega, wr, h1, h2,
      fun e => absurd e K.2.2.2⟩ X.part v1 (fun e => by cases e) e0 e1 e3 fun t E => ?_
    have f1 := (E.b.r _ (rs_no u v .part (ro u v) (by simp) (by simp) (.inl rfl))).trans e4
    have f2 := (E.b.r _ (rs_no u v .part (rl u v) (by simp) (by simp) (.inl rfl))).trans e5
    have f3 := (E.b.r _ (rs_no u v .part (no u v) (by simp) (by simp) (.inl rfl))).trans e6
    have f4 := (E.b.r _ (show nm u v ∉ _ by cases u <;> cases v <;> decide)).trans e2
    have f5 := (E.b.r _ (show rx u v ∉ _ by cases u <;> cases v <;> decide)).trans e3
    have b' := b.trans (E.b.mono (rs_cl u v .part))
    have M : Mat (all W u H s) (all W u H t) (H + T) off V := by
      rw [all_same b'.m, all]; refine mat_his l (by omega) (Nat.le_refl _) ?_
      have c := E.cp; rw [show (rs u v .part).o = ko u from rfl, show (rs u v .part).k = kh u from rfl, m, b.m _ K.2.2.2] at c; exact c
    have eq := E.eq; change t.get (rq u v) = _ at eq
    clear same whole E e0 e1 e2 e4 e5
    have D := regs u v
    sp D
    have key : ∀ t', But (clr u v) (ko u) t t' → t'.mem (ko u) = t.mem (ko u) → t'.get (rq u v) = t.get (rq u v) → t'.get (ro u v) = T + V → t'.get (rl u v) = t.get (rl u v) →
        t'.get (no u v) = t.get (no u v) → t'.get (nm u v) = n - V → Run code W Q (code L.same) t' := by
      intro t' b2 m' d1 d2 d3 d4 d5
      refine same_ok (a := W.base (ko u) + (T + V) - off) (q := W.base (ko u) + (T + V)) X ⟨by omega, by omega, by omega, wr, h2⟩ (by omega) o1 (by rw [d1, eq]; omega) d5 (d4.trans f3)
        d2 (by omega) fun w b3 g1 g2 g3 c => ?_
      refine go w (b'.trans (b2.trans b3)) (by omega) (by omega) (g3.trans (d3.trans f2)) ?_
      have M2 : Mat (all W u H t) (all W u H w) (H + (T + V)) off (n - V) := by
        rw [all_same (b2.trans b3).m, all]; rw [m'] at c; exact mat_out (by omega) c
      have := M.trans (by rw [show H + T + V = H + (T + V) by omega]; exact M2) o1
      rwa [show V + (n - V) = n by omega] at this
    rw [X.end5]
    iterate 2 y1 [D, f1, f4, f5]
    refine .jmp (key _ (by bt [clr]) ?_ ?_ ?_ ?_ ?_ ?_) <;> rd [D, f1, f4, f5]
  clear go X
  have sg : ∀ x : Nat, x < 9223372036854775808 → ((some (slt n x) : Option Bool).bind fun l => Option.map (fun z => !(l || z)) (some (decide (n = x)))) = some (decide (x < n)) :=
    fun x hx => by rw [slt_nn (by omega) hx]; exact ja_iff
  have be : (some (decide (off < T)) : Option Bool).bind (fun c => Option.map (fun z => c || z) (some (decide (off = T)))) = some (decide (off ≤ T)) := by
    refine congrArg some ?_
    show (decide _ || decide _) = _
    rw [← Bool.decide_or]; exact decide_eq_decide.mpr (by omega)
  cases u <;> cases v <;> simp only [spl, rx, ro, nm, no, List.cons_append, List.nil_append] <;> dsimp only [rq, ro, no, nm, rl, rz, rx] at hq hn ho hT hz same whole part <;>
  · repeat y1 [hq, hn, ho, hT]
    refine Run.br (decide (off ≤ T)) (by simp only [holds, St.fls]; exact be) (fun h => ?_) fun h => ?_
    · refine same (of_decide_eq_true h) _ (by bt [clr, rx]) ?_ ?_ ?_ ?_ ?_ ?_ <;> rd [hq, hn, ho, hT]
    · have h := of_decide_eq_false h
      repeat y1 [hq, hn, ho, hT, hz]
      refine Run.br (decide (off - T < n)) (by simp only [holds, St.fls]; exact sg _ (by omega)) (fun h' => ?_) fun h' => ?_
      · refine part (off - T) (by omega) (by omega) (of_decide_eq_true h') _ (by bt [clr, rx]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rd [hq, hn, ho, hT, hz]
      · refine whole (off - T) (by omega) (Nat.le_of_not_lt (of_decide_eq_false h')) _ (by bt [clr, rx]) ?_ ?_ ?_ ?_ ?_ ?_ <;> rd [hq, hn, ho, hT, hz]

/-! ### With its literals -/
/-- What the registers hold before a sequence of `ll` literals and a match of `ml` bytes from `off` back: `T` bytes of the output are there. -/
structure At (W : World) (u : U) (v : V) (H win T p ll ml off : Nat) (s : St) : Prop where
  q : s.get (rq u v) = W.base (ko u) + T
  T : s.get (ro u v) = T
  p : s.get (rl u v) = p
  l : s.get (nl u v) = ll
  m : s.get (nm u v) = ml
  o : s.get (no u v) = off
  h : s.get (rh u v) = H
  z : s.get (rz u v) = W.base (kh u) + H
  w : s.get (rw' u v) = win

theorem seq_ok (X : Blocks code u v z L) {ll ml p win : Nat} (G : Geo W u z H T (ll + ml)) (P1 : W.base (kl u) ≤ p) (P2 : p + ll + z.n ≤ W.base (kl u) + W.len (kl u))
    (m3 : 3 ≤ ml) (o1 : 1 ≤ off) (o2 : off < 9223372036854775808) (w2 : win < 9223372036854775808) (R : At W u v H win T p ll ml off s)
    (bad : win < off ∨ H + T + ll < off → ∀ s', But (clr u v) (ko u) s s' → s'.get (ro u v) = T + ll → s'.get (rl u v) = p + ll →
      (∀ i, i < W.base (ko u) + T → s'.mem (ko u) i = s.mem (ko u) i) → Run code W Q (code L.bad) s')
    (go : ¬ (win < off ∨ H + T + ll < off) → ∀ s', But (clr u v) (ko u) s s' → s'.get (rq u v) = W.base (ko u) + (T + ll + ml) → s'.get (ro u v) = T + ll + ml →
      s'.get (rl u v) = p + ll → (∀ (o l : List Asm.Byte), Is (all W u H s) o → o.length = H + T → ll ≤ l.length → (∀ j, j < ll → l.getD j 0 = s.mem (kl u) (p + j)) →
        Is (all W u H s') (Seq.copy off ml (o ++ l.take ll))) → (∀ i, i < T → s'.mem (ko u) (W.base (ko u) + i) = s.mem (ko u) (W.base (ko u) + i)) → Run code W Q (code L.done) s') : Run code W Q (lits u v L z) s := by
  obtain ⟨hq, hT, hp, hl, hm, ho, hH, hz, hw⟩ := R
  obtain ⟨g1, g2, wr, hi⟩ := G
  have h1 := hi (kh u); have h2 := hi (ko u); have h3 := hi (kl u); have K := kos u
  have D := regs u v
  sp D
  have F := fix_no u v
  -- After the literals.
  have mid : ∀ s', But (clr u v) (ko u) s s' → s'.get (rq u v) = W.base (ko u) + (T + ll) → s'.get (ro u v) = T + ll → s'.get (rl u v) = p + ll → s'.get (nm u v) = ml →
      s'.get (no u v) = off → Cp (s.mem (ko u)) (s'.mem (ko u)) (W.base (ko u) + T) ll (fun j => s.mem (kl u) (p + j)) → Run code W Q (rng u v L ++ spl u v L) s' := by
    intro s' b e1 e2 e3 e4 e5 c
    refine rng_ok (H := H) (w := win) e2 e5 ((b.r _ (F _ (by simp))).trans hH) ((b.r _ (F _ (by simp))).trans hw) (by omega) o2 w2 (fun h t b' m => ?_) fun h h' t b' m => ?_
    · have b2 := b'.mono (cl' := clr u v) (by simp [clr])
      exact bad (h.symm.imp id (by omega)) t (b.trans b2) ((b'.r _ (by simp [D])).trans e2) ((b'.r _ (by simp [D])).trans e3) fun i hi => by rw [m]; exact c.old i hi
    · have b2 := b'.mono (cl' := clr u v) (by simp [clr])
      refine match_ok X ⟨g1, by omega, wr, hi⟩ m3 o1 (by omega) ((b'.r _ (by simp [D])).trans e1) ((b'.r _ (by simp [D])).trans e4) ?_ ((b'.r _ (by simp [D])).trans e2)
        (((b.trans b2).r _ (F _ (by simp))).trans hz) fun w b3 f1 f2 f3 M => ?_
      · exact (b'.r _ (by simp [D])).trans e5
      · refine go (by omega) w (b.trans (b2.trans b3)) (by omega) (by omega) (f3.trans ((b'.r _ (by simp [D])).trans e3)) (fun o l i1 i2 i3 i4 => ?_) fun i hi => ?_
        rotate_left
        · have := M.old (H + i) (by omega)
          rw [all_same b3.m, all, view_at, view_at, m] at this
          exact this.trans (c.old _ (by omega))
        have len : (o ++ l.take ll).length = H + (T + ll) := by rw [List.length_append, List.length_take, i2]; omega
        rw [← len] at M
        refine M.is ?_ o1 (by omega)
        have e : all W u H t = view (s.mem (kh u)) (W.base (kh u)) H (s'.mem (ko u)) (W.base (ko u)) := by rw [all_same (b.trans b2).m, m]
        rw [e]
        refine (i1.old fun i hi => ?_).append fun j hj => ?_
        · exact view_old (t := T) c.old i (by omega)
        · rw [List.length_take] at hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, i4 j (by omega), i2]
          simp only [view]; rw [ite_eq_right (by omega), show W.base (ko u) + (H + T + j - H) = W.base (ko u) + T + j by omega]
          exact (c.new j (by omega)).symm
  clear go bad
  have R := X.rest
  cases z with
  | over =>
    simp only [Slack.n] at g2 P2
    obtain ⟨e1, e2, -⟩ := R
    refine lit1_ok e2 P1 (by omega) (by omega) (by omega) wr h3 h2 hp hq hl fun t b c => ?_
    have f := fun r h => b.r r h
    have f1 := (b.r (rq u v) (by simp [D])).trans hq; have f2 := (b.r (ro u v) (by simp [D])).trans hT; have f3 := (b.r (rl u v) (by simp [D])).trans hp
    have f4 := (b.r (nl u v) (by simp [D])).trans hl; have f5 := (b.r (nm u v) (by simp [D])).trans hm; have f6 := (b.r (no u v) (by simp [D])).trans ho
    have b' := b.mono (cl' := clr u v) (by simp [clr])
    rw [e1]
    iterate 3 y1 [D, f1, f2, f3, f4]
    refine mid _ (b'.trans (by bt [clr])) ?_ ?_ ?_ ?_ ?_ ?_ <;> rd [D, f1, f2, f3, f4, f5, f6] <;> first | exact c | omega
  | exact =>
    simp only [Slack.n] at g2 P2
    obtain ⟨e1, e2, e3, -⟩ := R
    unfold lits
    y1 [D, hl]
    refine Run.br (decide (ll = 0)) (by simp only [holds, St.fls]) (fun h => ?_) fun h => ?_
    · have h := of_decide_eq_true h
      subst h
      rw [e2]
      refine mid _ (by bt [clr]) ?_ ?_ ?_ ?_ ?_ ?_ <;> rd [D, hq, hT, hp, hl, hm, ho]
      exact .nil
    · have h := of_decide_eq_false h
      refine bgn_ok .lit (p := p) (q := W.base (ko u) + T) (n := ll) ⟨P1, by simp only [kc]; omega, by omega, by omega, wr, h3, h2, fun e => absurd e K.2.1⟩ e3 (by omega)
        (fun e => by cases e) (by rd [rp, hp]) (by rd [hq]) (by rd [rn, hl]) fun t E => ?_
      have b0 : But (clr u v) (ko u) s t := But.trans (by bt [clr]) (E.b.mono (rs_cl u v .lit))
      have f1 := E.eq; change t.get (rq u v) = _ at f1
      have f3 := E.ep; change t.get (rl u v) = _ at f3
      have f2 := (E.b.r (ro u v) (rs_no u v .lit _ (by simp) (.inr (by simp [D])) (.inr (by simp [D])))).trans (by rd [hT]; rfl)
      have f4 := (E.b.r (nl u v) (by cases u <;> cases v <;> decide)).trans (by rd [hl]; rfl)
      have f5 := (E.b.r (nm u v) (by cases u <;> cases v <;> decide)).trans (by rd [hm]; rfl)
      have f6 := (E.b.r (no u v) (by cases u <;> cases v <;> decide)).trans (by rd [ho]; rfl)
      have c : Cp (s.mem (ko u)) (t.mem (ko u)) (W.base (ko u) + T) ll fun j => s.mem (kl u) (p + j) := by
        have c := E.cp; simp only [St.fl, St.mem_fls] at c; exact c
      rw [e1]
      y1 [D, f2, f4]
      refine .jmp ?_
      rw [e2]
      refine mid _ (b0.trans (by bt [clr])) ?_ ?_ ?_ ?_ ?_ ?_ <;> rd [D, f1, f2, f3, f4, f5, f6] <;> first | exact c | omega
end Zstd.Copy
