import Zstd.Sync.End
/-! A whole sequence of `decodeSync`, and the loop over them. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Sync
open Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Huff (V)
open Zstd.Dec (Rdr Rdy uz ue tab at' Ks Okw Prev.Ok total total_cons pre fin one_eq all_succ offset_ok reads_ok)

variable {W : World} {M : K → Nat → Asm.Byte} {v : V} {k : Kind} {z : Slack} {H T0 win S0 N n c r T p L : Nat} {w : Part → Nat} {x : Prev} {l0 l o : List Asm.Byte}
  {sz lim : Part → Nat} {Q : St → Prop} {code' : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s u : St}

/-- The check for room. -/
theorem spc_ok {ll ml q e : Nat} (h1 : s.get (nl .sync v) = ll) (h2 : s.get (nm .sync v) = ml) (h3 : s.get (rq .sync v) = q) (h4 : s.get (eo v) = e)
    (b : ll + ml + q < 18446744073709551000)
    (bad : e < q + (ll + ml) + z.n → ∀ s', (∀ k, s'.mem k = s.mem k) → Run code' W Q (code' .error_not_enough_space) s')
    (go : q + (ll + ml) + z.n ≤ e → ∀ s', But [.r14] .k7 s s' → s'.mem .k7 = s.mem .k7 → Run code' W Q rest s') : Run code' W Q (spc v z ++ rest) s := by
  have key := fun s' (K : Dec.Keep [.r14] s s') (h : q + (ll + ml) + z.n ≤ e) => go h s' ⟨K.r, fun k _ => K.m k⟩ (K.m _)
  clear go
  have zn : z.n ≤ 32 := by cases z <;> decide
  subst h1 h2 h3 h4
  cases v <;> cases z <;> dsimp only [nl, nm, rq, eo, St.get, Slack.n] at * <;> simp only [spc, nl, nm, rq, eo, Slack.n, List.cons_append, List.nil_append] <;>
  · repeat x1
    xj h
    · exact bad (by omega) _ fun k => by cases k <;> rfl
    · exact key _ (by kp) (by omega)

/-- What is left, if the format gives `y` for the sequences that are to come: `T` bytes of the output are there, all bytes so far are `o`, and the literals `l` are left, of
the `l0` at first. -/
def Res (W : World) (M : K → Nat → Asm.Byte) (z : Slack) (H T0 win S0 N : Nat) (l0 : List Asm.Byte) (y : Option (List Seq × State)) (T : Nat) (l o : List Asm.Byte) (u : St) : Prop :=
  Fr W M T0 u ∧ match y with
  | none => Err u ∨ u.rt = 0 ∧ le (u.mem .k1) (W.base .k1 + 32) 8 = 0 ∧ 64 < le (u.mem .k1) (W.base .k1 + 40) 1
  | some (qs, x) => match exec win qs l o with
    | none => Err u
    | some (l', o') => if T + total qs + z.n ≤ W.len .k7 then
        ∃ c r P, Fin W N c r T0 S0 (T + total qs) P x.lits x.r u ∧ (r ≤ 64 ∧ (r < 64 ∨ c = 0)) ∧ x.p = 8 * c + 64 - r ∧ (l' = l0.drop P ∧ P ≤ l0.length) ∧ o'.length = H + (T + total qs) ∧
          Is (view (M .k9) (W.base .k9) H (u.mem .k7) (W.base .k7)) o'
      else u.rt = 5

/-- The format's result, with one more sequence in front. -/
def add (e : Seq) (y : Option (List Seq × State)) : Option (List Seq × State) := y.bind fun a => some (e :: a.1, a.2)
theorem Res.room {e : Seq} {y} (f : Fr W M T0 u) (r : u.rt = 5) (h : W.len .k7 < T + (e.ll + e.ml) + z.n) : Res W M z H T0 win S0 N l0 (add e y) T l o u := by
  have E : Err u := .inr (.inr (.inr (.inl r)))
  refine ⟨f, ?_⟩
  cases y with
  | none => exact .inl E
  | some a =>
    simp only [add, Option.bind_some, total_cons]
    split
    · exact E
    · rw [ite_eq_right (by omega)]; exact r
theorem Res.bad {e : Seq} {y} (f : Fr W M T0 u) (E : Err u) (h : l.length < e.ll ∨ e.off = 0 ∨ win < e.off ∨ o.length + e.ll < e.off) :
    Res W M z H T0 win S0 N l0 (add e y) T l o u := by
  refine ⟨f, ?_⟩
  cases y with
  | none => exact .inl E
  | some a => simp only [add, Option.bind_some, exec, ite_eq_left h]; exact E
theorem Res.next {e : Seq} {y} (h : ¬ (l.length < e.ll ∨ e.off = 0 ∨ win < e.off ∨ o.length + e.ll < e.off))
    (R : Res W M z H T0 win S0 N l0 y (T + (e.ll + e.ml)) (l.drop e.ll) (copy e.off e.ml (o ++ l.take e.ll)) u) : Res W M z H T0 win S0 N l0 (add e y) T l o u := by
  cases y with
  | none => exact R
  | some a =>
    refine ⟨R.1, ?_⟩
    have := R.2
    simp only [add, Option.bind_some, exec, ite_eq_right h, total_cons]
    simp only [Nat.add_assoc] at this ⊢
    exact this

theorem offset_lt {V l : Nat} (h : x.r1 < 9223372036854775808 ∧ x.r2 < 9223372036854775808 ∧ x.r3 < 9223372036854775808) (hV : V < 9223372036854775808) :
    (offset V l x).1 < 9223372036854775808 ∧ (offset V l x).2.r1 < 9223372036854775808 ∧ (offset V l x).2.r2 < 9223372036854775808 ∧ (offset V l x).2.r3 < 9223372036854775808 := by
  unfold offset
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

/-- What holds before a sequence, with `n` more behind it, and after the last. -/
structure Lp (W : World) (M : K → Nat → Asm.Byte) (v : V) (k : Kind) (sz lim : Part → Nat) (H T0 win N n T p L c r : Nat) (w : Part → Nat) (x : Prev) (l0 l o : List Asm.Byte) (s : St) :
    Prop where
  B : Bas W M v H win T p L x s
  hx : Prev.Ok x
  hp : x.r1 < 9223372036854775808 ∧ x.r2 < 9223372036854775808 ∧ x.r3 < 9223372036854775808
  ll : l.length = L
  ld : l = l0.drop (p - W.base .k8)
  pl : p - W.base .k8 + L = l0.length
  p1 : W.base .k8 ≤ p
  p2 : p + L + (slk k).n ≤ W.base .k8 + W.len .k8
  lit : ∀ j, j < L → l.getD j 0 = M .k8 (p + j)
  hw : ∀ p, Okw sz lim (fls k) p (w p)
  r1 : r ≤ 64 ∨ c = 0
  r2 : r < 200
  hc : c + 8 ≤ W.len .k6 ∨ c = 0
  V : Is (view (M .k9) (W.base .k9) H (s.mem .k7) (W.base .k7)) o
  ol : o.length = H + T
  t0 : T0 ≤ T
  t1 : T ≤ W.len .k7
  old : ∀ i, i < T0 → s.mem .k7 (W.base .k7 + i) = M .k7 (W.base .k7 + i)
/-- What the format makes of what is left of the stream. -/
def left (W : World) (M : K → Nat → Asm.Byte) (N n c r L : Nat) (w : Part → Nat) (x : Prev) : Option (List Seq × State) :=
  if r ≤ 64 then Seq.all (tab W M) N n (at' w x L (8 * c + 64 - r)) else none

theorem step_ok (G : Fx W H) (KT : Ks W M (fls k) sz lim) (hN : N = le (M .k6) (W.base .k6) (W.len .k6)) (hwin : win < 9223372036854775808)
    (Y : Rdy W M .sync v N n w c r s) (hz : s.get (uz .sync v) = W.base .k6 + c) (I : Lp W M v k sz lim H T0 win N n T p L c r w x l0 l o s)
    (go : ∀ u, Res W M (slk k) H T0 win S0 N l0 (left W M N (n + 1) c r L w x) T l o u → Q u)
    (next : ∀ T' p' L' c' r' w' x' l' o' s', Rdy W M .sync v N n w' c' r' s' → s'.get (uz .sync v) = W.base .k6 + c' → Lp W M v k sz lim H T0 win N n T' p' L' c' r' w' x' l0 l' o' s' →
      T' + (slk k).n ≤ W.len .k7 → r' < 64 ∨ c' = 0 → (∀ u, Res W M (slk k) H T0 win S0 N l0 (left W M N n c' r' L' w' x') T' l' o' u → Q u) → Run (code v k) W Q (code v k .handle_loop) s') :
    Run (code v k) W Q (code v k .main_loop) s := by
  obtain ⟨B, hx, hp, hl, ld, pl, p1, p2, lit, hw, hr, hr', hc, V, len, t0, t1, old⟩ := I
  have h7 := G.hi .k7; have h8 := G.hi .k8; have h9 := G.hi .k9; have l9 := G.l9
  have none' : ∀ u, left W M N (n + 1) c r L w x = none → Fr W M T0 u → Err u → Q u := fun u e f E => go u (by rw [e]; exact ⟨f, .inl E⟩)
  have ne := @one_eq (tab W M) N (n == 0) (at' w x L (8 * c + 64 - r))
  simp only [at'] at ne
  refine reads_ok (reads v k) (inv_ok (H := H) (win := win) (T := T) (p := p) (L := L) (x := x) (m7 := s.mem .k7)) ⟨G.lt, G.hi⟩ KT hN Y hz ⟨B, rfl, fun _ _ h => by cases h⟩ hw hr hr' hc
    (fun h l s' I i => ?_) fun h s1 c1 r1 w1 of ml ll e vs Y1 z1 e1 I X y1 y2 hr1 hc1 hw1 => ?_
  · refine err_ok G (I.b.mid (by rw [I.o]; exact old)) (l := .error_overread) (n := 6) (by simp) fun u f r => none' u ?_ f (by unfold Err; omega)
    unfold left
    split
    · rename_i r64; rw [all_succ]; simp only [at']; rw [ne, h r64]; rfl
    · rfl
  -- What the format's reads give.
  have lv : ∀ {y}, y = fin vs (fun p => Dec.cell p (w1 p)) (8 * c1 + 64 - r1) x L → left W M N (n + 1) c r L w x = if r1 ≤ 64 then (y.bind fun y => (Seq.all (tab W M) N n y.2).bind
      fun a => some (y.1 :: a.1, a.2)) else none := by
    intro y hy
    unfold left
    rw [ite_eq_left h, all_succ]; simp only [at']; rw [ne]
    split
    · rename_i c; rw [y1 c, Option.bind_some, hy]
    · rename_i c; rw [(y2 (by omega)).2]; rfl
  have L63 : L < 9223372036854775808 := by omega
  have X3 := X.o3; have X4 := X.m; have X5 := X.l
  obtain ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, hx5, hx6⟩ := hx
  refine adjust_ok G I.b.m0 (I.l .off of rfl) (I.l .ll ll rfl) e1 X.o1 X.o2 X.o3 ⟨hx1, hx2⟩ hx4 hx6 ?_
  rw [← X.v1]
  have ov : vs .off < W64 := by rw [X.v1]; split <;> omega
  have oo := @offset_ok (vs .off) ll x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩, hx5, hx6⟩ ov
  have ol := @offset_lt x (vs .off) ll hp (by rw [X.v1]; split <;> omega)
  generalize ho : offset (vs .off) ll x = q at oo ol
  obtain ⟨off, x1⟩ := q
  dsimp only at oo ol
  intro s2 a2 P2 K2
  have lit2 := (K2.m .k2 (by decide))
  refine after_ok G (T0 := T0) (L := L) (o := off) (ml := ml) (ll := ll) ⟨P2.rest, (K2.m .k1 (by decide)).trans (I.b.m .k1 (by decide) (by decide) (by decide)),
      fun i hi => by rw [lit2]; exact I.b.m2.rest i (by omega), fun i hi => by rw [K2.m .k7 (by decide), I.o]; exact old i hi⟩ (by rw [lit2]; exact I.b.m2.val) a2
    ((K2.r _ (by cases v <;> decide)).trans (I.l .ml ml rfl)) ((K2.r _ (by cases v <;> decide)).trans (I.l .ll ll rfl)) X.m.1 X.m.2 (by omega) L63 (fun b u f E => none' u ?_ f E)
    fun o0 lL s3 b1 b2 b3 K3 U3 => ?_
  · rw [lv rfl]
    split
    · unfold fin; rw [X.v3, ho, ite_eq_left (by exact b)]; rfl
    · rfl
  -- The sequence, and what is left behind it.
  have o1 := oo o0
  have hy : left W M N (n + 1) c r L w x = add ⟨ll, ml, off⟩ (left W M N n c1 r1 (L - ll) w1 x1) := by
    rw [lv rfl]; unfold left
    split
    · unfold fin; rw [X.v3, X.v2, ho, ite_eq_right (by dsimp only; omega)]; rfl
    · rfl
  rw [hy] at go
  clear lv none' ne hy y1
  have kr : ∀ r, r ∉ adl v → r ∉ afl v → s3.get r = s1.get r := fun r h h' => (K3.r r h').trans (K2.r r h)
  have m7 : s3.mem .k7 = s.mem .k7 := (K3.m _ (by decide)).trans ((K2.m _ (by decide)).trans I.o)
  have B3 : Bas W M v H win T p (L - ll) x1 s3 := by
    have f : ∀ r, r ∈ bas v → s3.get r = s1.get r := fun r h => kr r (by cases v <;> revert r <;> decide) (by cases v <;> revert r <;> decide)
    exact ⟨(f _ (by simp [bas])).trans I.b.q, (f _ (by simp [bas])).trans I.b.T, (f _ (by simp [bas])).trans I.b.p, (f _ (by simp [bas])).trans I.b.h, (f _ (by simp [bas])).trans I.b.z,
      (f _ (by simp [bas])).trans I.b.w, (f _ (by simp [bas])).trans I.b.e, by rw [K3.m _ (by decide)]; exact P2, U3,
      fun j a b c => (K3.m _ b).trans ((K2.m _ a).trans (I.b.m j a b c))⟩
  have Y3 := Y1.out (s' := s3) (fun r h => kr r (by cases v <;> revert r <;> decide) (by cases v <;> revert r <;> decide))
    fun j h => (K3.m _ (by revert j; decide)).trans (K2.m _ (by revert j; decide))
  have z3 : s3.get (uz .sync v) = W.base .k6 + c1 := (kr _ (by cases v <;> decide) (by cases v <;> decide)).trans z1
  have zn : (slk k).n ≤ 32 := by cases k <;> decide
  clear I Y1 z1 K2 K3 P2 U3
  rw [mlo_eq]
  refine spc_ok b1 b2 B3.q B3.e (by omega) (fun f s4 m4 => ?_) fun f s4 K4 m4 => ?_
  · refine err_ok G ⟨fun i hi => by rw [m4]; exact B3.m0.rest i hi, by rw [m4]; exact B3.m _ (by decide) (by decide) (by decide), fun i hi => by rw [m4]; exact B3.m2.rest i (by omega),
      fun i hi => by rw [m4, m7]; exact old i hi⟩ (l := .error_not_enough_space) (n := 5) (by simp) fun u f' r => go u (.room f' r ?_)
    dsimp only; omega
  have mm : ∀ j, s4.mem j = s3.mem j := fun j => by by_cases e : j = .k7 <;> first | (subst e; exact m4) | exact K4.m j e
  have B4 := B3.same (fun r h => K4.r r (by cases v <;> revert r <;> decide)) mm
  have Y4 := Y3.out (fun r h => K4.r r (by cases v <;> revert r <;> decide)) fun j _ => mm j
  have z4 := (K4.r (uz .sync v) (by cases v <;> decide)).trans z3
  rw [← m7, ← m4] at V old
  have K4' := K4
  clear B3 Y3 z3 K4
  have mv : ∀ {s' : St}, But (clr .sync v) .k7 s4 s' → (∀ i, i < W.base .k7 + T → s'.mem .k7 i = s4.mem .k7 i) → Mid W M T0 s' := fun b f1 =>
    ⟨fun i hi => by rw [b.m _ (by decide)]; exact B4.m0.rest i hi, (b.m _ (by decide)).trans (B4.m _ (by decide) (by decide) (by decide)),
      fun i hi => by rw [b.m _ (by decide)]; exact B4.m2.rest i (by omega), fun i hi => (f1 _ (by omega)).trans (old i hi)⟩
  refine seq_ok (H := H) (win := win) (T := T) (ll := ll) (ml := ml) (off := off) (p := p) (blocks v k) ⟨by show H ≤ W.len .k9; omega, by show _ ≤ W.len .k7; omega, G.w7, G.hi⟩
    p1 (by show _ ≤ W.base .k8 + W.len .k8; omega) X4.1 (by omega) ol.1 hwin
    ⟨B4.q, B4.T, B4.p, (K4'.r _ (by cases v <;> decide)).trans b1, (K4'.r _ (by cases v <;> decide)).trans b2, (K4'.r _ (by cases v <;> decide)).trans b3, B4.h, B4.z, B4.w⟩
    (fun h s5 b f1 f2 f3 => ?_) fun h s5 b f0 f1 f2 f3 f4 => ?_
  · refine err_ok G (mv b f3) (l := .error_match_off_too_big) (n := 3) (by simp) fun u f' r => go u (.bad f' (by unfold Err; omega) ?_)
    dsimp only; omega
  · have b' : ∀ r, r ∈ rdy v → s5.get r = s4.get r := fun r h => b.r r (by cases v <;> revert r <;> decide)
    have ex : ¬ (l.length < ll ∨ off = 0 ∨ win < off ∨ o.length + ll < off) := by omega
    have dl : (l.drop ll).length = l.length - ll := List.length_drop
    refine next (T + (ll + ml)) (p + ll) (L - ll) c1 r1 w1 x1 (l.drop ll) (Seq.copy off ml (o ++ l.take ll)) s5 (Y4.out b' fun j h => b.m _ (by revert j; decide))
      ((b.r _ (by cases v <;> decide)).trans z4) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, o1, ol.2, by omega, ?_, by omega, by omega, by omega, fun j hj => ?_, hw1, ?_, by omega, hc1, ?_, ?_, by omega, by omega,
        fun i hi => (f4 i (by omega)).trans (old i hi)⟩ (by omega) (by omega) fun u R => go u (.next ex (by exact R))
    · exact f0.trans (by show W.base .k7 + _ = _; omega)
    · exact f1.trans (by omega)
    · exact f2
    · exact (b.r _ (by cases v <;> decide)).trans B4.h
    · exact (b.r _ (by cases v <;> decide)).trans B4.z
    · exact (b.r _ (by cases v <;> decide)).trans B4.w
    · exact (b.r _ (by cases v <;> decide)).trans B4.e
    · rw [b.m _ (by decide)]; exact B4.m0
    · rw [b.m _ (by decide)]; exact B4.m2
    · exact fun j a1 a2 a3 => (b.m j a3).trans (B4.m j a1 a2 a3)
    · rw [ld, List.drop_drop]; congr 1; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, lit _ (by omega)]; congr 1; omega
    · by_cases q : r1 ≤ 64
      · exact .inl q
      · exact .inr (y2 (by omega)).1
    · have := f3 o l (by show Is (view (s4.mem .k9) (W.base .k9) H (s4.mem .k7) (W.base .k7)) o; rw [B4.m .k9 (by decide) (by decide) (by decide)]; exact V) len (by omega)
        fun j hj => by rw [lit j (by omega)]; show _ = s4.mem .k8 _; rw [B4.m .k8 (by decide) (by decide) (by decide)]
      change Is (view (s5.mem .k9) (W.base .k9) H (s5.mem .k7) (W.base .k7)) _ at this
      rwa [b.m .k9 (by decide), B4.m .k9 (by decide) (by decide) (by decide)] at this
    · rw [copy_len, List.length_append, List.length_take]; omega

theorem loop_ok (G : Fx W H) (C : Beg W M T0 S0) (KT : Ks W M (fls k) sz lim) (hN : N = le (M .k6) (W.base .k6) (W.len .k6)) (hwin : win < 9223372036854775808) :
    ∀ n T p L x s c r w l o, n < 9223372036854775808 → Rdy W M .sync v N n w c r s → s.get (uz .sync v) = W.base .k6 + c → Lp W M v k sz lim H T0 win N n T p L c r w x l0 l o s →
      (∀ u, Res W M (slk k) H T0 win S0 N l0 (left W M N (n + 1) c r L w x) T l o u → Q u) → Run (code v k) W Q (code v k .main_loop) s := by
  have h6 := G.hi .k6; have h7 := G.hi .k7; have h8 := G.hi .k8
  intro n
  induction n with
  | zero =>
    intro T p L x s c r w l o hn Y hz I go
    refine step_ok G KT hN hwin Y hz I go fun T' p' L' c' r' w' x' l' o' s' Y' z' I' room r3 go' => next_ok Y' z' I'.B hn (fun h => absurd rfl h) fun _ s2 R2 B2 m2 => ?_
    have e1 := I'.t1; have e2 := I'.p2; have e3 := I'.r2; have e4 := I'.hc
    refine fin_ok G C R2 B2 (by rw [m2]; exact I'.old) I'.t0 (by omega) I'.p1 (by omega) (by omega) (by omega) fun u f F e => go' u ⟨f, ?_⟩
    unfold left
    by_cases r64 : r' ≤ 64
    · rw [ite_eq_left r64]
      simp only [Seq.all, exec, total, List.map_nil, List.sum_nil, Nat.add_zero, ite_eq_left room]
      exact ⟨c', r', _, F, ⟨r64, r3⟩, rfl, ⟨I'.ld, by have := I'.pl; omega⟩, I'.ol, by rw [e, m2]; exact I'.V⟩
    · rw [ite_eq_right r64]
      have c0 := I'.r1
      exact .inr ⟨F.rt, by rw [F.cur]; omega, by rw [F.bits]; omega⟩
  | succ n ih =>
    intro T p L x s c r w l o hn Y hz I go
    refine step_ok G KT hN hwin Y hz I go fun T' p' L' c' r' w' x' l' o' s' Y' z' I' room _ go' => next_ok Y' z' I'.B hn (fun _ s2 Y2 z2 B2 m2 => ?_) fun h => by omega
    exact ih T' p' L' x' s2 c' r' w' l' o' (by omega) Y2 z2 { I' with B := B2, V := by rw [m2]; exact I'.V, old := by rw [m2]; exact I'.old } go'
end Zstd.Sync
