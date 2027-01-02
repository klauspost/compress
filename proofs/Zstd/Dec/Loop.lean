import Zstd.Dec.Step
/-! A whole sequence, and the loop over them. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)
variable {W : World} {M : K → Nat → Byte} {v : V} {z : Fills} {sz lim : Part → Nat} {cnt n q S L : Nat} {w : Part → Nat} {x : Prev} {m m0 : Nat → Byte} {Q : St → Prop} {s : St}
  {N c r : Nat}

/-- A whole sequence. -/
theorem step_ok (G : Fx W cnt) (T : Ks W M z sz lim) (hN : N = le (M .k7) (W.base .k7) (W.len .k7)) (E : Env W M v n q S L w x m s) (R : Rdr v N c r s)
    (hz : s.get (rz v) = W.base .k7 + c) (hq : W.base .k6 ≤ q ∧ q + 24 ≤ W.base .k6 + W.len .k6) (hn : n < cnt) (hx : Prev.Ok x) (hL : L < 9223372036854775808)
    (hw : ∀ p, Okw sz lim z p (w p)) (hr : r ≤ 64 ∨ c = 0) (hr' : r < 200) (hc : c + 8 ≤ W.len .k7 ∨ c = 0) (over : 64 < r → ∀ u, Fr W M u → Err W cnt u → Q u)
    (bad : r ≤ 64 → one (tab W M) N (n == 0) (at' w x L (8 * c + 64 - r)) = none → ∀ u, Fr W M u → Err W cnt u → Q u)
    (good : r ≤ 64 → Nx W M Q v z sz lim N n q S m (one (tab W M) N (n == 0) (at' w x L (8 * c + 64 - r)))) : Run (code v z) W Q (code v z .main_loop) s := by
  have h6 := G.hi .k6; have l6 := G.l6
  have ne := @one_eq (tab W M) N (n == 0) (at' w x L (8 * c + 64 - r))
  simp only [at'] at ne bad good
  refine reads_ok (reads v z) (inv_ok hq.1 hq.2 h6 G.w6) ⟨G.lt, G.hi⟩ T hN (E.rdy R) (by rw [uz_eq]; exact hz) E.bas hw hr hr' hc (fun h l s' I i => ?_)
    fun h s1 c1 r1 w1 o ml ll e vs H z1 e1 I X y1 y2 hr1 hc1 hw1 => ?_
  · refine err_ok G (.inr (.inr rfl)) (by rw [← ui_eq, i]; exact hn) (by omega) I.m0 I.m1 I.m2 ?_
    by_cases r64 : r ≤ 64
    · exact bad r64 (by rw [ne, h r64]; rfl)
    · exact over (by omega)
  · have bad := bad h; have good := good h
    rw [ne] at bad good
    rw [ue_eq] at e1; rw [uz_eq] at z1
    simp only [Inv, List.foldr, fld, Nat.add_zero] at I
    have lo := X.o3; have ll' := X.l; have lm := X.m
    refine rest_ok G (Env.of I H) H.R z1 hq hn hx hL hw1 hr1 hc1 e1 X.o1 X.o2 X.m X.l X.o3 ?_ ?_ (le_put (show _ < W64 by omega)) X.v1 X.v2 X.v3 (fun h => by rw [y1 h, Option.bind_some])
      (fun h => ⟨(y2 h).1, by rw [(y2 h).2, Option.bind_none]⟩) bad fun s c r w x L m' f a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 =>
        good s c r w x L m' f a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 fun i hi => (b3 i hi).trans ?_
    · rw [le_put_ne (by omega), le_put_ne (by omega)]; exact le_put (show _ < W64 by omega)
    · rw [le_put_ne (by omega)]; exact le_put (show _ < W64 by omega)
    · simp only [put]; repeat rw [ite_eq_right (by omega)]

/-! ### The loop -/
/-- The sequences `l` are in memory from `q` on. -/
def Wr (m : Nat → Byte) (q : Nat) (l : List Seq) : Prop :=
  ∀ i e, l[i]? = some e → le m (q + 24 * i) 8 = e.ll ∧ le m (q + 24 * i + 8) 8 = e.ml ∧ le m (q + 24 * i + 16) 8 = e.off
/-- What is left in the end, if the format gives `y` for the sequences that go to `q` and behind. -/
def Res (W : World) (M : K → Nat → Byte) (N cnt q S : Nat) (m : Nat → Byte) (y : Option (List Seq × State)) (u : St) : Prop := Fr W M u ∧ match y with
  | none => Err W cnt u ∨ u.rt = 0 ∧ le u.m1 (W.base .k1 + 32) 8 = 0 ∧ 64 < le u.m1 (W.base .k1 + 40) 1
  | some (l, x) => ∃ c r m', Fin W N c r ((S + total l) % W64) x.lits x.r m' u ∧ (r ≤ 64 ∧ (r < 64 ∨ c = 0)) ∧ x.p = 8 * c + 64 - r ∧ Wr m' q l ∧ ∀ i, i < q → m' i = m i

theorem loop_ok (G : Fx W cnt) (T : Ks W M z sz lim) (hN : N = le (M .k7) (W.base .k7) (W.len .k7)) : ∀ n q S L w x m s c r, Env W M v n q S L w x m s → Rdr v N c r s →
    s.get (rz v) = W.base .k7 + c → W.base .k6 ≤ q → q + 24 * (n + 1) = W.base .k6 + W.len .k6 → n < cnt → Prev.Ok x → L < 9223372036854775808 →
    (∀ p, Okw sz lim z p (w p)) → r ≤ 64 ∨ c = 0 → r < 200 → c + 8 ≤ W.len .k7 ∨ c = 0 →
    (∀ u, Res W M N cnt q S m (if r ≤ 64 then all (tab W M) N (n + 1) (at' w x L (8 * c + 64 - r)) else none) u → Q u) → Run (code v z) W Q (code v z .main_loop) s := by
  have h6 := G.hi .k6; have l6 := G.l6; have h7 := G.hi .k7
  intro n
  induction n with
  | zero =>
    intro q S L w x m s c r E R hz q1 q2 hn hx hL hw hr hr' hc go
    refine step_ok G T hN E R hz ⟨q1, by omega⟩ hn hx hL hw hr hr' hc (fun h u f e => go u ?_) (fun h h1 u f e => go u ?_)
      fun h s1 c1 r1 w1 x1 L1 m1 e a1 a2 a3 a4 E1 R1 z1 hw1 hx1 hL1 b1 b2 => ?_
    · rw [ite_eq_right (by omega)]; exact ⟨f, .inl e⟩
    · rw [ite_eq_left h, all_succ, h1]; exact ⟨f, .inl e⟩
    · rw [ite_eq_left h, all_succ] at go
      refine match_ok G E1 R1 z1 (by omega) (by omega) (by omega) (by omega) (Nat.mod_lt _ (by decide)) (by omega) ⟨hx1.1.2, hx1.2.1.2, hx1.2.2.2⟩ (fun n' h => by omega) fun _ u f F => go u ?_
      by_cases c64 : r1 ≤ 64
      · rw [a1 c64]
        refine ⟨f, c1, r1, m1, ?_, ⟨c64, by omega⟩, rfl, fun i e' hi => ?_, b2⟩
        · simpa only [total, List.map, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_comm e.ll] using F
        · obtain ⟨rfl, rfl⟩ : i = 0 ∧ e = e' := by cases i <;> simp_all
          exact b1
      · obtain ⟨c0, o0⟩ := a2 (by omega)
        rw [o0]
        exact ⟨f, .inr ⟨F.rt, by rw [F.cur, c0], by rw [F.bits]; omega⟩⟩
  | succ n ih =>
    intro q S L w x m s c r E R hz q1 q2 hn hx hL hw hr hr' hc go
    refine step_ok G T hN E R hz ⟨q1, by omega⟩ hn hx hL hw hr hr' hc (fun h u f e => go u ?_) (fun h h1 u f e => go u ?_)
      fun h s1 c1 r1 w1 x1 L1 m1 e a1 a2 a3 a4 E1 R1 z1 hw1 hx1 hL1 b1 b2 => ?_
    · rw [ite_eq_right (by omega)]; exact ⟨f, .inl e⟩
    · rw [ite_eq_left h, all_succ, h1]; exact ⟨f, .inl e⟩
    · rw [ite_eq_left h, all_succ] at go
      refine match_ok G E1 R1 z1 (by omega) (by omega) (by omega) (by omega) (Nat.mod_lt _ (by decide)) (by omega) ⟨hx1.1.2, hx1.2.1.2, hx1.2.2.2⟩ (fun n' h s2 E2 R2 z2 => ?_) fun h => by omega
      obtain rfl : n = n' := by omega
      refine ih (q + 24) _ L1 w1 x1 m1 s2 c1 r1 E2 R2 z2 (by omega) (by omega) (by omega) hx1 hL1 hw1 (by omega) (by omega) a4 fun u f => go u ?_
      by_cases c64 : r1 ≤ 64
      · rw [ite_eq_left c64] at f
        rw [a1 c64]
        simp only [Option.bind_some]
        simp only [at'] at f
        obtain ⟨f1, f2⟩ := f
        refine ⟨f1, ?_⟩
        revert f2
        cases all (tab W M) N (n + 1) _ with
        | none => exact id
        | some y =>
          rintro ⟨c, r, m', F, g1, g2, g3, g4⟩
          refine ⟨c, r, m', ?_, g1, g2, fun i e' hi => ?_, fun i hi => (g4 i (by omega)).trans (b2 i hi)⟩
          · have : ((S + (e.ml + e.ll)) % W64 + total y.1) % W64 = (S + total (e :: y.1)) % W64 := by simp only [total, List.map, List.sum_cons]; omega
            rw [← this]; exact F
          · cases i with
            | zero =>
              obtain rfl : e = e' := by simpa using hi
              have t : ∀ d, d + 8 ≤ 24 → le m' (q + d) 8 = le m1 (q + d) 8 := fun d hd => le_congr fun j hj => g4 _ (by omega)
              have t0 := t 0 (by decide); have t1 := t 8 (by decide); have t2 := t 16 (by decide)
              exact ⟨t0.trans b1.1, t1.trans b1.2.1, t2.trans b1.2.2⟩
            | succ i =>
              have := g3 i e' (by simpa using hi)
              rw [show q + 24 * (i + 1) = q + 24 + 24 * i by omega]; exact this
      · rw [ite_eq_right c64] at f
        rw [(a2 (by omega)).2]; exact f
end Zstd.Dec
