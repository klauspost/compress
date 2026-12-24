import Zstd.Dec.Adjust
/-! The end of a sequence, and of the function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)

/-- What is where: the sizes of the regions, which of them may be written, and the arguments. -/
structure Fx (W : World) (cnt : Nat) : Prop where
  l0 : W.len .k0 = 264
  l1 : W.len .k1 = 41
  l2 : W.len .k2 = 136
  lt : ∀ p, W.len (kt p) = 4096
  l6 : W.len .k6 = 24 * cnt
  w0 : W.wr .k0 = true
  w1 : W.wr .k1 = true
  w2 : W.wr .k2 = true
  w6 : W.wr .k6 = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
  a0 : W.arg 0 = W.base .k0
  a1 : W.arg 1 = W.base .k1
  a2 : W.arg 2 = W.base .k2

/-- What the function leaves alone, whatever happens. -/
structure Fr (W : World) (M : K → Nat → Byte) (u : St) : Prop where
  m0 : ∀ i, i < W.base .k0 + 144 ∨ (W.base .k0 + 168 ≤ i ∧ i < W.base .k0 + 256) ∨ W.base .k0 + 264 ≤ i → u.m0 i = M .k0 i
  m1 : ∀ i, i < W.base .k1 + 24 ∨ W.base .k1 + 41 ≤ i → u.m1 i = M .k1 i
  m2 : ∀ i, i < W.base .k2 + 96 ∨ (W.base .k2 + 104 ≤ i ∧ i < W.base .k2 + 128) ∨ W.base .k2 + 136 ≤ i → u.m2 i = M .k2 i
/-- What it leaves if it stops at a sequence that is not valid. -/
def Err (W : World) (cnt : Nat) (u : St) : Prop := (u.rt = 1 ∨ u.rt = 4 ∨ u.rt = 6) ∧ le u.m2 (W.base .k2 + 96) 8 < cnt
/-- What it leaves in the end. -/
structure Fin (W : World) (N c r S L : Nat) (x : Prev) (m : Nat → Byte) (u : St) : Prop where
  rt : u.rt = 0
  m6 : u.m6 = m
  p1 : le u.m0 (W.base .k0 + 144) 8 = x.r1
  p2 : le u.m0 (W.base .k0 + 152) 8 = x.r2
  p3 : le u.m0 (W.base .k0 + 160) 8 = x.r3
  S : le u.m0 (W.base .k0 + 256) 8 = S
  L : le u.m2 (W.base .k2 + 128) 8 = L
  val : le u.m1 (W.base .k1 + 24) 8 = word N c
  cur : le u.m1 (W.base .k1 + 32) 8 = c
  bits : le u.m1 (W.base .k1 + 40) 1 = r

variable {W : World} {M : K → Nat → Byte} {v : V} {z : Fills} {cnt n q S L : Nat} {w : Part → Nat} {x : Prev} {m : Nat → Byte} {Q : St → Prop} {s : St} {N c r : Nat}

/-- The blocks that return an error. -/
theorem err_ok (G : Fx W cnt) {l : Lab} (hl : l = .error_match_len_ofs_mismatch ∨ l = .error_not_enough_literals ∨ l = .error_overread) (hi : s.get (ri v) < cnt) (hc : cnt < W64)
    {S L : Nat} (m0 : Upd s.m0 (M .k0) (W.base .k0 + 256) S) (m1 : s.m1 = M .k1) (m2 : Upd s.m2 (M .k2) (W.base .k2 + 128) L)
    (go : ∀ u, Fr W M u → Err W cnt u → Q u) : Run (code v z) W Q (code v z l) s := by
  have a2 := G.a2; have h2 := G.hi .k2; have l2 := G.l2; have w2 := G.w2
  have key : ∀ (u : St) e, e = 1 ∨ e = 4 ∨ e = 6 → u.rt = e → u.m0 = s.m0 → u.m1 = s.m1 → u.m2 = put s.m2 (W.base .k2 + 96) 8 (byteOf (s.get (ri v))) → Q u := by
    intro u e he r e0 e1 e2
    refine go u ⟨fun i hi => by rw [e0]; exact m0.rest i (by omega), fun i _ => by rw [e1, m1], fun i hi => ?_⟩ ⟨by rw [r]; exact he, by rw [e2, le_put (show _ < W64 by omega)]; exact hi⟩
    rw [e2]; simp only [put]; rw [ite_eq_right (by omega)]; exact m2.rest i (by omega)
  rcases hl with rfl | rfl | rfl <;> cases v <;> cases z <;> dsimp only [ri, St.get] at key <;>
  · uc
    repeat (x1; try simp only [a2])
    first
      | exact .ret (key _ 1 (by decide) rfl rfl rfl rfl)
      | exact .ret (key _ 4 (by decide) rfl rfl rfl rfl)
      | exact .ret (key _ 6 (by decide) rfl rfl rfl rfl)

/-- What `after_adjust` may change, besides the memory. -/
def afl (v : V) : List R := [re v, .cx, .r14, .r15, .bp, .t2, .t3]
set_option maxHeartbeats 1000000 in
theorem after_ok (G : Fx W cnt) (E : Env W M v n q S L w x m s) (hq : W.base .k6 ≤ q ∧ q + 24 ≤ W.base .k6 + W.len .k6) (hn : n < cnt) {o ml ll : Nat} (ho : s.cx = o)
    (hm : le m (q + 8) 8 = ml) (hl : le m q 8 = ll) (m1 : 3 ≤ ml) (m2 : ml ≤ 131074) (l1 : ll < 4294967296) (hL : L < 9223372036854775808)
    (bad : o = 0 ∨ L < ll → ∀ u, Fr W M u → Err W cnt u → Q u)
    (go : o ≠ 0 → ll ≤ L → ∀ s', Env W M v n q ((S + (ml + ll)) % W64) (L - ll) w x (put m (q + 16) 8 (byteOf o)) s' → (∀ r, r ∉ afl v → s'.get r = s.get r) →
      Run (code v z) W Q (code v z .match_len_ofs_ok) s') : Run (code v z) W Q (code v z .after_adjust) s := by
  have a0 := G.a0; have a2 := G.a2; have h0 := G.hi .k0; have h2 := G.hi .k2; have l0 := G.l0; have l2 := G.l2; have w0 := G.w0; have w2 := G.w2; have w6 := G.w6
  have h6 := G.hi .k6; have l6 := G.l6
  have eq := E.q; have e6 := E.m6; have e0 := E.m0; have e2 := E.m2; have ei := E.i
  have S1 := e0.val; have L1 := e2.val
  have lm : le (put m (q + 16) 8 (byteOf o)) (q + 8) 8 = ml := by rw [le_put_ne (by omega)]; exact hm
  have lq : le (put m (q + 16) 8 (byteOf o)) q 8 = ll := by rw [le_put_ne (by omega)]; exact hl
  have e0' := e0.put (y := (S + (ml + ll)) % W64) (by omega)
  have good := fun (oz : o ≠ 0) (lz : ll ≤ L) (s' : St) (hr : ∀ r, r ∉ afl v → s'.get r = s.get r) m0' m2' m6' (mk : ∀ k, k ≠ .k0 → k ≠ .k2 → k ≠ .k6 → s'.mem k = s.mem k) =>
    go oz lz s' ⟨(hr _ (by cases v <;> decide)).trans E.i, (hr _ (by cases v <;> decide)).trans E.q, (hr _ (by cases v <;> decide)).trans E.p1, (hr _ (by cases v <;> decide)).trans E.p2,
      (hr _ (by cases v <;> decide)).trans E.p3, ⟨fun p => (hr _ (by cases v <;> cases p <;> decide)).trans (E.t.a p), fun p => (mk _ (by cases p <;> decide) (by cases p <;> decide)
      (by cases p <;> decide)).trans (E.t.m p)⟩, fun p => (hr _ (by cases v <;> cases p <;> decide)).trans (E.w p), (mk .k1 (by decide) (by decide) (by decide)).trans E.m1,
      (mk .k7 (by decide) (by decide) (by decide)).trans E.m7, m6', m0', m2'⟩ hr
  have er := fun (s' : St) S L l hl h => err_ok (M := M) (Q := Q) (v := v) (z := z) (S := S) (L := L) (s := s') G (l := l) hl h (by omega)
  subst eq
  by_cases c : L < ll
  · have ng : isNeg (((L : Int) - (ll : Nat)) % W64).toNat = true := by unfold isNeg; simp only [decide_eq_true_eq]; omega
    have e2' := e2.put (y := (((L : Int) - (ll : Nat)) % W64).toNat) (by omega)
    cases v <;> cases z <;> dsimp only [rq, St.get] at * <;>
    · uc
      repeat (x1; try simp only [e6, ho, lm, lq, a0, a2, S1, L1])
      refine Run.br true (by simp only [holds, ng]) (fun _ => ?_) fun q => by cases q
      exact er _ _ _ .error_not_enough_literals (.inr (.inl rfl)) (by simp only [ri, St.get] at ei ⊢; omega) (by first | exact e0' | exact e0.put (by omega)) E.m1 (by exact e2') (bad (.inr c))
  · have e2' := e2.put (y := L - ll) (by omega)
    have ng : isNeg (L - ll) = false := by unfold isNeg; simp only [decide_eq_false_iff_not]; omega
    cases v <;> cases z <;> dsimp only [rq, St.get] at * <;>
    · uc
      repeat (x1; try simp only [e6, ho, lm, lq, a0, a2, S1, L1])
      refine Run.br false (by simp only [holds, ng]) (fun q => by cases q) fun _ => ?_
      x1
      refine Run.br false (by simp only [holds]; simp; omega) (fun q => by cases q) fun _ => ?_
      x1
      by_cases o0 : o = 0
      · refine Run.br false (by simp only [holds]; simp [o0]) (fun q => by cases q) fun _ => ?_
        x1
        refine Run.br true (by simp only [holds]; simp; omega) (fun _ => ?_) fun q => by cases q
        exact er _ _ _ .error_match_len_ofs_mismatch (.inl rfl) (by simp only [ri, St.get] at ei ⊢; omega) (by first | exact e0' | exact e0.put (by omega)) E.m1 (by exact e2') (bad (.inl o0))
      · refine Run.br true (by simp only [holds]; simp [o0]) (fun _ => ?_) fun q => by cases q
        exact good o0 (by omega) _ (fun r h => by cases r <;> first | rfl | exact absurd (by decide) h | exact ho.symm) (by exact e0') (by exact e2') rfl
          (fun k a b c => by cases k <;> first | rfl | exact absurd rfl a | exact absurd rfl b | exact absurd rfl c)

/-- After a sequence: to the next one, or to the end. -/
theorem match_ok (G : Fx W cnt) (E : Env W M v n q S L w x m s) (R : Rdr v N c r s) (hz : s.get (rz v) = W.base .k7 + c) (hq : q + 24 < 281474976710656)
    (hn : n < 281474976710656) (hr : r < 256) (hc : c < W64) (lS : S < W64) (lL : L < W64) (lx : x.r1 < W64 ∧ x.r2 < W64 ∧ x.r3 < W64)
    (go : ∀ n', n = n' + 1 → ∀ s', Env W M v n' (q + 24) S L w x m s' → Rdr v N c r s' → s'.get (rz v) = W.base .k7 + c → Run (code v z) W Q (code v z .main_loop) s')
    (fin : n = 0 → ∀ u, Fr W M u → Fin W N c r S L x m u → Q u) : Run (code v z) W Q (code v z .match_len_ofs_ok) s := by
  have a0 := G.a0; have a1 := G.a1; have a2 := G.a2; have h0 := G.hi .k0; have h1 := G.hi .k1; have h2 := G.hi .k2; have l0 := G.l0; have l1 := G.l1; have l2 := G.l2
  have w0 := G.w0; have w1 := G.w1; have w2 := G.w2
  have eq := E.q; have ei := E.i; have p1 := E.p1; have p2 := E.p2; have p3 := E.p3; have e6 := E.m6; have e1 := E.m1; have e0 := E.m0; have e2 := E.m2
  by_cases n0 : n = 0
  · have key : ∀ u : St, u.rt = 0 → u.m6 = s.m6 → u.m0 = put (put (put s.m0 (W.base .k0 + 144) 8 (byteOf x.r1)) (W.base .k0 + 152) 8 (byteOf x.r2)) (W.base .k0 + 160) 8 (byteOf x.r3) →
        u.m1 = put (put (put (M .k1) (W.base .k1 + 24) 8 (byteOf (word N c))) (W.base .k1 + 40) 1 (byteOf r)) (W.base .k1 + 32) 8 (byteOf c) →
        (∃ y, u.m2 = put s.m2 (W.base .k2 + 96) 8 y) → Q u := by
      intro u r0 g6 g0 g1 ⟨y, g2⟩
      refine fin n0 u ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ ⟨r0, g6.trans e6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rw [g0] | rw [g1] | rw [g2]
      · simp only [put]; repeat rw [ite_eq_right (by omega)]
        exact e0.rest i (by omega)
      · simp only [put]; repeat rw [ite_eq_right (by omega)]
      · simp only [put]; repeat rw [ite_eq_right (by omega)]
        exact e2.rest i (by omega)
      · repeat rw [le_put_ne (by omega)]
        exact le_put lx.1
      · repeat rw [le_put_ne (by omega)]
        exact le_put lx.2.1
      · exact le_put lx.2.2
      · repeat rw [le_put_ne (by omega)]
        exact e0.val
      · repeat rw [le_put_ne (by omega)]
        exact e2.val
      · repeat rw [le_put_ne (by omega)]
        exact le_put (word_lt N c)
      · exact le_put hc
      · repeat rw [le_put_ne (by omega)]
        exact le_put hr
    clear go fin
    obtain ⟨v1, v2, v3⟩ := R
    cases v <;> cases z <;> dsimp only [rq, ri, r1, r2, r3, rv, rr, rc, St.get] at * <;>
    · uc
      iterate 2 x1
      refine Run.br false (by simp only [holds, ei]; exact congrArg (fun b => some (!b)) (neg_0 n0)) (fun q => by cases q) fun _ => ?_
      repeat (x1; try simp only [a0, a1, a2, p1, p2, p3, v1, v2, v3, e1])
      exact .ret (key _ rfl rfl rfl rfl ⟨_, rfl⟩)
  · have go := go (n - 1) (by omega)
    clear fin
    have key := fun (s' : St) (hr : ∀ r, r ∉ [ri v, rq v] → s'.get r = s.get r) (hm : ∀ k, s'.mem k = s.mem k) (b1 : s'.get (ri v) = n - 1) (b2 : s'.get (rq v) = q + 24) =>
      go s' ⟨b1, b2, (hr _ (by cases v <;> decide)).trans E.p1, (hr _ (by cases v <;> decide)).trans E.p2, (hr _ (by cases v <;> decide)).trans E.p3,
        ⟨fun p => (hr _ (by cases v <;> cases p <;> decide)).trans (E.t.a p), fun p => (hm _).trans (E.t.m p)⟩, fun p => (hr _ (by cases v <;> cases p <;> decide)).trans (E.w p),
        (hm .k1).trans E.m1, (hm .k7).trans E.m7, (hm .k6).trans E.m6, by have := hm .k0; dsimp only [St.mem] at this; rw [this]; exact E.m0,
        by have := hm .k2; dsimp only [St.mem] at this; rw [this]; exact E.m2⟩ (R.same fun r h => hr r (by cases v <;> revert r <;> decide)) ((hr _ (by cases v <;> decide)).trans hz)
    clear go
    cases v <;> cases z <;> dsimp only [rq, ri, St.get] at eq ei key <;>
    · uc
      iterate 2 x1
      refine Run.br true (by simp only [holds, ei]; simp only [neg_1 n0 (by omega)]; rfl) (fun _ => ?_) fun q => by cases q
      exact key _ (fun r h => by cases r <;> first | rfl | exact absurd (by decide) h) (fun k => by cases k <;> rfl) (by dsimp only; omega) (by dsimp only; omega)
end Zstd.Dec
