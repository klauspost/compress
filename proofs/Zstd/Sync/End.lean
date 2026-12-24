import Zstd.Sync.Adjust
/-! The checks of a sequence, and the end of the function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Sync
open Zstd.Asm Zstd.Seq Zstd.Copy
open Zstd.Huff (V)
open Zstd.Dec (Upd word ks kt rt rs rv rr rc uz ui Rdr Rdy Tabs neg_0 neg_1)

variable {W : World} {M : K → Nat → Asm.Byte} {v : V} {k : Kind} {H T0 : Nat} {Q : St → Prop} {s : St}

theorem put_ne {m : Nat → Asm.Byte} {a w i : Nat} {f} (h : i < a ∨ a + w ≤ i) : put m a w f i = m i := by simp only [put]; exact ite_eq_right (by omega)
theorem Prv.le_ne {m m0 : Nat → Asm.Byte} {a d : Nat} {x} (h : Prv m m0 a x) (e : 168 ≤ d) : le m (a + d) 8 = le m0 (a + d) 8 := le_congr fun j _ => h.rest _ (by omega)
theorem _root_.Zstd.Dec.Upd.le_ne {m m0 : Nat → Asm.Byte} {a d x : Nat} (h : Upd m m0 (a + 104) x) (e : 112 ≤ d) : le m (a + d) 8 = le m0 (a + d) 8 :=
  le_congr fun j _ => h.rest _ (by omega)

/-- The memory at any time, but for the literals that are left. -/
structure Mid (W : World) (M : K → Nat → Asm.Byte) (T0 : Nat) (s : St) : Prop where
  m0 : ∀ i, i < W.base .k0 + 144 ∨ W.base .k0 + 168 ≤ i → s.mem .k0 i = M .k0 i
  m1 : s.mem .k1 = M .k1
  m2 : ∀ i, i < W.base .k2 + 104 ∨ W.base .k2 + 112 ≤ i → s.mem .k2 i = M .k2 i
  old : ∀ i, i < T0 → s.mem .k7 (W.base .k7 + i) = M .k7 (W.base .k7 + i)
/-- The blocks that return an error, and which. -/
theorem err_ok (G : Fx W H) (m : Mid W M T0 s) {l : Lab} {n : Nat}
    (hl : (l, n) ∈ [(Lab.error_match_len_ofs_mismatch, 1), (.error_match_off_too_big, 3), (.error_not_enough_literals, 4), (.error_not_enough_space, 5), (.error_overread, 6)])
    (go : ∀ u, Fr W M T0 u → u.rt = n → Q u) : Run (code v k) W Q (code v k l) s := by
  have a2 := G.a2; have h2 := G.hi .k2; have l2 := G.l2; have w2 := G.w2
  have key : ∀ u : St, u.rt = n → u.mem .k0 = s.mem .k0 → u.mem .k1 = s.mem .k1 → u.mem .k7 = s.mem .k7 →
      (∀ i, i < W.base .k2 + 136 ∨ (W.base .k2 + 144 ≤ i ∧ i < W.base .k2 + 208) ∨ W.base .k2 + 232 ≤ i → u.mem .k2 i = s.mem .k2 i) → Q u := by
    intro u r e0 e1 e7 e2
    exact go u ⟨fun i hi => by rw [e0]; exact m.m0 i (by omega), fun i _ => by rw [e1, m.m1], fun i hi => (e2 i (by omega)).trans (m.m2 i (by omega)), fun i hi => by rw [e7]; exact m.old i hi⟩ r
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases v <;>
  · ub
    repeat (x1; try simp only [a2])
    exact .ret (key _ rfl rfl rfl rfl fun i hi => by first | rfl | simp (disch := omega) only [St.mem, put_ne])

/-- What `after_adjust` may change, besides the memory. -/
def afl (v : V) : List R := [nv v .off, nl .sync v, nm .sync v, .r14, .t2]
theorem after_ok (G : Fx W H) (m : Mid W M T0 s) {o ml ll L : Nat} (hL' : le (s.mem .k2) (W.base .k2 + 104) 8 = L) (ho : s.get (no .sync v) = o) (hm : s.get (nv v .ml) = ml)
    (hl : s.get (nv v .ll) = ll) (m1 : 3 ≤ ml) (m2 : ml ≤ 131074) (l1 : ll < 4294967296) (hL : L < 9223372036854775808)
    (bad : o = 0 ∨ L < ll → ∀ u, Fr W M T0 u → Err u → Q u)
    (go : o ≠ 0 → ll ≤ L → ∀ s', s'.get (nl .sync v) = ll → s'.get (nm .sync v) = ml → s'.get (no .sync v) = o → But (afl v) .k2 s s' → Upd (s'.mem .k2) (M .k2) (W.base .k2 + 104) (L - ll) →
      Run (code v k) W Q (code v k .match_len_ofs_ok) s') : Run (code v k) W Q (code v k .after_adjust) s := by
  have a2 := G.a2; have h2 := G.hi .k2; have l2 := G.l2; have w2 := G.w2
  have U : ∀ y, y < W64 → Upd (put (s.mem .k2) (W.base .k2 + 104) 8 (byteOf y)) (M .k2) (W.base .k2 + 104) y := fun y hy =>
    ⟨le_put hy, fun i hi => by simp only [put]; rw [ite_eq_right (by omega)]; exact m.m2 i (by omega)⟩
  have er : ∀ (s' : St) (l : Lab) (n : Nat) y, y < W64 → (l, n) ∈ [(Lab.error_match_len_ofs_mismatch, 1), (.error_match_off_too_big, 3), (.error_not_enough_literals, 4),
      (.error_not_enough_space, 5), (.error_overread, 6)] → s'.mem .k0 = s.mem .k0 → s'.mem .k1 = s.mem .k1 → s'.mem .k7 = s.mem .k7 →
      s'.mem .k2 = put (s.mem .k2) (W.base .k2 + 104) 8 (byteOf y) → (o = 0 ∨ L < ll) → Run (code v k) W Q (code v k l) s' := by
    intro s' l n y hy hl' e0 e1 e7 e2 b
    refine err_ok G ⟨by rw [e0]; exact m.m0, by rw [e1]; exact m.m1, fun i hi => by rw [e2]; exact (U y hy).rest i (by omega), by rw [e7]; exact m.old⟩ hl' fun u f r => bad b u f ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl'
    unfold Err; omega
  by_cases c : L < ll
  · have ng : isNeg (((L : Int) - (ll : Nat)) % W64).toNat = true := by unfold isNeg; simp only [decide_eq_true_eq]; omega
    clear go
    cases v <;> dsimp only [nv, nl, nm, no, St.get, St.mem] at * <;>
    · ub
      repeat (x1; try simp only [hL', ho, hm, hl, a2])
      refine Run.br true (by simp only [holds, ng]) (fun _ => ?_) fun q => by cases q
      exact er _ .error_not_enough_literals 4 (((L : Int) - (ll : Nat)) % W64).toNat (by omega) (by simp) rfl rfl rfl rfl (.inr c)
  · have U' := U (L - ll) (by omega)
    have ng : isNeg (L - ll) = false := by unfold isNeg; simp only [decide_eq_false_iff_not]; omega
    cases v <;> dsimp only [nv, nl, nm, no, St.get, St.mem] at * <;>
    · ub
      repeat (x1; try simp only [hL', ho, hm, hl, a2])
      refine Run.br false (by simp only [holds, ng]) (fun q => by cases q) fun _ => ?_
      x1
      refine Run.br false (by simp only [holds]; simp; omega) (fun q => by cases q) fun _ => ?_
      x1
      by_cases o0 : o = 0
      · refine Run.br false (by simp only [holds]; simp [o0]) (fun q => by cases q) fun _ => ?_
        x1
        refine Run.br true (by simp only [holds]; simp; omega) (fun _ => ?_) fun q => by cases q
        exact er _ .error_match_len_ofs_mismatch 1 (L - ll) (by omega) (by simp) rfl rfl rfl rfl (.inl o0)
      · refine Run.br true (by simp only [holds]; simp [o0]) (fun _ => ?_) fun q => by cases q
        exact go o0 (by omega) _ rfl rfl rfl ⟨fun r h => by cases r <;> first | rfl | exact absurd (by decide) h | exact ho.symm | exact hm.symm | exact hl.symm, fun k h => by cases k <;> first | rfl | exact absurd rfl h⟩ U'

/-- What `ctx` and `s` hold at first, that the end needs. -/
structure Beg (W : World) (M : K → Nat → Asm.Byte) (T0 S0 : Nat) : Prop where
  T : le (M .k2) (W.base .k2 + 136) 8 = T0
  l : le (M .k2) (W.base .k2 + 144) 8 = W.base .k8
  S : le (M .k0) (W.base .k0 + 256) 8 = S0
/-- What is left in the end, when `T` bytes of the output are there and `P` literals are used. -/
structure Fin (W : World) (N c r T0 S0 T P L : Nat) (x : Prev) (u : St) : Prop where
  rt : u.rt = 0
  p1 : le (u.mem .k0) (W.base .k0 + 144) 8 = x.r1
  p2 : le (u.mem .k0) (W.base .k0 + 152) 8 = x.r2
  p3 : le (u.mem .k0) (W.base .k0 + 160) 8 = x.r3
  S : le (u.mem .k0) (W.base .k0 + 256) 8 = (S0 + (T - T0)) % W64
  L : le (u.mem .k2) (W.base .k2 + 104) 8 = L
  T : le (u.mem .k2) (W.base .k2 + 136) 8 = T
  P : le (u.mem .k2) (W.base .k2 + 168) 8 = P
  val : le (u.mem .k1) (W.base .k1 + 24) 8 = word N c
  cur : le (u.mem .k1) (W.base .k1 + 32) 8 = c
  bits : le (u.mem .k1) (W.base .k1 + 40) 1 = r

variable {N n c r win T p L S0 : Nat} {w : Part → Nat} {x : Prev}
theorem Bas.mid (B : Bas W M v H win T p L x s) (o : ∀ i, i < T0 → s.mem .k7 (W.base .k7 + i) = M .k7 (W.base .k7 + i)) : Mid W M T0 s :=
  ⟨B.m0.rest, B.m .k1 (by decide) (by decide) (by decide), fun i hi => B.m2.rest i (by omega), o⟩

theorem fin_ok (G : Fx W H) (C : Beg W M T0 S0) (R : Rdr v N c r s) (B : Bas W M v H win T p L x s) (o : ∀ i, i < T0 → s.mem .k7 (W.base .k7 + i) = M .k7 (W.base .k7 + i))
    (t0 : T0 ≤ T) (t1 : T < W64) (p0 : W.base .k8 ≤ p) (p1 : p < W64) (hr : r < 256) (hc : c < W64)
    (go : ∀ u, Fr W M T0 u → Fin W N c r T0 S0 T (p - W.base .k8) L x u → u.mem .k7 = s.mem .k7 → Q u) : Run (code v k) W Q (code v k .loop_finished) s := by
  have a0 := G.a0; have a1 := G.a1; have a2 := G.a2; have h0 := G.hi .k0; have h1 := G.hi .k1; have h2 := G.hi .k2; have l0 := G.l0; have l1 := G.l1; have l2 := G.l2
  have w0 := G.w0; have w1 := G.w1; have w2 := G.w2
  have e1 := (B.m2.le_ne (d := 136) (by decide)).trans C.T
  have e2 := (B.m2.le_ne (d := 144) (by decide)).trans C.l
  have e3 := (B.m0.le_ne (d := 256) (by decide)).trans C.S
  have q1 := B.m .k1 (by decide) (by decide) (by decide)
  have wd := Dec.word_lt N c
  have sb : (((p : Int) - (W.base .k8 : Nat)) % W64).toNat = p - W.base .k8 := by omega
  have key : ∀ u : St, u.rt = 0 → u.mem .k7 = s.mem .k7 → u.mem .k0 = put (s.mem .k0) (W.base .k0 + 256) 8 (byteOf ((S0 + (T - T0)) % W64)) →
      u.mem .k1 = put (put (put (M .k1) (W.base .k1 + 24) 8 (byteOf (word N c))) (W.base .k1 + 40) 1 (byteOf r)) (W.base .k1 + 32) 8 (byteOf c) →
      u.mem .k2 = put (put (s.mem .k2) (W.base .k2 + 136) 8 (byteOf T)) (W.base .k2 + 168) 8 (byteOf (p - W.base .k8)) → Q u := by
    intro u r0 g7 g0 g1 g2
    refine go u ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => by rw [g7]; exact o i hi⟩ ⟨r0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ g7 <;> first | rw [g0] | rw [g1] | rw [g2]
    · rw [put_ne (by omega)]; exact B.m0.rest i (by omega)
    · simp (disch := omega) only [put_ne]
    · simp (disch := omega) only [put_ne]; exact B.m2.rest i (by omega)
    · rw [le_put_ne (by omega)]; exact B.m0.p1
    · rw [le_put_ne (by omega)]; exact B.m0.p2
    · rw [le_put_ne (by omega)]; exact B.m0.p3
    · exact le_put (Nat.mod_lt _ (by decide))
    · rw [le_put_ne (by omega), le_put_ne (by omega)]; exact B.m2.val
    · rw [le_put_ne (by omega)]; exact le_put t1
    · exact le_put (by omega)
    · rw [le_put_ne (by omega), le_put_ne (by omega)]; exact le_put wd
    · exact le_put hc
    · rw [le_put_ne (by omega)]; exact le_put hr
  clear go
  obtain ⟨v1, v2, v3⟩ := R
  have bT := B.T; have bp := B.p
  clear B C o
  cases v <;> dsimp only [ro, rl, rv, rr, rc, St.get, St.mem] at * <;>
  · ub
    repeat (x1; try simp (disch := omega) only [a0, a1, a2, v1, v2, v3, bT, bp, e1, e2, e3, q1, sb, le_put_ne])
    exact .ret (key _ rfl rfl rfl rfl rfl)

/-- After a sequence: to the next one, or to the end. -/
theorem next_ok (Y : Rdy W M .sync v N n w c r s) (hz : s.get (uz .sync v) = W.base .k6 + c) (B : Bas W M v H win T p L x s) (hn : n < 9223372036854775808)
    (go : n ≠ 0 → ∀ s', Rdy W M .sync v N (n - 1) w c r s' → s'.get (uz .sync v) = W.base .k6 + c → Bas W M v H win T p L x s' → s'.mem .k7 = s.mem .k7 →
      Run (code v k) W Q (code v k .main_loop) s')
    (fin : n = 0 → ∀ s', Rdr v N c r s' → Bas W M v H win T p L x s' → s'.mem .k7 = s.mem .k7 → Run (code v k) W Q (code v k .loop_finished) s') :
    Run (code v k) W Q (code v k .handle_loop) s := by
  have ei : s.get .f4 = n := by have := Y.i; cases v <;> exact this
  have K : ∀ s', Dec.Keep [.f4] s s' → Rdr v N c r s' ∧ s'.get (uz .sync v) = W.base .k6 + c ∧ Bas W M v H win T p L x s' ∧
      (∀ p, s'.get (rs v p) = w p) ∧ (∀ p, s'.get (rt .sync v p) = W.base (kt p)) := fun s' K =>
    ⟨Y.R.same fun r h => K.r r (by cases v <;> revert r <;> decide), (K.r _ (by cases v <;> decide)).trans hz, B.same (fun r h => K.r r (by cases v <;> revert r <;> decide)) K.m,
      fun p => (K.r _ (by cases v <;> cases p <;> decide)).trans (Y.w p), fun p => (K.r _ (by cases v <;> cases p <;> decide)).trans (Y.T.a p)⟩
  by_cases n0 : n = 0
  · have key := fun s' (K' : Dec.Keep [.f4] s s') => fin n0 s' (K s' K').1 (K s' K').2.2.1 (K'.m _)
    clear go fin K
    cases v <;> dsimp only [St.get] at ei <;>
    · ub
      x1
      refine Run.br false (by simp only [holds, ei]; exact congrArg (fun b => some (!b)) (neg_0 n0)) (fun q => by cases q) fun _ => ?_
      exact .jmp (key _ (by kp))
  · have key := fun s' (K' : Dec.Keep [.f4] s s') (e : s'.get .f4 = n - 1) => go n0 s' ⟨(K s' K').1, ⟨(K s' K').2.2.2.2, fun p => (K'.m _).trans (Y.T.m p)⟩, (K s' K').2.2.2.1,
      by cases v <;> exact e, (K'.m _).trans Y.k⟩ (K s' K').2.1 (K s' K').2.2.1 (K'.m _)
    clear go fin K
    cases v <;> dsimp only [St.get] at ei <;>
    · ub
      x1
      refine Run.br true (by simp only [holds, ei]; simp only [neg_1 n0 (by omega)]; rfl) (fun _ => ?_) fun q => by cases q
      exact key _ (by kp) (by dsimp only [St.get]; omega)
end Zstd.Sync
