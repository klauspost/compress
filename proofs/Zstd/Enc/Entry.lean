import Zstd.Enc.Loop
/-! The first and the last block, and with them the whole function. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Enc
open Zstd.Asm
open Zstd.Huff (V)
variable {W : World} {M : K → Nat → Byte} {cnt pos cap lim : Nat} {en : Part → Nat} {ok : Part → Nat → Prop} {v : V} {j k n : Nat} {Q : St → Prop} {s : St}

/-- What the function leaves, when the sequences are written in `x`: `k` bytes of the output, and the context. -/
structure Fin (W : World) (M : K → Nat → Byte) (pos : Nat) (x : Bits × (Part → Nat)) (k n : Nat) (u : St) : Prop where
  len : x.1.len = 8 * k + n
  lt : x.1.val < 2 ^ x.1.len
  mem : ∀ i, i < k → u.m2 (W.base .k2 + pos + i) = byteOf x.1.val i
  rest : ∀ a, a < W.base .k2 + pos ∨ W.base .k2 + pos + k + 8 ≤ a → u.m2 a = M .k2 a
  pos : le u.m0 (W.base .k0 + 40) 8 = pos + k
  c : le u.m0 (W.base .k0 + 48) 8 = x.1.val / 2 ^ (8 * k)
  n : le u.m0 (W.base .k0 + 56) 8 = n
  s : ∀ p : Part, le u.m0 (W.base .k0 + (112 + 2 * p.n)) 2 = x.2 p
  m0 : ∀ a, a < W.base .k0 + 40 ∨ (W.base .k0 + 64 ≤ a ∧ a < W.base .k0 + 112) ∨ W.base .k0 + 118 ≤ a → u.m0 a = M .k0 a

set_option maxHeartbeats 1000000 in
theorem done (G : Fx W M cnt pos cap lim en ok) (a0 : W.arg 0 = W.base .k0) (a1 : le (M .k0) (W.base .k0 + 16) 8 = W.base .k2) {x : Bits × (Part → Nat)}
    (hs : ∀ p, x.2 p < 65536) (hn : n ≤ 37) (hk : pos + k < 281474976710656) (m0 : s.m0 = M .k0) (B : Buf W M pos v x.1 k n s) (r : ∀ p, s.get (rs v p) = x.2 p)
    (go : ∀ u, Fin W M pos x k n u → Q u) : Run (code v) W Q (code v .done) s := by
  obtain ⟨h, b2, b3, b4, b5⟩ := B
  have u0 := G.hi .k0; have u2 := G.hi .k2; have l0 := G.l0; have w0 := G.w0
  have xl : s.get (rc v) < W64 := Nat.lt_trans h.xlt (Nat.pow_lt_pow_right (by decide) (show n < 64 by omega))
  have hv := h.val
  generalize hx : s.get (rc v) = X at *
  have o : W.base .k2 + pos + k - W.base .k2 = pos + k := by omega
  have r0 := r .off; have r1 := r .ml; have r2 := r .ll
  have l1 := hs .off; have l2 := hs .ml; have l3 := hs .ll
  have fin : ∀ u : St, u.m2 = s.m2 → u.m0 = put (put (put (put (put (put (M .k0) (W.base .k0 + 40) 8 (byteOf (pos + k))) (W.base .k0 + 48) 8 (byteOf X))
      (W.base .k0 + 56) 8 (byteOf n)) (W.base .k0 + 112) 2 (byteOf (x.2 .off))) (W.base .k0 + 114) 2 (byteOf (x.2 .ml))) (W.base .k0 + 116) 2 (byteOf (x.2 .ll)) → Q u := by
    intro u e2 e0
    refine go u ⟨h.len, h.lt, by rw [e2]; exact b4, by rw [e2]; exact b5, ?_, ?_, ?_, fun p => ?_, fun a ha => ?_⟩ <;> rw [e0]
    · repeat rw [le_put_ne (by omega)]
      exact le_put (show pos + k < W64 by omega)
    · repeat rw [le_put_ne (by omega)]
      rw [← hv]; exact le_put xl
    · repeat rw [le_put_ne (by omega)]
      exact le_put (show n < W64 by omega)
    · cases p <;> simp only [Part.n] <;> (repeat rw [le_put_ne (by omega)]) <;> first | exact le_put l1 | exact le_put l2 | exact le_put l3
    · simp only [put]; repeat rw [ite_eq_right (by omega)]
  cases v <;> dsimp only [rc, rn, ro, rs, St.get] at hx b2 b3 r0 r1 r2 <;>
  · uc
    repeat (x1; try simp only [m0, a0, a1, b2, b3, hx, o, r0, r1, r2])
    exact .ret (fin _ rfl rfl)

theorem step_lt (T : Table) (s c : Nat) (h : ∀ i, T.next i < 65536) : T.step s c < 65536 := h _
theorem run_lt : ∀ j x, (∀ p, x.2 p < 65536) → ∀ p, (run W M j x).2 p < 65536
  | 0, _, h => h
  | j + 1, x, _ => run_lt j _ fun _ => le_lt2 ..

/-- What the context holds. -/
structure Ctx (W : World) (M : K → Nat → Byte) (cnt pos n0 : Nat) (b : Bits) (st : Part → Nat) : Prop where
  arg : W.arg 0 = W.base .k0
  seqs : 0 < cnt → le (M .k0) (W.base .k0) 8 = W.base .k1 + 16 * (cnt - 1)
  cnt : le (M .k0) (W.base .k0 + 8) 8 = cnt
  out : le (M .k0) (W.base .k0 + 16) 8 = W.base .k2
  pos : le (M .k0) (W.base .k0 + 40) 8 = pos
  c : le (M .k0) (W.base .k0 + 48) 8 = b.val
  n : le (M .k0) (W.base .k0 + 56) 8 = n0
  len : b.len = n0
  tt : ∀ p : Part, le (M .k0) (W.base .k0 + (64 + 8 * p.n)) 8 = W.base (kt p)
  tb : ∀ p : Part, le (M .k0) (W.base .k0 + (88 + 8 * p.n)) 8 = W.base (kb p)
  s : ∀ p : Part, le (M .k0) (W.base .k0 + (112 + 2 * p.n)) 2 = st p

set_option maxHeartbeats 2000000 in
theorem entry (G : Fx W M cnt pos cap lim en ok) {b : Bits} {n0 : Nat} {st : Part → Nat} (C : Ctx W M cnt pos n0 b st) (hn : n0 ≤ 37) (hb : b.val < 2 ^ n0)
    (o : 0 < cnt → ∀ p, ok p (st p)) (hl : n0 + 89 * cnt ≤ lim)
    (go : ∀ k n u, (n ≤ 7 ∨ cnt = 0) → 8 * k + n ≤ lim → Fin W M pos (run W M cnt (b, st)) k n u → Q u) (hm : ∀ k, s.mem k = M k) : Run (code v) W Q (code v .entry) s := by
  have u0 := G.hi .k0; have u1 := G.hi .k1; have u2 := G.hi .k2; have l0 := G.l0; have l1 := G.l1; have l2 := G.l2; have rm := G.room
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := C
  have t0 := a8 .off; have t1 := a8 .ml; have t2 := a8 .ll; have b0 := a9 .off; have b1 := a9 .ml; have b2 := a9 .ll
  have s0 := a10 .off; have s1 := a10 .ml; have s2 := a10 .ll
  have sl : ∀ p, st p < 65536 := fun p => by rw [← a10 p]; exact le_lt2 ..
  have m0 : s.m0 = M .k0 := hm .k0
  simp only [Part.n, Nat.reduceMul, Nat.reduceAdd] at t0 t1 t2 b0 b1 b2 s0 s1 s2
  have hold : Hold b 0 b.val n0 := ⟨by omega, by simp, by rw [a7]; exact hb⟩
  have fin : cnt = 0 → ∀ t : St, t.m0 = M .k0 → t.m2 = M .k2 → t.get (ro v) = W.base .k2 + pos → t.get (rc v) = b.val → t.get (rn v) = n0 →
      (∀ p, t.get (rs v p) = st p) → Run (code v) W Q (code v .done) t := by
    intro z t m0 m2 h1 h2 h3 h4
    subst z
    exact done G a0 a3 (x := (b, st)) (k := 0) sl hn (by omega) m0 ⟨by rw [h2]; exact hold, h3, h1, fun _ q => absurd q (Nat.not_lt_zero _), fun a _ => by rw [m2]⟩ h4
      fun u f => go 0 n0 u (.inr rfl) (by omega) f
  have lp : 0 < cnt → ∀ t : St, t.m2 = M .k2 → Env W M v (cnt - 1) t → t.get (ro v) = W.base .k2 + pos → t.get (rc v) = b.val → t.get (rn v) = n0 →
      (∀ p, t.get (rs v p) = st p) → Run (code v) W Q (code v .loop) t := by
    intro z t m2 E h1 h2 h3 h4
    refine loop G (cnt - 1) b st t 0 n0 (by omega) E ⟨by rw [h2]; exact hold, h3, h1, fun _ q => absurd q (Nat.not_lt_zero _), fun a _ => by rw [m2]⟩ h4 (o z) hn
      (by rw [a7]; omega) ?_
    rw [Nat.sub_add_cancel z]
    intro s k n hn m0 B hs
    have bl : ∀ j x, (∀ p, ok p (x.2 p)) → j ≤ cnt → (run W M j x).1.len ≤ x.1.len + 89 * j := by
      intro j
      induction j with
      | zero => intro x _ _; exact Nat.le_refl _
      | succ j ih =>
        intro x hx hj
        have O := fun p => G.ok p (x.2 p) j (hx p) (by omega)
        have := ih (seqStep (table W M) x (seqAt W M j)) (fun p => (O p).2.2.2.2.1) (by omega)
        have o1 := O .off; have o2 := O .ml; have o3 := O .ll
        simp only [Part.log, Part.max] at o1 o2 o3
        have e : (seqStep (table W M) x (seqAt W M j)).1.len ≤ x.1.len + 89 := by simp only [seqStep, List.foldl, Bits.add]; omega
        exact Nat.le_trans this (by omega)
    have := bl cnt (b, st) (o z) (Nat.le_refl _)
    simp only [a7] at this
    have := B.hold.len
    exact done G a0 a3 (run_lt _ _ sl) (by omega) (by omega) m0 B hs fun u f => go k n u (.inl hn) (by omega) f
  have c0 : cnt < 9223372036854775808 := by omega
  cases v <;>
  · uc
    repeat (x1; try simp only [m0, a0, a2, a3, a4, a5, a6, t0, t1, t2, b0, b1, b2, s0, s1, s2])
    refine Run.br _ rfl (fun c => ?_) fun c => ?_ <;> rw [slt_nn (by omega) (by omega)] at c <;>
      simp only [Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at c
    · exact fin (by omega) _ (by first | rfl | exact m0) (hm .k2) rfl rfl rfl (fun | .off => rfl | .ml => rfl | .ll => rfl)
    · have z : 0 < cnt := by omega
      refine .jmp (lp z _ (hm .k2) ⟨a1 z, ?_, fun | .off => rfl | .ml => rfl | .ll => rfl, fun | .off => rfl | .ml => rfl | .ll => rfl, by first | rfl | exact m0, hm .k1,
        fun | .off => hm .k3 | .ml => hm .k4 | .ll => hm .k5, fun | .off => hm .k6 | .ml => hm .k7 | .ll => hm .k8⟩ rfl rfl rfl (fun | .off => rfl | .ml => rfl | .ll => rfl))
      dsimp only [rj, St.get]; omega
end Zstd.Enc
