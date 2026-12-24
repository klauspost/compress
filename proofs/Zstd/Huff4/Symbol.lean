import Zstd.Huff4.Regs
/-! One symbol of one stream, one reload of one stream, and by induction a group of symbols for all four, for every kind of processor. -/
namespace Zstd.Huff4
open Zstd.Asm Zstd.Huff

/-- `f`, but `x` at `i`. -/
def up (f : S → Nat) (i : S) (x : Nat) : S → Nat := fun y => if y = i then x else f y
@[simp] theorem up_same {f : S → Nat} {i x} : up f i x i = x := by simp [up]
theorem up_ne {f : S → Nat} {i x y} (h : y ≠ i) : up f i x y = f y := by simp [up, h]
theorem up_all {f : S → Nat} {x : Nat} : up (up (up (up f .s0 x) .s1 x) .s2 x) .s3 x = fun _ => x := by funext i; cases i <;> rfl

/-- What does not change: the regions are the context, the four bit readers, the table, the output and the input, of `n` bytes, whose number is `N`.
Stream `i` writes from byte `e * i` of the output on, and none writes more than `lim` bytes. -/
structure Fx (W : World) (T : Table) (z : Z) (N n e lim cap : Nat) (M2 M4 : Nat → Byte) : Prop where
  v : T.Valid
  log : T.L ≤ z.log
  l0 : W.len .k0 = 96
  l1 : W.len .k1 = 192
  l2 : W.len .k2 = 2 * 2 ^ T.L
  l3 : W.len .k3 = cap
  l4 : W.len .k4 = n
  w0 : W.wr .k0 = true
  w1 : W.wr .k1 = true
  w3 : W.wr .k3 = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
  tab : ∀ x, x < 2 ^ T.L → le M2 (W.base .k2 + 2 * x) 2 = T.entry x
  num : N = le M4 (W.base .k4) n
  le : lim ≤ e
  room : 3 * e + lim ≤ cap

/-- After `k` symbols of each stream, and then `J i` more of stream `i`, which began at bit `p i`: its window is at byte `o i`, and `c i` of the bits there
are consumed. -/
structure At (W : World) (T : Table) (N n e : Nat) (p : S → Nat) (M0 M1 M2 M3 M4 : Nat → Byte) (v : V) (k : Nat) (J o c : S → Nat) (s : St) : Prop where
  peek : s.get (rp v) = 64 - T.L
  tbl : s.dx = W.base .k2
  m0 : s.m0 = M0
  m1 : s.m1 = M1
  m2 : s.m2 = M2
  m4 : s.m4 = M4
  op : ∀ i, s.get (ro v i) = W.base .k3 + e * i.n + k
  ip : ∀ i, s.get (ri i) = W.base .k4 + o i
  bits : ∀ i, s.get (rb v i) = scont N (o i) (c i)
  at' : ∀ i, 8 * o i + 64 - c i = pos T N (p i) (k + J i)
  ol : ∀ i, o i + 8 ≤ n
  out : ∀ i a, a < k + J i → s.m3 (W.base .k3 + e * i.n + a) = BitVec.ofNat 8 (sym T N (p i) a)
  rest : ∀ a, (∀ i : S, a < e * i.n ∨ e * i.n + (k + J i) ≤ a) → s.m3 (W.base .k3 + a) = M3 (W.base .k3 + a)

variable {W : World} {T : Table} {z : Z} {N n e lim cap : Nat} {p : S → Nat} {M0 M1 M2 M3 M4 : Nat → Byte} {v : V} {k : Nat} {J o c : S → Nat} {Q : St → Prop}
  {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St}

/-- Two streams do not meet. -/
theorem far {e lim a b : Nat} {i x : S} (h : lim ≤ e) (n : x ≠ i) (ha : a < lim) (hb : b < lim) : e * x.n + a ≠ e * i.n + b := by
  cases x <;> cases i <;> first | exact absurd rfl n | (simp only [S.n]; omega)
theorem inside {e lim cap a : Nat} {i : S} (h : 3 * e + lim ≤ cap) (ha : a < lim) : e * i.n + a < cap := by cases i <;> simp only [S.n] <;> omega

theorem symbol (i : S) (G : Fx W T z N n e lim cap M2 M4) {j : Nat} (hj : J i = j) (room : ∀ x, k + J x ≤ lim) (r : k + J i < lim) (hc : c i + T.L ≤ 63)
    (h : At W T N n e p M0 M1 M2 M3 M4 v k J o c s)
    (go : ∀ c' s', c' ≤ c i + T.L → At W T N n e p M0 M1 M2 M3 M4 v k (up J i (j + 1)) o (up c i c') s' → s'.f4 = s.f4 → Run code W Q rest s') :
    Run code W Q (symc v j i ++ rest) s := by
  obtain ⟨L1, L2⟩ := G.v.log
  obtain ⟨h1, h2, m0, m1, m2, m4, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have pk : scont N (o i) (c i) / 2 ^ (64 - T.L) = Huff.peek N (pos T N (p i) (k + J i)) T.L := by rw [← h6]; exact scont_peek (by omega)
  have pl : Huff.peek N (pos T N (p i) (k + J i)) T.L < 2 ^ T.L := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have te := G.tab _ pl
  obtain ⟨b1, b2, b3⟩ := G.v.bits _ pl
  have sy : sym T N (p i) (k + J i) = T.entry (Huff.peek N (pos T N (p i) (k + J i)) T.L) / 256 := rfl
  have ps : pos T N (p i) (k + (J i + 1)) = pos T N (p i) (k + J i) - T.entry (Huff.peek N (pos T N (p i) (k + J i)) T.L) % 256 := rfl
  have a6 := h6 i
  generalize Huff.peek N (pos T N (p i) (k + J i)) T.L = x at *
  generalize T.entry x = y at *
  have u2 := G.hi .k2; have u3 := G.hi .k3; have l2 := G.l2; have l3 := G.l3
  have ins := inside (i := i) G.room r
  have sh : scont N (o i) (c i) * 2 ^ (y % 64) % W64 = scont N (o i) (c i + y % 256) := by rw [scont_shift]; congr 2; omega
  subst hj
  refine sym_regs v i (x := x) (y := y) (hL := ⟨L1, L2⟩) h1 (h5 i) (h3 i) h2 pk (by rw [m2, Nat.mul_comm x 2]; exact te) (by simp only [Rd]; omega) (by simp only [Rd]; omega) G.w3
    (by omega) (by omega) fun s' ⟨q1, q2, q3, q4, q5, q6, n0, n1, n2, n4⟩ r1 r2 r3 => go (c i + y % 256) s' (by omega) ?_ q3
  rw [sh] at r2
  refine ⟨q1.trans h1, q2.trans h2, n0.trans m0, n1.trans m1, n2.trans m2, n4.trans m4, fun x => (q4 x).trans (h3 x), fun x => ?_, fun x => ?_, fun x => ?_, h7, fun x a ha => ?_,
    fun a ha => ?_⟩
  · by_cases q : x = i
    · subst q; exact r1.trans (h4 x)
    · exact (q6 x q).trans (h4 x)
  · by_cases q : x = i
    · subst q; rw [r2, up_same]
    · rw [q5 x q, up_ne q]; exact h5 x
  · by_cases q : x = i
    · subst q; rw [up_same, up_same, ps]; omega
    · rw [up_ne q, up_ne q]; exact h6 x
  · rw [r3]; simp only [put]
    by_cases q : x = i
    · subst q; rw [up_same] at ha
      by_cases q : a = k + J x
      · subst q; rw [ite_eq_left (by omega), sy, show W.base .k3 + e * x.n + (k + J x) - (W.base .k3 + e * x.n + k + J x) = 0 by omega]
        simp only [byteOf, Nat.pow_zero, Nat.div_one]
      · rw [ite_eq_right (by omega)]; exact h8 x a (by omega)
    · rw [up_ne q] at ha
      have := room x; have := far (a := a) (b := k + J i) G.le q (by omega) r
      rw [ite_eq_right (by omega)]; exact h8 x a ha
  · rw [r3]; simp only [put]
    have hi := ha i; rw [up_same] at hi
    rw [ite_eq_right (by omega)]
    refine h9 a fun x => ?_
    by_cases q : x = i
    · subst q; omega
    · have := ha x; rwa [up_ne q] at this

theorem reload (i : S) (G : Fx W T z N n e lim cap M2 M4) (hc : c i < 64) (ho : c i / 8 ≤ o i) (h : At W T N n e p M0 M1 M2 M3 M4 v k J o c s)
    (go : ∀ s', At W T N n e p M0 M1 M2 M3 M4 v k J (up o i (o i - c i / 8)) (up c i (c i % 8)) s' → s'.f4 = s.f4 → Run code W Q rest s') :
    Run code W Q (relc v i ++ rest) s := by
  obtain ⟨h1, h2, m0, m1, m2, m4, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have u4 := G.hi .k4; have l4 := G.l4; have a7 := h7 i
  refine rel_regs v i (h5 i) (h4 i) hc ho (by rw [m4, G.num]; exact le_win (by omega)) (by simp only [Rd]; omega) (by omega)
    fun s' ⟨q1, q2, q3, q4, q5, q6, n0, n1, n2, n4⟩ r1 r2 r3 => go s' ?_ q3
  refine ⟨q1.trans h1, q2.trans h2, n0.trans m0, n1.trans m1, n2.trans m2, n4.trans m4, fun x => (q4 x).trans (h3 x), fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    by rw [r3]; exact h8, by rw [r3]; exact h9⟩
  · by_cases q : x = i
    · subst q; rw [r1, up_same]
    · rw [q6 x q, up_ne q]; exact h4 x
  · by_cases q : x = i
    · subst q; rw [r2, up_same, up_same]
    · rw [q5 x q, up_ne q, up_ne q]; exact h5 x
  · by_cases q : x = i
    · subst q; rw [up_same, up_same, ← h6 x]; omega
    · rw [up_ne q, up_ne q]; exact h6 x
  · by_cases q : x = i
    · subst q; rw [up_same]; omega
    · rw [up_ne q]; exact h7 x

/-- Symbol `j` of all four streams. -/
def row (v : V) (j : Nat) : List (Ln Lab) := symc v j .s0 ++ (symc v j .s1 ++ (symc v j .s2 ++ symc v j .s3))
theorem fits (h : T.L ≤ z.log) {j : Nat} (hj : j < z.n) : j * T.L + T.L ≤ 56 := by
  have : (j + 1) * T.L ≤ z.n * z.log := Nat.mul_le_mul hj h
  rw [Nat.succ_mul] at this
  have : z.n * z.log ≤ 56 := by cases z <;> decide
  omega

/-- The rows of a group from `j` on. -/
theorem group (G : Fx W T z N n e lim cap M2 M4) (room : k + z.n ≤ lim) {I : Nat}
    (go : ∀ c' s', (∀ i, c' i < 64) → At W T N n e p M0 M1 M2 M3 M4 v k (fun _ => z.n) o c' s' → s'.f4 = I → Run code W Q rest s') :
    ∀ m j c s, j + m = z.n → (∀ i, c i ≤ 7 + j * T.L) → At W T N n e p M0 M1 M2 M3 M4 v k (fun _ => j) o c s → s.f4 = I →
      Run code W Q ((List.range' j m).flatMap (row v) ++ rest) s
  | 0, j, c, s, q, b, h, i => by
    cases (show j = z.n from q)
    have : z.n * T.L ≤ 56 := Nat.le_trans (Nat.mul_le_mul (Nat.le_refl z.n) G.log) (by cases z <;> decide)
    exact go c s (fun i => by have := b i; omega) h i
  | m + 1, j, c, s, q, b, h, i => by
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc, row, List.append_assoc, List.append_assoc, List.append_assoc]
    have f := fits G.log (j := j) (by omega)
    have jl : (j + 1) * T.L = j * T.L + T.L := Nat.succ_mul ..
    have b0 := b .s0; have b1 := b .s1; have b2 := b .s2; have b3 := b .s3
    refine symbol .s0 G rfl (fun _ => by omega) (by omega) (by omega) h fun c0 s0 l0 h i0 => ?_
    refine symbol .s1 G rfl (fun x => by cases x <;> simp [up] <;> omega) (by simp [up]; omega) (by simp [up]; omega) h fun c1 s1 l1 h i1 => ?_
    refine symbol .s2 G rfl (fun x => by cases x <;> simp [up] <;> omega) (by simp [up]; omega) (by simp [up]; omega) h fun c2 s2 l2 h i2 => ?_
    refine symbol .s3 G rfl (fun x => by cases x <;> simp [up] <;> omega) (by simp [up]; omega) (by simp [up]; omega) h fun c3 s3 l3 h i3 => ?_
    simp [up] at l1 l2 l3
    refine group G room go m (j + 1) _ s3 (by omega) (fun x => ?_) (up_all ▸ h) (by rw [i3, i2, i1, i0]; exact i)
    cases x <;> simp [up] <;> omega
end Zstd.Huff4
