import Bridge.EncSpec
import Zstd.Enc.Inverse
/-! Facts about `Bridge/EncSpec.lean`: sequences that are written in two parts are written. -/
namespace Zstd.Enc
theorem seqs_add {T : Part → Table} {q : Nat → Seq} (a : Nat) : ∀ b x, seqs T q (a + b) x = seqs T q a (seqs T (fun j => q (a + j)) b x)
  | 0, _ => rfl
  | b + 1, x => by rw [← Nat.add_assoc, seqs, seqs_add a b, seqs]
theorem step_shift {T : Part → Table} {q : Seq} {v L : Nat} {b : Bits} {s : Part → Nat} :
    seqStep T (⟨v + 2 ^ L * b.val, L + b.len⟩, s) q = (⟨v + 2 ^ L * (seqStep T (b, s) q).1.val, L + (seqStep T (b, s) q).1.len⟩, (seqStep T (b, s) q).2) := by
  have h : ∀ (b : Bits) (y n : Nat), Bits.add ⟨v + 2 ^ L * b.val, L + b.len⟩ y n = ⟨v + 2 ^ L * (b.add y n).val, L + (b.add y n).len⟩ := fun b y n => by
    simp only [Bits.add, Nat.pow_add, Nat.mul_add, Nat.add_assoc, Bits.mk.injEq, Nat.add_left_cancel_iff, and_true]
    exact Nat.mul_left_comm ..
  simp only [seqStep, List.foldl, h]
/-- What was written before stays where it is. -/
theorem seqs_shift {T : Part → Table} {q : Nat → Seq} {v L : Nat} : ∀ n (b : Bits) (s : Part → Nat),
    seqs T q n (⟨v + 2 ^ L * b.val, L + b.len⟩, s) = (⟨v + 2 ^ L * (seqs T q n (b, s)).1.val, L + (seqs T q n (b, s)).1.len⟩, (seqs T q n (b, s)).2)
  | 0, _, _ => rfl
  | n + 1, b, s => by rw [seqs, step_shift, seqs_shift n, seqs]
theorem byte_low {v c i k : Nat} (h : i < k) : (v + 2 ^ (8 * k) * c) / 256 ^ i % 256 = v / 256 ^ i % 256 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - i - 1, by omega⟩
  rw [Nat.pow_mul, show 2 ^ 8 = 256 from rfl, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.add_mul_mod_self_left]
theorem byte_high {v c i k : Nat} (hv : v < 2 ^ (8 * k)) (h : k ≤ i) : (v + 2 ^ (8 * k) * c) / 256 ^ i % 256 = c / 256 ^ (i - k) % 256 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k + d := ⟨i - k, by omega⟩
  rw [Nat.pow_mul, show 2 ^ 8 = 256 from rfl] at *
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hv, Nat.zero_add, Nat.add_sub_cancel_left]

variable {g : In} {a b n m : Nat} {s s1 s2 : Part → Nat} {out out1 out2 : List Nat} {w w1 w2 : Wait}
theorem In.Wrote.refl (h : w.pos ≤ out.length) : g.Wrote a 0 s out w s out w :=
  ⟨rfl, ⟨Nat.le_refl _, h⟩, rfl, ⟨by simp [seqs], .inr rfl⟩, fun i hi => by omega, by simp [seqs]⟩
/-- Only the bytes before `pos` matter, of what was there and of what is there. -/
theorem In.Wrote.regrow (h : g.Wrote a n s out w s1 out1 w1) (l : w1.pos ≤ out2.length) (e : out2.take w1.pos = out1.take w1.pos) : g.Wrote a n s out w s1 out2 w1 := by
  have get : ∀ i, i < w1.pos → out2.getD i 0 = out1.getD i 0 := fun i hi => by
    have := congrArg (·[i]?) e
    simp only [List.getElem?_take_of_lt hi] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
  refine ⟨h.states, ⟨h.pos.1, l⟩, ?_, h.len, fun i hi => by rw [get _ hi]; exact h.bytes i hi, h.waiting⟩
  have := congrArg (List.take w.pos) e
  rw [List.take_take, List.take_take, Nat.min_eq_left h.pos.1] at this
  exact this.trans h.before
/-- First the `n` sequences from `a + m` on, and then the `m` from `a` on. -/
theorem In.Wrote.trans (h : g.Wrote (a + m) n s out w s1 out1 w1) (k : g.Wrote a m s1 out1 w1 s2 out2 w2) : g.Wrote a (m + n) s out w s2 out2 w2 := by
  have p1 := h.pos; have p2 := k.pos; have l1 := h.len.1; have l2 := k.len.1
  have q : (fun j => g.seq a (m + j)) = g.seq (a + m) := funext fun j => by simp only [In.seq, Nat.add_assoc]
  generalize hR : seqs g.table (g.seq (a + m)) n (⟨w.c, w.nb⟩, s) = R at *
  generalize hK : seqs g.table (g.seq a) m (⟨w1.c, w1.nb⟩, s1) = K at *
  have hst := h.states; have hb := h.bytes; have hw := h.waiting
  have kst := k.states; have kb := k.bytes; have kw := k.waiting
  rw [hR] at hst hb hw; rw [hK] at kst kb kw
  have hv := Nat.mod_lt R.1.val (Nat.two_pow_pos (8 * (w1.pos - w.pos)))
  have e : R.1.val = R.1.val % 2 ^ (8 * (w1.pos - w.pos)) + 2 ^ (8 * (w1.pos - w.pos)) * w1.c := by rw [hw]; exact (Nat.mod_add_div _ _).symm
  have E : seqs g.table (g.seq a) (m + n) (⟨w.c, w.nb⟩, s) = (⟨R.1.val % 2 ^ (8 * (w1.pos - w.pos)) + 2 ^ (8 * (w1.pos - w.pos)) * K.1.val, 8 * (w1.pos - w.pos) + K.1.len⟩, K.2) := by
    rw [seqs_add, q, hR, ← hK, ← seqs_shift, ← e, ← l1, hst]
  generalize hV : R.1.val % 2 ^ (8 * (w1.pos - w.pos)) = V at *
  refine ⟨by rw [E]; exact kst, ⟨by omega, p2.2⟩, ?_, ⟨by rw [E]; dsimp only; omega, ?_⟩, fun i hi => ?_, ?_⟩
  · have := congrArg (List.take w.pos) k.before
    rw [List.take_take, List.take_take, Nat.min_eq_left p1.1] at this
    exact this.trans h.before
  · rcases k.len.2 with x | x
    · exact .inl x
    · subst x
      have : w1.nb = K.1.len := by rw [← hK]; rfl
      rcases h.len.2 with y | y <;> omega
  · rw [E]; dsimp only
    by_cases c : w.pos + i < w1.pos
    · have b1 := hb i c
      rw [byte_low (by omega)]
      have := congrArg (·[w.pos + i]?) k.before
      simp only [List.getElem?_take_of_lt c] at this
      rw [List.getD_eq_getElem?_getD, this, ← List.getD_eq_getElem?_getD, b1, e, byte_low (by omega)]
    · have b2 := kb (w.pos + i - w1.pos) (by omega)
      rw [show w1.pos + (w.pos + i - w1.pos) = w.pos + i by omega] at b2
      rw [byte_high hv (by omega), b2, show i - (w1.pos - w.pos) = w.pos + i - w1.pos by omega]
  · rw [E, kw]; dsimp only
    rw [show 8 * (w2.pos - w.pos) = 8 * (w1.pos - w.pos) + 8 * (w2.pos - w1.pos) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hv, Nat.zero_add]

theorem In.Fits.part (h : g.Fits 0 n s) (l : a + m ≤ n) : g.Fits a m s := by
  obtain ⟨ok, h0, h⟩ := h
  refine ⟨ok, h0, fun p s j hs hj => ?_⟩
  have := h p s (a + j) hs (by omega)
  simp only [In.seq, Nat.zero_add] at this ⊢; exact this
/-- The states behind the last sequences are good for those before. -/
theorem In.Fits.rest (h : g.Fits 0 (a + m) s) (b : Bits) : g.Fits 0 a (seqs g.table (g.seq a) m (b, s)).2 := by
  obtain ⟨ok, h0, h⟩ := h
  refine ⟨ok, ?_, fun p s j hs hj => h p s j hs (by omega)⟩
  have H : ∀ (m' : Nat), m' ≤ m → ∀ b s, (∀ p, ok p (s p)) → ∀ p, ok p ((seqs g.table (g.seq a) m' (b, s)).2 p) := by
    intro m' hm
    induction m' with
    | zero => exact fun _ _ h => h
    | succ m' ih =>
      intro b s hs
      refine ih (by omega) _ _ fun p => ?_
      have := (h p (s p) (a + m') (hs p) (by omega)).2.2.2.1
      simp only [In.seq, Nat.zero_add] at this ⊢; exact this
  exact H m (Nat.le_refl _) b s h0
theorem In.Fits.next {k : Nat} (h : g.Fits 0 n s) (r : g.Wrote a m s out w s1 out1 w1) (e : n = a + m) (e' : k = a) : g.Fits 0 k s1 := by
  subst e; subst e'; rw [r.states]; exact h.rest _
theorem seqs_lt {T : Part → Table} {q : Nat → Seq} : ∀ n {x : Bits × (Part → Nat)}, x.1.val < 2 ^ x.1.len → (seqs T q n x).1.val < 2 ^ (seqs T q n x).1.len
  | 0, _, h => h
  | n + 1, _, h => seqs_lt n (step_lt h _)
/-- No other bits are waiting than those that `nb` counts. -/
theorem In.Wrote.few (h : g.Wrote a n s out w s1 out1 w1) (f : w.c < 2 ^ w.nb) : w1.c < 2 ^ w1.nb := by
  have := seqs_lt (T := g.table) (q := g.seq a) n (x := (⟨w.c, w.nb⟩, s)) f
  rw [h.waiting]
  rw [h.len.1, Nat.pow_add] at this
  exact Nat.div_lt_of_lt_mul this
end Zstd.Enc
