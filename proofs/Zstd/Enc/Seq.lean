import Zstd.Enc.Regs
import Zstd.Enc.Contract
/-! One sequence: its bits are added to the container, and the container is written before it could run over. -/
namespace Zstd.Enc
open Zstd.Asm
open Zstd.Huff (V)

/-- The tables and the sequences that are in memory. -/
def table (W : World) (M : K → Nat → Byte) (p : Part) : Table where
  bits c := le (M (kt p)) (W.base (kt p) + c * 8) 4
  find c := (BitVec.ofNat 16 (le (M (kt p)) (W.base (kt p) + c * 8 + 4) 2)).toInt
  extra c := le (M (kt p)) (W.base (kt p) + c * 8 + 6) 1
  next i := le (M (kb p)) (W.base (kb p) + i * 2) 2
def seqAt (W : World) (M : K → Nat → Byte) (j : Nat) : Seq where
  val p := le (M .k1) (W.base .k1 + 16 * j + (8 - 4 * p.n)) 4
  code p := le (M .k1) (W.base .k1 + 16 * j + (14 - p.n)) 1

/-- What does not change. The output goes to byte `pos` on, and may have up to `lim` bits. For the states in `ok`, the tables stay in their bounds. -/
structure Fx (W : World) (M : K → Nat → Byte) (cnt pos cap lim : Nat) (n : Part → Nat) (ok : Part → Nat → Prop) : Prop where
  l0 : W.len .k0 = 120
  l1 : W.len .k1 = 16 * cnt
  l2 : W.len .k2 = cap
  lt : ∀ p, W.len (kt p) = 2048
  lb : ∀ p, W.len (kb p) = 2 * n p
  w0 : W.wr .k0 = true
  w2 : W.wr .k2 = true
  hi : ∀ k, W.base k + W.len k < 281474976710656
  room : pos + lim / 8 + 8 ≤ cap
  ok : ∀ p s j, ok p s → j < cnt → let T := table W M p; let c := (seqAt W M j).code p
    s < 65536 ∧ T.out s c ≤ p.log ∧ 0 ≤ T.place s c ∧ (T.place s c).toNat < n p ∧ ok p (T.step s c) ∧ T.extra c ≤ p.max

/-- Where the code is: at sequence `j`. -/
structure Env (W : World) (M : K → Nat → Byte) (v : V) (j : Nat) (s : St) : Prop where
  q : s.ax = W.base .k1 + 16 * j
  j : s.get (rj v) = j + 1
  tt : ∀ p, s.get (rt p) = W.base (kt p)
  tb : ∀ p, s.get (rb p) = W.base (kb p)
  m0 : s.m0 = M .k0
  m1 : s.m1 = M .k1
  t : ∀ p, s.mem (kt p) = M (kt p)
  b : ∀ p, s.mem (kb p) = M (kb p)
theorem Env.same {W M v j s s'} (h : Env W M v j s) (q : Same v s s') : Env W M v j s' :=
  ⟨q.q.trans h.q, q.j.trans h.j, fun p => (q.tt p).trans (h.tt p), fun p => (q.tb p).trans (h.tb p), q.m0.trans h.m0, q.m1.trans h.m1,
    fun p => (q.t p).trans (h.t p), fun p => (q.b p).trans (h.b p)⟩

/-- `b` has been written: `k` bytes of it are in memory, and the other `n` bits in the container. -/
structure Buf (W : World) (M : K → Nat → Byte) (pos : Nat) (v : V) (b : Bits) (k n : Nat) (s : St) : Prop where
  hold : Hold b k (s.get (rc v)) n
  n : s.get (rn v) = n
  out : s.get (ro v) = W.base .k2 + pos + k
  mem : ∀ i, i < k → s.m2 (W.base .k2 + pos + i) = byteOf b.val i
  rest : ∀ a, a < W.base .k2 + pos ∨ W.base .k2 + pos + k + 8 ≤ a → s.m2 a = M .k2 a

variable {W : World} {M : K → Nat → Byte} {cnt pos cap lim : Nat} {en : Part → Nat} {ok : Part → Nat → Prop} {v : V} {j k n : Nat} {b : Bits} {Q : St → Prop}
  {code' : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St}

theorem Buf.add (h : Buf W M pos v b k n s) {s'} {x m : Nat} (hn : n + m ≤ 64) (c : s'.get (rc v) = s.get (rc v) ||| x % 2 ^ m * 2 ^ (n % 64) % W64)
    (e : s'.get (rn v) = n + m) (o : s'.get (ro v) = s.get (ro v)) (m2 : s'.m2 = s.m2) : Buf W M pos v (b.add x m) k (n + m) s' :=
  ⟨by rw [c]; exact h.hold.add hn, e, o.trans h.out, fun i hi => by rw [m2, add_byte (by have := h.hold.len; omega)]; exact h.mem i hi, by rw [m2]; exact h.rest⟩

theorem state (p : Part) (G : Fx W M cnt pos cap lim en ok) (E : Env W M v j s) (B : Buf W M pos v b k n s) (hj : j < cnt) {S : Nat} (hS : s.get (rs v p) = S) (o : ok p S)
    (hn : n + p.log ≤ 63)
    (go : ∀ s' m, m = (table W M p).out S ((seqAt W M j).code p) → m ≤ p.log → Env W M v j s' → Buf W M pos v (b.add S m) k (n + m) s' →
      s'.get (rs v p) = (table W M p).step S ((seqAt W M j).code p) → (∀ p', p' ≠ p → s'.get (rs v p') = s.get (rs v p')) →
      s'.get (rx v p) = (table W M p).extra ((seqAt W M j).code p) → (∀ p', p'.n < p.n → s'.get (rx v p') = s.get (rx v p')) → Run code' W Q rest s') :
    Run code' W Q (stc v p ++ rest) s := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := G.ok p S j o hj
  have h1 := G.hi .k1; have l1 := G.l1; have h3 := G.hi (kt p); have l3 := G.lt p; have h6 := G.hi (kb p); have l6 := G.lb p
  have p2 : p.n ≤ 2 := by cases p <;> decide
  have pm : p.max < 32 := by cases p <;> decide
  have pl : p.log ≤ 9 := by cases p <;> decide
  have cl : (seqAt W M j).code p < 256 := le_lt1 ..
  refine st_regs v p E.q (E.tt p) (E.tb p) hS rfl B.n (c := (seqAt W M j).code p) (by rw [E.m1]; rfl) (by rw [E.t]) rfl ?_ (by rw [E.t]) rfl (by rw [E.b])
    (by simp only [Rd]; omega) (by simp only [Rd]; omega) ?_ (by omega) (by omega) ?_ o1 (by omega) ?_
  all_goals
    have en : (le (M (kt p)) (W.base (kt p) + (seqAt W M j).code p * 8) 4 + S) % W32 % W32 / 2 ^ 16 = (table W M p).out S ((seqAt W M j).code p) := by
      simp only [Table.out, table]; rw [Nat.add_comm, Nat.mod_mod]
    rw [en]
  · omega
  all_goals
    have xl : S / 2 ^ (table W M p).out S ((seqAt W M j).code p) < 65536 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) o1
    have ea : (S / 2 ^ (table W M p).out S ((seqAt W M j).code p) + sx16 (le (s.mem (kt p)) (W.base (kt p) + (seqAt W M j).code p * 8 + 4) 2)) % W64 =
        ((table W M p).place S ((seqAt W M j).code p)).toNat := by rw [E.t]; exact place_eq xl (le_lt2 ..) rfl o3
    rw [ea]
  · simp only [Rd]; omega
  · omega
  · intro s' sm r1 r2 r3 r4 r5 r6 r7 r8
    refine go s' _ rfl o2 (E.same sm) (B.add (by omega) r3 r4 r1 r2) r5 r6 ?_ r8
    rw [r7]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt o6 pm)

theorem extra (p : Part) (G : Fx W M cnt pos cap lim en ok) (E : Env W M v j s) (B : Buf W M pos v b k n s) (hj : j < cnt) {m : Nat} (hm : s.get (rx v p) = m) (hn : n + m ≤ 63)
    (go : ∀ s', Env W M v j s' → Buf W M pos v (b.add ((seqAt W M j).val p) m) k (n + m) s' → (∀ p, s'.get (rs v p) = s.get (rs v p)) →
      (∀ p', p'.n < p.n → s'.get (rx v p') = s.get (rx v p')) → Run code' W Q rest s') : Run code' W Q (exc v p ++ rest) s := by
  have h1 := G.hi .k1; have l1 := G.l1
  have p2 : p.n ≤ 2 := by cases p <;> decide
  refine ex_regs v p E.q hm rfl B.n (by rw [E.m1]; rfl) (by simp only [Rd]; omega) (by omega) (by omega) (by omega) fun s' sm r1 r2 r3 r4 r5 r6 =>
    go s' (E.same sm) (B.add (by omega) r3 r4 r1 r2) r5 r6

theorem flush (t : Left) (G : Fx W M cnt pos cap lim en ok) (E : Env W M v j s) (B : Buf W M pos v b k n s) (hn : n ≤ 63) (hl : b.len ≤ lim)
    (go : ∀ s', Env W M v j s' → Buf W M pos v b (k + n / 8) (n % 8) s' → (∀ p, s'.get (rs v p) = s.get (rs v p)) →
      (∀ p, t.has p → s'.get (rx v p) = s.get (rx v p)) → (t = .all → s'.get (re v) = s.get (re v)) → Run code' W Q rest s') : Run code' W Q (flc v t ++ rest) s := by
  have h2 := G.hi .k2; have l2 := G.l2; have r := G.room; have kl := B.hold.len
  refine fl_regs v t B.out rfl B.n (by simp only [Rd]; omega) G.w2 (by omega) (by omega) fun s' sm r1 r2 r3 r4 r5 r6 r7 => go s' (E.same sm) ?_ r5 r6 r7
  refine ⟨by rw [r3]; exact (B.hold.flush).resolve_right (by omega), r4, by rw [r1]; omega, fun i hi => ?_, fun a ha => ?_⟩ <;> rw [r2] <;> simp only [put]
  · by_cases c : i < k
    · rw [ite_eq_right (by omega)]; exact B.mem i c
    · rw [ite_eq_left (by omega), B.hold.byte]; congr 1; omega
  · rw [ite_eq_right (by omega)]; exact B.rest a (by omega)
end Zstd.Enc
