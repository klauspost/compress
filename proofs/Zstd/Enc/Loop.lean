import Zstd.Enc.Seq
/-! The loop over the sequences, and the blocks before and after it. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Enc
open Zstd.Asm
open Zstd.Huff (V)

/-- The compare of how many bits there will be with 63. -/
def chk (v : V) : List (Ln Lab) := (match v with
  | .amd64 => [.i (.lea .r14 ⟨.k0, .r13, some .r12, 0, 0, .x1⟩), .i (.add .r14 .r14 (.r .r11)), .i (.lea .cx ⟨.k0, .di, some .r14, 0, 0, .x1⟩), .i (.cmp .cx (.i 63))]
  | .bmi2 => [.i (.lea .r13 ⟨.k0, .r12, some .r11, 0, 0, .x1⟩), .i (.add .r13 .r13 (.r .r10)), .i (.lea .r14 ⟨.k0, .si, some .r13, 0, 0, .x1⟩), .i (.cmp .r14 (.i 63))]
  | .arm64 => [.i (.add .r13 .r12 (.r .r11)), .i (.add .r13 .r13 (.r .r10)), .i (.add .r14 .si (.r .r13)), .i (.cmp .r14 (.i 63))]) ++
  [.jcc .a .flush_before_extra, .jmp .add_extra]
theorem loop_eq (v : V) : code v .loop = stc v .off ++ (stc v .ml ++ (stc v .ll ++ chk v)) := by cases v <;> rfl
theorem add_eq (v : V) : code v .add_extra = exc v .ll ++ (exc v .ml ++ (exc v .off ++ (flc v .none ++ [.jmp .next]))) := by cases v <;> rfl
theorem flush_eq (v : V) : code v .flush_before_extra = flc v .all ++ (.i (.cmp (re v) (.i 56)) :: .jcc .be .add_extra ::
    (exc v .ll ++ (exc v .ml ++ (flc v .off ++ (exc v .off ++ (flc v .none ++ [.jmp .next])))))) := by cases v <;> rfl

variable {W : World} {M : K → Nat → Byte} {cnt pos cap lim : Nat} {en : Part → Nat} {ok : Part → Nat → Prop} {v : V} {j k n : Nat} {b : Bits} {Q : St → Prop} {s : St}

/-- What a block leaves as it is that only counts, or only sets the flags. -/
structure Keep (v : V) (s s' : St) : Prop where
  same : Same v s s'
  o : s'.get (ro v) = s.get (ro v)
  c : s'.get (rc v) = s.get (rc v)
  n : s'.get (rn v) = s.get (rn v)
  st : ∀ p, s'.get (rs v p) = s.get (rs v p)
  x : ∀ p, s'.get (rx v p) = s.get (rx v p)
  m2 : s'.m2 = s.m2
theorem Buf.keep (B : Buf W M pos v b k n s) {s'} (h : Keep v s s') : Buf W M pos v b k n s' :=
  ⟨by rw [h.c]; exact B.hold, h.n.trans B.n, h.o.trans B.out, by rw [h.m2]; exact B.mem, by rw [h.m2]; exact B.rest⟩
theorem chk_ok (hn : s.get (rn v) = n) {x y z : Nat} (hx : s.get (rx v .off) = x) (hy : s.get (rx v .ml) = y) (hz : s.get (rx v .ll) = z)
    (_ : n ≤ 63 ∧ x < 32 ∧ y < 32 ∧ z < 32)
    (go : n + (x + y + z) ≤ 63 → ∀ s', Keep v s s' → s'.get (re v) = x + y + z → Run (code v) W Q (code v .add_extra) s')
    (go' : 63 < n + (x + y + z) → ∀ s', Keep v s s' → s'.get (re v) = x + y + z → Run (code v) W Q (code v .flush_before_extra) s') :
    Run (code v) W Q (chk v) s := by
  have a : z + y + x = x + y + z := by omega
  cases v <;> dsimp only [rx, rn, St.get] at hn hx hy hz <;> simp only [chk, List.cons_append, List.nil_append] <;>
  · repeat (x1; try simp only [hx, hy, hz, hn, a])
    refine Run.br _ rfl (fun c => go' ?_ _ ⟨⟨rfl, rfl, fun p => by cases p <;> rfl, fun p => by cases p <;> rfl, rfl, rfl, fun p => by cases p <;> rfl,
        fun p => by cases p <;> rfl⟩, rfl, rfl, by first | rfl | exact hn.symm, fun p => by cases p <;> rfl,
        fun p => by cases p <;> first | rfl | exact hx.symm | exact hy.symm | exact hz.symm, rfl⟩ rfl)
      fun c => .jmp (go ?_ _ ⟨⟨rfl, rfl, fun p => by cases p <;> rfl, fun p => by cases p <;> rfl, rfl, rfl, fun p => by cases p <;> rfl,
        fun p => by cases p <;> rfl⟩, rfl, rfl, by first | rfl | exact hn.symm, fun p => by cases p <;> rfl,
        fun p => by cases p <;> first | rfl | exact hx.symm | exact hy.symm | exact hz.symm, rfl⟩ rfl) <;>
      simp only [Bool.not_eq_true', Bool.not_eq_false', Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at c <;> omega

/-- What `next` starts from, once the sequence `j` is written. -/
def Nx (W : World) (M : K → Nat → Byte) (pos : Nat) (Q : St → Prop) (v : V) (j : Nat) (b : Bits) (st : Part → Nat) : Prop :=
  ∀ s k n, n ≤ 7 → Env W M v j s → Buf W M pos v b k n s → (∀ p, s.get (rs v p) = st p) → Run (code v) W Q (code v .next) s

theorem add_extra (G : Fx W M cnt pos cap lim en ok) (E : Env W M v j s) (B : Buf W M pos v b k n s) (hj : j < cnt) {x : Part → Nat} (hx : ∀ p, s.get (rx v p) = x p)
    {st : Part → Nat} (hs : ∀ p, s.get (rs v p) = st p) (hn : n + (x .off + x .ml + x .ll) ≤ 63) (hl : b.len + (x .off + x .ml + x .ll) ≤ lim)
    (go : Nx W M pos Q v j (((b.add ((seqAt W M j).val .ll) (x .ll)).add ((seqAt W M j).val .ml) (x .ml)).add ((seqAt W M j).val .off) (x .off)) st) :
    Run (code v) W Q (code v .add_extra) s := by
  rw [add_eq]
  refine extra .ll G E B hj (hx _) (by omega) fun s1 E1 B1 r1 x1 => ?_
  refine extra .ml G E1 B1 hj ((x1 _ (by decide)).trans (hx _)) (by omega) fun s2 E2 B2 r2 x2 => ?_
  refine extra .off G E2 B2 hj ((x2 _ (by decide)).trans ((x1 _ (by decide)).trans (hx _))) (by omega) fun s3 E3 B3 r3 x3 => ?_
  refine flush .none G E3 B3 (by omega) (by simp only [Bits.add]; omega) fun s4 E4 B4 r4 _ _ => .jmp ?_
  exact go s4 _ _ (by omega) E4 B4 fun p => by rw [r4, r3, r2, r1]; exact hs p

theorem flush_extra (G : Fx W M cnt pos cap lim en ok) (E : Env W M v j s) (B : Buf W M pos v b k n s) (hj : j < cnt) {x : Part → Nat} (hx : ∀ p, s.get (rx v p) = x p)
    {st : Part → Nat} (hs : ∀ p, s.get (rs v p) = st p) (he : s.get (re v) = x .off + x .ml + x .ll) (hm : ∀ p, x p ≤ p.max) (hn : n ≤ 63)
    (hl : b.len + (x .off + x .ml + x .ll) ≤ lim)
    (go : Nx W M pos Q v j (((b.add ((seqAt W M j).val .ll) (x .ll)).add ((seqAt W M j).val .ml) (x .ml)).add ((seqAt W M j).val .off) (x .off)) st) :
    Run (code v) W Q (code v .flush_before_extra) s := by
  have m0 := hm .off; have m1 := hm .ml; have m2 := hm .ll
  simp only [Part.max] at m0 m1 m2
  rw [flush_eq]
  refine flush .all G E B hn (by omega) fun s1 E1 B1 r1 x1 e1 => ?_
  have hx1 := fun p => (x1 p trivial).trans (hx p)
  have hs1 := fun p => (r1 p).trans (hs p)
  have he1 := (e1 rfl).trans he
  refine Run.i trivial ?_
  have E2 : Env W M v j (next W s1 (.cmp (re v) (.i 56))) := ⟨E1.q, by have := E1.j; cases v <;> exact this, fun p => by have := E1.tt p; cases p <;> exact this,
    fun p => by have := E1.tb p; cases p <;> exact this, E1.m0, E1.m1, fun p => by have := E1.t p; cases p <;> exact this, fun p => by have := E1.b p; cases p <;> exact this⟩
  have B2 : Buf W M pos v b (k + n / 8) (n % 8) (next W s1 (.cmp (re v) (.i 56))) :=
    ⟨by have := B1.hold; cases v <;> exact this, by have := B1.n; cases v <;> exact this, by have := B1.out; cases v <;> exact this, B1.mem, B1.rest⟩
  have hx2 : ∀ p, (next W s1 (.cmp (re v) (.i 56))).get (rx v p) = x p := fun p => by have := hx1 p; cases v <;> cases p <;> exact this
  have hs2 : ∀ p, (next W s1 (.cmp (re v) (.i 56))).get (rs v p) = st p := fun p => by have := hs1 p; cases v <;> cases p <;> exact this
  refine Run.br (decide (s1.get (re v) < 56) || decide (s1.get (re v) = 56)) rfl (fun c => ?_) fun c => ?_ <;> rw [he1] at c <;>
    simp only [Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at c
  · exact add_extra G E2 B2 hj hx2 hs2 (by omega) hl go
  · refine extra .ll G E2 B2 hj (hx2 _) (by omega) fun s1 E1 B1 r1 x1 => ?_
    refine extra .ml G E1 B1 hj ((x1 _ (by decide)).trans (hx2 _)) (by omega) fun s2 E2 B2 r2 x2 => ?_
    refine flush .off G E2 B2 (by omega) (by simp only [Bits.add]; omega) fun s3 E3 B3 r3 x3 _ => ?_
    refine extra .off G E3 B3 hj ((x3 _ rfl).trans ((x2 _ (by decide)).trans ((x1 _ (by decide)).trans (hx2 _)))) (by omega) fun s4 E4 B4 r4 x4 => ?_
    refine flush .none G E4 B4 (by omega) (by simp only [Bits.add]; omega) fun s5 E5 B5 r5 _ _ => .jmp ?_
    exact go s5 _ _ (by omega) E5 B5 fun p => by rw [r5, r4, r3, r2, r1]; exact hs2 p

set_option maxHeartbeats 1000000 in
/-- A sequence. -/
theorem sequence (G : Fx W M cnt pos cap lim en ok) (E : Env W M v j s) (B : Buf W M pos v b k n s) (hj : j < cnt) {st : Part → Nat} (hs : ∀ p, s.get (rs v p) = st p)
    (o : ∀ p, ok p (st p)) (hn : n ≤ 37) (hl : b.len + 89 ≤ lim)
    (go : ∀ b' st', seqStep (table W M) (b, st) (seqAt W M j) = (b', st') → b'.len ≤ b.len + 89 → (∀ p, ok p (st' p)) → Nx W M pos Q v j b' st') :
    Run (code v) W Q (code v .loop) s := by
  have O := fun p => G.ok p (st p) j (o p) hj
  rw [loop_eq]
  refine state .off G E B hj (hs _) (o _) (by simp only [Part.log]; omega) fun s1 m1 e1 l1 E1 B1 t1 r1 x1 y1 => ?_
  simp only [Part.log] at l1
  refine state .ml G E1 B1 hj ((r1 _ (by decide)).trans (hs _)) (o _) (by simp only [Part.log]; omega) fun s2 m2 e2 l2 E2 B2 t2 r2 x2 y2 => ?_
  simp only [Part.log] at l2
  refine state .ll G E2 B2 hj ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans (hs _))) (o _) (by simp only [Part.log]; omega) fun s3 m3 e3 l3 E3 B3 t3 r3 x3 y3 => ?_
  simp only [Part.log] at l3
  have hx : ∀ p, s3.get (rx v p) = (table W M p).extra ((seqAt W M j).code p) := fun p => by
    cases p
    · exact (y3 _ (by decide)).trans ((y2 _ (by decide)).trans x1)
    · exact (y3 _ (by decide)).trans x2
    · exact x3
  have hs' : ∀ p, s3.get (rs v p) = (table W M p).step (st p) ((seqAt W M j).code p) := fun p => by
    cases p
    · exact (r3 _ (by decide)).trans ((r2 _ (by decide)).trans t1)
    · exact (r3 _ (by decide)).trans t2
    · exact t3
  have hm : ∀ p, (table W M p).extra ((seqAt W M j).code p) ≤ p.max := fun p => (O p).2.2.2.2.2
  have m0 := hm .off; have m1' := hm .ml; have m2' := hm .ll
  simp only [Part.max] at m0 m1' m2'
  have nx := go _ _ rfl (by simp only [Bits.add, List.foldl]; rw [← e1, ← e2, ← e3]; omega) (fun p => (O p).2.2.2.2.1)
  simp only [List.foldl] at nx
  rw [← e1, ← e2, ← e3] at nx
  refine chk_ok B3.n (hx _) (hx _) (hx _) (by omega) (fun c s4 K4 w4 => ?_) fun _ s4 K4 w4 => ?_
  · exact add_extra G (E3.same K4.same) (B3.keep K4) hj (fun p => (K4.x p).trans (hx p)) (fun p => (K4.st p).trans (hs' p)) c (by simp only [Bits.add]; omega) nx
  · exact flush_extra G (E3.same K4.same) (B3.keep K4) hj (fun p => (K4.x p).trans (hx p)) (fun p => (K4.st p).trans (hs' p)) w4 hm (by omega) (by simp only [Bits.add]; omega) nx

/-- The state of the encoder after the sequences from `j - 1` down to 0. -/
abbrev run (W : World) (M : K → Nat → Byte) : Nat → Bits × (Part → Nat) → Bits × (Part → Nat) := seqs (table W M) (seqAt W M)

/-- What the last block starts from. -/
def Dn (W : World) (M : K → Nat → Byte) (pos : Nat) (Q : St → Prop) (v : V) (x : Bits × (Part → Nat)) : Prop :=
  ∀ s k n, n ≤ 7 → s.m0 = M .k0 → Buf W M pos v x.1 k n s → (∀ p, s.get (rs v p) = x.2 p) → Run (code v) W Q (code v .done) s

theorem next_ok (E : Env W M v j s) (B : Buf W M pos v b k n s) {st : Part → Nat} (hs : ∀ p, s.get (rs v p) = st p) (hj : j < 281474976710656)
    (hq : W.base .k1 + 16 * j < 281474976710656)
    (go : j = 0 → ∀ s', Buf W M pos v b k n s' → (∀ p, s'.get (rs v p) = st p) → s'.m0 = M .k0 → Run (code v) W Q (code v .done) s')
    (go' : ∀ i, j = i + 1 → ∀ s', Buf W M pos v b k n s' → (∀ p, s'.get (rs v p) = st p) → Env W M v i s' → Run (code v) W Q (code v .loop) s') :
    Run (code v) W Q (code v .next) s := by
  obtain ⟨q, jj, tt, tb, m0, m1, t, bb⟩ := E
  obtain ⟨b1, b2, b3, b4, b5⟩ := B
  cases v <;> dsimp only [rj, rc, rn, ro, St.get] at jj b1 b2 b3 <;>
  · uc
    repeat x1
    refine Run.br _ rfl (fun c => ?_) fun c => .jmp (go ?_ _ ⟨b1, b2, b3, b4, b5⟩ (fun p => Eq.trans (by cases p <;> rfl) (hs p)) m0) <;>
      simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at c
    · exact go' (j - 1) (by omega) _ ⟨b1, b2, b3, b4, b5⟩ (fun p => Eq.trans (by cases p <;> rfl) (hs p))
        ⟨by dsimp only; omega, by dsimp only [rj, St.get]; omega, fun p => Eq.trans (by cases p <;> rfl) (tt p), fun p => Eq.trans (by cases p <;> rfl) (tb p), m0, m1,
          fun p => Eq.trans (by cases p <;> rfl) (t p), fun p => Eq.trans (by cases p <;> rfl) (bb p)⟩
    · omega

theorem loop (G : Fx W M cnt pos cap lim en ok) : ∀ j b st s k n, j < cnt → Env W M v j s → Buf W M pos v b k n s → (∀ p, s.get (rs v p) = st p) → (∀ p, ok p (st p)) →
    n ≤ 37 → b.len + 89 * (j + 1) ≤ lim → Dn W M pos Q v (run W M (j + 1) (b, st)) → Run (code v) W Q (code v .loop) s := by
  have h1 := G.hi .k1; have l1 := G.l1
  intro j
  induction j with
  | zero =>
    intro b st s k n hj E B hs o hn hl dn
    refine sequence G E B hj hs o hn (by omega) fun b' st' e _ _ s k n hn E B hs => next_ok E B hs (by omega) (by omega) (fun _ s' B hs m0 => ?_) fun i c => absurd c (by omega)
    refine dn s' k n hn m0 ?_ ?_ <;> simp only [seqs, e] <;> assumption
  | succ j ih =>
    intro b st s k n hj E B hs o hn hl dn
    refine sequence G E B hj hs o hn (by omega) fun b' st' e l o s k n hn E B hs => next_ok E B hs (by omega) (by omega) (fun c => absurd c (by omega)) fun i c s' B hs E => ?_
    obtain rfl : j = i := by omega
    exact ih b' st' s' k n (by omega) E B hs o (by omega) (by omega) (by rw [← e]; exact dn)
end Zstd.Enc
