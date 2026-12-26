import Zstd.Dec.Fill
import Zstd.Dec.Table
/-! All reads for a sequence, for `decode` and `decodeSync`: from the refill in `main_loop` to `skip_update`. The two differ in where they keep the three
numbers until then. `Sto` says what the proof needs to know of that. -/
set_option linter.unusedSimpArgs false
namespace Zstd.Dec
open Zstd.Asm Zstd.Seq
open Zstd.Huff (V)

/-- `m` is `m0`, but for 8 bytes at `a`, which hold `x`. -/
structure Upd (m m0 : Nat → Byte) (a x : Nat) : Prop where
  val : le m a 8 = x
  rest : ∀ i, i < a ∨ a + 8 ≤ i → m i = m0 i
theorem Upd.put {m m0 : Nat → Byte} {a x y : Nat} (h : Upd m m0 a x) (hy : y < W64) : Upd (put m a 8 (byteOf y)) m0 a y :=
  ⟨le_put hy, fun i hi => by simp only [Asm.put]; rw [ite_eq_right (by omega)]; exact h.rest i hi⟩
/-- What a function leaves in the end of the reader, which is at byte `c` of the stream with `r` bits used, and of the repeated offsets. -/
structure Back (W : World) (N c r : Nat) (x : Prev) (u : St) : Prop where
  p1 : le (u.mem .k0) (W.base .k0 + 144) 8 = x.r1
  p2 : le (u.mem .k0) (W.base .k0 + 152) 8 = x.r2
  p3 : le (u.mem .k0) (W.base .k0 + 160) 8 = x.r3
  val : le (u.mem .k1) (W.base .k1 + 24) 8 = word N c
  cur : le (u.mem .k1) (W.base .k1 + 32) 8 = c
  bits : le (u.mem .k1) (W.base .k1 + 40) 1 = r

/-! More registers: how many sequences are left after this one; the number of extra bits of its offset; and where the reader is in memory, between two
sequences. -/
def ui : U → V → R | .dec, .arm64 => .f0 | _, _ => .f4
def ue (u : U) : V → R | .bmi2 => rp u .bmi2 | _ => .ax
def uz (u : U) : V → R | .arm64 => rp u .arm64 | _ => .f0
/-- What the reads may change, and what they need. -/
def chg (u : U) (v : V) : List R := uz u v :: rs v .ll :: rs v .ml :: rs v .off :: tmp u v
def use (u : U) (v : V) : List R := [rv v, rr v, rc v, rp u v, uz u v, ui u v, rs v .ll, rs v .ml, rs v .off, rt u v .ll, rt u v .ml, rt u v .off]

variable {Lab : Type}
def pr (u : U) (v : V) : List (Ln Lab) := match v with | .arm64 => [] | v => [.i (.mov (rp u v) (.r .f0))]
/-- Keeps where the reader is, and how many extra bits the offset had. -/
def las (u : U) (v : V) : List (Ln Lab) := match v with
  | .amd64 => [.i (.mov .f0 (.r (rp u .amd64))), .i (.mov .ax (.r .r9)), .i (.shr .ax .ax 8), .i (.ubfx .ax .ax 0 8)]
  | .bmi2 => [.i (.mov .f0 (.r (rp u .bmi2))), .i (.mov .cx (.i 2056)), .i (.bextr (rp u .bmi2) .r8 .cx)]
  | .arm64 => [.i (.ubfx .ax .r9 8 8)]
/-- The names of the blocks. -/
structure Names (Lab : Type) where
  (main fill slow chk fill2 slow2 chk2 over skip : Lab)
/-- The first two numbers, and the third with what follows. `st p` is the code that puts number `p` where the function keeps it. -/
def front (u : U) (v : V) (st : Part → List (Ln Lab)) (rest : List (Ln Lab)) : List (Ln Lab) := exc u v .off ++ (st .off ++ (exc u v .ml ++ (st .ml ++ rest)))
def tail (u : U) (v : V) (st : Part → List (Ln Lab)) (l : Lab) : List (Ln Lab) :=
  exc u v .ll ++ (st .ll ++ (las u v ++ (.i (.cmp (ui u v) (.i 0)) :: .jcc .e l :: (sta u v ++ [.jmp l]))))
/-- The blocks of a function that reads sequences. -/
structure Reads (code : Lab → List (Ln Lab)) (u : U) (v : V) (z : Fills) (st : Part → List (Ln Lab)) (L : Names Lab) : Prop where
  main : code L.main = pr u v ++ flc u v L.slow L.fill
  slow : code L.slow = slc u v L.slow L.chk L.fill
  chk : code L.chk = chc v L.over L.fill
  rest : match z with
    | .two => code L.fill = front u v st (flc u v L.slow2 L.fill2) ∧ code L.slow2 = slc u v L.slow2 L.chk2 L.fill2 ∧ code L.chk2 = chc v L.over L.fill2 ∧
        code L.fill2 = tail u v st L.skip
    | .one => code L.fill = front u v st (tail u v st L.skip)

variable {W : World} {M : K → Nat → Byte} {Q : St → Prop} {code : Lab → List (Ln Lab)} {rest : List (Ln Lab)} {s : St} {u : U} {v : V} {z : Fills}
  {sz lim : Part → Nat} {N n c r : Nat} {w : Part → Nat} {st : Part → List (Ln Lab)} {L : Names Lab}

/-- What the reads need stays. -/
structure Same (u : U) (v : V) (s s' : St) : Prop where
  r : ∀ r, r ∈ use u v → s'.get r = s.get r
  m : ∀ p, s'.mem (kt p) = s.mem (kt p)
  k : s'.mem (ks u) = s.mem (ks u)
/-- `I l` holds when the numbers `l` are in their places, the last first. -/
structure Sto (code : Lab → List (Ln Lab)) (W : World) (Q : St → Prop) (u : U) (v : V) (st : Part → List (Ln Lab)) (I : List (Part × Nat) → St → Prop) : Prop where
  keep : ∀ {l s s'}, I l s → Keep (chg u v) s s' → I l s'
  st : ∀ p {l s x rest}, I l s → s.get (rg v) = x → x < W64 → (∀ s', Same u v s s' → I ((p, x) :: l) s' → Run code W Q rest s') → Run code W Q (st p ++ rest) s
/-- The reader's state: the bits, the tables, the states of the three parts, and how many sequences are left. -/
structure Rdy (W : World) (M : K → Nat → Byte) (u : U) (v : V) (N n : Nat) (w : Part → Nat) (c r : Nat) (s : St) : Prop where
  R : Rdr v N c r s
  T : Tabs u v W M s
  w : ∀ p, s.get (rs v p) = w p
  i : s.get (ui u v) = n
  k : s.mem (ks u) = M (ks u)
theorem Rdr.same (R : Rdr v N c r s) {s' : St} (h : ∀ r, r ∈ [rv v, rr v, rc v] → s'.get r = s.get r) : Rdr v N c r s' :=
  ⟨(h _ (by simp)).trans R.val, (h _ (by simp)).trans R.r, (h _ (by simp)).trans R.c⟩
theorem Rdy.same (H : Rdy W M u v N n w c r s) {s' : St} (S : Same u v s s') : Rdy W M u v N n w c r s' :=
  ⟨H.R.same fun r h => S.r r (List.mem_append_left (as := [rv v, rr v, rc v]) _ h),
    ⟨fun p => (S.r _ (by cases p <;> simp [use])).trans (H.T.a p), fun p => (S.m p).trans (H.T.m p)⟩, fun p => (S.r _ (by cases p <;> simp [use])).trans (H.w p),
    (S.r _ (by simp [use])).trans H.i, S.k.trans H.k⟩
/-- After a read that leaves the states alone. -/
theorem Rdy.keep (H : Rdy W M u v N n w c r s) {s' : St} {c' r' : Nat} (S : Keep (uz u v :: tmp u v) s s') (R : Rdr v N c' r' s') : Rdy W M u v N n w c' r' s' :=
  ⟨R, ⟨fun p => (S.r _ (by cases u <;> cases v <;> cases p <;> decide)).trans (H.T.a p), fun p => (S.m _).trans (H.T.m p)⟩,
    fun p => (S.r _ (by cases u <;> cases v <;> cases p <;> decide)).trans (H.w p), (S.r _ (by cases u <;> cases v <;> decide)).trans H.i, (S.m _).trans H.k⟩
theorem Keep.uz {s s' : St} (K : Keep (tmp u v) s s') : Keep (Dec.uz u v :: tmp u v) s s' := K.mono fun _ h => List.mem_cons_of_mem _ h
theorem tmp_chg (u : U) (v : V) : ∀ r, r ∈ tmp u v → r ∈ chg u v := by cases u <;> cases v <;> decide
theorem fl_keep (cl : List R) (a b c : Option Bool) : Keep cl s (s.fl a b c) := ⟨fun r _ => by cases r <;> rfl, fun k => by cases k <;> rfl⟩

theorem pr_ok (h : s.get (uz u v) = W.base (ks u) + c) (H : Rdy W M u v N n w c r s)
    (go : ∀ s', s'.get (rp u v) = W.base (ks u) + c → Rdy W M u v N n w c r s' → Keep (tmp u v) s s' → Run code W Q rest s') : Run code W Q (pr u v ++ rest) s := by
  have key := fun (s' : St) hp (K : Keep [rp u v] s s') =>
    have K' := K.mono (cl' := tmp u v) (by cases u <;> cases v <;> decide)
    go s' hp (H.keep K'.uz (H.R.same fun r h => K.r r (by cases u <;> cases v <;> revert r <;> decide))) K'
  cases v with
  | arm64 => exact go s h H .rfl
  | _ => cases u <;> simp only [pr, rp, List.cons_append, List.nil_append] <;> · x1; exact key _ h (by kp)

theorem las_ok {o : Nat} (hw : s.get (rs v .off) = o) (go : ∀ s', s'.get (ue u v) = o / 256 % 256 → s'.get (uz u v) = s.get (rp u v) →
    Keep [ue u v, .cx, uz u v] s s' → Run code W Q rest s') : Run code W Q (las u v ++ rest) s := by
  subst hw
  cases v with
  | arm64 =>
    simp only [las, List.cons_append, List.nil_append]
    x1
    cases u <;> exact go _ rfl rfl (by kp)
  | _ =>
    cases u <;> simp only [las, rp, List.cons_append, List.nil_append] <;>
    · repeat (x1; try simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.pow_zero, Nat.div_one])
      exact go _ rfl rfl (by kp)

/-- What the cells say of the three numbers, as Go has them: `o`, `ml` and `ll`. The offset's cell has `e` extra bits, and the format's numbers are `vs`. -/
structure Nums (e o ml ll : Nat) (vs : Part → Nat) : Prop where
  o1 : e ≤ 1 → o ≤ 2
  o2 : 1 < e → 1 ≤ o
  o3 : o < 8589934592
  m : 3 ≤ ml ∧ ml ≤ 131074
  l : ll < 131072
  v1 : vs .off = o + if e ≤ 1 then 1 else 3
  v2 : vs .ml = ml
  v3 : vs .ll = ll
/-- What `skip_update` starts from, if the format's reads give `y`: the reader is at the next sequence. -/
def Skip (code : Lab → List (Ln Lab)) (W : World) (Q : St → Prop) (M : K → Nat → Byte) (u : U) (v : V) (z : Fills) (sz lim : Part → Nat) (N n : Nat)
    (I : List (Part × Nat) → St → Prop) (l : Lab) (y : Option ((Part → Nat) × (Part → Cell) × Nat)) : Prop :=
  ∀ s c r w o ml ll e vs, Rdy W M u v N n w c r s → s.get (uz u v) = W.base (ks u) + c → s.get (ue u v) = e → I [(.ll, ll), (.ml, ml), (.off, o)] s → Nums e o ml ll vs →
    (r ≤ 64 → y = some (vs, fun p => cell p (w p), 8 * c + 64 - r)) → (64 < r → c = 0 ∧ y = none) → r < 64 ∨ c = 0 ∧ r < 200 → c + 8 ≤ W.len (ks u) ∨ c = 0 → (∀ p, Okw sz lim z p (w p)) →
    Run code W Q (code l) s

/-! Whether a sequence is the last. -/
theorem neg_0 {n : Nat} (h : n = 0) : isNeg (((n : Int) - (1 : Nat)) % W64).toNat = true := by subst h; unfold isNeg; decide
theorem neg_1 {n : Nat} (h : n ≠ 0) (h' : n < 9223372036854775808) : isNeg (n - 1) = false := by
  unfold isNeg; simp only [decide_eq_false_iff_not]; omega

/-- The sizes of the tables. -/
structure Szs (W : World) : Prop where
  l : ∀ p, W.len (kt p) = 4096
  hi : ∀ k, W.base k + W.len k < 281474976710656

theorem tail_ok {I} (A : Sto code W Q u v st I) (G : Szs W) (T : Ks W M z sz lim) {c2 r2 : Nat} (H : Rdy W M u v N n w c2 r2 s) (hp : s.get (rp u v) = W.base (ks u) + c2)
    (hw : ∀ p, Okw sz lim z p (w p)) (hc : c2 + 8 ≤ W.len (ks u) ∨ c2 = 0) {go gm : Nat} (hr : r ≤ 64) (g1 : Got N c r (w .off / 256 % 256) go)
    (g2 : Got N c (r + w .off / 256 % 256) (w .ml / 256 % 256) gm) (e : 8 * c2 + (r + w .off / 256 % 256 + w .ml / 256 % 256) = 8 * c + r2)
    (h1 : r + w .off / 256 % 256 + w .ml / 256 % 256 ≤ 64 ∨ c = 0) (hI : I [(.ml, w .ml / 4294967296 + gm), (.off, w .off / 4294967296 + go)] s)
    (hB : r2 + w .ll / 256 % 256 + w .ll % 256 + w .ml % 256 + w .off % 256 < 64 ∨ c2 = 0) (h110 : r2 ≤ 110) {l : Lab}
    (good : Skip code W Q M u v z sz lim N n I l (pre (tab W M) N (n == 0) (fun p => cell p (w p)) (8 * c + 64 - r))) : Run code W Q (tail u v st l) s := by
  have b1 := (hw .ll).bits (T.le _); have b2 := (hw .ml).bits (T.le _); have b3 := (hw .off).bits (T.le _)
  have el := ((hw .ll).ll (g := 0) (Nat.pow_pos (by decide))).1
  obtain ⟨no, n1, n2⟩ := (hw .off).off g1.lt
  obtain ⟨_, nm⟩ := (hw .ml).ml g2.lt
  have wl := (hw .off).lt
  have lo := pow30 g1.lt (by omega)
  unfold tail
  refine exc_ok u v .ll H.R (H.w _) (hw _).lt (by omega) (by omega) fun s1 gl g3 R1 a1 p1 K1 => ?_
  have nl := ((hw .ll).ll g3.lt).2
  refine A.st .ll (A.keep hI (K1.mono (tmp_chg u v))) a1 (by omega) fun s2 S2 I2 => ?_
  have H2 := (H.keep K1.uz R1).same S2
  refine las_ok (u := u) (H2.w _) fun s3 a3 z3 K3 => ?_
  have H3 := H2.keep (s' := s3) (K3.mono (by cases u <;> cases v <;> decide)) (H2.R.same fun r h => K3.r r (by cases u <;> cases v <;> revert r <;> decide))
  have I3 := A.keep I2 (K3.mono (by cases u <;> cases v <;> decide))
  have z3' : s3.get (uz u v) = W.base (ks u) + c2 := z3.trans ((S2.r _ (by simp [use])).trans (p1.trans hp))
  refine Run.i trivial ?_
  have K4 := fun cl => fl_keep (s := s3) cl (some (decide (s3.get (ui u v) = 0))) (some (decide (s3.get (ui u v) < 0))) (some (slt (s3.get (ui u v)) 0))
  have H4 := H3.keep (K4 _) (H3.R.same fun r _ => (K4 []).r r (by simp))
  have I4 := A.keep I3 (K4 _)
  have a4 := ((K4 []).r (ue u v) (by simp)).trans a3
  have z4 := ((K4 []).r (uz u v) (by simp)).trans z3'
  let gg : Part → Nat := fun | .off => go | .ml => gm | .ll => gl
  have NN : Nums (w .off / 256 % 256) (w .off / 4294967296 + go) (w .ml / 4294967296 + gm) (w .ll / 4294967296 + gl) fun p => (cell p (w p)).base + gg p :=
    ⟨n1, n2, by omega, nm, nl, Nat.add_right_comm .., by simp only [cell, gg, Nat.add_zero], by simp only [cell, gg, Nat.add_zero]⟩
  have ei := H3.i
  refine Run.br (decide (s3.get (ui u v) = 0)) rfl (fun q0 => ?_) fun q0 => ?_ <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, ei] at q0
  · have l0 : (n == 0) = true := by simp [q0]
    rw [l0] at good
    obtain ⟨y1, y2⟩ := pre_ok (T := tab W M) (N := N) (c := c) (r := r) (c2 := c2) (r2 := r2) (r3 := r2 + w .ll / 256 % 256) (last := true) (s := fun p => cell p (w p)) (g := gg)
      (gs := fun _ => 0) hr g1 g2 e g3 (fun h => by cases h) rfl h1
    exact good _ _ _ _ _ _ _ _ _ H4 z4 a4 I4 NN y1 (fun h => ⟨by omega, y2 h (by omega)⟩) (by omega) hc hw
  · have l0 : (n == 0) = false := by simp [q0]
    rw [l0] at good
    refine sta_ok u v H4.R H4.T H4.w (fun p => (hw p).good (T.le p)) (by omega) G.l G.hi fun s5 gs G3 R5 a5 K5 => .jmp ?_
    obtain ⟨y1, y2⟩ := pre_ok (T := tab W M) (N := N) (c := c) (r := r) (c2 := c2) (r2 := r2) (r3 := r2 + w .ll / 256 % 256 + w .ll % 256 + w .ml % 256 + w .off % 256)
      (last := false) (s := fun p => cell p (w p)) (g := gg) (gs := gs) hr g1 g2 e g3 (fun _ => G3)
      (by simp only [Bool.false_eq_true, ite_false, cell]; omega) h1
    have c0 := fun h => hB.resolve_left (Nat.not_lt_of_le (Nat.le_of_lt h))
    have lt : r2 + w .ll / 256 % 256 + w .ll % 256 + w .ml % 256 + w .off % 256 < 200 := by clear hB h1 e; omega
    have H5 : Rdy W M u v N n (fun p => tabw W M p (w p / 65536 % 65536 + gs p)) c2 (r2 + w .ll / 256 % 256 + w .ll % 256 + w .ml % 256 + w .off % 256) s5 :=
      ⟨R5, ⟨fun p => (K5.r _ (by cases u <;> cases v <;> cases p <;> decide)).trans (H4.T.a p), fun p => (K5.m _).trans (H4.T.m p)⟩, a5,
        (K5.r _ (by cases u <;> cases v <;> decide)).trans H4.i, (K5.m _).trans H4.k⟩
    exact good _ _ _ _ _ _ _ _ _ H5 ((K5.r _ (by cases u <;> cases v <;> decide)).trans z4) ((K5.r _ (by cases u <;> cases v <;> decide)).trans a4)
      (A.keep I4 (K5.mono (by cases u <;> cases v <;> decide))) NN y1 (fun h => ⟨c0 h, y2 h (c0 h)⟩) (hB.imp_right fun q => ⟨q, lt⟩) hc
      fun p => (hw p).next T (G3.lt p)

/-- The first two numbers. -/
theorem front_ok {I} (A : Sto code W Q u v st I) (H : Rdy W M u v N n w c r s) (hp : s.get (rp u v) = W.base (ks u) + c) (hI : I [] s)
    (hw : ∀ p, Okw sz lim z p (w p)) (hr : r ≤ 64)
    (go : ∀ s' go gm, Got N c r (w .off / 256 % 256) go → Got N c (r + w .off / 256 % 256) (w .ml / 256 % 256) gm →
      I [(.ml, w .ml / 4294967296 + gm), (.off, w .off / 4294967296 + go)] s' → Rdy W M u v N n w c (r + w .off / 256 % 256 + w .ml / 256 % 256) s' →
      s'.get (rp u v) = W.base (ks u) + c → Run code W Q rest s') : Run code W Q (front u v st rest) s := by
  have wo := (hw .off).lt; have wm := (hw .ml).lt
  have o1 := ((hw .off).off (g := 0) (Nat.pow_pos (by decide))).1
  have o2 := ((hw .ml).ml (g := 0) (Nat.pow_pos (by decide))).1
  refine exc_ok u v .off H.R (H.w _) wo (by omega) (by omega) fun s1 g1 G1 R1 a1 p1 K1 => ?_
  have l1 := pow30 G1.lt (by omega)
  refine A.st .off (A.keep hI (K1.mono (tmp_chg u v))) a1 (by omega) fun s2 S2 I2 => ?_
  have H2 := (H.keep K1.uz R1).same S2
  refine exc_ok u v .ml H2.R (H2.w _) wm (by omega) (by omega) fun s3 g3 G3 R3 a3 p3 K3 => ?_
  have l3 := pow30 G3.lt (by omega)
  refine A.st .ml (A.keep I2 (K3.mono (tmp_chg u v))) a3 (by omega) fun s4 S4 I4 => ?_
  exact go s4 g1 g3 G1 G3 I4 ((H2.keep K3.uz R3).same S4) ((S4.r _ (by simp [use])).trans (p3.trans ((S2.r _ (by simp [use])).trans (p1.trans hp))))

theorem fit {r c d n : Nat} (h : r ≤ 7 ∨ c = 0) (hd : d ≤ n) (hn : n ≤ 56) : r + d < 64 ∨ c = 0 := h.imp (fun _ => by omega) id
theorem back {a c' l : Nat} (h : a + 8 ≤ l ∨ a = 0) (h' : c' ≤ a) : c' + 8 ≤ l ∨ c' = 0 := by omega
/-- **All reads for a sequence are the format's.** -/
theorem reads_ok {I} (B : Reads code u v z st L) (A : Sto code W Q u v st I) (G : Szs W) (T : Ks W M z sz lim) (hN : N = le (M (ks u)) (W.base (ks u)) (W.len (ks u)))
    (H : Rdy W M u v N n w c r s) (hz : s.get (uz u v) = W.base (ks u) + c) (hI : I [] s) (hw : ∀ p, Okw sz lim z p (w p)) (hr : r ≤ 64 ∨ c = 0) (hr' : r < 200)
    (hc : c + 8 ≤ W.len (ks u) ∨ c = 0)
    (over : (r ≤ 64 → pre (tab W M) N (n == 0) (fun p => cell p (w p)) (8 * c + 64 - r) = none) → ∀ l s', I l s' → s'.get (ui u v) = n → Run code W Q (code L.over) s')
    (good : r ≤ 64 → Skip code W Q M u v z sz lim N n I L.skip (pre (tab W M) N (n == 0) (fun p => cell p (w p)) (8 * c + 64 - r))) : Run code W Q (code L.main) s := by
  have h7 := G.hi (ks u)
  have b1 := (hw .ll).bits (T.le _); have b2 := (hw .ml).bits (T.le _); have b3 := (hw .off).bits (T.le _)
  have o1 := ((hw .off).off (g := 0) (Nat.pow_pos (by decide))).1
  have o2 := ((hw .ml).ml (g := 0) (Nat.pow_pos (by decide))).1
  have o3 := ((hw .ll).ll (g := 0) (Nat.pow_pos (by decide))).1
  have ki : ∀ {s s' : St}, Keep (tmp u v) s s' → s'.get (ui u v) = s.get (ui u v) := fun K => K.r _ (by cases u <;> cases v <;> decide)
  rw [B.main]
  refine pr_ok hz H fun s1 p1 H1 K1 => ?_
  have I1 := A.keep hI (K1.mono (tmp_chg u v))
  refine fill_ok u v B.slow B.chk H1.R p1 ⟨by rw [hN, H1.k], h7, hc.symm⟩ hr (by omega) (fun s2 c' r' R2 p2 e e1 e2 e3 K2 => ?_)
    fun _ h s' K => over (fun h' => by omega) _ s' (A.keep I1 (K.mono (tmp_chg u v))) ((ki K).trans H1.i)
  have r64 : r ≤ 64 := by omega
  have pe : 8 * c + 64 - r = 8 * c' + 64 - r' := by omega
  have good := good r64
  rw [pe] at over good
  have hc' : c' + 8 ≤ W.len (ks u) ∨ c' = 0 := back hc e3
  have I2 := A.keep I1 (K2.mono (tmp_chg u v))
  have B' := B.rest
  cases z with
  | one =>
    have f0 := (hw .off).few rfl; have f1 := (hw .ml).few rfl; have f2 := (hw .ll).few rfl; have f3 := T.few rfl
    simp only [cell] at f0 f1 f2
    rw [show code L.fill = _ from B']
    refine front_ok A (H1.keep K2.uz R2) p2 I2 hw e1 fun s3 go gm g1 g2 I3 H3 p3 => ?_
    have h1 := fit (d := w .off / 256 % 256 + w .ml / 256 % 256) e2 (Nat.le_refl _) (by omega)
    have hB := fit (d := w .off / 256 % 256 + w .ml / 256 % 256 + w .ll / 256 % 256 + w .ll % 256 + w .ml % 256 + w .off % 256) e2 (Nat.le_refl _) (by omega)
    simp only [← Nat.add_assoc] at h1 hB
    exact tail_ok A G T H3 p3 hw hc' e1 g1 g2 rfl (h1.imp Nat.le_of_lt id) I3 hB (by clear hB h1; omega) good
  | two =>
    obtain ⟨b1, b2, b3, b4⟩ := B'
    rw [b1]
    refine front_ok A (H1.keep K2.uz R2) p2 I2 hw e1 fun s3 go gm g1 g2 I3 H3 p3 => ?_
    refine fill_ok u v b2 b3 H3.R p3 ⟨by rw [hN, H3.k], h7, hc'.symm⟩ (by omega) (by omega) (fun s4 c2 r2 R4 p4 k k1 k2 k3 K4 => ?_)
      fun q0 h s' K => over (fun _ => ?_) _ s' (A.keep I3 (K.mono (tmp_chg u v))) ((ki K).trans H3.i)
    · rw [b4]
      have h1 := fit (d := w .off / 256 % 256 + w .ml / 256 % 256) e2 (Nat.le_refl _) (by omega)
      have hB := fit (d := w .ll / 256 % 256 + w .ll % 256 + w .ml % 256 + w .off % 256) k2 (Nat.le_refl _) (by omega)
      simp only [← Nat.add_assoc] at h1 hB
      exact tail_ok A G T (H3.keep K4.uz R4) p4 hw (back hc' k3) e1 g1 g2 k (h1.imp Nat.le_of_lt id) (A.keep I3 (K4.mono (tmp_chg u v))) hB (Nat.le_trans k1 (by decide)) good
    · exact pre_none (by simp only [need, cell]; omega)
end Zstd.Dec
