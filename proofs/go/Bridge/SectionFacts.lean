import TCB.Section
import TCB.Counts
import Bridge.WrittenBits
import Bridge.EncFacts
import Bridge.StartFacts
import Bridge.TableFacts
/-! The stream of sequences that `encodeBlock` writes, read back by the rules of RFC 8878: the first and the last bits, `In.Wrote` between them, and then `Says`. -/
namespace Zstd.Written.Ends
open Zstd.Huff (stream start stream_lt stream_byte)
open Zstd.Enc (In Wait seqs)

/-- `b` are the bits that are written behind `out`, as `encodeSeqs` counts them (`In.Wrote`). -/
def Holds (out : List Nat) (w : Bits) (b : Enc.Bits) : Prop := ∃ l, w.out = out ++ l ∧ (⟨w.c, w.nb, l⟩ : Bits).Ok ∧ (⟨w.c, w.nb, l⟩ : Bits).all = b.val ∧ (⟨w.c, w.nb, l⟩ : Bits).at = b.len
/-- The extra bits of the last sequence `q` come first. Its codes write no bits: they give the first states. -/
def opening (T : Enc.Part → Enc.Table) (q : Enc.Seq) : Enc.Bits := [Enc.Part.ll, .ml, .off].foldl (fun b p => b.add (q.val p) ((T p).extra (q.code p))) ⟨0, 0⟩
/-- And the three states last, each with the bits of its table log. A decoder reads them first: the one for literal lengths, then offsets, then match lengths. -/
def ending (b : Enc.Bits) (s L : Enc.Part → Nat) : Enc.Bits := [Enc.Part.ml, .off, .ll].foldl (fun b p => b.add (s p) (L p)) b
variable {out : List Nat} {w w' : Bits} {b : Enc.Bits} {v n : Nat}
theorem Holds.lt (h : Holds out w b) : w.c < 2 ^ w.nb := by obtain ⟨_, -, k, -⟩ := h; exact k.1
theorem Holds.added (h : Holds out w b) (a : w.Added w' v n) : Holds out w' (b.add v n) := by
  obtain ⟨l, h1, k, h2, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨q1, q2, q3⟩ := Bits.Added.all (w := ⟨w.c, w.nb, l⟩) (w' := ⟨w'.c, w'.nb, l⟩) (v := v) (n := n) ⟨rfl, a2, a3⟩ k
  exact ⟨l, a1.trans h1, q1, by rw [q3, h2, h3]; rfl, by rw [q2, h3]; rfl⟩
theorem Holds.moved (h : Holds out w b) (m : w.Moved w') : Holds out w' b := by
  obtain ⟨l, h1, k, h2, h3⟩ := h
  obtain ⟨x, m1, m2⟩ := m
  obtain ⟨q1, q2, q3⟩ := Bits.Moved.all (w := ⟨w.c, w.nb, l⟩) (w' := ⟨w'.c, w'.nb, l ++ x⟩) ⟨x, rfl, m2⟩ k
  exact ⟨l ++ x, by rw [m1, h1, List.append_assoc], q1, q3.trans h2, q2.trans h3⟩
theorem Holds.then (h : Holds out w b) (t : w.Then v n w') : Holds out w' (b.add v n) := by
  obtain ⟨_, _, a, c, d⟩ := t; exact ((h.moved a).added c).moved d
theorem opens (T : Enc.Part → Enc.Table) (q : Enc.Seq) {w0 w1 w2 w3 w4 w5 w6 : Bits} (r : w0 = ⟨0, 0, out⟩) (d1 : w0.Moved w1) (a1 : w1.Added w2 (q.val .ll) ((T .ll).extra (q.code .ll)))
    (a2 : w2.Added w3 (q.val .ml) ((T .ml).extra (q.code .ml))) (d2 : w3.Moved w4) (a3 : w4.Added w5 (q.val .off) ((T .off).extra (q.code .off))) (d3 : w5.Moved w6) : Holds out w6 (opening T q) := by
  subst r
  have h0 : Holds out ⟨0, 0, out⟩ ⟨0, 0⟩ := ⟨[], by simp, ⟨by simp, by simp⟩, by simp [Bits.all, stream], by simp [Bits.at]⟩
  exact ((((((h0.moved d1).added a1).added a2).moved d2).added a3).moved d3)
theorem finishes {s L : Enc.Part → Nat} {w0 w1 w2 w3 : Bits} {out' : List Nat} (h : Holds out w0 b) (t1 : w0.Then (s .ml) (L .ml) w1) (t2 : w1.Then (s .off) (L .off) w2)
    (t3 : w2.Then (s .ll) (L .ll) w3) (c : out' = w3.out ++ bytes (put w3.c w3.nb 1 1) ((w3.nb + 8) / 8)) :
    ∃ l, out' = out ++ l ∧ (∀ x ∈ l, x < 256) ∧ stream l = (ending b s L).val + 2 ^ (ending b s L).len ∧ l.length = (ending b s L).len / 8 + 1 := by
  have h3 := ((h.then t1).then t2).then t3
  have h4 := h3.added (w' := ⟨put w3.c w3.nb 1 1, w3.nb + 1, w3.out⟩) (v := 1) (n := 1) ⟨rfl, rfl, rfl⟩
  obtain ⟨x, x1, k, x2, x3⟩ := h4
  dsimp only at x1 k x2 x3
  obtain ⟨y1, y2, y3⟩ := k.aligned (l := x ++ bytes (put w3.c w3.nb 1 1) ((w3.nb + 8) / 8)) (by rfl)
  refine ⟨_, by rw [c, x1, List.append_assoc], y1, ?_, ?_⟩
  · rw [y2, x2]; show (ending b s L).val + 1 % 2 ^ 1 * 2 ^ (ending b s L).len = _; simp
  · rw [y3, x3]; show ((ending b s L).len + 1 + 7) / 8 = _; omega
/-- **`Holds` fits onto `In.Wrote`.** `buf` is the slice up to its capacity, so the output is its first `pos` bytes. -/
theorem Holds.wrote {out buf buf' : List Nat} {w : Bits} {b : Enc.Bits} {g : In} {a n : Nat} {s s' : Enc.Part → Nat} {w' : Wait} (h : Holds out w b) (hb : buf.take w.out.length = w.out)
    (W : g.Wrote a n s buf ⟨w.c, w.nb, w.out.length⟩ s' buf' w') (hn : w.nb < 64) :
    Holds out ⟨w'.c, w'.nb, buf'.take w'.pos⟩ (seqs g.table (g.seq a) n (b, s)).1 ∧ s' = (seqs g.table (g.seq a) n (b, s)).2 ∧ w'.nb < 64 := by
  have few := W.few h.lt
  obtain ⟨l, e, ok, v, at'⟩ := h
  have p1 := W.pos; have st := W.states; have be := W.before; have ln := W.len; have by' := W.bytes; have wa := W.waiting
  dsimp only at p1 st be ln by' wa few
  simp only [Bits.all, Bits.at] at v at'
  generalize hR : seqs g.table (g.seq a) n (⟨w.c, w.nb⟩, s) = R at *
  have E : seqs g.table (g.seq a) n (b, s) = (⟨stream l + 2 ^ (8 * l.length) * R.1.val, 8 * l.length + R.1.len⟩, R.2) := by
    rw [← hR, ← Enc.seqs_shift]; congr 2
    cases b; simp only [Enc.Bits.mk.injEq]; dsimp only at v at'
    exact ⟨by rw [← v, Nat.mul_comm], by omega⟩
  have hl : buf'.take w'.pos = w.out ++ bytes R.1.val (w'.pos - w.out.length) := by
    refine List.ext_getElem? fun i => ?_
    rcases Nat.lt_or_ge i w.out.length with q | q
    · have := congrArg (·[i]?) (be.trans hb)
      simp only [List.getElem?_take_of_lt q] at this
      rw [List.getElem?_take_of_lt (by omega), this, List.getElem?_append_left q]
    · rw [List.getElem?_append_right q]
      rcases Nat.lt_or_ge i w'.pos with q' | q'
      · rw [List.getElem?_take_of_lt q']
        have z := by' (i - w.out.length) (by omega)
        rw [show w.out.length + (i - w.out.length) = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at z
        rw [List.getElem?_eq_getElem (by omega), z]
        have gb : ∀ (k c j : Nat), j < k → (bytes c k)[j]? = some (c / 256 ^ j % 256) := by
          intro k; induction k with
          | zero => intro c j h; omega
          | succ k ih =>
            intro c j h; unfold bytes
            cases j with
            | zero => simp
            | succ j => rw [List.getElem?_cons_succ, ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 256]
        rw [gb _ _ _ (by omega)]
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [bytes_length]; omega)]
  refine ⟨⟨l ++ bytes R.1.val (w'.pos - w.out.length), by rw [hl, e, List.append_assoc], ⟨few, fun x hx => (List.mem_append.1 hx).elim (ok.2 x) bytes_lt⟩, ?_, ?_⟩, by rw [E]; exact st, by
    rcases ln.2 with x | x
    · omega
    · subst x; have := ln.1; rw [← hR] at this; dsimp only [seqs] at this; omega⟩
  · have z := bytes_stream (w'.pos - w.out.length) R.1.val
    rw [E]; simp only [Bits.all, stream_append, List.length_append, bytes_length, wa]
    generalize w'.pos - w.out.length = k at *
    rw [Nat.mul_add 8, Nat.pow_add, Nat.add_assoc, Nat.mul_left_comm (R.1.val / _), Nat.mul_comm (stream (bytes _ _)), ← Nat.mul_add, z]
  · rw [E]; simp only [Bits.at, List.length_append, bytes_length]; have := ln.1; omega

theorem start_of_mark {l : List Nat} {v P : Nat} (hl : ∀ x ∈ l, x < 256) (e : stream l = v + 2 ^ P) (hv : v < 2 ^ P) (len : l.length = P / 8 + 1) : l.getLastD 0 ≠ 0 ∧ start l = P := by
  have big : 2 ^ P ≤ stream l := by omega
  have k2 : stream l < 2 ^ (P + 1) := by rw [Nat.pow_succ]; omega
  have last : l.getLastD 0 = stream l / 2 ^ (8 * (P / 8)) := by
    have q := stream_byte hl (P / 8)
    have r := stream_lt hl
    rw [len, show 8 * (P / 8 + 1) = 8 * (P / 8) + 8 by omega, Nat.pow_add] at r
    rw [Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm]; exact r)] at q
    rw [q, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, len, Nat.add_sub_cancel]
  have lo : 2 ^ (P - 8 * (P / 8)) ≤ stream l / 2 ^ (8 * (P / 8)) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by rw [← Nat.pow_add, show P - 8 * (P / 8) + 8 * (P / 8) = P by omega]; exact big)
  have pos := Nat.two_pow_pos (P - 8 * (P / 8))
  have lg : (stream l / 2 ^ (8 * (P / 8))).log2 = P - 8 * (P / 8) :=
    (Nat.log2_eq_iff (by omega)).2 ⟨lo, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by rw [← Nat.pow_add, show P - 8 * (P / 8) + 1 + 8 * (P / 8) = P + 1 by omega]; exact k2)⟩
  exact ⟨by rw [last]; omega, by unfold start; rw [last, lg, len]; omega⟩

/-- **The whole stream.** The last sequence is number `n`, `s0` are the states that `init` gives, and `w` the writer behind the opening. The loop writes the `n` before it, and `out'` is what
`close` leaves. Then a decoder finds the end mark, reads three states, the numbers of all sequences in their order, and nothing is left: the last bit it reads is bit 0. -/
theorem whole {g : In} {n : Nat} {s0 s' L size : Enc.Part → Nat} {out buf buf' out' : List Nat} {w w1 w2 w3 : Bits} {w' : Wait} {D : Seq.Part → Nat → Seq.Cell} {base : Enc.Part → Nat → Nat}
    {ok : Enc.Part → Nat → Prop}
    (h : Holds out w (opening g.table (g.seq 0 n))) (hn : w.nb < 64) (hb : buf.take w.out.length = w.out)
    (W : g.Wrote 0 n s0 buf ⟨w.c, w.nb, w.out.length⟩ s' buf' w')
    (f1 : (⟨w'.c, w'.nb, buf'.take w'.pos⟩ : Bits).Then (s' .ml) (L .ml) w1) (f2 : w1.Then (s' .off) (L .off) w2) (f3 : w2.Then (s' .ll) (L .ll) w3)
    (c : out' = w3.out ++ bytes (put w3.c w3.nb 1 1) ((w3.nb + 8) / 8))
    (u : ∀ p j, j < n → Enc.Undoes (g.table p) (D p.dec) (base p) (size p) (ok p) ((g.seq 0 j).code p)) (o : ∀ p, ok p (s0 p)) (sz : ∀ p s, ok p s → s % 2 ^ L p = s - size p)
    /- `Inits` and `BitsSet`: the first state is in a cell for the code of the last sequence. -/
    (i : ∀ p, (D p.dec (s0 p - size p)).base = base p ((g.seq 0 n).code p) ∧ (D p.dec (s0 p - size p)).extra = (g.table p).extra ((g.seq 0 n).code p)) :
    ∃ l, out' = out ++ l ∧ (∀ x ∈ l, x < 256) ∧ l.getLastD 0 ≠ 0 ∧ ∃ x y, Dec.begin' D (stream l) (fun p => L p.enc) (start l) = some x ∧
      Enc.read D (stream l) n x = some ((List.range n).map fun j => Enc.value g.table base (g.seq 0 j), y) ∧ Seq.nums (stream l) y.1 y.2 = some (Enc.value g.table base (g.seq 0 n), 0) := by
  obtain ⟨h1, h2, h3⟩ := h.wrote hb W hn
  generalize hS : seqs g.table (g.seq 0) n (opening g.table (g.seq 0 n), s0) = S at *
  have oS : ∀ p, ok p (S.2 p) := by
    rw [← hS]
    have H : ∀ m, m ≤ n → ∀ x : Enc.Bits × (Enc.Part → Nat), (∀ p, ok p (x.2 p)) → ∀ p, ok p ((seqs g.table (g.seq 0) m x).2 p) := by
      intro m; induction m with
      | zero => exact fun _ _ h => h
      | succ m ih => exact fun hm x hx => ih (by omega) _ fun p => (u p m (by omega) _ (hx p)).1
    exact H n (Nat.le_refl _) _ o
  obtain ⟨l, e1, e2, e3, e4⟩ := finishes h1 f1 f2 f3 c
  subst h2
  have z0 : (0 : Nat) < 2 ^ 0 := by decide
  have o1 := Enc.add_lt (b := ⟨0, 0⟩) z0 ((g.seq 0 n).val .ll) ((g.table .ll).extra ((g.seq 0 n).code .ll))
  have o2 := Enc.add_lt o1 ((g.seq 0 n).val .ml) ((g.table .ml).extra ((g.seq 0 n).code .ml))
  have lt0 : (opening g.table (g.seq 0 n)).val < 2 ^ (opening g.table (g.seq 0 n)).len := Enc.add_lt o2 _ _
  have ltS : S.1.val < 2 ^ S.1.len := by rw [← hS]; exact Enc.seqs_lt n lt0
  have l1 := Enc.add_lt ltS (S.2 .ml) (L .ml)
  have l2 := Enc.add_lt l1 (S.2 .off) (L .off)
  have l3 : (ending S.1 S.2 L).val < 2 ^ (ending S.1 S.2 L).len := Enc.add_lt l2 _ _
  obtain ⟨m1, m2⟩ := start_of_mark e2 e3 l3 e4
  have H : Enc.Has (stream l) (ending S.1 S.2 L) := by unfold Enc.Has; rw [e3, Nat.add_mod_right, Nat.mod_eq_of_lt l3]
  obtain ⟨t3, H⟩ := Enc.Has.take (b := (S.1.add (S.2 .ml) (L .ml)).add (S.2 .off) (L .off)) H l2
  obtain ⟨t2, H⟩ := H.take l1
  obtain ⟨t1, H⟩ := H.take ltS
  rw [← hS] at H
  obtain ⟨r, H⟩ := Enc.read_seqs (D := D) (g.seq 0) n _ u o lt0 H
  rw [hS] at r
  obtain ⟨q3, H⟩ := Enc.Has.take (b := (Enc.Bits.add ⟨0, 0⟩ ((g.seq 0 n).val .ll) ((g.table .ll).extra ((g.seq 0 n).code .ll))).add ((g.seq 0 n).val .ml) ((g.table .ml).extra ((g.seq 0 n).code .ml))) H o2
  obtain ⟨q2, H⟩ := H.take o1
  obtain ⟨q1, H⟩ := H.take z0
  refine ⟨l, e1, e2, m1, (Enc.cells D size S.2, S.1.len), _, ?_, r, ?_⟩
  · rw [m2]; unfold Dec.begin'
    show ((Seq.take (stream l) (ending S.1 S.2 L).len (L .ll)).bind _) = _
    erw [t3]; simp only [Option.bind_some, Seq.Part.enc, Option.bind_eq_bind]
    rw [t2]; simp only [Option.bind_some]
    rw [t1]; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
    funext p; cases p <;> simp only [Enc.cells, Seq.Part.enc, sz _ _ (oS _)]
  · have i1 := i .off; have i2 := i .ml; have i3 := i .ll
    simp only [Enc.Part.dec] at i1 i2 i3
    simp only [Seq.nums, Enc.cells, Seq.Part.enc, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2]
    erw [q3]; simp only [Option.bind_eq_bind, Option.bind_some]
    rw [q2]; simp only [Option.bind_some]
    rw [q1]; simp only [Option.bind_some]
    congr 2; funext p; cases p <;> rfl
open Zstd.Enc (Part Table Undoes)
open Zstd.Dec (row)
def baseOf (p : Part) (i : Nat) : Nat := ((row p.dec i).getD (0, 0)).1
def cellOf (p : Part) (k : Kept) (u : Nat) : Seq.Cell := (k.cell p.dec u).getD ⟨0, 0, 0, 0⟩
def good (L s : Nat) : Prop := 2 ^ L ≤ s ∧ s < 2 * 2 ^ L
theorem good_mod {L s : Nat} (h : good L s) : s % 2 ^ L = s - 2 ^ L := by rw [Nat.mod_eq_sub_mod h.1, Nat.mod_eq_of_lt (by have := h.2; omega)]
/-- A table that meets `Table.For`: modes 0, 2 and 3. -/
theorem fse_undoes {p : Part} {T : Table} {L : Nat} {c : List Int} {i : Nat} {r : Nat × Nat} (f : T.For L c) (hi : i < c.length) (h0 : c.getD i 0 ≠ 0) (hr : row p.dec i = some r) (x : T.extra i = r.2) :
    Undoes T (cellOf p (.fse L c)) (baseOf p) (2 ^ L) (good L) i := by
  intro s hs
  obtain ⟨-, -, -, a, b, e1, e2, e3⟩ := f.1 i s hi h0 hs.1 hs.2
  simp only [cellOf, Kept.cell, e1, hr, Option.map_some, Option.getD_some, baseOf]
  exact ⟨⟨a, b⟩, e2, e3, x.symm, trivial⟩
theorem fse_first {p : Part} {T : Table} {L : Nat} {c : List Int} {i s : Nat} {r : Nat × Nat} (f : T.For L c) (hi : i < c.length) (h0 : c.getD i 0 ≠ 0) (hr : row p.dec i = some r) (x : T.extra i = r.2)
    (hs : s = T.next (T.first i).toNat) : good L s ∧ (cellOf p (.fse L c) (s - 2 ^ L)).base = baseOf p i ∧ (cellOf p (.fse L c) (s - 2 ^ L)).extra = T.extra i := by
  obtain ⟨-, -, -, -, a, b, e⟩ := f.2 i hi h0
  subst hs
  simp only [cellOf, Kept.cell, e, hr, Option.map_some, Option.getD_some, baseOf]
  exact ⟨⟨a, b⟩, trivial, x.symm⟩
/-- RLE_Mode: one state, 0, which `init` has put into the table. -/
theorem rle_undoes {p : Part} {T : Table} {i : Nat} {r : Nat × Nat} (b : T.bits i = 0) (f : T.find i = 0) (n : T.next 0 = 0) (hr : row p.dec i = some r) (x : T.extra i = r.2) :
    Undoes T (cellOf p (.rle i)) (baseOf p) 0 (· = 0) i ∧ (cellOf p (.rle i) 0).base = baseOf p i ∧ (cellOf p (.rle i) 0).extra = T.extra i := by
  have o : T.out 0 i = 0 := by simp [Table.out, b]
  have st : T.step 0 i = 0 := by simp [Table.step, Table.place, o, f, n]
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · subst hs; simp [st, o, cellOf, Kept.cell, hr, baseOf, x]
  · simp [cellOf, Kept.cell, hr, baseOf]
  · simp [cellOf, Kept.cell, hr, x]
/-- What `Enc.value` then reads is the number itself, for the bits that Go writes: `litLen`, `matchLen`, which is 3 less, and the offset. -/
def raw (q : Num) : Part → Nat | .ll => q.ll | .ml => q.ml - 3 | .off => q.off
theorem value_right {p : Part} {c v : Nat} {r : Nat × Nat} (hr : row p.dec c = some r) (h : r.1 ≤ v ∧ v < r.1 + 2 ^ r.2) : baseOf p c + (if p = .ml then v - 3 else v) % 2 ^ r.2 = v := by
  have B : baseOf p c = r.1 := by simp [baseOf, hr]
  rw [B]
  have key : ∀ (b n v : Nat), 2 ^ n ∣ b → b ≤ v → v < b + 2 ^ n → v % 2 ^ n = v - b := by
    rintro b n v ⟨d, rfl⟩ h1 h2
    rw [show v = v - 2 ^ n * d + 2 ^ n * d by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  cases p with
  | off =>
    simp only [Part.dec, row] at hr; split at hr
    · cases hr; dsimp only at h ⊢; simp only [reduceCtorEq, ite_false]; rw [key _ _ _ (Nat.dvd_refl _) h.1 h.2]; omega
    · cases hr
  | ll =>
    have hc : c < 36 := by
      simp only [Part.dec, row] at hr; split at hr
      · omega
      · obtain ⟨q, -⟩ := List.getElem?_eq_some_iff.1 hr; simp at q; omega
    have d : ∀ c, c < 36 → ∀ r, row Part.ll.dec c = some r → 2 ^ r.2 ∣ r.1 := by
      intro c hc r hr
      have : ∀ c < 36, ((row Part.ll.dec c).all fun r => r.1 % 2 ^ r.2 == 0) = true := by decide
      have := this c hc; rw [hr] at this; simp at this; exact Nat.dvd_of_mod_eq_zero this
    simp only [reduceCtorEq, ite_false]; rw [key _ _ _ (d c hc r hr) h.1 h.2]; omega
  | ml =>
    have hc : c < 53 := by
      simp only [Part.dec, row] at hr; split at hr
      · omega
      · obtain ⟨q, -⟩ := List.getElem?_eq_some_iff.1 hr; simp at q; omega
    have d : ∀ c < 53, ((row Part.ml.dec c).all fun r => (r.1 - 3) % 2 ^ r.2 == 0 && decide (3 ≤ r.1)) = true := by decide
    have := d c hc; rw [hr] at this; simp at this
    simp only [ite_true]; rw [key (r.1 - 3) _ _ (Nat.dvd_of_mod_eq_zero this.1) (by omega) (by omega)]; omega
/-- The state that `init` finds for the code `i`. -/
def Begins (T : Table) (i s : Nat) : Kept → Prop | .rle _ => T.next 0 = 0 ∧ s = 0 | .fse _ _ => s = T.next (T.first i).toNat
theorem row_some {p : Seq.Part} {i : Nat} (h : i < Dec.codes p) : ∃ r, row p i = some r := by
  have k : (∀ i < 36, (row .ll i).isSome = true) ∧ (∀ i < 53, (row .ml i).isSome = true) ∧ ∀ i < 31, (row .off i).isSome = true := by decide
  refine Option.isSome_iff_exists.1 ?_
  cases p
  · exact k.1 i h
  · exact k.2.1 i h
  · exact k.2.2 i h
/-- The states that a table for `k` has. -/
def okOf : Kept → Nat → Prop | .rle _ => (· = 0) | .fse L _ => good L
def sizeOf' : Kept → Nat | .rle _ => 0 | .fse L _ => 2 ^ L
variable {p : Part} {T : Table} {f : Nat → Nat} {m s : Nat} {k : Kept}
theorem undoes (h : Suits p.dec T f (m + 1) k) (e : Explains p.dec T k) (z : Begins T (f m) s k) :
    (∀ j, j ≤ m → Undoes T (cellOf p k) (baseOf p) (sizeOf' k) (okOf k) (f j)) ∧ okOf k s ∧ (∀ s, okOf k s → s % 2 ^ k.log = s - sizeOf' k) ∧
      (cellOf p k (s - sizeOf' k)).base = baseOf p (f m) ∧ (cellOf p k (s - sizeOf' k)).extra = T.extra (f m) := by
  cases h with
  | rle hi a b c =>
    obtain ⟨r, hr⟩ := row_some hi
    obtain ⟨d, z⟩ := z
    have q := rle_undoes b c d hr (e _ r rfl hr)
    subst z
    refine ⟨fun j hj => by rw [a j (by omega)]; exact q.1, rfl, fun s hs => ?_, by rw [a m (Nat.lt_succ_self _)]; exact q.2.1, by rw [a m (Nat.lt_succ_self _)]; exact q.2.2⟩
    have hs : s = 0 := hs
    subst hs; simp [Kept.log, sizeOf']
  | fse v _ t len a =>
    have U : ∀ j, j ≤ m → Undoes T (cellOf p (.fse _ _)) (baseOf p) _ _ (f j) := fun j hj => by
      obtain ⟨x, y⟩ := a j (by omega)
      obtain ⟨r, hr⟩ := row_some (Nat.lt_of_lt_of_le x len)
      exact fse_undoes t x y hr (e _ r x hr)
    obtain ⟨x, y⟩ := a m (Nat.lt_succ_self _)
    obtain ⟨r, hr⟩ := row_some (Nat.lt_of_lt_of_le x len)
    have q := fse_first t x y hr (e _ r x hr) z
    exact ⟨U, q.1, fun s hs => good_mod hs, q.2⟩
theorem extra_le {p : Part} {i : Nat} {r : Nat × Nat} (h : row p.dec i = some r) : r.2 ≤ (Enc.most p).2 := by
  have k : (∀ i < 36, ((row .ll i).all fun r => decide (r.2 ≤ 16)) = true) ∧ (∀ i < 53, ((row .ml i).all fun r => decide (r.2 ≤ 16)) = true) ∧ ∀ i < 31, ((row .off i).all fun r => decide (r.2 ≤ 31)) = true := by decide
  have l : i < Dec.codes p.dec := by
    refine Nat.lt_of_not_le fun q => ?_
    have : row p.dec i = none := by
      cases p
      · have q : 31 ≤ i := q
        exact if_neg (by omega)
      · have q : 53 ≤ i := q
        exact (if_neg (by omega)).trans (List.getElem?_eq_none (by simp; omega))
      · have q : 36 ≤ i := q
        exact (if_neg (by omega)).trans (List.getElem?_eq_none (by simp; omega))
    rw [this] at h; cases h
  cases p
  · have := k.2.2 i l; rw [show row .off i = some r from h] at this; exact of_decide_eq_true this
  · have := k.2.1 i l; rw [show row .ml i = some r from h] at this; exact of_decide_eq_true this
  · have := k.1 i l; rw [show row .ll i = some r from h] at this; exact of_decide_eq_true this
/-- The loop of `encode` may take these tables. -/
theorem fits {g : In} {n : Nat} {s0 : Enc.Part → Nat} {k : Seq.Part → Kept} (su : ∀ p : Part, Suits p.dec (g.table p) (fun j => (g.seq 0 j).code p) (n + 1) (k p.dec)) (ex : ∀ p : Part, Explains p.dec (g.table p) (k p.dec))
    (z : ∀ p : Part, Begins (g.table p) ((g.seq 0 n).code p) (s0 p) (k p.dec)) (len : ∀ p : Part, (g.next p).length = 2 ^ (k p.dec).log) : g.Fits 0 n s0 := by
  refine ⟨fun p => okOf (k p.dec), fun p => (undoes (su p) (ex p) (z p)).2.1, fun p s j hs hj => ?_⟩
  have U := (undoes (su p) (ex p) (z p)).1 j (by omega) s hs
  have l := len p; have q := su p; have e := ex p; have z := z p
  replace hs : okOf (k p.dec) s := hs
  show _ ∧ _ ∧ _ ∧ okOf (k p.dec) _ ∧ _
  generalize k p.dec = K at *
  cases q with
  | rle hi a b c =>
    have a := a j (by omega)
    have hs : s = 0 := hs
    subst hs
    have o : (g.table p).out 0 ((g.seq 0 j).code p) = 0 := by rw [a]; simp [Table.out, b]
    have pl : (g.table p).place 0 ((g.seq 0 j).code p) = 0 := by rw [Table.place, o, a, c]; simp
    obtain ⟨r, hr⟩ := row_some hi
    refine ⟨by rw [o]; exact Nat.zero_le _, by rw [pl]; exact Int.le_refl _, by rw [pl, l]; exact Nat.one_pos, U.1, ?_⟩
    rw [a, e _ r rfl hr]; exact extra_le hr
  | fse v L t c a =>
    obtain ⟨x, y⟩ := a j (by omega)
    obtain ⟨r, hr⟩ := row_some (Nat.lt_of_lt_of_le x c)
    obtain ⟨t1, t2, t3, -⟩ := t.1 _ s x y hs.1 hs.2
    refine ⟨Nat.le_trans t1 (by cases p <;> exact L), t2, by rw [l]; exact t3, U.1, ?_⟩
    show (g.table p).extra _ ≤ _
    rw [e _ r x hr]; exact extra_le hr
/-- A sequence takes at most 89 bits. -/
theorem seqs_len {g : In} : ∀ {n : Nat} {b : Enc.Bits} {s : Enc.Part → Nat}, g.Fits 0 n s → (seqs g.table (g.seq 0) n (b, s)).1.len ≤ b.len + 89 * n
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, b, s, h => by
    have r := h.rest (a := n) (m := 1) b
    obtain ⟨ok, h0, h⟩ := h
    have H := fun p => h p (s p) n (h0 p) (Nat.lt_succ_self n)
    have h1 := H .off; have h2 := H .ml; have h3 := H .ll
    dsimp only [Enc.most] at h1 h2 h3
    have e : seqs g.table (g.seq n) 1 (b, s) = Enc.seqStep g.table (b, s) (g.seq 0 n) := by
      show Enc.seqStep g.table (b, s) (g.seq n 0) = _
      simp only [In.seq, Nat.add_zero, Nat.zero_add]
    rw [e] at r
    have := seqs_len (b := (Enc.seqStep g.table (b, s) (g.seq 0 n)).1) r
    rw [Enc.seqs]
    refine Nat.le_trans this ?_
    have : (Enc.seqStep g.table (b, s) (g.seq 0 n)).1.len ≤ b.len + 89 := by
      simp only [Enc.seqStep, List.foldl, Enc.Bits.add]; omega
    omega
theorem cell_of (h : Suits p.dec T f m k) {u : Nat} (hu : u < 2 ^ k.log) : k.cell p.dec u = some (cellOf p k u) := by
  unfold cellOf
  cases h with
  | rle hi => obtain ⟨r, hr⟩ := row_some hi; simp [Kept.cell, hr]
  | fse v _ t len => obtain ⟨r, hr⟩ := row_some (Nat.lt_of_lt_of_le (v.symbol_ok hu).1 len); simp only [Kept.cell]; rw [show (Fse.cell _ _ u).sym = Fse.symbol _ _ u from rfl, hr]; rfl

/-! From `read`, which has the states behind each sequence, to `all`, which stops before the last. -/
theorem read_front {D : Seq.Part → Nat → Seq.Cell} {N : Nat} : ∀ n x, Enc.read D N (n + 1) x = (Seq.nums N x.1 x.2).bind fun v => (Seq.states D N x.1 v.2).bind fun y => (Enc.read D N n y).map fun z => (v.1 :: z.1, z.2)
  | 0, x => by
    simp only [Enc.read, Option.bind_eq_bind, Option.bind_some]
    cases Seq.nums N x.1 x.2 with
    | none => rfl
    | some v => simp only [Option.bind_some]; cases Seq.states D N x.1 v.2 <;> rfl
  | n + 1, x => by
    rw [Enc.read, read_front n x]
    cases Seq.nums N x.1 x.2 with
    | none => rfl
    | some v =>
      simp only [Option.bind_some, Option.bind_eq_bind]
      cases Seq.states D N x.1 v.2 with
      | none => rfl
      | some y =>
        simp only [Option.bind_some]
        rw [Enc.read]
        cases Enc.read D N n y with
        | none => rfl
        | some z =>
          simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind]
          cases Seq.nums N z.2.1 z.2.2 with
          | none => rfl
          | some w => simp only [Option.bind_some]; cases Seq.states D N z.2.1 w.2 <;> rfl
/-- The numbers of a sequence, by part. -/
def Num.at' (q : Num) : Seq.Part → Nat | .ll => q.ll | .ml => q.ml | .off => q.off
theorem one_of {D : Seq.Part → Nat → Seq.Cell} {N m : Nat} {last : Bool} {x : Seq.State} {q : Num} {y : (Seq.Part → Seq.Cell) × Nat} (h : Seq.nums N x.s x.p = some (Num.at' q, m))
    (g : (if last then some (x.s, m) else Seq.states D N x.s m) = some y) (c : ¬ ((Seq.offset q.off q.ll x.r).1 = 0 ∨ x.lits < q.ll)) :
    Seq.one D N last x = some (⟨q.ll, q.ml, (Seq.offset q.off q.ll x.r).1⟩, ⟨y.2, y.1, (Seq.offset q.off q.ll x.r).2, x.lits - q.ll⟩) := by
  unfold Seq.one
  rw [h]; simp only [Option.bind_eq_bind, Option.bind_some]
  cases last with
  | true => cases (Option.some.inj g); exact if_neg c
  | false => rw [show Seq.states D N x.s m = some y from g]; exact if_neg c
theorem all_of {D : Seq.Part → Nat → Seq.Cell} {N : Nat} {q : Num} {y : (Seq.Part → Seq.Cell) × Nat} (e : Seq.nums N y.1 y.2 = some (Num.at' q, 0)) :
    ∀ (l : List Num) (x : (Seq.Part → Seq.Cell) × Nat), Enc.read D N l.length x = some (l.map Num.at', y) → ∀ prev lits sq r left, resolve (l ++ [q]) prev lits = some (sq, r, left) →
      ∃ s, Seq.all D N (l.length + 1) ⟨x.2, x.1, prev, lits⟩ = some (sq, ⟨0, s, r, left⟩)
  | [], x, h, prev, lits, sq, r, left, g => by
    simp only [Enc.read, List.length_nil, List.map_nil, Option.some.injEq, Prod.mk.injEq, true_and] at h
    subst h
    simp only [List.nil_append, resolve] at g
    refine ⟨x.1, ?_⟩
    split at g
    · cases g
    · rename_i c
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at g
      obtain ⟨rfl, rfl, rfl⟩ := g
      rw [List.length_nil, Seq.all, one_of (x := ⟨x.2, x.1, prev, lits⟩) (last := 0 == 0) e rfl c]; rfl
  | a :: l, x, h, prev, lits, sq, r, left, g => by
    rw [List.length_cons, read_front] at h
    cases hv : Seq.nums N x.1 x.2 with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h; simp only [Option.bind_some] at h
      cases hs : Seq.states D N x.1 v.2 with
      | none => rw [hs] at h; cases h
      | some z =>
        rw [hs] at h; simp only [Option.bind_some, List.map_cons] at h
        cases hr : Enc.read D N l.length z with
        | none => rw [hr] at h; cases h
        | some t =>
          rw [hr] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h
          obtain ⟨⟨h1, h2⟩, h3⟩ := h
          have hr : Enc.read D N l.length z = some (l.map Num.at', y) := by rw [hr, ← h2, ← h3]
          simp only [List.cons_append, resolve] at g
          split at g
          · cases g
          · rename_i c
            obtain ⟨u, hu, g'⟩ := Option.map_eq_some_iff.1 g
            obtain ⟨s, z'⟩ := all_of e l z hr _ _ u.1 u.2.1 u.2.2 hu
            refine ⟨s, ?_⟩
            rw [List.length_cons, Seq.all, one_of (x := ⟨x.2, x.1, prev, lits⟩) (last := l.length + 1 == 0) (hv.trans (by rw [← h1])) hs c]
            simp only [Option.bind_eq_bind, Option.bind_some]
            rw [z']
            simp only [Prod.mk.injEq] at g'
            obtain ⟨g1, g2⟩ := g'
            rw [← g1, g2]; rfl

/-- **The stream says the sequences.** The numbers of `g` are those of `l`, but that a match is written as 3 less. -/
theorem says {g : In} {l : List Num} {n : Nat} {k : Seq.Part → Kept} {s0 s' : Enc.Part → Nat} {out buf buf' out' : List Nat} {w w1 w2 w3 : Bits} {w' : Wait} (len : l.length = n + 1)
    (nums : ∀ j (h : j < l.length) p, (if p = .ml then (g.seq 0 j).val p + 3 else (g.seq 0 j).val p) = Num.at' l[j] p.dec ∧ Names p.dec ((g.seq 0 j).code p) (Num.at' l[j] p.dec))
    (su : ∀ p : Part, Suits p.dec (g.table p) (fun j => (g.seq 0 j).code p) (n + 1) (k p.dec)) (ex : ∀ p : Part, Explains p.dec (g.table p) (k p.dec))
    (z : ∀ p : Part, Begins (g.table p) ((g.seq 0 n).code p) (s0 p) (k p.dec))
    (h : Holds out w (opening g.table (g.seq 0 n))) (hn : w.nb < 64) (hb : buf.take w.out.length = w.out)
    (W : g.Wrote 0 n s0 buf ⟨w.c, w.nb, w.out.length⟩ s' buf' w')
    (f1 : (⟨w'.c, w'.nb, buf'.take w'.pos⟩ : Bits).Then (s' .ml) (k .ml).log w1) (f2 : w1.Then (s' .off) (k .off).log w2) (f3 : w2.Then (s' .ll) (k .ll).log w3)
    (c : out' = w3.out ++ bytes (put w3.c w3.nb 1 1) ((w3.nb + 8) / 8)) : ∃ stream, out' = out ++ stream ∧ (∀ x ∈ stream, x < 256) ∧ Says k l stream := by
  have U := fun p => undoes (su p) (ex p) (z p)
  have de : ∀ p : Seq.Part, p.enc.dec = p := fun p => by cases p <;> rfl
  obtain ⟨st, e1, e2, e3, x, y, b1, b2, b3⟩ := whole (L := fun p => (k p.dec).log) (D := fun p => cellOf p.enc (k p)) (base := baseOf) (size := fun p => sizeOf' (k p.dec)) (ok := fun p => okOf (k p.dec))
    h hn hb W f1 f2 f3 c (fun p j hj => by cases p <;> exact (U _).1 j (by omega)) (fun p => (U p).2.1) (fun p => (U p).2.2.1) (fun p => by cases p <;> exact (U _).2.2.2)
  have V : ∀ j (h : j < l.length), Enc.value g.table baseOf (g.seq 0 j) = Num.at' l[j] := fun j h => by
    funext p
    obtain ⟨v, r, hr, lo, hi⟩ := nums j h p.enc
    rw [de] at v hr
    have x := value_right (p := p.enc) (by rw [de]; exact hr) ⟨lo, hi⟩
    rw [de] at x
    have ex : (g.table p.enc).extra ((g.seq 0 j).code p.enc) = r.2 := by
      have q := su p.enc
      refine ex p.enc _ r ?_ (by rw [de]; exact hr)
      generalize k p.enc.dec = K at q
      cases q with
      | rle hi a => exact a j (by omega)
      | fse v _ t len' a => exact (a j (by omega)).1
    unfold Enc.value
    rw [ex, ← x]; congr 2
    rw [← v]; split <;> omega
  refine ⟨st, e1, e2, fun p => cellOf p.enc (k p), fun p u hu => by have := cell_of (su p.enc) (u := u) (by rw [de]; exact hu); rwa [de] at this, fun prev lits q r left hq => ?_⟩
  have split : l = l.take n ++ [l[n]'(by omega)] := by rw [List.take_append_getElem]; exact (List.take_of_length_le (by omega)).symm
  have tl : (l.take n).length = n := by rw [List.length_take]; omega
  have m : (List.range n).map (fun j => Enc.value g.table baseOf (g.seq 0 j)) = (l.take n).map Num.at' := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    exact V i (by omega)
  rw [m] at b2; rw [V n (by omega)] at b3
  rw [split] at hq
  obtain ⟨s, z⟩ := all_of b3 (l.take n) x (by rw [tl]; exact b2) prev lits q r left hq
  refine ⟨s, ?_⟩
  have lg : (fun p : Seq.Part => (k p.enc.dec).log) = fun p => (k p).log := funext fun p => by rw [de]
  rw [lg] at b1
  unfold Dec.sequences
  rw [if_neg e3, b1, len, ← tl]
  exact z
end Zstd.Written.Ends
