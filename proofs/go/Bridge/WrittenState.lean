import Bridge.WrittenBits
/-! A list of symbols, written from its end by two states that take turns. -/
namespace Zstd.Written
open Zstd.Input
open Zstd.Huff (stream)
open Zstd.Fse (Cell cell cells first before symbol Valid)
/-- Where a state starts with a symbol, as `init` finds it. -/
abbrev startBits (T : Zstd.Enc.Table) (i : Nat) : Nat := (T.bits i + 32768) / 65536
abbrev startPlace (T : Zstd.Enc.Table) (i : Nat) : Int := (((65536 * startBits T i - T.bits i) / 2 ^ startBits T i : Nat) : Int) + T.find i
/-- What `init` finds is a cell of the symbol that needs bits. -/
def Starts (T : Zstd.Enc.Table) (L : Nat) (c : List Int) : Prop := ∀ i, i < c.length → c.getD i 0 ≠ 0 →
  T.bits i ≤ 65536 * startBits T i ∧ startBits T i ≤ L ∧ 0 ≤ startPlace T i ∧ (startPlace T i).toNat < 2 ^ L ∧ 2 ^ L ≤ T.next (startPlace T i).toNat ∧ T.next (startPlace T i).toNat < 2 * 2 ^ L ∧
    (cell L c (T.next (startPlace T i).toNat - 2 ^ L)).sym = i ∧ 0 < (cell L c (T.next (startPlace T i).toNat - 2 ^ L)).bits
/-- All symbols of `src` have cells. -/
def Has (c : List Int) (src : List Nat) : Prop := ∀ i ∈ src, i < c.length ∧ c.getD i 0 ≠ 0
/-- The symbols from number `k` on are written. State `a` was the last to write, and `b` is next. -/
structure Held (L : Nat) (c : List Int) (src : List Nat) (k a b : Nat) (w : Bits) : Prop where
  ok : w.Ok
  short : w.at ≤ 9 * (src.length - k)
  a1 : 2 ^ L ≤ a
  a2 : a < 2 * 2 ^ L
  b1 : 2 ^ L ≤ b
  b2 : b < 2 * 2 ^ L
  back : Exact (cell L c) (a - 2 ^ L) (b - 2 ^ L) (below w.all w.at) (src.drop k)
variable {T : Zstd.Enc.Table} {L : Nat} {c : List Int} {src : List Nat} {k a b : Nat} {w w' : Bits}
theorem Held.start (st : Starts T L c) (h : Has c src) (h2 : 2 ≤ src.length) (ha : a = T.next (startPlace T (src.getD (src.length - 2) 0)).toNat)
    (hb : b = T.next (startPlace T (src.getD (src.length - 1) 0)).toNat) : Held L c src (src.length - 2) a b ⟨0, 0, []⟩ := by
  have g (j : Nat) (hj : j < src.length) : src.getD j 0 ∈ src := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  have x := h _ (g (src.length - 2) (by omega))
  have y := h _ (g (src.length - 1) (by omega))
  obtain ⟨-, -, -, -, a1, a2, a3, a4⟩ := st _ x.1 x.2
  obtain ⟨-, -, -, -, b1, b2, b3, b4⟩ := st _ y.1 y.2
  rw [← ha] at a1 a2 a3 a4; rw [← hb] at b1 b2 b3 b4
  refine ⟨⟨by simp, by simp⟩, by simp [Bits.at], a1, a2, b1, b2, ?_⟩
  have e : src.drop (src.length - 2) = [src.getD (src.length - 2) 0, src.getD (src.length - 1) 0] := by
    rw [List.drop_eq_getElem_cons (by omega), show src.length - 2 + 1 = src.length - 1 by omega, List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  rw [e]
  have q := Exact.last (t := cell L c) (state := a - 2 ^ L) (other := b - 2 ^ L) a4
  rw [a3, b3] at q
  exact q
theorem Held.step (f : T.For L c) (hL : L ≤ 9) (h : Has c src) (g : Held L c src k a b w) (hk : k ≤ src.length) (k1 : 1 ≤ k)
    (ad : w.Added w' b (T.out b (src.getD (k - 1) 0))) : Held L c src (k - 1) (T.step b (src.getD (k - 1) 0)) a w' := by
  have m : src.getD (k - 1) 0 ∈ src := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  obtain ⟨m1, m2⟩ := h _ m
  obtain ⟨o1, -, -, s1, s2, -⟩ := f _ b m1 m2 g.b1 g.b2
  obtain ⟨q1, q2, q3⟩ := ad.all g.ok
  have e : src.drop (k - 1) = src.getD (k - 1) 0 :: src.drop k := by
    rw [List.drop_eq_getElem_cons (by omega), show k - 1 + 1 = k by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have sh := g.short
  refine ⟨q1, by omega, s1, s2, g.a1, g.a2, ?_⟩
  rw [e, q2, q3]
  exact exact_push f m1 m2 g.b1 g.b2 g.ok.lt g.back
theorem Held.move (g : Held L c src k a b w) (m : w.Moved w') : Held L c src k a b w' := by
  obtain ⟨q1, q2, q3⟩ := m.all g.ok
  exact ⟨q1, by rw [q2]; exact g.short, g.a1, g.a2, g.b1, g.b2, by rw [q2, q3]; exact g.back⟩
/-- What the decoder needs to read `src`. -/
def Coded (L : Nat) (c : List Int) (l src : List Nat) : Prop := l.getLast?.getD 0 ≠ 0 ∧
  (let bs := backward l; 2 * L ≤ bs.length ∧ Exact (cell L c) (value L bs) (value L (bs.drop L)) (bs.drop (2 * L)) src)
theorem Held.close {w1 w2 : Bits} {l : List Nat} (g : Held L c src 0 a b w) (h1 : w.Then b L w1) (h2 : w1.Then a L w2)
    (hl : l = w2.out ++ bytes (put w2.c w2.nb 1 1) ((w2.nb + 8) / 8)) : Coded L c l src := by
  obtain ⟨p1, p2, p3⟩ := h1.all g.ok
  obtain ⟨q1, q2, q3⟩ := h2.all p1
  have ad : w2.Added ⟨put w2.c w2.nb 1 1, w2.nb + 1, w2.out⟩ 1 1 := ⟨rfl, rfl, rfl⟩
  obtain ⟨r1, r2, r3⟩ := ad.all q1
  obtain ⟨s1, s2, s3⟩ := r1.aligned (l := l) hl
  refine exact_close (l := l) (N := w.all) (p := w.at) g.back g.ok.lt g.a1 g.a2 g.b1 g.b2 s1 ?_ ?_
  · rw [s2, r3, q3, p3, p2]; show _ + 1 % 2 ^ 1 * 2 ^ w2.at = _; rw [q2, p2, show w.at + L + L = w.at + 2 * L by omega]; simp
  · rw [s3, r2, q2, p2]; omega
end Zstd.Written
