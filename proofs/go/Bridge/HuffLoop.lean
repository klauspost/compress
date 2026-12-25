import Bridge.HuffSpec
import Zstd.Huff.Bits
/-! What Go's loop at the end of `Decompress1X` keeps, and the arithmetic of Go's bit reader. -/
namespace Zstd.Huff
/-- After the symbols in `out`: they are right, or the stream ended inside one of them, and then `bitsLeft` went below 0. -/
inductive Going (T : Table) (src inn : List Nat) (r : Rd) (out : List Nat) (left : Nat) : Prop
  | good (same : inn = src) (ok : r.Ok src) (at' : r.at = pos T (stream src) (start src) out.length) (left : left = r.at)
      (out : ∀ i, i < out.length → out.getD i 0 = sym T (stream src) (start src) i ∧
        T.entry (peek (stream src) (pos T (stream src) (start src) i) T.L) % 256 ≤ pos T (stream src) (start src) i)
  | over (off : r.o = 0) (left : 2 ^ 64 ≤ left + 11 * out.length) (i : Nat) (hi : i < out.length) (more : 0 < pos T (stream src) (start src) i)
      (bad : pos T (stream src) (start src) i < T.entry (peek (stream src) (pos T (stream src) (start src) i) T.L) % 256)

/-! The container. -/
theorem fill_or {N o c k : Nat} (h1 : k ≤ o) (h2 : 8 * k ≤ c) (h3 : c ≤ 64) :
    cont N o c ||| N / 2 ^ (8 * (o - k)) % 2 ^ (8 * k) * 2 ^ (c - 8 * k) % W64 = cont N (o - k) (c - 8 * k) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_or, cont_bit, cont_bit, show W64 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : i < 64
  · by_cases a : c ≤ i
    · simp [h, a, show c - 8 * k ≤ i by omega, show ¬ i - (c - 8 * k) < 8 * k by omega, show 8 * o + (i - c) = 8 * (o - k) + (i - (c - 8 * k)) by omega]
    · by_cases b : c - 8 * k ≤ i
      · simp [h, a, b, show i - (c - 8 * k) < 8 * k by omega, show i - (c - 8 * k) + 8 * (o - k) = 8 * (o - k) + (i - (c - 8 * k)) by omega]
      · simp [a, b]
  · simp [h]
theorem cont_peek' {N o c L : Nat} (h : L ≤ 64) (hc : c ≤ 64) (e : c + L ≤ 64 ∨ o = 0) : cont N o c / 2 ^ (64 - L) = peek N (8 * o + 64 - c) L := by
  rcases e with e | rfl
  · exact cont_peek e
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_div_two_pow, cont_bit, peek, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow]
  by_cases hi : i < L
  · by_cases a : c ≤ i + (64 - L)
    · simp [hi, a, show i + (64 - L) < 64 by omega, show L ≤ i + (64 - c) by omega, show i + (64 - L) - c = i + (64 - c) - L by omega]
    · simp [hi, a, show ¬ L ≤ i + (64 - c) by omega]
  · simp [hi, show ¬ i + (64 - L) < 64 by omega]
theorem cont_zero {N o : Nat} : cont N o 64 = 0 := by rw [cont]; exact Nat.mod_eq_zero_of_dvd ⟨win N o, Nat.mul_comm _ _⟩
theorem cont_none {N o : Nat} : cont N o 0 = win N o := by rw [cont, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (win_lt ..)]

theorem stream_byte {l : List Nat} (h : ∀ b ∈ l, b < 256) (i : Nat) : stream l / 2 ^ (8 * i) % 2 ^ (8 * 1) = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [stream]
  | cons b t ih =>
    have hb := h b (List.mem_cons_self ..)
    cases i with
    | zero => simp only [stream, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]; omega
    | succ i =>
      rw [stream, show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, show (b + 256 * stream t) / 2 ^ 8 = stream t by omega,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.getD_cons_succ]

namespace Rd
variable {src : List Nat} {o c v : Nat}
theorem Ok.cont (h : Ok ⟨o, c, v⟩ src) : v = cont (stream src) o c := h.value
theorem Ok.of (a : o ≤ src.length) (b : c ≤ 64) (h : v = Huff.cont (stream src) o c) : Ok ⟨o, c, v⟩ src := ⟨a, b, h⟩
theorem Ok.zero (h : o ≤ src.length) : Ok ⟨o, 64, 0⟩ src := .of h (Nat.le_refl _) cont_zero.symm
theorem Ok.load {k w : Nat} (h : Ok ⟨o, c, v⟩ src) (h1 : k ≤ o) (h2 : 8 * k ≤ c) (hw : w = stream src / 2 ^ (8 * (o - k)) % 2 ^ (8 * k)) :
    Ok ⟨o - k, c - 8 * k, v ||| w * 2 ^ (c - 8 * k) % 2 ^ 64⟩ src := by
  have a := h.off; have b := h.bits; dsimp only at a b
  refine .of (by omega) (by omega) ?_
  rw [hw, h.cont]; exact fill_or h1 h2 b
theorem Ok.window (h1 : o + 8 ≤ src.length) (hw : v = stream src / 2 ^ (8 * o) % 2 ^ 64) : Full ⟨o, 0, v⟩ src :=
  ⟨.of (by omega) (by omega) (hw.trans cont_none.symm), h1, by dsimp only; omega⟩
theorem Ok.advance {n : Nat} (h : Ok ⟨o, c, v⟩ src) (hn : c + n ≤ 64) : Ok ⟨o, c + n, v * 2 ^ n % 2 ^ 64⟩ src := by
  refine .of h.off hn ?_
  rw [h.cont]; exact cont_shift
theorem Ok.peek {L : Nat} (h : Ok ⟨o, c, v⟩ src) (hL : L ≤ 32) (e : c ≤ 32 ∨ o = 0) : v / 2 ^ (64 - L) = Huff.peek (stream src) (Rd.at ⟨o, c, v⟩) L := by
  rw [h.cont]; exact cont_peek' (by omega) h.bits (e.imp (fun _ => by omega) id)
end Rd

/-! Positions only go down. -/
variable {T : Table} {N p : Nat}
theorem pos_succ {i : Nat} : pos T N p (i + 1) = pos T N p i - T.entry (peek N (pos T N p i) T.L) % 256 := rfl
theorem pos_mono {i j : Nat} (h : i ≤ j) : pos T N p j ≤ pos T N p i := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (Nat.sub_le ..) ih
/-- If bits are left after `k` symbols, none of these had too few. -/
theorem enough {k : Nat} (h : 0 < pos T N p k) {i : Nat} (hi : i < k) : T.entry (peek N (pos T N p i) T.L) % 256 ≤ pos T N p i := by
  have := pos_mono (T := T) (N := N) (p := p) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_eq_add_one, pos_succ] at this; omega
theorem peek_lt {L : Nat} : peek N p L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem getD_snoc {l : List Nat} {x i : Nat} : (l ++ [x]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then x else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · split
    · next h => subst h; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

section
variable {src inn out : List Nat} {o c v left : Nat}
theorem Going.start (h : Rd.Ok ⟨o, c, v⟩ src) (e : Rd.at ⟨o, c, v⟩ = Huff.start src) (l : left = Rd.at ⟨o, c, v⟩) : Going T src src ⟨o, c, v⟩ [] left :=
  .good rfl h e l fun i hi => absurd hi (Nat.not_lt_zero i)
theorem Going.loop {r : Rd} {dst dst' : List Nat} {k : Nat} (e : r.at = Huff.start src) (h : Looped T src r ⟨o, c, v⟩ dst dst' k) (hk : k ≤ dst'.length) (l : left = Rd.at ⟨o, c, v⟩) :
    Going T src src ⟨o, c, v⟩ (dst'.take k) left := by
  have hl : (dst'.take k).length = k := by rw [List.length_take]; omega
  refine .good rfl h.reader.toOk (by rw [hl, h.at', e]) l fun i hi => ?_
  rw [hl] at hi
  refine ⟨?_, enough ?_ hi⟩
  · rw [← e, ← h.out i hi]; simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]
  · rw [← e, ← h.at']; have := h.reader.few; simp only [Rd.at] at this ⊢; omega
/-- One symbol. `o` and `c` are after `fill`. -/
theorem Going.step (hT : T.Valid) {e : Nat} (h : Going T src inn ⟨o, c, v⟩ out left) (h0 : 0 < left) (hf : c ≤ 32 ∨ o = 0) (hl : out.length < 2 ^ 48) (hlt : left < 2 ^ 64)
    (he : e = T.entry (v / 2 ^ (64 - T.L))) (hv : v < 2 ^ 64) {c' v' left' x : Nat} (hc : c + e % 256 ≤ 64 → c' = c + e % 256) (hv' : e % 256 < 64 → v' = v * 2 ^ (e % 256) % 2 ^ 64)
    (hleft : left' = (left + 2 ^ 64 - e % 256) % 2 ^ 64) (hx : x = e / 256) : Going T src inn ⟨o, c', v'⟩ (out ++ [x]) left' := by
  have hL := hT.log
  have lt : v / 2 ^ (64 - T.L) < 2 ^ T.L := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show T.L + (64 - T.L) = 64 by omega]; exact hv
  obtain ⟨b1, b2, b3⟩ := hT.bits _ lt
  rw [← he] at b1 b2 b3
  cases h with
  | good s ok at' l ho =>
    have pk : v / 2 ^ (64 - T.L) = peek (stream src) (pos T (stream src) (Huff.start src) out.length) T.L := by rw [← at']; exact ok.peek (by omega) hf
    have hb := ok.bits; dsimp only at hb
    rw [pk] at he
    by_cases q : e % 256 ≤ left
    · have hc : c' = c + e % 256 := hc (by simp only [Rd.at] at l; omega)
      have hv' := hv' (by omega)
      subst hc hv'
      refine .good s (ok.advance (by simp only [Rd.at] at l; omega)) ?_ ?_ fun i hi => ?_
      · rw [List.length_append, List.length_singleton, pos_succ, ← he, ← at', ]; simp only [Rd.at]; omega
      · rw [hleft, l, show Rd.at ⟨o, c, v⟩ + 2 ^ 64 - e % 256 = (Rd.at ⟨o, c, v⟩ - e % 256) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [Rd.at]; omega
      · rw [List.length_append, List.length_singleton] at hi
        rw [getD_snoc]
        by_cases z : i < out.length
        · rw [ite_eq_left z]; exact ho i z
        · obtain rfl : i = out.length := by omega
          rw [ite_eq_right z, ite_eq_left rfl, sym, ← he, ← at', ← l]; exact ⟨hx, q⟩
    · have ho0 : o = 0 := by
        rcases hf with hf | hf
        · simp only [Rd.at] at l; omega
        · exact hf
      refine .over ho0 ?_ out.length (by simp) (by rw [← at', ← l]; exact h0) (by rw [← he, ← at', ← l]; omega)
      rw [hleft, Nat.mod_eq_of_lt (by omega), List.length_append, List.length_singleton]; omega
  | over hoff l i hi m b =>
    refine .over hoff ?_ i (by rw [List.length_append]; omega) m b
    rw [hleft, List.length_append, List.length_singleton, show left + 2 ^ 64 - e % 256 = (left - e % 256) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
/-- `bitsLeft` is 0: that was the whole stream. -/
theorem Going.done {r : Rd} (h : Going T src inn r out 0) (hl : out.length < 2 ^ 48) : Decodes T (stream src) (Huff.start src) out ∧ r.o = 0 ∧ r.c = 64 := by
  cases h with
  | good s ok at' l ho => have := ok.bits; simp only [Rd.at] at l at'; exact ⟨⟨ho, by omega⟩, by omega, by omega⟩
  | over hoff l => omega
/-- There is no room for the next one. -/
theorem Going.full {r : Rd} (h : Going T src inn r out left) (h0 : 0 < left) {all : List Nat} (d : Decodes T (stream src) (Huff.start src) all) : out.length < all.length := by
  refine Nat.lt_of_not_le fun q => ?_
  cases h with
  | good s ok at' l ho => have := pos_mono (T := T) (N := stream src) (p := Huff.start src) q; have := d.2; omega
  | over hoff l i hi m b =>
    by_cases z : i < all.length
    · have := (d.1 i z).2; omega
    · have := pos_mono (T := T) (N := stream src) (p := Huff.start src) (Nat.le_of_not_lt z); have := d.2; omega
end
end Zstd.Huff
