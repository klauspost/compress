import encgo.encgo_gen
import Bridge.Tac
import Bridge.Slice
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
open Zstd.Enc
theorem grow.correct : grow.spec := by
  intro b n
  vcgen [grow]
  all_goals go_zeta
  all_goals z_ptr
  all_goals simp only [Go2Lean.natCast_eq_cast] at *
  case vc1 => rw [add_ok] <;> have := len_int b <;> omega
  all_goals have e : (b.len + n).toInt = b.data.size + n.toInt := by rw [add_ok] <;> have := len_int b <;> omega
  case vc2 => omega
  case vc3 => exact start_of (by omega) (by with_reducible assumption) (by with_reducible assumption)
go_spec grow.correct
/-! The numbers of one round. -/
theorem round {s p : Int64} {b : Slice UInt8} (hb : (b.data.size : Int) < 2305843009213693952) (p1 : p.toInt ≤ b.data.size) (p0 : 0 ≤ p.toInt) (h0 : Int64.toInt 0 ≤ s.toInt) (h1 : s.toInt < 1099511627776) :
    ((s + 1) * 12 + 16).toInt = 12 * (s.toInt + 1) + 16 ∧ (((b.len - p - 16) / 12).toInt ≤ 0 ↔ (b.data.size : Int) < p.toInt + 28) ∧
    (¬ ((b.len - p - 16) / 12).toInt ≤ 0 → (12 * ((b.len - p - 16) / 12).toInt ≤ b.data.size - p.toInt - 16 ∧ b.data.size - p.toInt - 16 < 12 * ((b.len - p - 16) / 12).toInt + 12) ∧ (max (s - (b.len - p - 16) / 12) (-1)).toInt = max (s.toInt - ((b.len - p - 16) / 12).toInt) (-1)) := by
  have z0 : Int64.toInt 0 = 0 := rfl
  have l := len_int b
  have e1 : (s + 1).toInt = s.toInt + 1 := by rw [add_ok] <;> have : Int64.toInt 1 = 1 := rfl <;> omega
  have e2 : ((s + 1) * 12).toInt = (s.toInt + 1) * 12 := by rw [Int64.toInt_mul, e1, show Int64.toInt 12 = 12 from rfl, Int.bmod_eq_of_le] <;> omega
  have c16 : Int64.toInt 16 = 16 := rfl
  have d1 : (b.len - p).toInt = b.data.size - p.toInt := by rw [sub_ok] <;> omega
  have d2 : (b.len - p - 16).toInt = b.data.size - p.toInt - 16 := by rw [sub_ok] <;> omega
  have q : ((b.len - p - 16) / 12).toInt = (b.data.size - p.toInt - 16).tdiv 12 := by
    rw [Int64.toInt_div, d2, show Int64.toInt 12 = 12 from rfl]
    have : -(b.data.size - p.toInt - 16).natAbs ≤ (b.data.size - p.toInt - 16).tdiv 12 ∧ (b.data.size - p.toInt - 16).tdiv 12 ≤ (b.data.size - p.toInt - 16).natAbs := by
      rcases Int.le_total 0 (b.data.size - p.toInt - 16) with h | h
      · rw [Int.tdiv_eq_ediv_of_nonneg h]; omega
      · rw [← Int.neg_neg (b.data.size - p.toInt - 16), Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [Int.bmod_eq_of_le] <;> omega
  have t : (0 ≤ (b.data.size : Int) - p.toInt - 16 → (b.data.size - p.toInt - 16).tdiv 12 = (b.data.size - p.toInt - 16) / 12) ∧ ((b.data.size : Int) - p.toInt - 16 < 0 → (b.data.size - p.toInt - 16).tdiv 12 ≤ 0) := by
    refine ⟨fun h => Int.tdiv_eq_ediv_of_nonneg h, fun h => ?_⟩
    rw [← Int.neg_neg (b.data.size - p.toInt - 16), Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  refine ⟨by rw [add_ok] <;> omega, by omega, fun h => ⟨by omega, ?_⟩⟩
  rw [max_int, sub_ok (by omega)]; rfl

variable {sq : Slice seq} {stop s last : Int64} {t1 t2 t3 : Slice symbolTransform} {n1 n2 n3 : Slice UInt16} {a1 a2 a3 b1 b2 b3 c1 c2 c3 : UInt16} {o o1 o2 e : Slice UInt8} {w w1 w2 : bitState}
theorem wrote_refl (h0 : 0 ≤ w.pos.toInt) (h : w.pos.toInt ≤ o.data.size) : wrote sq s s t1 t2 t3 n1 n2 n3 a1 a2 a3 o w a1 a2 a3 o w := by
  unfold wrote; rw [Int.sub_self]; exact In.Wrote.refl (by rw [nb_len]; dsimp only; omega)
theorem wrote_trans (h : wrote sq s last t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o1 w1)
    (k : wrote sq stop s t1 t2 t3 n1 n2 n3 b1 b2 b3 o1 w1 c1 c2 c3 o2 w2) (h1 : -1 ≤ stop.toInt) (h2 : stop.toInt ≤ s.toInt) (h3 : s.toInt ≤ last.toInt) : wrote sq stop last t1 t2 t3 n1 n2 n3 a1 a2 a3 o w c1 c2 c3 o2 w2 := by
  unfold wrote at *
  rw [show (s.toInt + 1).toNat = (stop.toInt + 1).toNat + (s.toInt - stop.toInt).toNat by omega] at h
  rw [show (last.toInt - stop.toInt).toNat = (s.toInt - stop.toInt).toNat + (last.toInt - s.toInt).toNat by omega]
  exact h.trans k
theorem wrote_grow (h : wrote sq s last t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o1 w1) (p0 : 0 ≤ w1.pos.toInt) (p1 : w1.pos.toInt ≤ o1.data.size) (l : (e.data.size : Int) = w1.pos.toInt - Int64.toInt 0)
    (g : ∀ k : Nat, k < e.data.size → e.data[k]! = o1.data[(Int64.toInt 0).toNat + k]!) (st : start e o2) (l2 : (e.data.size : Int) ≤ o2.data.size) : wrote sq s last t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o2 w1 := by
  have z : Int64.toInt 0 = 0 := rfl
  have st : o2.data.toList.take e.data.size = e.data.toList := st
  have ee : e.data.size = w1.pos.toInt.toNat := by omega
  refine In.Wrote.regrow h (by rw [nb_len]; dsimp only; omega) ?_
  show (nb o2).take w1.pos.toInt.toNat = (nb o1).take w1.pos.toInt.toNat
  rw [← ee, nb, ← List.map_take, st]
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < e.data.size
  · have := g k hk; rw [z, show (0 : Int).toNat + k = k by omega] at this
    rw [List.getElem?_take_of_lt hk]
    simp [hk, show k < o1.data.size by omega] at this ⊢; rw [this]
  · rw [List.getElem?_eq_none (by simpa using hk), List.getElem?_eq_none (by rw [List.length_take]; omega)]
theorem wrote_end (h : wrote sq s last t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o1 w1) (e : s.toInt = -1) : wrote sq (-1) last t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o1 w1 := by
  obtain rfl : s = -1 := Int64.toInt_inj.1 e
  exact h
theorem wrote_nums (h : wrote sq stop s t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o1 w1) (hs : stop.toInt < s.toInt) (hp : 0 ≤ w1.pos.toInt) (f : few w) :
    w1.pos.toInt ≤ o1.data.size ∧ (w1.nb.toNat : Int) ≤ 37 ∧ few w1 := by
  have p := h.pos.2; rw [nb_len] at p; have l := h.len.2
  exact ⟨by dsimp only at p; omega, by dsimp only at l; omega, In.Wrote.few h f⟩
theorem fits_part (h : fits sq (-1) s t1 t2 t3 n1 n2 n3 a1 a2 a3) (h1 : -1 ≤ stop.toInt) (h2 : stop.toInt ≤ s.toInt) : fits sq stop s t1 t2 t3 n1 n2 n3 a1 a2 a3 :=
  In.Fits.part h (by have : Int64.toInt (-1) = -1 := rfl; omega)
theorem fits_rest (h : fits sq (-1) s t1 t2 t3 n1 n2 n3 a1 a2 a3) (k : wrote sq stop s t1 t2 t3 n1 n2 n3 a1 a2 a3 o w b1 b2 b3 o1 w1) (h1 : -1 ≤ stop.toInt) (h2 : stop.toInt ≤ s.toInt) :
    fits sq (-1) stop t1 t2 t3 n1 n2 n3 b1 b2 b3 := by
  have m : Int64.toInt (-1) = -1 := rfl
  exact In.Fits.next h k (by omega) (by omega)
end encgo
