import fsego.lemmas
import Bridge.WeightRead
/-! `Decompress`: what the table and the stream say together. -/
open Go2Lean Bridge
open Zstd Zstd.Input
set_option linter.unusedVariables false
namespace fsego
variable {b r out : Slice UInt8} {v w : Scratch} {q : byteReader}
theorem len127 (h : (b.data.size : Int) ≤ 127) : (nb b).length < 128 := by rw [nb_len]; omega
theorem read_nb (h : read b 0 v q.off) : Read (nb b) v.actualTableLog.toNat (pr v) q.off.toInt.toNat := h
theorem behind_nb (u : behind q r) (e : fsego.eq b q.b) : nb r = (nb b).drop q.off.toInt.toNat := by
  have e : b = q.b := e
  unfold nb; rw [u, List.map_drop, e]
theorem valid.codes (h : valid v) : (pr v).length ≤ 256 := by have := h.nums; omega
theorem kept_of (k : kept v w) : w.actualTableLog.toNat = v.actualTableLog.toNat ∧ pr w = pr v := ⟨k.log, k.pr⟩
theorem weighs_of (hb : (b.data.size : Int) ≤ 127) (h : read b 0 v q.off) (hv : valid v) (hl : (v.actualTableLog.toNat : Int) ≤ 6) (k : kept v w) (e : fsego.eq b q.b) (u : behind q r)
    (d : decoded w r out) (ho : (out.data.size : Int) ≤ 255) : weighs b out := by
  have d : Decoded w.actualTableLog.toNat (pr w) (nb r) (nb out) := d
  rw [(kept_of k).1, (kept_of k).2, behind_nb u e] at d
  have := weights_sole (len127 hb) (read_nb h) (by omega) hv.codes d (by rw [nb_len]; omega)
  rw [nb_len] at this; exact this
theorem weightless_nothing (hb : (b.data.size : Int) ≤ 127) (h : read b 0 v q.off) (k : kept v w) (e : fsego.eq b q.b) (u : behind q r) (d : nothing w r) : weightless b := by
  have d : ∀ ws : List Nat, ws.length ≤ 255 → ¬ Decoded w.actualTableLog.toNat (pr w) (nb r) ws := d
  rw [(kept_of k).1, (kept_of k).2, behind_nb u e] at d
  intro ws used; rw [← nb_len (s := b)]
  exact weights_none (len127 hb) (read_nb h) d
theorem weightless_long (hb : (b.data.size : Int) ≤ 127) (h : read b 0 v q.off) (k : kept v w) (e : fsego.eq b q.b) (u : behind q r) (d : decoded w r out) (ho : 255 < (out.data.size : Int)) : weightless b := by
  have d : Decoded w.actualTableLog.toNat (pr w) (nb r) (nb out) := d
  refine weightless_nothing hb h k e u fun ws hw d' => ?_
  have d' : Decoded w.actualTableLog.toNat (pr w) (nb r) ws := d'
  have a := d.2.2
  have b' : whole _ _ _ (nb out).length = some ws := turns_room d'.2.2 (by rw [nb_len]; omega)
  rw [b'] at a
  have := congrArg List.length (Option.some.inj a); rw [nb_len] at this; omega
theorem weightless_few (hb : (b.data.size : Int) ≤ 127) (h : few b 0) : weightless b := by
  intro ws used; rw [← nb_len (s := b)]
  exact few_none (len127 hb) h
theorem weightless_short (h : ¬ 4 ≤ (b.data.size : Int)) : weightless b := by
  intro ws used; rw [← nb_len (s := b)]
  exact short_weights nb_lt (by rw [nb_len]; omega)
theorem weightless_sole (hb : (b.data.size : Int) ≤ 127) (h : read b 0 v q.off) (hv : valid v) (d : sole v) : weightless b := by
  obtain ⟨i, hi, e⟩ := d
  intro ws used; rw [← nb_len (s := b)]
  exact weights_none (len127 hb) (read_nb h) fun ws _ => sole_none hv.2.2 hi e
theorem behind_of {b : byteReader}  (hb : 0 ≤ b.off.toInt ∧ b.off.toInt ≤ b.b.data.size)
    (h : (r.data.size : Int) = Int64.toInt b.b.len - b.off.toInt ∧ ∀ k : Nat, k < r.data.size → r.data[k]! = b.b.data[b.off.toInt.toNat + k]!) : behind b r := by
  obtain ⟨h0, h1⟩ := hb
  have hn := h.1; rw [Slice.toInt_len] at hn
  have hn : (r.data.size : Int) = b.b.data.size - b.off.toInt := hn
  unfold behind
  apply List.ext_getElem
  · simp only [List.length_drop, Array.length_toList]; omega
  intro k h2 h3
  have h2 : k < r.data.size := by simpa using h2
  have := h.2 k h2
  have h4 : b.off.toInt.toNat + k < b.b.data.size := by omega
  rw [getElem!_pos r.data k h2, getElem!_pos b.b.data _ h4] at this
  simpa [List.getElem_drop] using this
theorem behind_lt (hb : (b.data.size : Int) ≤ 127) (e : fsego.eq b q.b) (u : behind q r) : (r.data.size : Int) < 1099511627776 := by
  have e : b = q.b := e
  have h := congrArg List.length (show r.data.toList = _ from u)
  simp only [List.length_drop, Array.length_toList] at h
  rw [← e] at h; omega
theorem out_zero {s : Scratch} (a : apart s v) (k : kept v w) (h : (s.Out.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) : (w.Out.data.size : Int) = 0 := by
  rw [k.2.2.2.2, a.1, h]; rfl
theorem limit_eq {s : Scratch} (a : apart s v) (k : kept v w) (h : s.DecompressLimit.toInt = 255) : w.DecompressLimit.toInt = 255 := by
  rw [k.2.2.2.1, a.2]; exact h
theorem kept.valid (k : kept v w) (h : valid v) : valid w := by
  unfold fsego.valid at h ⊢; rw [k.2.2.1, k.1, k.2.1]; exact h
theorem kept.log6 (k : kept v w) (h : (v.actualTableLog.toNat : Int) ≤ 6) : (w.actualTableLog.toNat : Int) ≤ 6 := by rw [k.2.1]; exact h
theorem kept.sole (k : kept v w) (h : sole w) : sole v := by
  unfold fsego.sole at h ⊢; rw [k.2.2.1, k.1, k.2.1] at h; exact h
theorem eq_rfl : fsego.eq b b := rfl
theorem weightless_err {a : Option Err} (hb : (b.data.size : Int) ≤ 127) (e : ¬ a = none) (h : ¬ a = none ∧ 4 ≤ (b.data.size : Int) → few b 0) : weightless b := by
  by_cases h4 : 4 ≤ (b.data.size : Int)
  · exact weightless_few hb (h ⟨e, h4⟩)
  · exact weightless_short h4
theorem size0 {n : Nat} : Int64.toInt 0 ≤ (n : Int) := by rw [show Int64.toInt 0 = 0 from rfl]; omega
end fsego
