import Bridge.Spec
import TCB.Start
import Zstd.Fse.Table
/-! The tables that `buildDtable` makes are what `initialize` and `decode` need. -/
namespace Zstd.Dec
open Zstd.Seq
/-- A code and its word have the parts apart. -/
theorem word_add {e s b n : Nat} (he : e < 2 ^ 64) (h0 : e % 256 = 0) (h1 : e / 65536 % 65536 = 0) (hb : b < 256) (hn : n < 65536) : Fse.cellWord e ⟨s, b, n⟩ = e + b + n * 65536 := by
  unfold Fse.cellWord
  have k : n * 65536 < 2 ^ 32 := by omega
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (a := n) (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have a1 : e ||| b = e + b := by
    have := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := b) (by omega) (e / 256)
    rw [show 2 ^ 8 * (e / 256) = e by omega] at this; exact this.symm
  have a2 : e + b = 2 ^ 32 * (e / 2 ^ 32) ||| (e % 2 ^ 32 + b) := by
    rw [← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have a3 : (e % 2 ^ 32 + b) ||| n * 65536 = e % 2 ^ 32 + b + n * 65536 := by
    have := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := e % 2 ^ 32 + b) (by omega) n
    rw [Nat.or_comm, show n * 65536 = 2 ^ 16 * n by omega, ← this]; omega
  rw [a1, a2, Nat.or_assoc, show n * 2 ^ 16 = n * 65536 from rfl, a3, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
theorem cell_word {p : Part} {e s b n : Nat} {r : Nat × Nat} (he : e < 2 ^ 64) (h : cell p e = ⟨0, 0, r.2, r.1⟩) (hb : b < 256) (hn : n < 65536) : cell p (Fse.cellWord e ⟨s, b, n⟩) = ⟨b, n, r.2, r.1⟩ := by
  simp only [cell, Cell.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [word_add he h1 h2 hb hn]
  have a : (e + b + n * 65536) / 256 % 256 = e / 256 % 256 := by omega
  have b : (e + b + n * 65536) / 4294967296 = e / 4294967296 := by omega
  simp only [cell, Cell.mk.injEq, a, b]
  exact ⟨by omega, by omega, h3, h4⟩

theorem row_some : ∀ p c, c < codes p → (row p c).isSome = true := by
  intro p; cases p <;> decide
theorem row_mono : ∀ p c, c < codes p → ∀ d, d ≤ c → ((row p d).getD (0, 0)).2 ≤ ((row p c).getD (0, 0)).2 := by
  intro p; cases p <;> decide
theorem row_valid : ∀ p c, c < codes p → ∀ r, row p c = some r → match p with
    | .ll => r.2 ≤ 16 ∧ r.1 + 2 ^ r.2 ≤ 131072
    | .ml => r.2 ≤ 16 ∧ 3 ≤ r.1 ∧ r.1 + 2 ^ r.2 ≤ 131075
    | .off => r.2 ≤ 30 ∧ r.1 = 2 ^ r.2 := by
  intro p c hc r h
  have g : (row p c).getD (0, 0) = r := by rw [h]; rfl
  subst g
  cases p
  · exact (by decide +kernel : ∀ c, c < codes .ll → ((row .ll c).getD (0, 0)).2 ≤ 16 ∧ ((row .ll c).getD (0, 0)).1 + 2 ^ ((row .ll c).getD (0, 0)).2 ≤ 131072) c hc
  · exact (by decide +kernel : ∀ c, c < codes .ml → ((row .ml c).getD (0, 0)).2 ≤ 16 ∧ 3 ≤ ((row .ml c).getD (0, 0)).1 ∧ ((row .ml c).getD (0, 0)).1 + 2 ^ ((row .ml c).getD (0, 0)).2 ≤ 131075) c hc
  · exact (by decide +kernel : ∀ c, c < codes .off → ((row .off c).getD (0, 0)).2 ≤ 30 ∧ ((row .off c).getD (0, 0)).1 = 2 ^ ((row .off c).getD (0, 0)).2) c hc
theorem cell_ok {L : Nat} {c : List Int} (v : Fse.Valid L c) {u : Nat} (h : u < 2 ^ L) :
    (Fse.cell L c u).sym < c.length ∧ (Fse.cell L c u).bits ≤ 9 ∧ (Fse.cell L c u).base + 2 ^ (Fse.cell L c u).bits ≤ 2 ^ L := by
  obtain ⟨k1, k2⟩ := v.symbol_ok h
  have x1 := Fse.num_le (L := L) (c := c) u (Fse.symbol (2 ^ L) c u)
  have x2 : Fse.cells (c.getD (Fse.symbol (2 ^ L) c u) 0) ≤ Fse.num L c u (Fse.symbol (2 ^ L) c u) := Nat.le_add_right ..
  have x3 := v.le k1
  have e : Fse.cell L c u = ⟨Fse.symbol (2 ^ L) c u, L - (Fse.num L c u (Fse.symbol (2 ^ L) c u)).log2,
    Fse.num L c u (Fse.symbol (2 ^ L) c u) * 2 ^ (L - (Fse.num L c u (Fse.symbol (2 ^ L) c u)).log2) - 2 ^ L⟩ := rfl
  rw [e]; dsimp only
  generalize Fse.num L c u (Fse.symbol (2 ^ L) c u) = x at *
  obtain ⟨y1, y2, -⟩ := Fse.lead (L := L) (x := x) (by omega) (by omega)
  refine ⟨k1, by have := v.log; omega, ?_⟩
  have d := Nat.lt_log2_self (n := x)
  have : (x + 1) * 2 ^ (L - x.log2) ≤ 2 * 2 ^ L := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ d) ?_
    rw [← Nat.pow_add, show x.log2 + 1 + (L - x.log2) = L + 1 by omega, Nat.pow_succ]; omega
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- The words of `table` in `zstdgo` are such a table. -/
theorem made_of {p : Part} {tab ext : List Nat} {L : Nat} {c : List Int} (v : Fse.Valid L c) (hn : c.length ≤ codes p) (hr : Rows p ext) (hx : ∀ e ∈ ext, e < 2 ^ 64)
    (h : ∀ u, u < 2 ^ L → tab.getD u 0 = Fse.cellWord (ext.getD (Fse.cell L c u).sym 0) (Fse.cell L c u)) : Made p tab L c := by
  intro u hu
  obtain ⟨a, b, d⟩ := cell_ok v hu
  have w := h u hu
  have l : 2 ^ L ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) v.log.2
  generalize Fse.cell L c u = x at *
  obtain ⟨s, b', n⟩ := x
  dsimp only at a b d w ⊢
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 (row_some p _ (Nat.lt_of_lt_of_le a hn))
  have := Nat.two_pow_pos b'
  refine ⟨r, e, ?_⟩
  rw [w]
  refine cell_word ?_ (hr _ _ e) (by omega) (by omega)
  by_cases q : s < ext.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q]; exact hx _ (List.getElem_mem q)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
/-- And it is one that the decoder needs, if `most` is what the last code has. -/
theorem Made.good {p : Part} {tab : List Nat} {L most : Nat} {c : List Int} (v : Fse.Valid L c) (hn : c.length ≤ codes p) (h : Made p tab L c) (hs : tab.length = 512)
    (hm : ∃ r, row p (c.length - 1) = some r ∧ most = r.2) : Usable p tab L most := by
  obtain ⟨r0, e0, rfl⟩ := hm
  have h0 : c.length - 1 < codes p := by
    obtain ⟨a, -⟩ := cell_ok v (Nat.two_pow_pos L); omega
  have v0 := row_valid p _ h0 r0 e0
  refine ⟨⟨hs, v.log.2⟩, fun u hu => ?_, by cases p <;> dsimp only at v0 <;> simp <;> omega⟩
  obtain ⟨a, b, d⟩ := cell_ok v hu
  obtain ⟨r, e, w⟩ := h u hu
  rw [w]
  have m := row_mono p _ h0 _ (Nat.le_sub_one_of_lt a)
  rw [e, e0] at m
  exact ⟨⟨d, row_valid p _ (Nat.lt_of_lt_of_le a hn) r e⟩, m⟩
end Zstd.Dec
