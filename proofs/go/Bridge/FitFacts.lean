import Bridge.CodeSpec
import Bridge.EncSpec
/-! From what `buildCTable` promises to `In.Fits`, which the proof of the loop of `encode` assumes. -/
namespace Zstd.Enc
/-- Tables as `buildCTable` makes them are good for sequences whose codes all have a cell, if the extra bits are not too many, from any states of the tables. -/
theorem fits_of {g : In} {a n : Nat} {s L : Part → Nat} {c : Part → List Int} (t : ∀ p, (g.table p).For (L p) (c p)) (hL : ∀ p, L p ≤ (most p).1) (len : ∀ p, (g.next p).length = 2 ^ L p)
    (codes : ∀ p j, j < n → (g.seq a j).code p < (c p).length ∧ (c p).getD ((g.seq a j).code p) 0 ≠ 0) (extra : ∀ p j, j < n → (g.table p).extra ((g.seq a j).code p) ≤ (most p).2)
    (h : ∀ p, 2 ^ L p ≤ s p ∧ s p < 2 * 2 ^ L p) : g.Fits a n s := by
  refine ⟨fun p s => 2 ^ L p ≤ s ∧ s < 2 * 2 ^ L p, h, fun p s j hs hj => ?_⟩
  obtain ⟨c1, c2⟩ := codes p j hj
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := t p _ s c1 c2 hs.1 hs.2
  exact ⟨Nat.le_trans t1 (hL p), t2, len p ▸ t3, ⟨t4, t5⟩, extra p j hj⟩
end Zstd.Enc
