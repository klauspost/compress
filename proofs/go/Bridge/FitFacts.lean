import TCB.Steps
/-! From what `buildCTable` promises to `In.Fits`, which the proof of the loop of `encode` assumes. -/
namespace Zstd.Enc
theorem fits_of : FitsOf := by
  intro g a n s L c t hL len codes extra h
  refine ⟨fun p s => 2 ^ L p ≤ s ∧ s < 2 * 2 ^ L p, h, fun p s j hs hj => ?_⟩
  obtain ⟨c1, c2⟩ := codes p j hj
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := (t p).1 _ s c1 c2 hs.1 hs.2
  exact ⟨Nat.le_trans t1 (hL p), t2, len p ▸ t3, ⟨t4, t5⟩, extra p j hj⟩
end Zstd.Enc
