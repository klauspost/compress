import TCB.Code
import TCB.Enc
import decgo.decgo_gen
/-! What one claim gives the next. Each of these is proved, like the claims themselves. -/
/-- Tables as `buildCTable` makes them are good for the loop in `encode`: for sequences whose codes all have a cell, if the extra bits are not too many, from any states of the tables. -/
def Zstd.Enc.FitsOf : Prop := ∀ {g : In} {a n : Nat} {s L : Part → Nat} {c : Part → List Int}, (∀ p, (g.table p).For (L p) (c p)) → (∀ p, L p ≤ (most p).1) → (∀ p, (g.next p).length = 2 ^ L p) →
  (∀ p j, j < n → (g.seq a j).code p < (c p).length ∧ (c p).getD ((g.seq a j).code p) 0 ≠ 0) → (∀ p j, j < n → (g.table p).extra ((g.seq a j).code p) ≤ (most p).2) →
  (∀ p, 2 ^ L p ≤ s p ∧ s p < 2 * 2 ^ L p) → g.Fits a n s
/-- What `decode` leaves, if it returns no error, is what `executeSimple` needs. -/
def decgo.Executes : Prop := ∀ {s t : sequenceDecs} {seqs : Go2Lean.Slice seqVals}, good s → done' s t seqs → able seqs t.literals ∧ sized seqs t.literals t.seqSize
