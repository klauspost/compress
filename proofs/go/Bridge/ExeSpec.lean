import Zstd.Spec.Exec
/-! What Go must give zstd's `executeSimple` functions, and what it gets back, in Go's terms. **Trusted.** -/
namespace Zstd.Exe
open Zstd.Seq
/-- A list of numbers as bytes. -/
def by8 (l : List Nat) : List (BitVec 8) := l.map (BitVec.ofNat 8)
/-- What `decode` ensures of the sequences, for `lits` literals: a match has 3 bytes or more, its offset is not 0, and there are enough literals. -/
def Able (seqs : List Seq) (lits : Nat) : Prop := (∀ q ∈ seqs, 3 ≤ q.ml ∧ 1 ≤ q.off ∧ q.off < 2 ^ 63) ∧ (seqs.map fun q => q.ll).sum ≤ lits
/-- How many bytes the sequences make. -/
def size (seqs : List Seq) : Nat := (seqs.map fun q => q.ll + q.ml).sum
/-- What an assembly function promises if it returns true: the output `out'` up to `pos` is what the format says, and the literals from `lpos` on are left. The first `t` bytes of
`out` were there before, and `his` comes before them. -/
def Runs (window : Nat) (seqs : List Seq) (his out lits out' : List Nat) (t pos lpos : Nat) : Prop :=
  ∃ l o, exec window seqs (by8 lits) (by8 his ++ by8 (out.take t)) = some (l, o) ∧ o = by8 his ++ by8 (out'.take pos) ∧ l = by8 (lits.drop lpos) ∧ pos ≤ out'.length ∧ lpos ≤ lits.length
/-- And if it returns false. -/
def Fails (window : Nat) (seqs : List Seq) (his out lits : List Nat) (t : Nat) : Prop := exec window seqs (by8 lits) (by8 his ++ by8 (out.take t)) = none
/-- What `executeSimple` makes of it: the output `out'` is what the sequences make of the output `out`, and then the literals `lits'` that they leave. -/
def Whole (window : Nat) (seqs : List Seq) (his out lits out' lits' : List Nat) : Prop :=
  ∃ l o, exec window seqs (by8 lits) (by8 his ++ by8 out) = some (l, o) ∧ by8 his ++ by8 out' = o ++ l ∧ l = by8 lits'
end Zstd.Exe
