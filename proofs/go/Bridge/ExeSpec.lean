import TCB.Exe
/-! What zstd's `executeSimple` functions promise, in Go's terms. -/
namespace Zstd.Exe
open Zstd.Seq
/-- What an assembly function promises if it returns true: the output `out'` up to `pos` is what the format says, and the literals from `lpos` on are left. The first `t` bytes of
`out` were there before, and `his` comes before them. -/
def Runs (window : Nat) (seqs : List Seq) (his out lits out' : List Nat) (t pos lpos : Nat) : Prop :=
  ∃ l o, exec window seqs (by8 lits) (by8 his ++ by8 (out.take t)) = some (l, o) ∧ o = by8 his ++ by8 (out'.take pos) ∧ l = by8 (lits.drop lpos) ∧ pos ≤ out'.length ∧ lpos ≤ lits.length
end Zstd.Exe
