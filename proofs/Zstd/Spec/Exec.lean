import Zstd.Spec.Seq
/-! What sequences make: RFC 8878, 3.1.1.4. **Trusted.** `ExecTest.lean` runs it on small examples. -/
namespace Zstd.Seq
local notation "Byte" => BitVec 8

/-- "match_length bytes are copied from previous decoded data", from `off` bytes back, one at a time, so that a match longer than `off` repeats what it
has just made. -/
def copy (off : Nat) : Nat → List Byte → List Byte
  | 0, o => o
  | n + 1, o => copy off n (o ++ [o.getD (o.length - off) 0])
/-- "To execute a sequence, first copy literals_length bytes from the decoded literals to the output", and then the match. `l` are the literals that are
left, and `o` is all that was decoded before, with a dictionary's content in front. There is no result, and the block is not valid, if there are too few
literals, or if an offset is 0, more than `window`, or more than there is. It gives the literals that no sequence takes, and everything decoded. -/
def exec (window : Nat) : List Seq → List Byte → List Byte → Option (List Byte × List Byte)
  | [], l, o => some (l, o)
  | q :: s, l, o =>
    if l.length < q.ll ∨ q.off = 0 ∨ window < q.off ∨ o.length + q.ll < q.off then none
    else exec window s (l.drop q.ll) (copy q.off q.ml (o ++ l.take q.ll))
end Zstd.Seq
