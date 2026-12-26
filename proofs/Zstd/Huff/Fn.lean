import Zstd.Machine
/-! huff0 has each loop for three kinds of processor and for three limits on the length of a code. -/
namespace Zstd.Huff
/-- Plain amd64, amd64 with BMI2, and arm64. -/
inductive V | amd64 | bmi2 | arm64
/-- By how many symbols a loop decodes between refills. -/
inductive Z | n5 | n7 | n14
def Z.n : Z → Nat | .n5 => 5 | .n7 => 7 | .n14 => 14
/-- The longest code that the loop is for. -/
def Z.log : Z → Nat | .n5 => 11 | .n7 => 8 | .n14 => 4
/-- The loop takes `n ≤ 2 ^ sh`. -/
def Z.sh : Z → Nat | .n5 => 3 | .n7 => 3 | .n14 => 4
/-- The four streams of the 4x loops. -/
inductive S | s0 | s1 | s2 | s3
  deriving DecidableEq
def S.n : S → Nat | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3
end Zstd.Huff
