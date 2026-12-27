set_option autoImplicit false
/-! The variants that the assembly functions have. -/
namespace Zstd.Asm
inductive Arch | amd64 | arm64

end Zstd.Asm

/-! huff0 has each loop for three kinds of processor and for three limits on the length of a code. -/
namespace Zstd.Huff
/-- Plain amd64, amd64 with BMI2, and arm64. -/
inductive V | amd64 | bmi2 | arm64
/-- By how many symbols a loop decodes between refills. -/
inductive Z | n5 | n7 | n14
def Z.n : Z → Nat | .n5 => 5 | .n7 => 7 | .n14 => 14
/-- The longest code that the loop is for. -/
def Z.log : Z → Nat | .n5 => 11 | .n7 => 8 | .n14 => 4
/-- The four streams of the 4x loops. -/
inductive S | s0 | s1 | s2 | s3
  deriving DecidableEq
def S.n : S → Nat | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3
end Zstd.Huff

namespace Zstd.Dec
/-- Whether a loop refills its bits twice for each sequence, or once, which is enough if a sequence takes at most 56 bits. -/
inductive Fills | two | one
end Zstd.Dec

namespace Zstd.Copy
/-- Whether a copy may write up to 32 bytes too many, and read as many, or none. -/
inductive Slack | over | exact
/-- How many bytes behind the literals a function may read, and behind the output write. -/
def Slack.n : Slack → Nat | .over => 32 | .exact => 0
end Zstd.Copy

namespace Zstd.Sync
/-- The loop refills its bits twice for each sequence, or once as in `Dec.Fills`, or it does so twice and copies no byte too many. -/
inductive Kind | two | one | safe
/-- What a variant is to the part that copies. -/
def slk : Kind → Copy.Slack | .safe => .exact | _ => .over
end Zstd.Sync
