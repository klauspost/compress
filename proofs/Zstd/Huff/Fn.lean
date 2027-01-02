import Zstd.TCB.Variants
/-! When the loops of huff0 stop. -/
namespace Zstd.Huff
/-- The loop takes `n ≤ 2 ^ sh`. -/
def Z.sh : Z → Nat | .n5 => 3 | .n7 => 3 | .n14 => 4
end Zstd.Huff
