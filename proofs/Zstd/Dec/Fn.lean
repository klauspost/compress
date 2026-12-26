import Zstd.Huff.Fn
/-! Which variants the sequence decoder has. -/
namespace Zstd.Dec
/-- Whether a loop refills its bits twice for each sequence, or once, which is enough if a sequence takes at most 56 bits. -/
inductive Fills | two | one
end Zstd.Dec
