/-! The headers of a block and of its literals: RFC 8878, 3.1.1.2 and 3.1.1.3.1.1. -/
namespace Zstd.Written
/-- `n` in `k` bytes, the lowest first. -/
def le : (k n : Nat) → List Nat | 0, _ => [] | k + 1, n => n % 256 :: le k (n / 256)
/-- 3.1.1.3.1.1, the header of literals that are not compressed: the type, the Size_Format, and how many there are. -/
def Sized (type n : Nat) (h : List Nat) : Prop := n < 2 ^ 5 ∧ h = le 1 (type + 8 * n) ∨ n < 2 ^ 12 ∧ h = le 2 (type + 4 + 16 * n) ∨ n < 2 ^ 20 ∧ h = le 3 (type + 12 + 16 * n)
/-- The same for compressed literals, one stream or four: how many there are, and the size of what follows, with the description of the table. -/
def Sizes (type : Nat) (four : Bool) (n size : Nat) (h : List Nat) : Prop :=
  n < 2 ^ 10 ∧ size < 2 ^ 10 ∧ h = le 3 (type + (if four then 4 else 0) + 16 * n + 2 ^ 14 * size) ∨
  four = true ∧ (n < 2 ^ 14 ∧ size < 2 ^ 14 ∧ h = le 4 (type + 8 + 16 * n + 2 ^ 18 * size) ∨ n < 2 ^ 18 ∧ size < 2 ^ 18 ∧ h = le 5 (type + 12 + 16 * n + 2 ^ 22 * size))
end Zstd.Written
