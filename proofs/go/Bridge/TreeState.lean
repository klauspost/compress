import Bridge.TreeNode
import Bridge.SortFacts
import Bridge.TreeFacts
import Bridge.ValueFacts
import Bridge.HeightFacts
/-! What holds in the loops of huff0's `buildCTableLog`, on the arrays that it has. -/
open Go2Lean
namespace Zstd.Written
/-- What the histogram `h` of `N` symbols has to be, for codes of at most `L` bits. -/
def Asked (h : Nat → Nat) (N L : Nat) : Prop := 2 ≤ N ∧ N ≤ 256 ∧ h (N - 1) ≠ 0 ∧ (∃ i, i < N - 1 ∧ h i ≠ 0) ∧ upto h N ≤ 2 ^ 19 - 2 ∧ 1 ≤ L ∧ L ≤ 11 ∧ upto (fun j => if h j = 0 then 0 else 1) N ≤ 2 ^ L
/-- `k` has for each bucket where it begins and where it ends. -/
structure Buckets (h : Nat → Nat) (N i : Nat) (k : List (Nat × Nat)) (a : Slice UInt64) : Prop where
  size : k.length = 32 ∧ a.data.size = 512
  base : ∀ r, r ≤ 19 → (k.getD r (0, 0)).1 = above h r N
  sorting : Sorting h N i (fun r => (k.getD r (0, 0)).2) (cs a) (sy a)
/-- `b` has the nodes before symbol `i` came, and `cu` where the buckets ended. -/
def Moving (h : Nat → Nat) (N i c r pos : Nat) (prev : UInt64) (k : List (Nat × Nat)) (a : Slice UInt64) : Prop := ∃ (b : Nat → UInt64) (cu : Nat → Nat),
  k.length = 32 ∧ a.data.size = 512 ∧ (∀ r, r ≤ 19 → (k.getD r (0, 0)).1 = above h r N) ∧ Sorting h N i cu (fun x => nCount (b x)) (fun x => nSym (b x)) ∧
  i < N ∧ c = h i ∧ r = bucket (h i) + 1 ∧ r ≤ 19 ∧ (k.getD r (0, 0)).2 = cu r + 1 ∧ (∀ q, q ≠ r → (k.getD q (0, 0)).2 = cu q) ∧
  above h r N ≤ pos ∧ pos ≤ cu r ∧ (∀ x, pos < x → x ≤ cu r → a.data[x]! = b (x - 1)) ∧ (∀ x, x < pos ∨ cu r < x → a.data[x]! = b x) ∧ (∀ x, pos ≤ x → x < cu r → nCount (b x) < h i) ∧ (0 < pos → prev = b (pos - 1))
/-! `setMaxHeight`. The nodes `0` to `k` are the used symbols. -/
/-- The lengths `d` of `k + 1` symbols are those of a complete code, the shortest first, and the longest has `D` bits. -/
structure Filled (k D : Nat) (d : Nat → Nat) : Prop where
  order : ∀ x y, x ≤ y → y ≤ k → d x ≤ d y
  range : ∀ x, x ≤ k → 1 ≤ d x ∧ d x ≤ D
  sum : need D d (k + 1) = 2 ^ D
  last : d k = D
/-- Only the lengths of `a` are others. -/
def Relined (a b : Slice UInt64) : Prop := b.data.size = 512 ∧ ∀ x, cs b x = cs a x ∧ sy b x = sy a x
/-- The nodes behind `n` have had more than `L` bits, and now have `L`. -/
def Cutting (L k n : Nat) (d d' : Nat → Nat) (cost : Int) : Prop :=
  n ≤ k ∧ (∀ x, x ≤ k → d' x = if n < x then L else d x) ∧ (∀ x, n < x → x ≤ k → L < d x) ∧ (need (d k) d' (k + 1) : Int) = 2 ^ d k + cost ∧ ∃ x, x ≤ n ∧ d x ≤ L
/-- The nodes behind `n` have `L` bits, and one before has less. -/
def Skipping (L k n : Nat) (d : Nat → Nat) : Prop := n ≤ k ∧ (∀ x, n < x → x ≤ k → d x = L) ∧ ∃ x, x ≤ n ∧ d x < L
/-- `r` is right for the nodes behind `p`, the shortest of which has `c` bits, if that is not `L`. -/
def Finding (L k : Nat) (c : Nat) (p : Int) (d r : Nat → Nat) : Prop :=
  p ≤ k ∧ c ≤ L ∧ (c = L ∨ ∃ y : Nat, p < y ∧ y ≤ k ∧ d y = c) ∧ (∀ x : Nat, p < x → x ≤ k → c ≤ d x) ∧ (∀ j, L ≤ j → j < 13 → r j = none') ∧
  ∀ i, 1 ≤ i → i < L → (r i = none' ∧ ∀ x : Nat, p < x → x ≤ k → d x ≠ L - i) ∨ (p < r i ∧ r i ≤ k ∧ d (r i) = L - i ∧ ∀ x, r i < x → x ≤ k → d x ≠ L - i)
/-- What is owed, and no length is 0. -/
def Paying (L k n : Nat) (d r : Nat → Nat) (cost : Int) : Prop := Owed L k d r n cost ∧ n ≤ k ∧ ∀ j, L ≤ j → j < 13 → r j = none'
end Zstd.Written
