import Bridge.HuffSpec
/-! The table that RFC 8878, 4.2.1, makes from the weights of the symbols, for huff0's `ReadTable`. **Trusted.** -/
namespace Zstd.Huff
/-- How often each weight comes. -/
abbrev cnt (ws : List Nat) (r : Nat) : Nat := ws.count r
/-- The entries for the weights 1 to `n`, if weight `r` comes `R r` times: each fills `2^(r-1)` of them. -/
def acc (R : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => acc R n + R (n + 1) * 2 ^ n
/-- The weights, with the last one, fill a table of `2^L` entries. -/
structure Whole (L : Nat) (ws : List Nat) : Prop where
  log : 1 ≤ L ∧ L ≤ 11
  sum : acc (cnt ws) L = 2 ^ L
  low : ∀ w ∈ ws, w ≤ L
/-- Where the entries of the symbol `n` begin: behind those of all lower weights, and of the lower symbols with its own weight. -/
def first (ws : List Nat) (n : Nat) : Nat := acc (cnt ws) (ws.getD n 0 - 1) + cnt (ws.take n) (ws.getD n 0) * 2 ^ (ws.getD n 0 - 1)
/-- Each symbol with a weight `w` has `2^(w-1)` entries. They hold the length of its code, `L+1-w`, and the symbol. -/
def Entries (L : Nat) (ws : List Nat) (e : Nat → Nat) : Prop :=
  ∀ n, n < ws.length → ws.getD n 0 ≠ 0 → ∀ t, t < 2 ^ (ws.getD n 0 - 1) → e (first ws n + t) = L + 1 - ws.getD n 0 + 256 * n
end Zstd.Huff
