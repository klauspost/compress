import TCB.Input
import TCB.Values
import TCB.Start
/-! What zstd's `genCodes`, `normalizeCountMax` and `writeCount` promise: the codes of the sequences and how often each comes, probabilities for them, and their description in the file. -/
namespace Zstd.Written
open Zstd.Fse
/-- The sum of the first `n` values. -/
def upto (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => upto f n + f n
/-- All cells are shared out: `p` has the probabilities for the counts in `f`. -/
def Shared (L n : Nat) (f : Nat → Nat) (p : Nat → Int) : Prop := (∀ j, j < n → (p j = 0 ↔ f j = 0) ∧ -1 ≤ p j) ∧ upto (fun j => cells (p j)) n = 2 ^ L

/-- `c` is the code of the number `v`: RFC 8878, 3.1.1.3.2.1.1. -/
def Names (p : Seq.Part) (c v : Nat) : Prop := ∃ r, Dec.row p c = some r ∧ r.1 ≤ v ∧ v < r.1 + 2 ^ r.2
/-- Each of the first `n` sequences, with the numbers `ll`, `ml` and `off`, has the codes `a`, `b` and `c`. -/
def Named (n : Nat) (ll ml off a b c : Nat → Nat) : Prop := ∀ k, k < n → Names .ll (a k) (ll k) ∧ Names .ml (b k) (ml k) ∧ Names .off (c k) (off k)
/-- How many of the first `n` values are `c`. -/
def often (f : Nat → Nat) (c n : Nat) : Nat := upto (fun k => if f k = c then 1 else 0) n
/-- The first `codes` counts say how often each of the first `n` values comes. -/
def Tallied (f : Nat → Nat) (codes n : Nat) (cnt : Go2Lean.Slice UInt32) : Prop := cnt.data.size = 256 ∧ ∀ c, c < codes → (cnt.data[c]!).toNat = often f c n
/-- `len` ends behind the last of the first `codes` counts that is not 0, and `most` is the largest. -/
def Extent (codes : Nat) (cnt : Go2Lean.Slice UInt32) (len : UInt16) (most : Int64) : Prop :=
  1 ≤ len.toNat ∧ len.toNat ≤ codes ∧ cnt.data[len.toNat - 1]! ≠ 0 ∧ (∀ k : Nat, k < codes → (len.toNat ≤ k → cnt.data[k]! = 0) ∧ (cnt.data[k]!).toNat ≤ most.toInt.toNat) ∧
  0 ≤ most.toInt ∧ ∃ k : Nat, k < len.toNat ∧ (cnt.data[k]!).toNat = most.toInt.toNat
/-- `cnt` is the histogram of the `n` codes `f`, which are codes for `p`. -/
def Histogram (p : Seq.Part) (f : Nat → Nat) (n : Nat) (cnt : Go2Lean.Slice UInt32) (len : UInt16) (most : Int64) : Prop := Tallied f (Dec.codes p) n cnt ∧ Extent (Dec.codes p) cnt len most

end Zstd.Written

open Go2Lean Zstd.Written Zstd.Fse
namespace Bridge.Sharing
/-- The count of a symbol, and its probability. -/
abbrev ct (c : Slice UInt32) (j : Nat) : Nat := (c.data[j]!).toNat
abbrev pb (p : Slice Int16) (j : Nat) : Int := (p.data[j]!).toInt

/-- All cells are shared out. -/
def Done (cnt : Slice UInt32) (len : UInt16) (l : UInt8) (nm : Slice Int16) : Prop := Shared l.toNat len.toNat (ct cnt) (pb nm)

end Bridge.Sharing

namespace Bridge.Writing
/-- The probabilities of the symbols. -/
abbrev pl (nm : Slice Int16) (len : UInt16) : List Int := (nm.data.toList.map (·.toInt)).take len.toNat
/-- What `writeCount` needs: probabilities for a table of 32 to 512 cells, the last of which is used. -/
def Table (nm : Slice Int16) (len : UInt16) (l : UInt8) : Prop := nm.data.size = 256 ∧ 1 ≤ len.toNat ∧ len.toNat ≤ 53 ∧ Valid l.toNat (pl nm len) ∧ (pl nm len).getLast?.getD 0 ≠ 0
/-- `new` is `old` and the table, and nothing more. -/
def Tabled (nm : Slice Int16) (len : UInt16) (l : UInt8) (old new : Slice UInt8) : Prop :=
  ∃ bytes, nb new = nb old ++ bytes ∧ Zstd.Input.Probabilities bytes l.toNat (pl nm len) bytes.length ∧ bytes.length ≤ len.toNat * l.toNat / 8 + 5

end Bridge.Writing
