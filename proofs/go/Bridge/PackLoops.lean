import Bridge.PackedFacts
import Bridge.TreeState
/-! The steps of huff0's `compress`, in the terms of `Packs`: a `Scratch` as lists. -/
namespace Zstd.Written
open Zstd.Huff

/-- What `prepare` leaves for the input `src`. -/
structure Pk.Begun (d : Pk) (src : List Nat) : Prop where
  prev : d.prev.Ok
  counts : d.counts = List.replicate 256 0
  most : d.most = 0
  restore : d.restore = false
  out : d.out = [] ∧ d.table = []
  log : 5 ≤ d.log ∧ d.log ≤ 11
  src : d.src = src.length ∧ 1 ≤ src.length ∧ src.length < 2 ^ 18
def Pk.Prepared (d e : Pk) (src : List Nat) : Prop := e.Begun src ∧ e.reuse = d.reuse ∧ e.prev = d.prev ∧ e.old = d.old

/-- After the first `i` counts: `m` is the largest, and `use` says that the symbols so far have a code in `lens`. -/
def Topping (counts lens : List Nat) (syms0 syms i m : Nat) (use : Bool) : Prop := (∀ k, k < i → counts.getD k 0 ≤ m) ∧ (m = 0 ∨ ∃ k, k < i ∧ counts.getD k 0 = m) ∧
  (if ∀ k, k < i → counts.getD k 0 = 0 then syms = syms0 else 1 ≤ syms ∧ syms ≤ i ∧ counts.getD (syms - 1) 0 ≠ 0 ∧ ∀ k, syms ≤ k → k < i → counts.getD k 0 = 0) ∧
  (use = true → ∀ k, k < i → counts.getD k 0 ≠ 0 → k < lens.length ∧ lens.getD k 0 ≠ 0)
/-- What `countSimple` returns. -/
def Pk.Counted (d e : Pk) (src : List Nat) (m : Nat) (use : Bool) : Prop := e = { d with counts := e.counts, syms := e.syms } ∧ Tally e.counts src ∧ Last e.counts e.syms ∧
  (∀ k, e.counts.getD k 0 ≤ m) ∧ (∃ k, e.counts.getD k 0 = m) ∧ (use = true → e.prev.lens ≠ [] ∧ Known e.prev.lens src)

/-- How many symbols are used. -/
def usedTo (counts : List Nat) (n : Nat) : Nat := upto (fun j => if counts.getD j 0 = 0 then 0 else 1) n
/-- What `optimalTableLog` and `optimalDepth` leave: a limit for the codes that is high enough. `cur` can be another table. -/
def Pk.Limited (d e : Pk) : Prop := e = { d with cur := e.cur } ∧ 1 ≤ e.cur.L ∧ e.cur.L ≤ 11 ∧ usedTo e.counts e.syms ≤ 2 ^ e.cur.L
/-- What `buildCTable` makes. -/
def Pk.Built (d e : Pk) (src : List Nat) : Prop := e = { d with cur := e.cur } ∧ Code e.cur.lens e.cur.vals e.cur.L ∧ e.cur.L ≤ 11 ∧ Known e.cur.lens src ∧ e.cur.lens.length = d.syms
/-- Only `Out` is another. -/
def Pk.Wrote (d e : Pk) : Prop := e = { d with out := e.out }
end Zstd.Written
