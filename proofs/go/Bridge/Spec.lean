import Zstd.Spec.Fse
/-! What Go must give each assembly function, and what it gets back, in Go's terms: its slices and arrays are lists and its integers
numbers, with no memory or addresses. `Call.lean` proves that this follows from the contracts, given only where the arguments are and
that Go's objects are apart: `At`. -/
namespace Zstd.Fse
/-- The fields of a `fseDecoder`. -/
structure Vars where
  dt : List Nat
  symbolLen : Nat
  log : Nat
  maxBits : Nat
  stateTable : List Nat
  norm : List Int
  preDefined : Nat
def Vars.probs (g : Vars) : List Int := g.norm.take g.symbolLen
/-- What `buildDtable_asm(s, ctx)` asks for. `ext` is the array that `ctx.ext` points into. -/
structure Vars.Ok (g : Vars) (ext : List Nat) : Prop where
  valid : Valid g.log g.probs
  norm : g.symbolLen ≤ g.norm.length
  /-- Go's array has 512 entries, but a list can be shorter. -/
  dt : 2 ^ g.log ≤ g.dt.length
  ext : g.symbolLen ≤ ext.length
/-- An entry of the table: the symbol's in `ext`, with the number of bits in the low byte and the base in bits 16 to 31. -/
def cellWord (e : Nat) (x : Cell) : Nat := (BitVec.ofNat 64 e ||| BitVec.ofNat 64 x.bits ||| BitVec.ofNat 64 x.base <<< 16).toNat
/-- It returned `ret`, and left `g'`. Nothing is said of what is in `stateTable`. -/
structure Vars.Built (g g' : Vars) (ext ext' : List Nat) (ret : Int) : Prop where
  ret : ret = 0
  dt : g'.dt.length = g.dt.length
  table : ∀ u, u < 2 ^ g.log → g'.dt.getD u 0 = cellWord (ext.getD (cell g.log g.probs u).sym 0) (cell g.log g.probs u)
  rest : ∀ u, 2 ^ g.log ≤ u → g'.dt.getD u 0 = g.dt.getD u 0
  stateTable : g'.stateTable.length = g.stateTable.length
  same : g'.symbolLen = g.symbolLen ∧ g'.log = g.log ∧ g'.maxBits = g.maxBits ∧ g'.norm = g.norm ∧ g'.preDefined = g.preDefined
  ext : ext' = ext
end Zstd.Fse
