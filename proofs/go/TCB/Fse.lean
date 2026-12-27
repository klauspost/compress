import Zstd.TCB.Fse
/-! What Go must give `buildDtable_asm`, and the table that it gets back, in Go's terms: its slices and arrays are lists and its integers
numbers, with no memory or addresses. `Bridge/Call.lean` proves this from the contract about memory, given only where the arguments are and
that Go's objects are apart: `At`, in `Call/Fse.lean`. -/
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
end Zstd.Fse
