import huffgo.huffgo_gen
import fsego.fsego_gen
/-! What `ReadTable`'s call of `fse.Decompress` is. -/
open Go2Lean
namespace huffgo
/-- `g` is `fse.Decompress` with a `Scratch` whose limit is 255 and whose output begins empty in `s.huffWeight`. Up to 255 weights have room there. -/
def Scratch.fseWeights.IsCallOf (g : Option Scratch → Slice UInt8 → GoM (Int64 × Option Go2Lean.Err × Option Scratch)) : Prop := ∀ (s : Scratch) (x : Slice UInt8), s.huffWeight.data.size = 256 → ∃ f : fsego.Scratch, f.norm.data.size = 256 ∧ f.DecompressLimit.toInt = 255 ∧
  ∀ out err f', fsego.Decompress x (some f) = .ok (out, err, f') → ∃ n s', g (some s) x = .ok (n, err, some s') ∧ n.toInt = out.data.size ∧ s'.huffWeight.data.size = 256 ∧
    (out.data.size ≤ 255 → s'.huffWeight.data.toList.take out.data.size = out.data.toList)
/-- `ReadTable`'s call is one. -/
def Scratch.fseWeights.IsCall : Prop := IsCallOf Scratch.fseWeights
/-- That asks for nothing impossible: some function is one. `Scratch.fseWeights.possible` proves it. -/
def Scratch.fseWeights.Possible : Prop := ∃ g, IsCallOf g
end huffgo
