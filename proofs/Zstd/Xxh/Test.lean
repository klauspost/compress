import Zstd.Xxh.Contract
import Zstd.Fse.Test
/-! `SumPre` and `BlocksPre` can hold: a memory with 33 bytes to hash, and one with none for `Sum64`, whose pointer is then 0. Without one, the theorems could be about nothing. -/
namespace Zstd.Xxh
open VG
def sampleMem (l : List Nat) : Mem := fun a =>
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1000 + 8 * l.length then BitVec.ofNat 8 (l[(a.toNat - 0x1000) / 8]?.getD 0 / 256 ^ (a.toNat % 8)) else 0
example : SumPre ⟨0x4000, 0x5000, 33⟩ 0x1000 (sampleMem [0x4000, 33, 33]) := ⟨by decide +kernel, Zstd.Fse.places_of (by decide +kernel)⟩
example : SumPre ⟨0, 0x5000, 0⟩ 0x1000 (sampleMem [0, 0, 0]) := ⟨by decide +kernel, Zstd.Fse.places_of (by decide +kernel)⟩
example : BlocksPre ⟨0x4000, 0x5000, 33⟩ 0x3000 0x1000 (sampleMem [0x3000, 0x4000, 33, 33]) := ⟨by decide +kernel, by decide, Zstd.Fse.places_of (by decide +kernel)⟩
end Zstd.Xxh
