import Zstd.Huff1.Contract
import Zstd.Spec.HuffTest
import Zstd.Fse.Test
/-! `Pre` can hold: a memory with the RFC's table. Without one, the theorems could be about nothing. -/
namespace Zstd.Huff1
open VG Zstd.Huff
def sample : Given := ⟨0x2000, 0x3000, 0x4000, 0x5000, 0x6000, 16, 32, example25, 8, 4⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v w : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % w))
  if n / 8 = 0x1000 / 8 then num 0x2000 8 else if n / 8 = 0x2000 / 8 then num 0x3000 8 else if n = 0x2008 then 60
  else if n / 8 = 0x2010 / 8 then num 0x5000 8 else if n / 8 = 0x2018 / 8 then num 32 8 else if n / 8 = 0x2020 / 8 then num 0x4000 8
  else if n / 8 = 0x2030 / 8 then num 0x6000 8 else if n / 8 = 0x2038 / 8 then num 0x6008 8
  else if n / 8 = 0x3000 / 8 then num 0x6000 8 else if n / 8 = 0x3020 / 8 then num 0x5A5A5A5A5A5A5A50 8 else if n = 0x3028 then 4
  else if 0x4000 ≤ n ∧ n < 0x4020 then num (example25.entry ((n - 0x4000) / 2)) 2
  else if 0x6000 ≤ n ∧ n < 0x6010 then 0xA5 else 0
example : Pre sample .n14 0x1000 sampleMem where
  valid := example25_valid
  log := by decide
  arg := by decide +kernel
  ptrs := by decide +kernel
  peekBits := by decide +kernel
  outCap := by decide +kernel
  value := by decide +kernel
  bitsRead := by decide +kernel
  place := by decide
  table := by decide +kernel
  places := Zstd.Fse.places_of (by decide +kernel)
end Zstd.Huff1
