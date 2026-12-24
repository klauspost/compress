import Zstd.Huff4.Contract
import Zstd.Spec.HuffTest
import Zstd.Fse.Test
/-! `Pre` can hold: a memory with the RFC's table and four streams, on both architectures. Without one, the theorems could be about nothing. -/
namespace Zstd.Huff4
open VG Zstd.Huff
def sample : Given := ⟨0x2000, 0x3000, 0x4000, 0x5000, 0x6000, 64, 128, 32, 16, example25, fun i => 16 * i.n, fun i => 16 * i.n + 8, fun _ => 4⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v w : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % w))
  if n / 8 = 0x1000 / 8 then num 0x2000 8 else if n / 8 = 0x2000 / 8 then num 0x3000 8 else if n = 0x2008 then 60
  else if n / 8 = 0x2010 / 8 then num 0x5000 8 else if n / 8 = 0x2018 / 8 then num 32 8 else if n / 8 = 0x2020 / 8 then num 0x4000 8
  else if n / 8 = 0x2030 / 8 then num 0x5010 8 else if n / 8 = 0x2038 / 8 then num 0x6000 8
  else if 0x2040 ≤ n ∧ n < 0x2060 then num (0x6008 + 16 * ((n - 0x2040) / 8)) 8
  else if 0x3000 ≤ n ∧ n < 0x30C0 then
    let d := (n - 0x3000) % 48
    if d < 8 then num (0x6000 + 16 * ((n - 0x3000) / 48)) 8 else if 32 ≤ d ∧ d < 40 then num 0x5A5A5A5A5A5A5A50 8 else if d = 40 then 4 else 0
  else if 0x4000 ≤ n ∧ n < 0x4020 then num (example25.entry ((n - 0x4000) / 2)) 2
  else if 0x6000 ≤ n ∧ n < 0x6040 then 0xA5 else 0
example (v : V) : Pre sample .n14 v 0x1000 sampleMem where
  valid := example25_valid
  log := by decide
  arg := by decide +kernel
  ptrs := by decide +kernel
  peekBits := by decide +kernel
  dstEvery := by decide +kernel
  ip i := by cases i <;> decide +kernel
  inp i := by cases i <;> decide +kernel
  value i := by cases i <;> decide +kernel
  bitsRead i := by cases i <;> decide +kernel
  place i := by cases i <;> decide
  room := by decide
  table := by decide +kernel
  places := by cases v <;> exact Zstd.Fse.places_of (by decide +kernel)
end Zstd.Huff4
