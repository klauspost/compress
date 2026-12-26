import Zstd.Enc.Contract
import Zstd.Fse.Test
/-! `Pre` can hold: a memory with one sequence and a table of two states, on all kinds of processor. Without one, the theorems could be about nothing. -/
namespace Zstd.Enc
open VG
def sample : Given := ⟨0x2000, 0x3000, 0x4000, fun _ => 0x5000, fun _ => 0x6000, 1, 2, 64, 3, fun _ => 2⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v w : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % w))
  if n / 8 = 0x1000 / 8 then num 0x2000 8 else if n / 8 = 0x2000 / 8 then num 0x4000 8 else if n = 0x2008 then 1
  else if n / 8 = 0x2010 / 8 then num 0x3000 8 else if n = 0x2028 then 2 else if n = 0x2030 then 5 else if n = 0x2038 then 3
  else if 0x2040 ≤ n ∧ n < 0x2058 then num 0x5000 8 else if 0x2058 ≤ n ∧ n < 0x2070 then num 0x6000 8
  else if n = 0x2070 then 2 else if n = 0x2072 then 3 else if n = 0x2074 then 2
  else if n = 0x4000 then 5 else if n = 0x4004 then 6 else if n = 0x4008 then 7
  else if n / 8 = 0x5000 / 8 then num 0x0003FFFF0000FFFE 8
  else if n = 0x6000 then 2 else if n = 0x6002 then 3 else 0
example (v : Huff.V) : Pre sample v 0x1000 sampleMem where
  arg := by decide +kernel
  seqs := by decide +kernel
  cnt := by decide +kernel
  out := by decide +kernel
  pos := by decide +kernel
  tt p := by cases p <;> decide +kernel
  tb p := by cases p <;> decide +kernel
  n := by decide +kernel
  room := by decide
  good := by
    refine ⟨fun _ s => s = 2 ∨ s = 3, fun p => by cases p <;> decide +kernel, fun p s j h hj => ?_⟩
    obtain rfl : j = 0 := by simp only [sample] at hj; omega
    rcases h with rfl | rfl <;> cases p <;> decide +kernel
  places := by cases v <;> exact Zstd.Fse.places_of (by decide +kernel)
end Zstd.Enc
