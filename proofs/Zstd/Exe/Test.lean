import Zstd.Exe.Contract
import Zstd.Fse.Test
/-! `Pre` can hold: a memory with one sequence, for all four functions. Without one, the theorems could be about nothing. The sequence has the literal 9 and
a match of 5 bytes from 3 back, which begins before the output, and runs into what it makes. Before the output lies 7, and it has the byte 8. -/
namespace Zstd.Exe
open VG Zstd.Seq Zstd.Copy
def sample : Given := ⟨0x3000, 0x4000, 0x5000, 0x6000, 0x7000, 1, 1, 39, 1, 1⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % 8))
  if n / 8 = 0x1000 / 8 then num 0x3000 else if n / 8 = 0x3000 / 8 then num 0x4000 else if n / 8 = 0x3008 / 8 then num 1
  else if n / 8 = 0x3020 / 8 then num 0x5000 else if n / 8 = 0x3038 / 8 then num 0x6000 else if n / 8 = 0x3040 / 8 then num 1
  else if n / 8 = 0x3050 / 8 then num 0x7000 else if n / 8 = 0x3068 / 8 then num 1 else if n / 8 = 0x3078 / 8 then num 1024
  else if n / 8 = 0x4000 / 8 then num 1 else if n / 8 = 0x4008 / 8 then num 5 else if n / 8 = 0x4010 / 8 then num 3
  else if n = 0x5000 then 8 else if n = 0x6000 then 7 else if n = 0x7000 then 9 else 0
theorem sample_all : sample.all sampleMem = [⟨1, 5, 3⟩] := by
  have : sample.seq sampleMem 0 = ⟨1, 5, 3⟩ := by
    simp only [Given.seq, Seq.mk.injEq]; decide +kernel
  exact congrArg (· :: []) this
example (v : Asm.Arch) (z : Slack) : Pre sample v z 0x1000 sampleMem where
  arg := by decide +kernel
  ptrs := by decide +kernel
  nums := by decide +kernel
  seqs q h := by rw [sample_all] at h; obtain rfl := List.mem_singleton.mp h; decide
  lits := by rw [sample_all]; decide
  room := by rw [sample_all]; cases z <;> decide
  places := by cases v <;> cases z <;> exact Zstd.Fse.places_of (by decide +kernel)
example : sample.result sampleMem = some ([], [7, 8, 9, 7, 8, 9, 7, 8]) := by unfold Given.result; rw [sample_all]; decide +kernel
end Zstd.Exe
