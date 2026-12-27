import Zstd.Dec.Contract
import Zstd.Fse.Test
/-! `Pre` can hold: a memory with one sequence, and tables of one cell, for all six decoders. Without one, the theorems could be about nothing. The sequence has no
literals, a match of 3 bytes, and Offset_Value 1, which means the second of the repeated offsets 1, 4, and 8. -/
namespace Zstd.Dec
open VG Zstd.Seq
def sample : Given := ⟨⟨0x10000, 0x2000, 0x3000, 0x5000, 1, 1, fun | .ll => 0x20000 | .ml => 0x21000 | .off => 0x22000, fun _ => 1⟩, 0x4000⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % 8))
  if n / 8 = 0x1000 / 8 then num 0x10000 else if n / 8 = 0x1008 / 8 then num 0x2000 else if n / 8 = 0x1010 / 8 then num 0x3000
  else if n / 8 = 0x2000 / 8 then num 0x5000 else if n / 8 = 0x2018 / 8 then num 1 else if n = 0x2028 then 64
  else if n / 8 = 0x3000 / 8 then num 0x20000 else if n / 8 = 0x3018 / 8 then num 0x21000 else if n / 8 = 0x3030 / 8 then num 0x22000
  else if n / 8 = 0x3050 / 8 then num (3 * 2 ^ 32) else if n / 8 = 0x3068 / 8 then num 0x4000 else if n / 8 = 0x3080 / 8 then num 5
  else if n / 8 = 0x10090 / 8 then num 1 else if n / 8 = 0x10098 / 8 then num 4 else if n / 8 = 0x100A0 / 8 then num 8
  else if n / 8 = 0x21000 / 8 then num (3 * 2 ^ 32) else if n = 0x5000 then 1 else 0
def sampleCell : Part → Cell | .ll => ⟨0, 0, 0, 0⟩ | .ml => ⟨0, 0, 0, 3⟩ | .off => ⟨0, 0, 0, 1⟩
theorem sample_cell {p c} (h : sample.has sampleMem p c) : c = sampleCell p := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · cases p <;> decide +kernel
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    clear hi; cases p <;> decide +kernel
theorem sample_src (z : Fills) : sample.Good z sampleMem where
  cnt := by decide +kernel
  inp := by decide +kernel
  tabs p := by cases p <;> decide +kernel
  reader := by decide +kernel
  size _ := Nat.le_of_ble_eq_true rfl
  cells p c h := by rw [sample_cell h]; cases p <;> exact ⟨by decide, by decide⟩
  few _ := ⟨fun _ => 0, fun p c h => by rw [sample_cell h]; cases p <;> decide, by decide⟩
  prev := by decide +kernel
example (v : Huff.V) (z : Fills) : Pre sample v z 0x1000 sampleMem where
  args := by decide +kernel
  src := sample_src z
  seqs := by decide +kernel
  lits := by decide +kernel
  places := by cases v <;> exact Zstd.Fse.places_of (by decide +kernel)
example : (sample.result sampleMem).map (fun y => (y.1.map fun e => (e.ll, e.ml, e.off), y.2.r, y.2.lits)) = some ([(0, 3, 4)], ⟨4, 1, 8⟩, 5) := by decide +kernel
end Zstd.Dec
