import Zstd.Sync.Contract
import Zstd.Fse.Test
/-! `Pre` can hold: a memory with one sequence, and tables of one cell, for all nine decoders. Without one, the theorems could be about nothing. The sequence has the
literal 9, and a match of 5 bytes from 3 back: Offset_Value 3 means the third of the repeated offsets 1, 4 and 3. The match begins before the output, and runs into what
it makes. Before the output lies 7, and it has the byte 8. -/
namespace Zstd.Sync
open VG Zstd.Seq Zstd.Dec
def sample : Given := ⟨⟨0x10000, 0x2000, 0x3000, 0x5000, 1, 1, fun | .ll => 0x20000 | .ml => 0x21000 | .off => 0x22000, fun _ => 1⟩, 0x6000, 0x7000, 0x8000, 1, 39, 1, 1⟩
def sampleMem : Mem := fun a =>
  let n := a.toNat
  let num (v : Nat) : Byte := BitVec.ofNat 8 (v / 256 ^ (n % 8))
  if n / 8 = 0x1000 / 8 then num 0x10000 else if n / 8 = 0x1008 / 8 then num 0x2000 else if n / 8 = 0x1010 / 8 then num 0x3000
  else if n / 8 = 0x2000 / 8 then num 0x5000 else if n / 8 = 0x2018 / 8 then num 3 else if n = 0x2028 then 62
  else if n / 8 = 0x3000 / 8 then num 0x20000 else if n / 8 = 0x3018 / 8 then num 0x21000 else if n / 8 = 0x3030 / 8 then num 0x22000
  else if n / 8 = 0x3048 / 8 ∨ n / 8 = 0x20000 / 8 then num (2 ^ 32) else if n / 8 = 0x3050 / 8 ∨ n / 8 = 0x21000 / 8 then num (5 * 2 ^ 32)
  else if n / 8 = 0x3058 / 8 ∨ n / 8 = 0x22000 / 8 then num (256 + 2 ^ 32)
  else if n / 8 = 0x3068 / 8 then num 1 else if n / 8 = 0x3070 / 8 then num 0x6000 else if n / 8 = 0x3080 / 8 then num 39 else if n / 8 = 0x3088 / 8 then num 1
  else if n / 8 = 0x3090 / 8 then num 0x7000 else if n / 8 = 0x30B0 / 8 then num 0x8000 else if n / 8 = 0x30B8 / 8 then num 1 else if n / 8 = 0x30C8 / 8 then num 1024
  else if n / 8 = 0x10090 / 8 then num 1 else if n / 8 = 0x10098 / 8 then num 4 else if n / 8 = 0x100A0 / 8 then num 3
  else if n = 0x5000 then 3 else if n = 0x6000 then 8 else if n = 0x7000 then 9 else if n = 0x8000 then 7 else 0
def sampleCell : Part → Cell | .ll => ⟨0, 0, 0, 1⟩ | .ml => ⟨0, 0, 0, 5⟩ | .off => ⟨0, 0, 1, 2⟩
theorem sample_cell {p c} (h : sample.has sampleMem p c) : c = sampleCell p := by
  rcases h with rfl | ⟨i, hi, rfl⟩
  · cases p <;> decide +kernel
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    clear hi; cases p <;> decide +kernel
example (v : Huff.V) (k : Kind) : Pre sample v k 0x1000 sampleMem where
  args := by decide +kernel
  src := {
    cnt := by decide +kernel
    inp := by decide +kernel
    tabs := fun p => by cases p <;> decide +kernel
    reader := by decide +kernel
    size := fun _ => Nat.le_of_ble_eq_true rfl
    cells := fun p c h => by rw [sample_cell h]; cases p <;> exact ⟨by decide, by decide⟩
    few := fun _ => ⟨fun _ => 1, fun p c h => by rw [sample_cell h]; cases p <;> decide, by decide⟩
    prev := by decide +kernel }
  ptrs := by decide +kernel
  nums := by decide +kernel
  pos := by decide
  places := by cases v <;> cases k <;> exact Zstd.Fse.places_of (by decide +kernel)
example : (sample.result sampleMem).map (fun y => (y.1.1.map fun e => (e.ll, e.ml, e.off), y.1.2.r, y.2)) = some ([(1, 5, 3)], ⟨3, 1, 4⟩, [], [7, 8, 9, 7, 8, 9, 7, 8]) := by
  decide +kernel
end Zstd.Sync
