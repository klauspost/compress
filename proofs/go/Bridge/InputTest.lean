import Bridge.InputSpec
/-! The examples of RFC 8878, tables that the `zstd` program, version 1.5.7, has written, and one that it reads. -/
namespace Zstd.Input
open Zstd.Fse (cells cell)
/-- 4.1.1, Table 20: a number from 0 to 157. Up to 97 it takes 7 bits, and the others take 8. -/
example : ∀ v, v < 158 → number 157 v = if v < 98 then low v 7 else if v < 128 then low v 8 else low (v + 98) 8 := by decide +kernel

/-- One way to write `c`: each run of zeros as long as it can be. `z` counts the zeros that are not written yet. -/
def write (most : Nat) : (z : Option Nat) → List Int → List Bool
  | none, [] => []
  | some z, [] => repeats z
  | none, p :: c => number most (p + 1).toNat ++ if p = 0 then write most (some 0) c else write (most - cells p) none c
  | some z, p :: c => if p = 0 then write most (some (z + 1)) c else repeats z ++ (number most (p + 1).toNat ++ write (most - cells p) none c)
def fits (most : Nat) : List Int → Bool
  | [] => most = 1
  | p :: c => 1 < most ∧ -1 ≤ p ∧ p < most ∧ fits (most - cells p) c
theorem write_ok : ∀ {c most}, fits most c → Numbers most c (write most none c) ∧
    ∀ z, 1 < most → Numbers most (0 :: (List.replicate z 0 ++ c)) (number most 1 ++ write most (some z) c)
  | [], most, h => by
    obtain rfl : most = 1 := by simpa [fits] using h
    exact ⟨.done, fun z q => absurd q (by omega)⟩
  | p :: c, most, h => by
    obtain ⟨h1, h2, h3, h4⟩ : 1 < most ∧ -1 ≤ p ∧ p < most ∧ fits (most - cells p) c := by simpa [fits] using h
    have ih := write_ok h4
    by_cases hp : p = 0
    · subst hp
      have e : most - cells 0 = most := rfl
      rw [e] at ih
      exact ⟨by simpa [write] using ih.2 0 h1, fun z _ => by
        have := ih.2 (z + 1) h1
        rw [List.replicate_succ', List.append_assoc] at this
        simpa [write] using this⟩
    · have a : Numbers most (p :: c) (write most none (p :: c)) := by simpa [write, hp] using Numbers.count h1 hp h2 h3 ih.1
      exact ⟨a, fun z _ => by simpa [write, hp] using Numbers.zeros (z := z) h1 a⟩
theorem written {inp : List Nat} {L used : Nat} {c : List Int} (h : 5 ≤ L ∧ L ≤ 9) (h1 : fits (2 ^ L + 1) c) (h2 : low (L - 5) 4 ++ write (2 ^ L + 1) none c <+: bits inp)
    (h3 : used = (4 + (write (2 ^ L + 1) none c).length + 7) / 8) : Probabilities inp L c used := ⟨h, _, (write_ok h1).1, h2, h3⟩

example : Probabilities [0x64, 0x96, 0xe8, 0xaa, 0x58, 0x0d, 0x10, 0xd0, 0x02, 0x33, 0x10] 9 [357, 67, 45, 20, 11, 4, 2, -1, -1, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1] 9 :=
  written (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- 4.2.1, Table 23: the weights 4, 3, 2, 0, 1, as 4 bits each. The header is 127 + 5, and the last half byte is not used. -/
example : Weights 132 [0x43, 0x20, 0x10] [4, 3, 2, 0, 1] 3 := .direct (by decide) (by decide)
/-- Weights in an FSE stream. -/
example : Weights 8 [0xc0, 0x77, 0x8c, 0x6c, 0x72, 0xf9, 0xbf, 0xb8, 0x2a, 0x00] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1] 8 :=
  .fse (L := 5) (c := [27, 2, 3]) (n := 2) (by decide) (by decide) (by decide) (by decide)
    (written (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel) (by decide +kernel)
/-- A state that needs no bits goes on when no bits are left. The `zstd` program reads these weights too. -/
example : Weights 6 [0x41, 0xe4, 0x92, 0x07, 0x0f, 0x14, 0x00] [1, 1, 1, 1] 6 :=
  .fse (L := 6) (c := [3, 55, 1, 1, 3, 1]) (n := 4) (by decide) (by decide) (by decide) (by decide)
    (written (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel) (by decide +kernel)
end Zstd.Input
