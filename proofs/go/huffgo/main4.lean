import huffgo.lemmas4
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
open Zstd.Huff
theorem bitReaderShifted.restoreFromAsm.correct : bitReaderShifted.restoreFromAsm.spec := by
  intro b
  vcgen [bitReaderShifted.restoreFromAsm, zeros]
  all_goals go_zeta
  all_goals h_ptr b
  all_goals try simp only [neg_iff.1, neg_iff.2, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.reduceToNat, UInt64.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Int64.lt_iff_toInt_lt, Slice.toInt_len, Slice.size_eq, Go2Lean.natCast_eq_cast] at *
  all_goals have z0 : (conv (0 : Int64) : UInt64).toNat = 0 := by decide
  all_goals have e8 : Int64.toInt 8 = 8 := rfl
  all_goals have p8 : ∀ {x : Int64}, 0 ≤ x.toInt → x.toInt < 2 ^ 62 → (x + 8).toInt = x.toInt + 8 := fun {x} h1 h2 => by rw [Int64.toInt_add, e8, Int.bmod_eq_of_le] <;> omega
  all_goals have ob : b.off.toNat < 2 ^ 60 ∨ 2 ^ 63 ≤ b.off.toNat := by omega
  all_goals have os := conv64_s b.off
  all_goals have ol := b.off.toNat_lt
  all_goals have oo := fun h => conv_i64 (x := (conv b.off : Int64)) h
  -- vc24 and vc42 come first: they ask whether a load stays in the stream, and say nothing of the position in it, which the others introduce below.
  case vc24.some => show (conv (0 : Int64) : UInt64).toNat + 8 ≤ _; omega
  case vc42.some =>
    show (conv (conv b.off : Int64) : UInt64).toNat + 8 ≤ _
    have := oo (by omega); have := p8 (x := conv b.off) (by omega) (by split at os <;> omega); omega
  all_goals
    intro N o c s hc ho hs e v
    obtain ⟨n1, n2, n3⟩ := parked_num hc ho hs e v (by with_reducible assumption)
  case vc6.some => omega
  case vc10.some => have := n3 (by omega) (by omega); omega
  case vc15.some => right; rw [List.length_map, Array.length_toList]; omega
  case vc21.some => have := n3 (by omega) (by omega); omega
  case vc28.some =>
    have n3 := n3 (by omega) (by omega)
    refine ⟨window_again (by omega) (by omega) (by with_reducible assumption), ?_⟩
    simp only [Rd.at, z0]; rw [conv8_n] <;> omega
  case vc33.some => have := p8 (x := conv b.off) (by omega) (by omega); right; rw [List.length_map, Array.length_toList]; omega
  case vc39.some => omega
  case vc46.some =>
    have o1 := oo (by omega); have o2 := p8 (x := conv b.off) (by omega) (by omega)
    have h1 : (conv (conv b.off : Int64) : UInt64).toNat + 8 ≤ b.«in».data.size := by omega
    refine ⟨window_again h1 (by omega) (by with_reducible assumption), ?_⟩
    show 8 * s + (8 * (conv (conv b.off : Int64) : UInt64).toNat + 64 - (conv (conv _ : UInt64) : UInt8).toNat) = _
    rw [conv8_n (by omega)]; omega
go_spec bitReaderShifted.restoreFromAsm.correct
end huffgo
