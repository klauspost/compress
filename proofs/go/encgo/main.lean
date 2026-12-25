import encgo.lemmas
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
local macro "a!" : term => `((by with_reducible assumption))
attribute [local irreducible] few fits wrote start
theorem encodeSeqs.correct : encodeSeqs.spec := by
  intro seqs last wrOut w ofTT mlTT llTT ofTab mlTab llTab ofState mlState llState
  vcgen [encodeSeqs]
  all_goals go_zeta
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  all_goals try simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, ge_iff_le] at *
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals have z1 : Int64.toInt (-1) = -1 := rfl
  all_goals first
    | omega
    | with_reducible assumption
    | with_reducible exact wrote_refl a! a!
    | exact wrote_end a! (by omega)
    | skip
  all_goals obtain ⟨r1, r2, r3⟩ := round a! a! a! a! (by omega)
  all_goals simp only [left] at *
  all_goals first
    | omega
    | with_reducible assumption
    | exact wrote_grow a! a! a! a! a! a! (by omega)
    | skip
  all_goals try obtain ⟨r3, r4⟩ := r3 (by omega)
  all_goals first
    | omega
    | exact fits_part a! (by omega) (by omega)
    | exact fits_rest (stop := max _ _) a! a! (by omega) (by omega)
    | exact wrote_trans (stop := max _ _) a! a! (by omega) (by omega) (by omega)
    | (obtain ⟨p1, p2, p3⟩ := wrote_nums (stop := max _ _) a! (by omega) a! a!
       first
         | omega
         | with_reducible assumption)
    | skip
end encgo
