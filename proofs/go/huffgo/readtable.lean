import huffgo.lemmasr
import huffgo.table
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
/-- Numbers, once each conversion is gone. -/
local macro "zc" : tactic => `(tactic| ((try simp only [Go2Lean.natCast_eq_cast, conv8_i, conv16_i, conv32_i, i12, i13, i14, i15, i2048, Int.toNat_natCast, show UInt16.toNat 1 = 1 from rfl] at *) <;> zi))
attribute [local irreducible] made laid ranked counted firsts all fours log2 halves taken unfit behind front low6 weighs weightless keyed coded firstKeys
set_option maxHeartbeats 4000000 in
theorem ReadTable.correct : ReadTable.spec := by
  intro w s
  vcgen +jp [ReadTable]
  all_goals z_dead
  all_goals go_zeta
  z_all
    z_ptr
    all_goals (try with_reducible assumption)
    all_goals (try (z_or Scratch.mk hz; have Z := from_ok a! a! hz))
    all_goals (try obtain ⟨Z1, Z2⟩ := Z.size)
    all_goals first
      -- the errors
      | with_reducible exact unfit_small a!
      | with_reducible exact unfit_short a! a! a! a!
      | with_reducible exact unfit_cut a! a! a! a!
      | with_reducible exact unfit_big a! a! a! a!
      | with_reducible exact unfit_fse a! a! a! a! a! a! a! (.inl a!)
      | with_reducible exact unfit_fse a! a! a! a! a! a! a! (.inr a!)
      | with_reducible exact cut_127 a! a!
      | with_reducible exact low6_ok a! a! (first_in a! a!)
      | with_reducible exact unfit_high Z a! a! a!
      | with_reducible exact unfit_zero Z a! a!
      | with_reducible exact unfit_log Z a! a! a! a!
      | with_reducible exact unfit_rest Z a! a! a! a! a! a! a!
      | with_reducible exact unfit_min Z a! a! a! a! a! a! a! a!
      -- the weights that it has read
      | with_reducible exact halves_start
      | exact (rfl : Int.tmod ((UInt8.toNat 0 : Nat) : Int) 2 = 0)
      | with_reducible exact even_step a! a! a! a!
      | with_reducible exact halves_step a! a! a! a! a! a! a! a! a!
      | with_reducible exact taken_dt a!
      | with_reducible exact taken_start Z a! (ranked_start ⟨Z1, Z2⟩ a! a! (no_high a! a!) a! a! a! a! a! a! a! a! a! a! (two_of a! a!)) (table_of a!)
      | with_reducible exact taken_with (taken_start Z a! (ranked_start ⟨Z1, Z2⟩ a! a! (no_high a! a!) a! a! a! a! a! a! a! a! a! a! (two_of a! a!)) (table_of a!))
      -- the table for the encoder
      | with_reducible exact keyed_start
      | with_reducible exact keyed_end a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact keyed_skip a! a! a! a! a! a!
      | with_reducible exact keyed_step a! a! a! a! a! a! a! a!
      | with_reducible exact keyed_in a! a! a! a!
      | with_reducible exact made_with (laid_end a! a! a!)
      | with_reducible exact taken_with a!
      -- the loops at the end
      | with_reducible exact laid_end a! a! a!
      | with_reducible exact laid_skip a! a! a! a! a!
      | with_reducible exact laid_step a! a! a! a! a! a! a! a! a! a! (Eq.trans a! a!) a!
      | with_reducible exact ranked_step a! rfl a! a! a! a! a!
      | with_reducible exact (ranked_start ⟨Z1, Z2⟩ a! a! (no_high a! a!) a! a! a! a! a! a! a! a! a! a! (two_of a! a!)).1
      | with_reducible exact last_lt a! a! a! a! a!
      | with_reducible exact last_log a! a! a!
      | with_reducible exact rest_ne a! a! a!
      | with_reducible exact fits_in a!
      | with_reducible exact ne_zero a!
      | exact (show eq _ _ from rfl)
      | with_reducible exact down a! a!
      | with_reducible exact fours_next a! a! a! a! a! a!
      | with_reducible exact room_le a! a! a! a! a!
      | with_reducible exact room_fits a! a! a! a! a!
      | (have q := (a! : errorfW _ _ _ = none); exact absurd q (fun q => by cases q))
      | (have R := room_of a! a! a! a! a!; obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := R; have e := next_lt a!; zc)
      | (have R := next8 a! a!; obtain ⟨r1, r2, r3, r4⟩ := R; have z := ranked.size a!; zc)
      | (have R := half_of a! a! a!; obtain ⟨r1, r2, r3, r4, r5⟩ := R; zc)
      | (have T := table_of a!; obtain ⟨t1, t2, t3, t4⟩ := T; rw [t1, UInt16.toNat_add]; zc)
      | (have T := table_of a!; obtain ⟨t1, t2, t3, t4⟩ := T; rw [t3]; zc)
      | (have T := table_of a!; with_reducible exact laid_start a! (done8 a! a!) T)
      | (have C := (a! : counted _ _ _ _); unfold counted at C; have C := C.1; zc)
      | (z_or Scratch.mk hz; obtain ⟨-, -, s1, n, -, v1, -, a1, -, -, rfl, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, v1, -, a2, -, -, rfl, -⟩ := hz <;> exact Option.some_ne_none _)
      | (clear hz; z_or Scratch.mk hy; obtain ⟨-, a, -, v1, -, rfl⟩ | ⟨-, rfl⟩ := hy <;> exact Option.some_ne_none _)
      | (have e := next_lt a!; zc)
      | zc
      | skip
end huffgo
