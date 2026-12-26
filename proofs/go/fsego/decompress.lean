import fsego.stream
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
/-! `decompress`, the loops: `fsego/lemmasd.lean` says what they keep. -/
namespace fsego
local macro "a!" : term => `((by with_reducible assumption))
attribute [local irreducible] reads can got filled stepped starts empty valid table turned turning decoded nothing same
set_option Elab.async false
set_option maxRecDepth 8000 in
/-- What is left of the conditions, which `z_all` proves one by one. -/
macro "d_end" : tactic => `(tactic| (
  all_goals first
    | with_reducible assumption
    | with_reducible contradiction
    | with_reducible exact Mid.can a!
    | with_reducible exact Mid.lt a!
    | with_reducible exact (Mid.pos a!).reads
    | with_reducible exact (Mid.pos a!).state
    | with_reducible exact (Mid.pos a!).bits16
    | with_reducible exact (Mid.pos a!).some a!
    | with_reducible exact Pos.reads a!
    | with_reducible exact Pos.state a!
    | with_reducible exact Pos.other a!
    | with_reducible exact Pos.bits16 a!
    | with_reducible exact Pos.can a! (by decide)
    | with_reducible exact off_eight a!
    | with_reducible exact turned_round a! a! a! a!
    | with_reducible exact measure_round a! a!
    | with_reducible exact full_none a! a! a! a!
    | with_reducible exact (full_over a! (a! : _ ∧ _ = _).2 a! a! a!).elim
    | with_reducible exact le16 a!
    | with_reducible exact starts.reads a!
    | with_reducible exact starts.can a! a!
    | with_reducible exact (starts.next a! a! a!).1
    | with_reducible exact (starts.next a! a! a!).2
    | with_reducible exact short_nothing a! a! a! a!
    | with_reducible exact empty_nothing ((a! : ¬ _ = none → empty _) a!)
    | with_reducible exact turning_start a! a! a! a! a! a! a!
    | with_reducible exact (a! : _ ∧ _ = _).2
    | with_reducible exact sz a! a!
    | with_reducible exact all_ok a! (a! : _ ∧ _ = _).2
    | with_reducible exact push_ok a!
    | with_reducible exact push_ok2 a! a!
    | with_reducible exact push_ok3 a! a! a!
    | with_reducible exact Pos.back a! a!
    | with_reducible exact same.put a!
    | with_reducible exact Pos.over a! a! a! (by decide) a! a! a! a! a! a!
    | with_reducible exact Pos.closed a! a! a!
    | with_reducible exact (a! : _ → nothing _ _) a!
    | with_reducible exact (a! : _ → decoded _ _ _) a!
    | with_reducible exact unchanged_refl
    | with_reducible exact is256 a!
    | with_reducible exact (tmp_in a! a!).1
    | with_reducible exact (tmp_in a! a!).2.1
    | with_reducible exact (tmp_in a! a!).2.2.1
    | with_reducible exact (tmp_in a! a!).2.2.2
    | with_reducible exact tmp_lt0 a! a!
    | with_reducible exact tmp_lt1 a! (sz a! a!)
    | with_reducible exact tmp_lt2 a! (sz a! (sz a! a!))
    | with_reducible exact tmp_lt3 a! (sz a! (sz a! (sz a! a!)))
    | with_reducible exact (show 0 ≤ Int64.toInt 256 by decide)
    | with_reducible exact (show 0 ≤ Int64.toInt 0 by decide)
    | with_reducible exact Pos.done a! a! a! a! a! a! a! a! a!
    | with_reducible exact Pos.limit a! a! (same.lim a! a!) a!
    | with_reducible exact below_lim a! (same.lim a! a!)
    | with_reducible exact measure_last a! a! a!
    | with_reducible exact (slice_ok a! a!).1
    | with_reducible exact (slice_ok a! a!).2
    | with_reducible exact cut_ok a! a! a!
    | with_reducible exact cut_lt a! a! a! a!
    | with_reducible exact cut_turned a! a! a! a! a! a! a!
    | with_reducible exact unchanged_same
    | skip))
theorem Scratch.decompress.correct : Scratch.decompress.spec := by
  intro s i
  vcgen +jp [Scratch.decompress]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals z_ptr
    all_goals (try subst_vars)
    all_goals (try dsimp only at *)
    all_goals (try simp only [true_implies, Int.toNat_natCast, Bool.not_eq_true', Bool.not_eq_true] at *)
    all_goals z_ands
    all_goals (try (z_get e := @unchanged.eq; subst e))
    all_goals (try z_get st := @ok_of)
    -- The main loop, one call after the other.
    all_goals (try (z_get p0 := @Pos.of; try (z_get f0 := @off_eight; z_get m0 := @Mid.load; z_get o0 := @off_four; try (z_get m1 := @Mid.one; z_get o1 := @off_stays; try (z_get m2 := @Mid.two; z_get o2 := @off_stays; try (z_get m3 := @Mid.load; try (z_get m4 := @Mid.one; try (z_get m5 := @Mid.two; z_get rd := @round))))))))
    -- The final loop.
    all_goals first
      | (z_get p0 := @same.pos; try (z_get n0 := @Pos.not; z_get p1 := @Pos.load; z_get p2 := @And.left; try (z_get p3 := @Pos.first; try (z_get n3 := @Pos.not; try z_get p4 := @Pos.second))))
      -- Between the loops.
      | (z_or turning j; rcases j with ⟨-, _, _, _, _, _, _, _, ⟨j1, j2, j3⟩, j4, j5, j6, j7, j8, j9, j10, j11⟩ | ⟨-, _, _, _, _, _, _, _, ⟨j1, j2, j3⟩, j4, j5, j6, j7, j8, j9, j10, j11⟩ <;> subst_vars <;> z_ptr <;> (try (z_get e := @unchanged.eq; subst e)))
      | skip
    all_goals (try simp only [Option.getD_some])
    d_end
go_spec Scratch.decompress.correct
end fsego
