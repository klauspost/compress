import encgo.files
import encgo.frame
/-! zstd's `encodeAll`, which writes a file. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace encgo
attribute [local irreducible] good previous seeded taken swapped blank standard huffReady huffEqual waits begun loaded between found blocks splits made parsed near able equal sameDict encgo.eq written nothing framed joined skipped summed behind sizeSet typeSet lastSet spans wide windowed in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem encodeAll.correct : encodeAll.spec := by
  intro o d f b sp k l lc fc mc lp fp mp ls fs ms src dst
  rcases f with _ | f
  · exact of_false (by simp)
  rcases b with _ | b
  · exact of_false (by simp)
  rcases sp with _ | sp
  · exact of_false (by simp)
  rcases k with _ | k
  · exact of_false (by simp)
  rcases l with _ | l
  · exact of_false (by simp)
  rcases lc with _ | lc <;> rcases fc with _ | fc <;> rcases mc with _ | mc <;> first | (refine of_false ?_; simp; done) | skip
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  rcases ls with _ | ls <;> rcases fs with _ | fs <;> rcases ms with _ | ms <;> first | (refine of_false ?_; simp; done) | skip
  rcases d with _ | d <;> obtain ⟨single, pad, bs, ws, crc, zero, noent, alllit⟩ := o <;> rcases single with _ | single
  all_goals vcgen +jp [encodeAll]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_ptr
    all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le] at *)
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals have d0 : (default : Slice UInt8).data.size = 0 := rfl
    all_goals (try have E := empty_src a!)
    all_goals (try have E := some_src a!)
    all_goals (try have M := or_both a!)
    all_goals (try obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨M1, M2⟩, M3⟩, M4⟩, M5⟩, M6⟩, M7⟩, M8⟩, -⟩, -⟩, B⟩, Z⟩, L, F, M⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := M)
    all_goals first
      | with_reducible assumption
      | exact Option.some_ne_none _
      | exact eq_rfl
      | exact sameDict_rfl
      | omega
      | exact (a! : ¬ d = none → loaded (d.getD default)) a!
      | exact absurd (a! : (none : Option _).isSome = true) (by decide)
      | exact (empty_out a!).1 a!
      | exact (empty_out a!).2 a!
      | exact windowed_of a!
      | exact window_ok a! a! a! a!
      | exact L.1.1.1.1 | exact L.1.1.1.2 | exact L.1.1.2 | exact L.1.2
      | exact F.1.1.1.1 | exact F.1.1.1.2 | exact F.1.1.2 | exact F.1.2
      | exact M.1.1.1.1 | exact M.1.1.1.2 | exact M.1.1.2 | exact M.1.2
      | (exfalso; omega)
      | (have q := crc_size a!; omega)
      | exact (pad_of a!).2 a!
      | exact written_of (single_none a!) (id_none a!) a! a! (window_is a! a!) a! B (crc_of a!) (pad_of a!).1
      | exact written_of (single_none a!) (id_some a!) a! a! (window_is a! a!) a! B (crc_of a!) (pad_of a!).1
      | exact written_of (single_some a!) (id_none a!) a! a! (window_is a! a!) a! B (crc_of a!) (pad_of a!).1
      | exact written_of (single_some a!) (id_some a!) a! a! (window_is a! a!) a! B (crc_of a!) (pad_of a!).1
      | skip
go_spec encodeAll.correct
end encgo
