import encgo.lemmasf
import encgo.tail
/-! The blocks of a file, and the file. -/
open Go2Lean Std.WP Bridge Bridge.Sharing Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace encgo
theorem sameDict_rfl {d : Option dict} : sameDict d d := rfl
attribute [local irreducible] good previous seeded taken swapped blank standard huffReady huffEqual waits begun loaded between found blocks splits made parsed near able equal sameDict encgo.eq in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem encodeAllBlocks.correct : encodeAllBlocks.spec := by
  intro o d f w b sp k l lc fc mc lp fp mp ls fs ms src dst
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
  vcgen +jp [encodeAllBlocks]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int, Int64.lt_iff_toInt_lt] at *)
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals have d0 : (default : Slice UInt8).data.size = 0 := rfl
  all_goals (try have K := kept_usable a! a! a! a!)
  all_goals (try obtain ⟨K1, K2, K3⟩ := K)
  all_goals (try have T := todo_of a! a! a!)
  all_goals (try obtain ⟨T1, T2, T3, T4⟩ := T)
  all_goals (try have M := marked a! a! (Iff.trans a! a!))
  all_goals (try obtain ⟨M1, M2, M3⟩ := M)
  all_goals (try have B := between_makes a! a! a! a! a!)
  all_goals (try obtain ⟨B1, B2⟩ := B)
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | exact K1
    | exact K2
    | exact K3
    | exact eq_rfl
    | exact sameDict_rfl
    | omega
    | exact (a! : ¬ d = none → loaded (d.getD default)) a!
    | exact (a! : ¬ _ = none → huffReady (Option.getD _ default)) a!
    | exact between_first a! a!
    | exact between_last a! a!
    | exact M1
    | (rw [M2]; exact a!)
    | exact B1
    | exact B2 a!
    | exact waits_none
    | exact absurd (a! : (none : Option Err).isSome = true) (by decide)
    | exact B2 rfl
    | (simp only [Int.toNat_natCast] at *; omega)
    | skip
  all_goals first
    | exact between_next a! a! a! a! a! a! a! (rest_of T1 T4 a! a!) (Iff.trans a! M3) (win_of T3 T4 a! a! a!) a! a!
    | skip
go_spec encodeAllBlocks.correct
attribute [local irreducible] good previous seeded taken swapped blank standard huffReady huffEqual waits begun loaded between found blocks splits made parsed near able equal sameDict encgo.eq in
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem encodeOne.correct : encodeOne.spec := by
  intro o d f w b sp k l lc fc mc lp fp mp ls fs ms src dst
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
  vcgen +jp [encodeOne]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [Go2Lean.natCast_eq_cast, len_int, Int64.lt_iff_toInt_lt] at *)
  all_goals have z0 : Int64.toInt 0 = 0 := rfl
  all_goals have d0 : (default : Slice UInt8).data.size = 0 := rfl
  all_goals (try have K := kept_usable' a! a!)
  all_goals (try obtain ⟨K1, K2, K3⟩ := K)
  all_goals (try have M := one_makes a! a!)
  all_goals (try obtain ⟨M1, M2⟩ := M)
  all_goals first
    | with_reducible assumption
    | exact Option.some_ne_none _
    | exact K1
    | exact K2
    | exact K3
    | exact eq_rfl
    | exact sameDict_rfl
    | omega
    | exact (a! : ¬ d = none → loaded (d.getD default)) a!
    | exact (a! : ¬ _ = none → huffReady (Option.getD _ default)) a!
    | exact M1
    | exact M2 a!
    | exact M2 rfl
    | exact absurd (a! : (none : Option Err).isSome = true) (by decide)
    | exact one_block a! a! a! ((Iff.trans a! a!).2 trivial) a! (one_win a! a! a!)
    | skip
go_spec encodeOne.correct
end encgo
