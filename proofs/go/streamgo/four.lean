import streamgo.stream
import streamgo.lemmas4
/-! huff0's `compress4X` writes the sizes of three streams and four streams, as the format wants them. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace streamgo
theorem own_error : Err.isSentinel ErrIncompressible "github.com/klauspost/compress/proofs/go/streamgo.ErrIncompressible" = true := by decide
theorem Scratch.compress4X.correct : Scratch.compress4X.spec := by
  intro s src
  vcgen [Scratch.compress4X]
  all_goals z_dead
  all_goals go_zeta
  all_goals (rcases s with _ | s)
  all_goals z_ptr
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *
  z_all
    first
    | exact absurd (a! : ErrIncompressible = none) incompressible
    | (have l := len_int src; have z0 : Int64.toInt 0 = 0 := rfl; have z3 : Int64.toInt 3 = 3 := rfl; have z4 : Int64.toInt 4 = 4 := rfl
       try have R := (a! : (_ : Option (Slice UInt8 × Option Err × Option Scratch)) = none → _) a!
       try obtain ⟨⟨⟨⟨R1, R2⟩, R3⟩, R4⟩, R5⟩ := R
       try have R0 := R1.1
       try have R1 : sameTable _ _ := R1.2
       try have G := seg a! a!
       try have E := split_more a! a! a! a! a! a!
       try have E2 := split_last a! a! a!
       try obtain ⟨E, E2⟩ := E2
       try have T := streamed_out a!
       try have O := quarters_out a!
       try have J := places a! a! a!
       try have M := next_four a! a! a!
       first
       | with_reducible assumption
       | exact True.intro
       | exact .inr own_error
       | exact .inl rfl
       | with_reducible exact eq_self
       | with_reducible exact table_self
       | with_reducible exact table_out a!
       | with_reducible exact table_out table_self
       | with_reducible exact coded_same a! a!
       | with_reducible exact known_rest a! a! a!
       | with_reducible exact known_part (known_rest a! a! a!) E
       | with_reducible exact log_same a! a!
       | with_reducible exact quarters_start a! a! a! a! a! a! a! a! a! a! a! a!
       | with_reducible exact quarters_next a! a! E a! a! a! (by omega) a! a! a! a! a!
       | with_reducible exact quarters_last a! a! E a! a! a! a! (by omega)
       | with_reducible exact quarters_done a! a! a! a! a!
       | (simp only [len_int, Int64.lt_iff_toInt_lt, z0, Int.zero_mul] at *; omega)
       | skip)
go_spec Scratch.compress4X.correct
end streamgo
