import packgo.small
/-! huff0's `compress`: what it puts together keeps the promises of `PackedSpec`. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace packgo
theorem few {o : Slice UInt8} (h : (o.data.size : Int) = Int64.toInt 0 - Int64.toInt 0) : (o.data.size : Int) ≤ 129 := by rw [h]; decide
theorem Scratch.compressReused.correct : Scratch.compressReused.spec := by
  intro s src four want
  vcgen [Scratch.compressReused]
  all_goals w_ptr s
  all_goals first
    | with_reducible assumption
    | exact Int.le_refl _
    | exact Int.natCast_nonneg _
    | exact reuse_coded a!
    | exact wrote_back a!
    | exact incompressible
    | exact Option.some_ne_none _
    | (have h : ¬ _ ≤ Slice.len _ := a!; rw [Int64.le_iff_toInt_le, len_int] at h; omega)
    | exact laid_of a! a! a! a!
    | exact few a!
go_spec Scratch.compressReused.correct
theorem logs_as {d v e : Scratch} (h : logs d v) (e1 : e.TableLog = v.TableLog) : logs d e := by unfold logs at *; rwa [e1]
theorem Scratch.prepare.correct : Scratch.prepare.spec := by
  intro s src
  vcgen [Scratch.prepare]
  all_goals w_ptr s
  all_goals first
    | with_reducible assumption
    | with_reducible exact encgo.up_low (by with_reducible assumption) (by with_reducible assumption)
    | with_reducible exact encgo.up_high (by with_reducible assumption) (by with_reducible assumption)
    | with_reducible exact encgo.up_less (by with_reducible assumption) (by with_reducible assumption)
    | exact Int.le_refl _
    | with_reducible exact zero_len
    | with_reducible exact (len_int _).symm
    | exact absurd a! (show ¬ decide ((11 : UInt8) < 5) = true by decide)
    | exact prepared_cleared a! a! a! a! a! a!
    | exact clearing_start a! (by decide) (by decide)
    | exact clearing_next a! a! a! a! a!
    | exact prepared_clean a! a! (.inl a!) (by decide) (by decide) a! a!
    | exact prepared_clean a! a! (.inr a!) (by decide) (by decide) a! a!
    | exact clearing_start (l := s.TableLog) a! (log_in a! a!).1 (log_in a! a!).2
    | exact prepared_clean (l := s.TableLog) a! a! (.inl a!) (log_in a! a!).1 (log_in a! a!).2 a! a!
    | exact prepared_clean (l := s.TableLog) a! a! (.inr a!) (log_in a! a!).1 (log_in a! a!).2 a! a!
    | exact clear_in a! a! a!
    | exact less_len a! a! a!
    | exact .inl (too_long a!)
    | exact .inr (log_out a! (.inl a!))
    | exact .inr (log_out a! (.inr a!))
    | exact Bool.false_ne_true
    | exact .inl rfl
    | exact logs_as a! (by rfl)
    | exact .inr ⟨by assumption, rfl⟩
    | skip
go_spec Scratch.prepare.correct
end packgo
