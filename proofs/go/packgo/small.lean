import packgo.lemmas
import treego.nodes
import Bridge.Tac
/-! The histogram of huff0's `compress`, and the limit for the length of the codes. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace packgo
/-- A loop over a list, which counts to its end. -/
macro "p_loop" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible exact encgo.up_low (by with_reducible assumption) (by with_reducible assumption)
  | with_reducible exact encgo.up_high (by with_reducible assumption) (by with_reducible assumption)
  | with_reducible exact encgo.up_less (by with_reducible assumption) (by with_reducible assumption)
  | with_reducible exact Nat.lt_of_lt_of_eq (encgo.up_less (by with_reducible assumption) (by with_reducible assumption)) (by with_reducible assumption)
  | exact Int.le_refl _
  | with_reducible exact zero_len
  | with_reducible exact lt_size (by with_reducible assumption)
  | exact conv8_ge
  | with_reducible exact (len_int _).symm)
-- `treego` has the same two functions.
theorem front.correct : front.spec := treego.counts.correct
go_spec front.correct
theorem highBit32.correct : highBit32.spec := treego.highBit32.correct
go_spec highBit32.correct
theorem Scratch.countSimple.correct : Scratch.countSimple.spec := by
  intro s src
  vcgen [Scratch.countSimple]
  all_goals w_ptr s
  z_all
    first
    | p_loop
    | (simp only [Int64.lt_iff_toInt_lt, len_int] at *; omega)
    | with_reducible exact counting_start a!
    | exact byte_in a!
    | with_reducible exact counting_next a! a! a! a! a! a!
    | with_reducible exact topping_start a! a!
    | with_reducible exact topping_zero a! a! a! a! a! a!
    | exact topping_used a! a! a! a! a! a! (by first | rw [ite_eq_left (by assumption)] | rw [ite_eq_right (by assumption)]) (by first | exact fun h => ⟨h, a!, a!⟩ | exact fun h => Bool.noConfusion h)
    | exact counted_of a! a! a! a! a! (by first | exact fun _ => a! | exact fun h => Bool.noConfusion h)
    | skip
go_spec Scratch.countSimple.correct
theorem cTable.estimateSize'.correct : cTable.estimateSize'.spec := by
  intro c h
  vcgen [cTable.estimateSize']
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | p_loop | skip
  all_goals simp only [Int64.lt_iff_toInt_lt, len_int, show Int64.toInt 0 = 0 from rfl, Go2Lean.natCast_eq_cast] at *
  all_goals omega
go_spec cTable.estimateSize'.correct
theorem Scratch.canUseTable.correct : Scratch.canUseTable.spec := by
  intro s c
  vcgen [Scratch.canUseTable]
  all_goals w_ptr s
  all_goals first | p_loop | skip
  all_goals simp only [Int64.lt_iff_toInt_lt, len_int, conv16_i] at *
  all_goals omega
go_spec Scratch.canUseTable.correct
theorem Scratch.minTableLog.correct : Scratch.minTableLog.spec := by
  intro s src
  vcgen [Scratch.minTableLog]
  all_goals w_ptr s
  all_goals first | p_loop | skip
  · exact fun q => src_some a! (Int.ofNat_inj.1 q)
  · exact fun q => syms_some a! (Int.ofNat_inj.1 q)
  · exact enough_a a! a!
  · exact enough_b a! a!
go_spec Scratch.minTableLog.correct
theorem Scratch.optimalTableLog.correct : Scratch.optimalTableLog.spec := by
  intro s src
  vcgen [Scratch.optimalTableLog]
  all_goals w_ptr s
  all_goals first | p_loop | skip
  · exact fun q => src1_some a! (Int.ofNat_inj.1 q)
  all_goals have n := two.nums a!
  all_goals refine limited_of a! a! ?_ ?_ ?_
  all_goals simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, show (5 : UInt8).toNat = 5 from rfl, show (11 : UInt8).toNat = 11 from rfl] at *
  all_goals first | omega | exact .inr True.intro | exact .inl (by omega)
go_spec Scratch.optimalTableLog.correct
theorem Scratch.optimalDepth.correct : Scratch.optimalDepth.spec := by
  intro s src
  vcgen [Scratch.optimalDepth]
  all_goals w_ptr s
  all_goals first | p_loop | skip
  · exact congrArg Int.ofNat (c_len.symm.trans (two.tally256 a!))
  · exact Int.ofNat_le.2 (two.nums a!).2.2.2.2.1
  · exact log_some a! a! a! a! a!
  all_goals first
    | exact lt_size' a!
    | exact spelled_next a! a! a! (two.nums a!).2.2.2.2.1 a! a! (by first | exact (ite_eq_left a!).symm | exact (ite_eq_right a!).symm) (c_len.symm.trans (two.tally256 a!))
    | skip
  all_goals obtain ⟨T, L, E, M, M'⟩ := low_log a! a! a! a! a! a!
  all_goals try simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le, Go2Lean.natCast_eq_cast] at *
  all_goals first
    | omega
    | exact limited_steady a! E (by omega) (by omega) (by omega)
    | exact two_steady T (steady_log a!)
    | exact enough_steady (enough_up E (by omega) (by omega)) (steady_log a!)
    | exact two_steady T (steady_built a! a!)
    | exact steady_built a! a!
    | exact coded_built a!
    | (rw [up8 (by omega)]; omega)
    | skip
  all_goals have T' := two_steady T (steady_built a! a!)
  all_goals first
    | exact congrArg Int.ofNat (c_len.symm.trans T'.tally256)
    | exact Int.ofNat_le.2 T'.nums.2.2.2.2.1
    | (have k := size_built T' (coded_built a!); omega)
go_spec Scratch.optimalDepth.correct
theorem Scratch.buildCTable.correct : Scratch.buildCTable.spec := by
  intro s src
  vcgen [Scratch.buildCTable]
  all_goals w_ptr s
  all_goals first | p_loop | skip
  all_goals have g : limited _ _ := a!
  all_goals first
    | exact two_limited a! g
    | exact enough_limited g
    | exact Int.ofNat_le.2 g.2.1
    | exact Int.ofNat_le.2 g.2.2.1
    | exact built_limited g a!
go_spec Scratch.buildCTable.correct
end packgo
