import encgo.lemmasr
import encgo.blocks
import encgo.tables
import encgo.stream
/-! zstd's `encodeBlock`. -/
open Go2Lean Std.WP Bridge Zstd.Written
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
theorem apart.correct : apart.spec := by
  intro d
  rcases d with _ | d
  · exact of_false (by simp)
  vcgen [apart]
  all_goals first | exact Option.some_ne_none _ | (simp_all [equal]; done) | skip
go_spec apart.correct
theorem put.correct : put.spec := by
  intro d s
  rcases d with _ | d
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  vcgen [put]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | exact Option.some_ne_none _ | exact rfl | exact ⟨⟨⟨nofun, nofun⟩, rfl⟩, rfl⟩ | trace_state
go_spec put.correct
theorem own.correct : own.spec := by
  intro m d s
  rcases d with _ | d
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  vcgen [own]
  all_goals z_ptr
  all_goals first | assumption | exact rfl | exact absurd (mode_new.1 a!) a! | exact absurd (mode_new.2 a!) (fun h => h.elim a! a!)
theorem compareSwap.correct : compareSwap.spec := by
  intro m d s
  rcases d with _ | d
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  vcgen [compareSwap]
  all_goals z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals try assumption
  all_goals (try simp only [equal] at *) <;> (try subst_vars) <;> unfold swapped
  · rw [ite_eq_left (by assumption)]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by assumption), ite_eq_right (by assumption)]; exact ⟨rfl, rfl⟩
go_spec own.correct
go_spec compareSwap.correct
go_spec encodeStream.correct
go_spec blockEnc.encodeLits.correct
go_spec blockEnc.encodeRawTo.correct
go_spec blockEnc.encodeRLE.correct
attribute [local irreducible] small allCoded named blank good standing previous standard suits fronted said extended equal swapped huffReady huffEqual littered undone alone copied repeated blocked made numbered lastSet typeSet sizeSet behind encgo.eq restored logs able waits
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
set_option maxErrors 100000 in
theorem blockEnc.encodeBlock.correct : blockEnc.encodeBlock.spec := by
  intro b o org lits sq size raw all s d lc fc mc lp fp mp ls fs ms
  rcases b with _ | b
  · exact of_false (by simp)
  rcases s with _ | s
  · exact of_false (by simp)
  rcases lc with _ | lc <;> rcases fc with _ | fc <;> rcases mc with _ | mc <;> first | (refine of_false ?_; simp; done) | skip
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  rcases ls with _ | ls <;> rcases fs with _ | fs <;> rcases ms with _ | ms <;> first | (refine of_false ?_; simp; done) | skip
  vcgen +jp [blockEnc.encodeBlock]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals (try exact absurd (a! : (none : Option Err).isSome = true) (by decide))
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals (try (have eo := (a! : _ = o).symm; subst eo))
    all_goals have z1 : Int64.toInt 1 = 1 := rfl
    all_goals have z2 : Int64.toInt 2 = 2 := rfl
    all_goals have z3 : Int64.toInt 3 = 3 := rfl
    all_goals (try (z_fact ms := made_small))
    all_goals (try obtain ⟨m1, m2, m3⟩ := ms)
    all_goals have ol := len_int org
    all_goals have ll := len_int lits
    all_goals have sl := len_int sq
    all_goals have ul := len_int o
    all_goals (try (have oo := after_o (o := o) a!))
    all_goals (try (z_fact ne := some_seqs))
    all_goals (try (z_fact nz := none_size))
    all_goals (try (z_fact gr := grown; obtain ⟨sect, front, stream, gn, gc, gf, gs⟩ := gr))
    all_goals (try (have gz := grown_size gn))
    all_goals (try (have cb := cut_back gn a! a!))
    all_goals (try (have sr := sized_right gn a! a! a! a!))
    all_goals (try (z_fact t0 := turned (t := 0)))
    all_goals (try (z_fact t1 := turned (t := 1)))
    all_goals (try (z_fact t2 := turned (t := 2)))
    all_goals (try (z_fact ro := raw_or))
    all_goals (try (have rs := restored_or a! a! rfl a!))
    all_goals (try (z_fact bz := behind_size))
    all_goals (try (z_fact cz := copied_size))
    all_goals (first
      | with_reducible assumption
      | exact rfl
      | omega
      | with_reducible first | exact equal_rfl | exact eq_rfl | exact waits_nil | exact waits_used | exact huffEqual_rfl | exact numbered_rfl | exact numbered_of a! | exact previous_standing a! | exact suits_equal a! a! | exact able_ready a!
      | with_reducible exact (a! : _ → huffReady _) a!
      | exact blocked_none a! (no_seqs a!) a!
      | exact blocked_bytes a!
      | exact lits_there a! a!
      | exact rs.1.1 | exact rs.1.2 | exact ro.1.1 | exact ro.1.2
      | exact t0.1 | exact t1.1 | exact t2.1
      | exact (t0.2 _ _ a!).1 | exact (t1.2 _ _ a!).1 | exact (t2.2 _ _ a!).1
      | exact (t0.2 _ _ a!).2.1 | exact (t1.2 _ _ a!).2.1 | exact (t2.2 _ _ a!).2.1
      | exact blocked_lits cb (undone_right a! rs.2) a!
      | with_reducible exact (top_there a! a!).1 | with_reducible exact (top_there a! a!).2.1 | with_reducible exact (top_there a! a!).2.2
      | exact blocked_raw cb ro.2 a! a!
      | exact blocked_all gn gc gf gs (by omega) a! (t0.2 _ _ a!).2.2 (t1.2 _ _ a!).2.2 (t2.2 _ _ a!).2.2 a! a! a! sr.1 sr.2.1 a! a! a! a! a! a! a! a! a!
      | with_reducible exact (blocked_same a! a! a! a! a! a! a!).1
      | with_reducible exact ((blocked_same a! a! a! a! a! a! a!).2 _ _ _ a!).1
      | with_reducible exact ((blocked_same a! a! a! a! a! a! a!).2 _ _ _ a!).2 _ _ _ _ _
      | (simp only [Int64.lt_iff_toInt_lt, ← Int64.toInt_inj] at *; omega)
      | skip)
end encgo
