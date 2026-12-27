import encgo.lemmast
/-! The part of zstd's `encodeBlock` that chooses the three tables of a block, and writes what stands in front of the bitstream. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
attribute [local irreducible] small allCoded named recounted histogramLL histogramOF histogramML fresh histogram topped peaked counts usable remade equal knows single only shared sized encodes describable headed blank good standing standard suits fronted
/-- What the context says of one part: its histogram, and the table that is chosen. -/
local macro "from_part " r:ident h:ident k:ident : tactic => `(tactic| with_reducible first
  | exact blank_made $r a! a! | exact ($h).1 | exact ($h).2.1 | exact ($h).2.2.1 | exact ($h).2.2.2 | exact (blank_ok $r).1 | exact (blank_ok $r).2.1 | exact (blank_ok $r).2.2
  | exact ($k).suits | exact ($k).can ⟨⟨a!, a!⟩, a!⟩ | exact ($k).is0 a! | exact ($k).is1 a! | exact ($k).is3 a!)
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem blockEnc.encodeTables.correct : blockEnc.encodeTables.spec := by
  -- With `+jp`, the pointers must be split first: see `chooseComp`.
  intro b o sq lc fc mc lp fp mp ls fs ms
  rcases b with _ | b
  · exact of_false (by simp)
  rcases lc with _ | lc <;> rcases fc with _ | fc <;> rcases mc with _ | mc <;> first | (refine of_false ?_; simp; done) | skip
  rcases lp with _ | lp <;> rcases fp with _ | fp <;> rcases mp with _ | mp <;> first | (refine of_false ?_; simp; done) | skip
  rcases ls with _ | ls <;> rcases fs with _ | fs <;> rcases ms with _ | ms <;> first | (refine of_false ?_; simp; done) | skip
  vcgen +jp [blockEnc.encodeTables]
  all_goals z_dead
  all_goals go_zeta
  z_all
    all_goals z_dead
    all_goals go_zeta
    all_goals z_ptr
    all_goals (try exact absurd (a! : (none : Option Err).isSome = true) (by decide))
    all_goals (try simp only [Go2Lean.natCast_eq_cast] at *)
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals (try have mn := many_of a! a!)
    all_goals (try (z_fact b0 := begin_ll; obtain ⟨⟨b0, r0⟩, h0⟩ := b0))
    all_goals (try (z_fact b1 := begin_of; obtain ⟨⟨b1, r1⟩, h1⟩ := b1))
    all_goals (try (z_fact b2 := begin_ml; obtain ⟨⟨b2, r2⟩, h2⟩ := b2))
    all_goals have e0 : (((9 : UInt8).toNat : Nat) : Int) = if Zstd.Dec.part (Int64.toInt 0).toNat = .off then 8 else 9 := by decide
    all_goals have e1 : (((8 : UInt8).toNat : Nat) : Int) = if Zstd.Dec.part (Int64.toInt 1).toNat = .off then 8 else 9 := by decide
    all_goals have e2 : (((9 : UInt8).toNat : Nat) : Int) = if Zstd.Dec.part (Int64.toInt 2).toNat = .off then 8 else 9 := by decide
    all_goals (try (z_fact k0 := chosen (t := 0) (lim := 9) (hl := e0) b0 r0))
    all_goals (try (z_fact k1 := chosen (t := 1) (lim := 8) (hl := e1) b1 r1))
    all_goals (try (z_fact k2 := chosen (t := 2) (lim := 9) (hl := e2) b2 r2))
    all_goals (first
      | with_reducible assumption
      | with_reducible exact equal_rfl
      | with_reducible exact usable_standing a!
      | with_reducible exact usable_standard a!
      | with_reducible exact blank_fresh a!
      | from_part r0 h0 k0 | from_part r1 h1 k1 | from_part r2 h2 k2
      | with_reducible exact named_of a!
      | with_reducible exact fronted_of k0 k1 k2 a! mn a! a! a! a! a!
      | (have w0 := k0.size a!; have w1 := k1.size a!; have w2 := k2.size a!; omega)
      | (have w0 := k0.size a!; have w1 := k1.size a!; omega)
      | (have w0 := k0.size a!; omega)
      | omega
      | decide
      | skip)
go_spec blockEnc.encodeTables.correct
end encgo
