import encgo.bits
import encgo.main
import encgo.lemmass
/-! The part of zstd's `encodeBlock` that writes the bitstream of the sequences. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace encgo
theorem full.correct : full.spec := by
  intro o
  vcgen [full]
  all_goals first
    | exact Int.le_refl _
    | assumption
    | (unfold start; rw [← Array.length_toList]; exact List.take_length)
go_spec full.correct
go_spec encodeSeqs.correct
attribute [local irreducible] few fits wrote start suits extended said explained named extras otherwise added32 moved flushed closed landed lands clean besides equal encgo.eq rightList
/-- All that the context says of one part. `i` is its code in the last sequence, `u` the limit of its extra bits, and `g` says that the list for `setBits` is right. -/
local macro "part " t:term:max i:term:max u:term:max x:ident n:ident r:ident y:ident q:ident e:ident b:ident : tactic => `(tactic| (
  (try z_fact $x := after_bits (t := $t))
  (try (z_fact $n := sizes_of (t := $t)
        obtain ⟨$n, $b⟩ := $n))
  (try z_fact $r := part_ready (t := $t) (i := $i) (lim := $u))
  (try (z_fact $y := set_int (t := $t) (i := $i)
        obtain ⟨$y, $q, $e, _⟩ := $y))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem encodeStream.correct : encodeStream.spec := by
  intro o sq l f m
  vcgen [encodeStream]
  -- `z_all` forgets that these pointers are new.
  all_goals try exact Option.some_ne_none _
  z_all
    z_dead
    all_goals go_zeta
    all_goals (rcases l with _ | l <;> rcases f with _ | f <;> rcases m with _ | m)
    all_goals z_ptr
    all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip
    all_goals try simp only [Go2Lean.natCast_eq_cast] at *
    all_goals obtain ⟨i1, i2, i3⟩ := last_idx (sq := sq) a! a!
    all_goals simp only [i2, conv8_n] at *
    all_goals have z0 : Int64.toInt 0 = 0 := rfl
    all_goals have z1 : Int64.toInt 256 = 256 := rfl
    all_goals first
      | with_reducible assumption
      | omega
      | (rw [conv8_i]; exact Int.natCast_nonneg _)
      | (rw [len_int]; omega)
      | (refine Int.lt_of_lt_of_le (byte_lt _) ?_; omega)
      | skip
    all_goals try z_fact g0 := ll_right
    all_goals have g1 := of_right
    all_goals try z_fact g2 := ml_right
    all_goals first
      | (z_fact q := bits_need (t := 0); with_reducible first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2)
      | (z_fact q := bits_need (t := 1); with_reducible first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2)
      | (z_fact q := bits_need (t := 2); with_reducible first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2)
      | skip
    all_goals part 0 ((sq.data[sq.data.size - 1]!).llCode.toNat) 16 x0 v0 r0 y0 q0 e0 b0
    all_goals part 1 ((sq.data[sq.data.size - 1]!).ofCode.toNat) 31 x1 v1 r1 y1 q1 e1 b1
    all_goals part 2 ((sq.data[sq.data.size - 1]!).mlCode.toNat) 16 x2 v2 r2 y2 q2 e2 b2
    all_goals first
      | with_reducible assumption
      | exact y0 | exact y1 | exact y2 | exact r0.lands | exact r1.lands | exact r2.lands
      | z_use fits_int q0 q1 q2
      | skip
    all_goals try (z_fact n1 := loop_end q0 q1 q2; obtain ⟨n1, n2, n3, n4⟩ := n1)
    all_goals first
      | exact n3 _
      | z_use clean_zero
      | z_use few_of
      | z_use nb_of
      | (z_use said_int q0 q1 q2 <;> omega)
      | skip
    all_goals (try have w0 := r0.extra) <;> (try have w1 := r1.extra) <;> (try have w2 := r2.extra)
    all_goals z_sizes
    all_goals try dsimp only at *
    all_goals first
      | omega
      | skip
end encgo
