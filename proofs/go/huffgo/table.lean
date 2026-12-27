import huffgo.lemmast
import Bridge.Tac
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace huffgo
theorem big16 {v : UInt32} : 65536 ≤ v ↔ 65536 ≤ v.toNat := ge32 (by decide)
theorem big8 {v : UInt32} : 256 ≤ v ↔ 256 ≤ v.toNat := ge32 (by decide)
theorem highBit32.correct : highBit32.spec := by
  intro v
  have := v.toNat_lt
  vcgen [highBit32, Go2Lean.Bits.Len32]
  all_goals z_dead
  all_goals go_zeta
  z_all
    z_ptr
    all_goals simp only [Go2Lean.natCast_eq_cast, big16, big8, s16, s8] at *
    all_goals first
      | exact (byte_ok (by (try simp only [s16, s8]) <;> omega)).1
      | exact (byte_ok (by (try simp only [s16, s8]) <;> omega)).2
      | exact bit_of 24 (by decide) (by omega) (by omega) (by (try simp only [s16, s8]) <;> omega) rfl
      | exact bit_of 16 (by decide) (by omega) (by omega) (by simp only [s16, s8]) rfl
      | exact bit_of 8 (by decide) (by omega) (by omega) (by simp only [s16, s8]) rfl
      | exact bit_of 0 (by decide) (by omega) (by omega) (by omega) rfl
go_spec highBit32.correct
set_option maxHeartbeats 2000000 in
theorem fill.correct : fill.spec := by
  intro t d
  have sz := size_lt' t
  vcgen [fill]
  all_goals z_dead
  all_goals go_zeta
  z_all
    z_ptr
    all_goals (try with_reducible assumption)
    all_goals first
      | exact fill_end a! (by zi)
      | exact repeats_start
      | (have r := room4 a! a! a! a! a! a!
         obtain ⟨e1, e2, e3, e4⟩ := next4 a! r (size_lt' _)
         first
           | exact fill_step a! a! (by simp only [Go2Lean.natCast_eq_cast] at *; omega) a! a! a! a! e4 e1 e2 e3
           | exact mod4 a! a! e4
           | zi
           | exact fill_step a! a! (by simp only [Go2Lean.natCast_eq_cast] at *; omega) a! a! a! a! e4 e1 e2 e3)
      | exact (rfl : Int.tmod (Int64.toInt 0) 4 = 0)
      | (have e := next_lt a!
         first
           | exact fill_one a! a! e a!
           | zi)
      | zi
go_spec fill.correct
/-- The histograms after some changes still have 16 numbers each. -/
local macro "zsz" : tactic => `(tactic| repeat' first | with_reducible exact tallied.sz a! | with_reducible exact tallies.sz a! | with_reducible refine Sz.mod a! a! (by decide) ?_)
set_option maxHeartbeats 4000000 in
theorem histogram.correct : histogram.spec := by
  intro w
  vcgen +jp [histogram]
  all_goals z_dead
  all_goals go_zeta
  z_all
    z_ptr
    all_goals (try with_reducible assumption)
    all_goals (try (have t0 := tallied.sizes a!))
    all_goals (try (have t1 := tallies.sizes a!))
    all_goals (try obtain ⟨a0, a1, a2, a3, a4⟩ := t0)
    all_goals (try obtain ⟨b0, b1, b2, b3, b4⟩ := t1)
    all_goals first
      | with_reducible exact tallied_start
      | with_reducible exact tallies_start a!
      | with_reducible exact added_start
      | with_reducible exact totalled_start
      | with_reducible exact counted_end a! a! a! a! (by zr) a! a! a!
      | with_reducible exact totalled_step a! a! a! a! (by zr) a! a! a!
      | with_reducible exact tallied_step a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a! a!
      | with_reducible exact tallies_step a! a! a! a! a! a! a! a!
      | with_reducible exact added_step a! a! a! a! a! (by zr) (next_lt a!) a! a!
      | with_reducible exact (and15_ok _).1
      | with_reducible exact (len_int _).symm
      | with_reducible exact added.lt a! a! ranks_len
      | with_reducible exact added.lt a! a! i16
      | with_reducible exact Sz.lt' (tallies.sz a!) (by decide) a! ranks_len
      | with_reducible exact Sz.lt (by zsz) (by decide)
      | (have e := next_lt a!; zr)
      | zr
      | skip
go_spec histogram.correct
theorem after.correct : after.spec := by
  intro b n
  vcgen [after]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [len_int] at *)
  all_goals first | exact behind_of a! a! a! a! | zi
go_spec after.correct
theorem before.correct : before.spec := by
  intro b n
  vcgen [before]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [len_int] at *)
  all_goals first | exact front_of a! a! a! a! | zi
go_spec before.correct
theorem weights.correct : weights.spec := by
  intro w n
  vcgen [weights]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [conv16_i] at *)
  all_goals first | exact firsts_of a! a! a! a! | zi
go_spec weights.correct
theorem room.correct : room.spec := by
  intro t
  vcgen [room]
  all_goals first
    | decide
    | (rename_i h; obtain ⟨h, -⟩ := h; exact h)
    | skip
go_spec room.correct
theorem firstKeys_of {w a : Slice cTableEntry} {n : UInt16} (hw : (w.data.size : Int) = 256) (hn : (n.toNat : Int) ≤ 256) (l : (a.data.size : Int) = n.toNat - Int64.toInt 0) (e : ∀ k : Nat, k < a.data.size → a.data[k]! = w.data[(Int64.toInt 0).toNat + k]!) : firstKeys w n a := by
  have z : Int64.toInt 0 = 0 := rfl
  refine List.ext_getElem (by rw [List.length_take, Array.length_toList, Array.length_toList]; omega) fun k a1 a2 => ?_
  have a1 : k < a.data.size := by simpa using a1
  have q := e k a1
  rw [getElem!_pos a.data k a1, getElem!_pos w.data _ (by omega)] at q
  simpa using q
theorem keys.correct : keys.spec := by
  intro w n
  vcgen [keys]
  all_goals go_zeta
  all_goals z_ptr
  all_goals (try simp only [conv16_i] at *)
  all_goals first | exact firstKeys_of a! a! a! a! | zi
go_spec keys.correct
end huffgo
