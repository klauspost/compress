import packgo.pack
import packgo.lemmasz
/-! huff0's `compress` and `Compress`: what they put together keeps the promises of `PackedSpec`. -/
open Go2Lean Std.WP Bridge
set_option experimental.vcgen true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace packgo
macro "p_state" : tactic => `(tactic| (
  z_dead
  all_goals go_zeta
  all_goals z_ptr
  all_goals first | exact absurd True.intro (by assumption) | exact rfl | with_reducible contradiction | skip
  all_goals try simp only [Go2Lean.natCast_eq_cast] at *))
macro "p_end" : tactic => `(tactic| first
  | with_reducible assumption
  | exact Int.le_refl _
  | exact Int.natCast_nonneg _
  | exact Option.some_ne_none _
  | exact .inl incompressible
  | exact absurd (by with_reducible assumption) inc_some
  | exact absurd (by with_reducible assumption) rle_some
  | exact absurd (by with_reducible assumption) inc_rle
  | exact absurd (by with_reducible assumption) rle_inc)
set_option hygiene false in
/-- What holds of the `Scratch` whether the first try of the old table failed or was not made. -/
local macro "p_mid" : tactic => `(tactic| (
  obtain ⟨u, a1, rfl, -, a2, rfl, a3, rfl, -, a4, rfl, a5, rfl, a6, rfl, a7, a8, a9, ⟨⟨⟨-, w1⟩, -⟩, -⟩, -, a10, rfl, a11, rfl, a12, rfl, -, -, -, a13, rfl, -, t⟩ | ⟨-, rfl, -⟩ :=
    (show ((_ && _) = true ∧ _) ∨ (¬ (_ && _) = true ∧ _ ∧ _) from by with_reducible assumption) <;> first
  | (dsimp only at w1 t
     obtain ⟨-, rfl, p, ⟨hp, -⟩, -, rfl, -, rfl, o, ⟨ho, -⟩, -, rfl, rfl, -⟩ := t
     have R := not_allow u (by assumption)
     replace R := R rfl
     have M := mid_drop M0
     replace M := M _ o p w1 R hp ho
     have O := old_drop O0
     replace O := O _ o p w1)
  | (have M := M0
     have O := O0)))
set_option maxHeartbeats 0
theorem compress.correct : compress.spec := by
  intro src s four
  -- To the copy of the old table.
  vcgen +jp [compress] until (Std.slicesClone _)
  rotate_right
  · rename_i g s0 e0 u o h v e1
    have c : Cut s0 v := by
      obtain ⟨n, a, e, t, ⟨z, -⟩, v', e', q⟩ | ⟨n, q⟩ := h
      · cases e; cases e'; cases e1.symm.trans q; exact cut_none n z
      · cases e1.symm.trans q; exact cut_same n
    clear h
    subst e0 e1
    replace g : begun s0 src := g.2
    have g' : begun v src := begun_cut g c
    -- To the histogram.
    vcgen +jp until (Ptr.modify _ _)
    rotate_right
    · rename_i b v' e1 u1 o m use h w e2 u2 want h'
      cases e1
      obtain ⟨-, m', use', b', ⟨-, C⟩, r1, r2, r3⟩ | ⟨n, -⟩ := h
      rotate_left
      · exact absurd (most_none g') n
      subst r1 r2 r3 e2
      have W : want.toInt ≤ src.data.size := by
        obtain ⟨-, a, e, r⟩ | ⟨-, r⟩ := h'
        · cases e; rw [r]; exact Int.le_trans (want_le zero_len) (Int.le_of_eq (len_int _))
        · rw [r]; exact Int.le_of_eq (len_int _)
      clear h'
      replace C : counted v w src m use := C
      have D := during_of g c C
      have K := knows_of C
      have N := not_more C
      have O0 := old_of c C
      -- To the new table.
      vcgen +jp until (Scratch.buildCTable _ _)
      rotate_right
      · rename_i x6 z er h1 a1 e1 x3 y old mar h2
        have Q : ∃ x, y = some x ∧ Mid s0 x src want use ∧ Old s0 before x := by
          obtain ⟨rfl, -⟩ := h2
          p_state
          have M0 := mid_of g c C W (by assumption)
          p_mid
          · exact ⟨_, rfl, M, O⟩
          · exact ⟨_, rfl, M, O⟩
        clear h2 h1 C D K N O0 W
        obtain ⟨x, rfl, M, O⟩ := Q
        vcgen +jp
        all_goals p_state
        all_goals first
          | p_end
          | exact M.two
          | exact none_or (by assumption)
          | exact .inr rfl
          | exact M.bytes.1
          | exact M.bytes.2
          | exact M.want
          | skip
        -- With the new table.
        all_goals have N0 := new_built M _ (by assumption)
        all_goals have O1 := old_built O _ (by assumption)
        all_goals clear O
        all_goals first
          | exact Option.some_ne_none _
          | exact N0.1.coded
          | exact N0.1.two
          | exact N0.1.sized
          | exact N0.2
          | skip
        all_goals subst_vars
        all_goals have N := new_next N0.1 _ (by assumption)
        all_goals have O := old_wrote O1 (by assumption)
        all_goals clear N0 O1
        all_goals first
          | exact Option.some_ne_none _
          | exact new_count N
          | exact new_syms N
          | exact new_size N (by assumption)
          | exact new_old N (by assumption)
          | exact new_coded' N
          | exact ((by assumption : _ = none → headed _ ∧ _) (Option.not_isSome_iff_eq_none.1 (by assumption))).2
          | exact during.ready (new_none N)
          | exact during.hard (new_none N)
          | exact (one_name (by assumption) (by assumption)).elim
          | exact during.ready (during.wrote N.during (by assumption))
          | exact during.hard (during.wrote N.during (by assumption))
          | (have R := new_reused (four := four) N (by assumption); exact R _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
          | (have R := new_reused (four := four) N (by assumption); exact R _ _ _ (by assumption) (by assumption) rfl rfl (by assumption))
          | exact len_ge
          | exact Int.le_of_eq (len_int _)
          | exact table_fits (by assumption) (by assumption) (by assumption)
          | (have F := finish (four := four) N g (by assumption) (by assumption) O M.want; exact (F _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).1)
          | (have F := finish (four := four) N g (by assumption) (by assumption) O M.want; exact (F _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)).2)
          | exact during.ready (new_dropped N _ _ (by assumption))
          | exact during.hard (new_dropped N _ _ (by assumption))
          | (have L := during.log (new_none N); exact L)
          | (have L := during.log N.during; exact L)
          | exact during.log (during.wrote N.during (by assumption))
          | (have L := during.log (new_dropped N _ default (by assumption)); exact L)
          | exact finish_log N (by assumption)
          | skip
      all_goals p_state
      all_goals first
        | p_end
        | exact .inr rfl
        | exact .inl (.inr rfl)
        | exact D.ready
        | exact D.hard
        | exact single_of D C a!
        | (have L := during.log D; exact L)
        | (have U := usable_of D (K ((Bool.and_eq_true _ _).mp a!).2); exact U)
        | exact (mid_of g c C W a!).bytes.2
        | (have o := (mid_of g c C W a!).out; dsimp only at o ⊢; omega)
        | (have B := during_back D; exact during.ready (B _ _ _ (by assumption)))
        | (have B := during_back D; exact during.hard (B _ _ _ (by assumption)))
        | (have B := during_back D; have L := during.log (B _ default default (by assumption)); exact L)
        | (have F := fits_want a! W
           have P := prefer_ok (four := four) D (K ((Bool.and_eq_true _ _).mp a!).2) (mid_of g c C W a!).out
           exact P _ _ _ (by assumption) a! F.1 F.2)
        | skip
      -- After the first try of the old table.
      all_goals have M0 := mid_of g c C W (by assumption)
      all_goals p_mid
      all_goals clear C D K
      all_goals first
        | exact Option.some_ne_none _
        | exact M.count
        | exact M.syms
        | exact M.bytes.1
        | exact M.size (by assumption) (by assumption)
        | exact M.bytes.2
        | exact usable_of M.during (M.old (by assumption))
        | exact none_or (by assumption)
        | exact (one_name (by assumption) (by assumption)).elim
        | exact during.ready (during.wrote M.during (by assumption))
        | exact during.hard (during.wrote M.during (by assumption))
        | exact during.log (during.wrote M.during (by assumption))
        | (have L := during.log M.during; exact L)
        | (rw [len_int]; exact M.bytes.1)
        | (rw [len_int]; exact M.bytes.2)
        | exact M.reused (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
    all_goals p_state
    all_goals first
      | exact g'
      | exact absurd (most_none g') (by assumption)
      | (obtain ⟨-, -, -, b, ⟨n, -⟩, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ := (show (_ ∧ _) ∨ _ ∧ _ from by assumption) <;> first | exact n | exact Option.some_ne_none _)
  all_goals p_state
  all_goals first
    | with_reducible assumption
    | exact Int.le_refl _
    | exact Int.natCast_nonneg _
    | (obtain ⟨-, -, -, -, -, -, -, rfl⟩ | ⟨-, rfl⟩ := (show (_ ∧ _) ∨ _ ∧ _ from by assumption) <;> exact Option.some_ne_none _)
go_spec compress.correct
end packgo
